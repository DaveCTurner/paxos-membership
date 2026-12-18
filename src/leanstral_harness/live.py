"""Bounded live proof loop with deterministic routing and no pod mutations."""

from __future__ import annotations

from collections import Counter
from copy import deepcopy
from dataclasses import dataclass, replace
import json
import math
import sys
from pathlib import Path
import time
from typing import Any, Callable
from uuid import uuid4

from .compiler import CompilationResult, Runner, compile_candidate
from .diagnostics import fingerprint_diagnostic
from .extraction import extract_response
from .persistence import Attempt, save_attempt
from .router import Decision, Fidelity, assess_fidelity, infrastructure_decision, retry_instruction, route_candidate
from .structural import StructuralResult, check_structure
from .tasks import Task
from .transport import DEFAULT_MODEL, ChatResult, Transport, TransportError, wait_for_models


@dataclass(frozen=True)
class LiveResult:
    run_id: str
    state: str
    readiness: dict[str, Any]
    attempts: list[Attempt]
    decisions: list[dict[str, Any]]
    output_dir: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "run_id": self.run_id,
            "state": self.state,
            "readiness": self.readiness,
            "attempt_ids": [attempt.attempt_id for attempt in self.attempts],
            "decisions": self.decisions,
            "output_dir": self.output_dir,
        }


def diagnostic_text(attempt: Attempt) -> str:
    """Preserve complete compiler streams verbatim for targeted retries."""
    if attempt.compiler is None:
        return ""
    stdout = attempt.compiler.stdout
    stderr = attempt.compiler.stderr
    if stdout and stderr:
        return stdout + ("\n" if not stdout.endswith("\n") else "") + stderr
    return stdout or stderr


def _failing_candidate(parent: Attempt) -> str:
    blocks = parent.extracted_lean_blocks
    if parent.candidate_index is not None and 0 <= parent.candidate_index < len(blocks):
        return blocks[parent.candidate_index]["text"]
    if len(blocks) == 1:
        return blocks[0]["text"]
    return "\n\n".join(f"Unselected block {block['index']}:\n{block['text']}" for block in blocks)


def _fixed_source_section(task: Task) -> str:
    if task.fixed_source is None:
        return ""
    return f"\nFixed Lean source and context:\n```lean\n{task.fixed_source}\n```\n"


def _console_block(compilation: CompilationResult) -> str:
    command = list(compilation.command)
    if compilation.candidate_path in command:
        command[command.index(compilation.candidate_path)] = Path(compilation.candidate_path).name
    lines = ["```console", "$ " + " ".join(command)]
    output = compilation.stdout or compilation.stderr
    if compilation.stdout and compilation.stderr:
        output = compilation.stdout + ("\n" if not compilation.stdout.endswith("\n") else "") + compilation.stderr
    if output.strip():
        lines.append(output.rstrip("\n"))
    lines.append(f"[exit status: {compilation.exit_code}]")
    lines.append("```")
    return "\n".join(lines) + "\n"


def console_session(parent: Attempt) -> str:
    """The compile step as a shell session: the command, its raw output, its status."""
    if parent.compiler is None:
        return ""
    return _console_block(parent.compiler)


def build_retry_messages(task: Task, parent: Attempt, instruction: str) -> list[dict[str, Any]]:
    session = console_session(parent)
    candidate = _failing_candidate(parent)
    return [{
        "role": "user",
        "content": (
            "The intended proposition and all premises are fixed. Do not add axioms, "
            "premises, placeholders, or change the theorem statement.\n\n"
            f"Intended theorem:\n{task.intended_theorem}\n"
            f"{_fixed_source_section(task)}\n"
            + (f"Candidate.lean:\n```lean\n{candidate}\n```\n\n" if candidate.strip() else "")
            + session
            + (
                "Instruction: Make the command above exit with status 0 by fixing Candidate.lean. "
                "Return one complete replacement Lean block.\n"
                if session else f"Instruction: {instruction}\n"
            )
        ),
    }]


def _log(message: str) -> None:
    print(message, file=sys.stderr, flush=True)


def _message_chars(messages: list[dict[str, Any]]) -> int:
    return sum(len(str(message.get("content", ""))) for message in messages)


def estimate_prompt_tokens(
    messages: list[dict[str, Any]], observed: tuple[int, int] | None = None,
) -> int:
    """Conservative prompt size: 2.5 characters per token, tightened by the server's
    own count for an earlier prompt in the same run when that was denser."""
    chars = _message_chars(messages)
    ratio = 2.5
    if observed is not None:
        observed_chars, observed_tokens = observed
        if observed_chars > 0 and observed_tokens > 0:
            ratio = min(ratio, observed_chars / observed_tokens)
    return max(1, math.ceil(chars / ratio))


def completion_cap(
    task: Task, messages: list[dict[str, Any]], *,
    max_tokens: int | None = None, observed: tuple[int, int] | None = None,
) -> int:
    """Largest completion allowance keeping prompt plus completion inside the budget."""
    budget = math.floor(task.context_window * task.context_budget)
    return min(max_tokens or task.max_tokens, budget - estimate_prompt_tokens(messages, observed))


def _initial_messages(task: Task) -> list[dict[str, Any]]:
    return [{
        "role": "user",
        "content": (
            f"{task.initial_prompt}\n\nThe intended theorem is fixed:\n{task.intended_theorem}\n"
            f"{_fixed_source_section(task)}\n"
            "Do not add axioms, premises, or placeholders. Return exactly one complete Lean fenced block."
        ),
    }]


def _save_run(result: LiveResult, output_dir: Path) -> None:
    (output_dir / "run.json").write_text(json.dumps(result.to_dict(), indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def _stop_state(classification: str) -> str:
    return {
        "retry_budget_exhausted": "retry_budget_exhausted",
        "response_budget_exhausted": "response_budget_exhausted",
        "repeated_diagnostic": "proof_design_review_required",
        "semantic_drift": "semantic_drift_rejected",
        "endpoint_unavailable": "endpoint_unavailable",
        "context_budget_exhausted": "context_budget_exhausted",
    }.get(classification, "stopped")


def run_live(
    task: Task,
    transport: Transport,
    output_dir: str | Path,
    *,
    model: str | None = None,
    max_tokens: int | None = None,
    candidate_index: int | None = None,
    temperature: float | None = None,
    reasoning_effort: str | None = None,
    compiler_runner: Runner | None = None,
    readiness_max_probes: int = 30,
    readiness_interval: float = 5,
    sleep: Callable[[float], None] = time.sleep,
    clock: Callable[[], float] = time.monotonic,
) -> LiveResult:
    """Run repeated attempts against one endpoint configuration.

    The router decision is persisted with its attempt before a retry or stop is
    executed.  Success only reaches ``semantic_review_pending``; this function
    never declares a theorem proved.
    """
    output = Path(output_dir)
    output.mkdir(parents=True, exist_ok=True)
    run_id = uuid4().hex[:12]
    selected_model = model or task.model or DEFAULT_MODEL
    selected_temperature = temperature if temperature is not None else task.temperature
    selected_effort = reasoning_effort or task.reasoning_effort
    readiness = wait_for_models(
        transport,
        max_probes=readiness_max_probes,
        interval=readiness_interval,
        sleep=sleep,
        clock=clock,
    )
    readiness_record = {
        "ready": readiness.ready,
        "probes": readiness.probes,
        "waits": readiness.waits,
        "elapsed_seconds": readiness.elapsed_seconds,
        "state": readiness.state,
    }
    decisions: list[dict[str, Any]] = []
    if not readiness.ready:
        decision = infrastructure_decision(False, retries_remaining=task.retry_budget)
        decisions.append(decision.to_dict())
        result = LiveResult(run_id, "waiting", readiness_record, [], decisions, str(output))
        _save_run(result, output)
        return result
    if task.response_budget == 0:
        decisions.append({
            "classification": "response_budget_exhausted",
            "action": "stop",
            "reason": "response budget is zero",
            "retry_budget_remaining": task.retry_budget,
            "evidence": ["task_budget"],
        })
        result = LiveResult(run_id, "response_budget_exhausted", readiness_record, [], decisions, str(output))
        _save_run(result, output)
        return result

    attempts: list[Attempt] = []
    repeated_counts: Counter[str] = Counter()
    messages = _initial_messages(task)
    state = "response_budget_exhausted"
    observed: tuple[int, int] | None = None
    for retry_number in range(task.response_budget):
        attempt_id = f"{run_id}-{retry_number:03d}"
        parent_id = attempts[-1].attempt_id if attempts else None
        prompt_chars = _message_chars(messages)
        token_limit = completion_cap(task, messages, max_tokens=max_tokens, observed=observed)
        if token_limit < 1:
            decisions.append({
                "classification": "context_budget_exhausted",
                "action": "stop",
                "confidence": 1.0,
                "reason": "estimated prompt tokens leave no completion room inside the context budget",
                "retry_budget_remaining": max(0, task.retry_budget - retry_number),
                "evidence": ["task_budget"],
                "context_window": task.context_window,
                "context_budget": task.context_budget,
                "estimated_prompt_tokens": estimate_prompt_tokens(messages, observed),
            })
            state = "context_budget_exhausted"
            break
        try:
            _log(
                f"[{attempt_id}] REQUEST SENT to {selected_model}: {prompt_chars} chars, "
                f"max_tokens {token_limit}, temperature {selected_temperature}, reasoning_effort {selected_effort}"
            )
            response = transport.chat(
                messages, model=selected_model, max_tokens=token_limit,
                temperature=selected_temperature, reasoning_effort=selected_effort,
            )
        except TransportError as exc:
            _log(f"[{attempt_id}] TRANSPORT ERROR: {exc}" + (f" (HTTP {exc.status})" if exc.status else ""))
            decision = Decision(
                "endpoint_unavailable", "stop", 1.0,
                "model endpoint request failed; no pod lifecycle action is permitted",
                max(0, task.retry_budget - retry_number), ["models_endpoint", "transport_error"], [],
            )
            attempt = Attempt(
                attempt_id=attempt_id, parent_id=parent_id, task_id=task.task_id,
                intended_theorem=task.intended_theorem, prompt_messages=deepcopy(messages),
                raw_response="", extracted_lean_blocks=[],
                extraction_issues=[{"kind": "transport_error", "message": "no model response received", "offset": 0}],
                model=selected_model, usage={}, candidate_file_path=None, compiler=None,
                router=decision.to_dict(), retry_number=retry_number, repeated_diagnostic_count=0,
                semantic_review={"status": "not_performed"}, final_disposition="endpoint_unavailable",
                finish_reason=None, model_latency_seconds=None, statement_fidelity={"status": "unknown", "reason": "no candidate"},
            )
            save_attempt(attempt, output)
            attempts.append(attempt)
            decisions.append(decision.to_dict())
            state = "endpoint_unavailable"
            break

        reported = response.usage.get("prompt_tokens") if isinstance(response.usage, dict) else None
        if isinstance(reported, int) and not isinstance(reported, bool) and reported > 0:
            observed = (prompt_chars, reported)
        extraction = extract_response(response.content)
        selected = None
        selected_position = None
        selection_valid = len(extraction.blocks) == 1
        if len(extraction.blocks) == 1:
            selected_position = candidate_index if candidate_index is not None else 0
            if selected_position == 0:
                selected = extraction.blocks[0]
            else:
                selection_valid = False
        elif candidate_index is not None and 0 <= candidate_index < len(extraction.blocks):
            selected_position = candidate_index
            selected = extraction.blocks[candidate_index]
            selection_valid = True
        elif candidate_index is not None:
            selection_valid = False

        structural = check_structure(selected.text) if selected else StructuralResult(True)
        fidelity = assess_fidelity(task.intended_theorem, selected.text, fixed_source=task.fixed_source) if selected else Fidelity("unknown", "no candidate selected")
        compilation = None
        _log(
            f"[{attempt_id}] RESPONSE RECEIVED: finish={response.finish_reason}, "
            f"prompt_tokens={response.usage.get('prompt_tokens')}, "
            f"completion_tokens={response.usage.get('completion_tokens')}, "
            f"latency={response.latency_seconds:.1f}s, lean_blocks={len(extraction.blocks)}"
        )
        if selected is not None and structural.accepted:
            compilation = compile_candidate(
                selected.text, task.project_root, filename="Candidate.lean",
                runner=compiler_runner,
            )
            _log(f"[{attempt_id}] COMPILE exit status {compilation.exit_code}")
            for line in _console_block(compilation).splitlines():
                _log("    " + line)
        retries_remaining = max(0, task.retry_budget - retry_number)
        responses_remaining = task.response_budget - retry_number
        decision = route_candidate(
            extraction=extraction, structural=structural, compilation=compilation,
            fidelity=fidelity, finish_reason=response.finish_reason,
            repeated_counts=repeated_counts, retries_remaining=retries_remaining,
            responses_remaining=responses_remaining, candidate_selected=selection_valid,
        )
        if compilation:
            for item in compilation.diagnostics:
                if item.severity == "error":
                    repeated_counts[fingerprint_diagnostic(item)] += 1
        semantic_review = {
            "status": "not_performed",
            "statement_fidelity": fidelity.to_dict(),
        }
        disposition = "retry_requested"
        if decision.action == "accept_semantic_review_pending":
            disposition = "semantic_review_pending"
            semantic_review = {
                "status": "required",
                "statement_fidelity": fidelity.to_dict(),
                "reason": "local compilation does not establish mathematical correctness",
            }
        elif decision.action not in {"targeted_leanstral_retry"}:
            disposition = decision.classification
        attempt = Attempt(
            attempt_id=attempt_id, parent_id=parent_id, task_id=task.task_id,
            intended_theorem=task.intended_theorem, prompt_messages=deepcopy(response.messages),
            raw_response=response.content,
            extracted_lean_blocks=[block.to_dict() for block in extraction.blocks],
            extraction_issues=[issue.to_dict() for issue in extraction.issues],
            model=response.model, usage=deepcopy(response.usage),
            candidate_file_path=compilation.candidate_path if compilation else None,
            compiler=compilation, router=decision.to_dict(), retry_number=retry_number,
            repeated_diagnostic_count=max(
                (repeated_counts[key] for key in decision.diagnostic_fingerprints), default=0
            ),
            semantic_review=semantic_review, final_disposition=disposition,
            structural_checks=structural, finish_reason=response.finish_reason,
            model_latency_seconds=response.latency_seconds,
            candidate_index=selected_position if selected else None,
            statement_fidelity=fidelity.to_dict(),
            request_max_tokens=token_limit,
        )
        save_attempt(attempt, output)
        attempts.append(attempt)
        decisions.append(decision.to_dict())
        _log(f"[{attempt_id}] ROUTER: {decision.classification} -> {decision.action}")
        if parent_id is not None and diagnostic_text(attempts[-2]):
            sent_in = attempt_id if any(
                diagnostic_text(attempts[-2]) in str(message.get("content", ""))
                for message in attempt.prompt_messages
            ) else None
            if sent_in:
                router = dict(attempts[-2].router)
                router["diagnostic_sent_in_later_request"] = True
                router["sent_in_attempt_id"] = sent_in
                attempts[-2] = replace(attempts[-2], router=router)
                save_attempt(attempts[-2], output)

        if decision.action == "accept_semantic_review_pending":
            state = "semantic_review_pending"
            break
        if decision.action != "targeted_leanstral_retry":
            state = _stop_state(decision.classification)
            break
        messages = build_retry_messages(task, attempt, retry_instruction(decision.classification))
        if decision.classification in {"response_truncated", "malformed_extraction"}:
            token_limit = max(256, token_limit // 2)

    result = LiveResult(run_id, state, readiness_record, attempts, decisions, str(output))
    _save_run(result, output)
    return result
