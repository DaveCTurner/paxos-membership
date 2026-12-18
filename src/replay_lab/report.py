"""Render per-attempt and aggregate wargame reports.

Reports separate four evidence layers: what the rollout says, what local
artifacts prove, what the router proposes, and what actually happened.  This is
prior art for tuning proof-assistant routing with evidence rather than
impressions: diagnostic classes, retry outcomes, token use, and disagreements
are visible without publishing private reasoning.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path
from typing import Any

from . import read_json, write_json


def _short(text: str, limit: int = 320) -> str:
    text = " ".join(str(text or "").split())
    return text if len(text) <= limit else text[: limit - 1] + "…"


def _compiler_summary(attempt: dict[str, Any]) -> str:
    result = attempt.get("compiler_result") or {}
    if not result:
        return "not run"
    exit_code = result.get("exit_code")
    diagnostics = _short(result.get("diagnostics", ""), 240)
    return f"exit {exit_code}" + (f": {diagnostics}" if diagnostics else "")


def _evidence_summary(value: Any) -> str:
    if not isinstance(value, dict):
        return _short(value, 360)
    if "response" in value:
        response = _short(value.get("response"), 220)
        evidence = value.get("explicit_action_evidence")
        return f"response: {response}" + (f"; action evidence: {_short(evidence, 120)}" if evidence else "")
    if "compiler_ran" in value:
        diagnostics = value.get("diagnostics") or []
        first = _short(diagnostics[0].get("exact", ""), 180) if diagnostics and isinstance(diagnostics[0], dict) else ""
        return (
            f"compiler_ran={value.get('compiler_ran')}, outcome={value.get('actual_outcome')}, "
            f"forbidden={value.get('forbidden_tokens')}, diagnostics={len(diagnostics)}"
            + (f"; first: {first}" if first else "")
        )
    if "next_action" in value:
        return f"{value.get('next_action')} ({value.get('classification')}): {_short(value.get('reason'), 180)}"
    if "actual_action" in value:
        return f"{value.get('actual_action')}; evidence={_short(value.get('evidence'), 180)}"
    return _short(value, 360)


def _lesson(attempt: dict[str, Any]) -> str:
    forbidden = attempt.get("forbidden_tokens") or {}
    if forbidden:
        return "Placeholders are rejection evidence, not partial success."
    if attempt.get("router_class") == "forbidden_placeholder":
        return "Placeholders are rejection evidence, not partial success."
    actual = attempt.get("actual_action")
    if actual == "design_review" and attempt.get("router_action") == "accept":
        return "Compilation does not establish fidelity to the intended theorem statement."
    feedback = attempt.get("diagnostic_feedback_summary") or {}
    if not feedback and isinstance(attempt.get("diagnostic_feedback"), list):
        kinds = {item.get("kind") for item in attempt["diagnostic_feedback"] if isinstance(item, dict)}
        feedback = {"exact_sent": "exact" in kinds, "equivalent_sent": "equivalent" in kinds}
    if attempt.get("compiler_ran") and not feedback.get("exact_sent"):
        return "A local diagnostic is not model feedback unless a later request contains it verbatim."
    if attempt.get("router_action") == "try_omega":
        return "Linear Nat/Int goals are a good deterministic automation target."
    if attempt.get("router_action") == "escalate_to_leanstral":
        return "Repeated identical diagnostics warrant escalation rather than another blind retry."
    return "No additional lesson recorded."


def build_report(replay: dict[str, Any] | list[dict[str, Any]]) -> dict[str, Any]:
    attempts = replay.get("attempts", []) if isinstance(replay, dict) else replay
    rows: list[dict[str, Any]] = []
    failure_classes: Counter[str] = Counter()
    prompt_tokens = 0
    completion_tokens = 0
    response_times: list[float] = []
    compile_successes = 0
    rejected_placeholders = 0
    agreements = 0
    disagreements = 0
    unknown_agreement = 0

    for attempt in attempts:
        usage = attempt.get("usage") or {}
        prompt_tokens += int(usage.get("prompt_tokens") or 0)
        completion_tokens += int(usage.get("completion_tokens") or 0)
        duration = attempt.get("duration_seconds")
        if duration is None:
            duration = attempt.get("model_response_time_seconds")
        if isinstance(duration, (int, float)):
            response_times.append(float(duration))

        compiler = attempt.get("compiler_result") or {}
        if compiler.get("exit_code") == 0:
            compile_successes += 1
        if attempt.get("router_class") == "forbidden_placeholder" or attempt.get("had_sorry"):
            rejected_placeholders += 1
        if attempt.get("router_class") not in (None, "accept", "unknown"):
            failure_classes[attempt["router_class"]] += 1

        correct = attempt.get("router_correct")
        if correct is True:
            agreements += 1
        elif correct is False:
            disagreements += 1
        else:
            unknown_agreement += 1

        blocks_value = attempt.get("lean_blocks") or []
        block_count = blocks_value if isinstance(blocks_value, int) else len(blocks_value)
        rows.append(
            {
                "attempt_id": attempt.get("attempt_id", "unknown"),
                "prompt_goal": _short(attempt.get("prompt", "")),
                "model_answer_summary": _short(attempt.get("response", "")),
                "lean_blocks": block_count,
                "proof_complete": attempt.get("proof_complete", "unknown"),
                "compiler_result": _compiler_summary(attempt),
                "router_decision": attempt.get("router_action", "unknown"),
                "router_class": attempt.get("router_class", "unknown"),
                "actual_decision": attempt.get("actual_action", "unknown"),
                "agreement": attempt.get("router_correct"),
                "prompt_tokens": usage.get("prompt_tokens"),
                "completion_tokens": usage.get("completion_tokens"),
                "lesson": _lesson(attempt),
                "rollout_says": attempt.get("rollout_says"),
                "artifacts_prove": attempt.get("artifacts_prove"),
                "router_would_do": attempt.get("router_would_do"),
                "actually_happened": attempt.get("actually_happened"),
            }
        )

    known = agreements + disagreements
    aggregate = {
        "attempts": len(attempts),
        "compile_successes": compile_successes,
        "rejected_placeholders": rejected_placeholders,
        "model_response_seconds_total": round(sum(response_times), 3),
        "model_response_seconds_mean": round(sum(response_times) / len(response_times), 3) if response_times else None,
        "prompt_tokens": prompt_tokens,
        "completion_tokens": completion_tokens,
        "router_agreement": round(agreements / known, 4) if known else None,
        "router_agreements": agreements,
        "router_disagreements": disagreements,
        "router_agreement_unknown": unknown_agreement,
        "most_common_failure_classes": failure_classes.most_common(),
    }
    return {"attempts": rows, "aggregate": aggregate}


def render_markdown(report: dict[str, Any]) -> str:
    aggregate = report["aggregate"]
    lines = [
        "# Offline proof-session wargame report",
        "",
        "This report separates four evidence layers: what the rollout says, what local artifacts prove, what the router would do, and what actually happened.",
        "",
        "## Aggregate",
        "",
        f"- Attempts: {aggregate['attempts']}",
        f"- Compile successes: {aggregate['compile_successes']}",
        f"- Rejected placeholders: {aggregate['rejected_placeholders']}",
        f"- Model response time: {aggregate['model_response_seconds_total']}s total, {aggregate['model_response_seconds_mean']}s mean",
        f"- Tokens: {aggregate['prompt_tokens']} prompt, {aggregate['completion_tokens']} completion",
        f"- Router agreement: {aggregate['router_agreement']} ({aggregate['router_agreements']} agree, {aggregate['router_disagreements']} disagree, {aggregate['router_agreement_unknown']} unknown)",
        f"- Common failure classes: {aggregate['most_common_failure_classes']}",
        "",
        "## Attempts",
        "",
    ]
    for row in report["attempts"]:
        lines.extend(
            [
                f"### {row['attempt_id']}",
                "",
                f"- **Prompt goal:** {row['prompt_goal']}",
                f"- **Model answer:** {row['model_answer_summary']}",
                f"- **Lean blocks:** {row['lean_blocks']}",
                f"- **Proof complete:** {row['proof_complete']}",
                f"- **Compiler:** {row['compiler_result']}",
                f"- **Router:** {row['router_decision']} (`{row['router_class']}`)",
                f"- **Actual decision:** {row['actual_decision']}",
                f"- **Agreement:** {row['agreement']}",
                f"- **Tokens:** {row['prompt_tokens']} prompt / {row['completion_tokens']} completion",
                f"- **Lesson:** {row['lesson']}",
                "",
                "#### Evidence layers",
                "",
                f"- **Rollout says:** {_evidence_summary(row['rollout_says'])}",
                f"- **Local artifacts prove:** {_evidence_summary(row['artifacts_prove'])}",
                f"- **Router would do:** {_evidence_summary(row['router_would_do'])}",
                f"- **Actually happened:** {_evidence_summary(row['actually_happened'])}",
                "",
            ]
        )
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="replay JSON")
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--md-out", type=Path)
    args = parser.parse_args(argv)
    report = build_report(read_json(args.input))
    if args.json_out:
        write_json(args.json_out, report)
    if args.md_out:
        args.md_out.parent.mkdir(parents=True, exist_ok=True)
        args.md_out.write_text(render_markdown(report) + "\n", encoding="utf-8")
    if not args.json_out and not args.md_out:
        print(render_markdown(report))


if __name__ == "__main__":
    main()
