from __future__ import annotations

from dataclasses import replace
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from urllib.error import URLError

from leanstral_harness.live import run_live
from leanstral_harness.compiler import CompilationResult
from leanstral_harness.diagnostics import Diagnostic, classify_diagnostic
from leanstral_harness.extraction import extract_response
from leanstral_harness.router import route_candidate
from leanstral_harness.structural import StructuralResult, check_structure
from leanstral_harness.tasks import Task
from leanstral_harness.transport import (
    ChatResult,
    EndpointConfig,
    HttpTransport,
    TransportError,
    USER_AGENT,
    load_endpoint_config,
    wait_for_models,
)


REPO = Path(__file__).resolve().parents[3]
FIXTURE = Path(__file__).with_name("fixtures") / "application_type_mismatch.txt"
THEOREM = "theorem smoke (n : Nat) : n + 0 = n := by omega"


class FakeResponse:
    def __init__(self, body: dict):
        self.body = json.dumps(body).encode()
        self.status = 200

    def __enter__(self):
        return self

    def __exit__(self, *args):
        return False

    def read(self):
        return self.body


class FakeTransport:
    def __init__(self, responses=(), models=()):
        self.responses = list(responses)
        self.models_results = list(models) or [{"data": [{"id": "leanstral"}]}]
        self.models_calls = 0
        self.chat_calls = []

    def models(self):
        self.models_calls += 1
        value = self.models_results.pop(0) if self.models_results else {"data": []}
        if isinstance(value, Exception):
            raise value
        return value

    def chat(
        self, messages: list[dict[str, Any]], *, model: str, max_tokens: int,
        temperature: float = 1.0, reasoning_effort: str = "high",
    ) -> ChatResult:
        self.chat_calls.append({
            "messages": deepcopy(messages), "model": model, "max_tokens": max_tokens,
            "temperature": temperature, "reasoning_effort": reasoning_effort,
        })
        value = self.responses.pop(0) if self.responses else TransportError("no fake response available")
        if isinstance(value, Exception):
            raise value
        return ChatResult(
            messages=deepcopy(messages), content=value, model=model,
            usage={"prompt_tokens": 10, "completion_tokens": 5, "total_tokens": 15},
            finish_reason="stop", latency_seconds=0.125,
        )


class LiveTests(unittest.TestCase):
    def setUp(self) -> None:
        scratch = REPO / ".tmp"
        scratch.mkdir(exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(prefix="leanstral-live-test-", dir=scratch)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.output = self.root / "attempts"
        self.task = Task(
            task_id="smoke", intended_theorem=THEOREM, initial_prompt="Prove the smoke theorem.",
            retry_budget=2, response_budget=3, project_root=self.root,
        )

    def lean(self, source: str) -> str:
        return f"```lean\n{source}\n```"

    def records(self):
        return [json.loads(path.read_text()) for path in sorted(self.output.glob("*.json")) if path.name != "run.json"]

    def compiler_success(self, command, **kwargs):
        return subprocess.CompletedProcess(command, 0, "", "")

    def test_readiness_is_model_based_not_running_pod_state(self) -> None:
        state = self.root / "state"
        state.mkdir()
        (state / "leanstral-pod-state.json").write_text(json.dumps({"desiredStatus": "RUNNING", "proxyUrl": "https://unit.invalid"}))
        (state / "leanstral-vllm-key").write_text("not-used")
        transport = FakeTransport(models=[{"data": []}, TransportError("not ready"), {"data": [{"id": "ready"}]}])
        sleeps = []
        ticks = iter((0.0, 1.0, 2.0, 3.0))
        result = wait_for_models(transport, max_probes=3, interval=7, sleep=sleeps.append, clock=lambda: next(ticks))
        self.assertTrue(result.ready)
        self.assertEqual((result.probes, result.waits), (3, 2))
        self.assertEqual(sleeps, [7, 7])

    def test_not_ready_stops_without_chat_or_lifecycle_calls(self) -> None:
        transport = FakeTransport(models=[{"data": []}])
        with patch("subprocess.run", side_effect=AssertionError("lifecycle/subprocess call")) as run:
            result = run_live(self.task, transport, self.output, readiness_max_probes=2, sleep=lambda _: None)
        self.assertEqual(result.state, "waiting")
        self.assertEqual(result.readiness["probes"], 2)
        self.assertEqual(transport.chat_calls, [])
        self.assertEqual(result.attempts, [])
        run.assert_not_called()
        self.assertIn("waiting", (self.output / "run.json").read_text())

    def test_success_requires_semantic_review_and_reuses_endpoint_configuration(self) -> None:
        transport = FakeTransport([self.lean(THEOREM)])
        result = run_live(self.task, transport, self.output, compiler_runner=self.compiler_success)
        self.assertEqual(result.state, "semantic_review_pending")
        self.assertEqual(len(transport.chat_calls), 1)
        self.assertEqual(transport.models_calls, 1)
        record = self.records()[0]
        self.assertEqual(record["router"]["action"], "accept_semantic_review_pending")
        self.assertEqual(record["semantic_review"]["status"], "required")
        self.assertNotEqual(record["final_disposition"], "proved")
        self.assertEqual(record["model_latency_seconds"], 0.125)
        self.assertEqual(record["finish_reason"], "stop")
        self.assertEqual(record["prompt_messages"], transport.chat_calls[0]["messages"])

    def test_multiline_application_mismatch_is_verbatim_in_targeted_retry(self) -> None:
        diagnostic = FIXTURE.read_text()
        transport = FakeTransport([self.lean(THEOREM), self.lean(THEOREM)])

        calls = 0

        def compiler(command, **kwargs):
            nonlocal calls
            calls += 1
            if calls > 1:
                return self.compiler_success(command, **kwargs)
            text = diagnostic
            return subprocess.CompletedProcess(command, 1, stdout=text, stderr="")

        result = run_live(self.task, transport, self.output, compiler_runner=compiler)
        self.assertEqual(result.state, "semantic_review_pending")
        retry = transport.chat_calls[1]["messages"][0]["content"]
        self.assertIn(THEOREM, retry)
        self.assertIn(THEOREM, retry)
        self.assertIn(diagnostic, retry)
        self.assertIn("has type\n  Nat\nbut is expected to have type\n  List Nat", retry)
        self.assertIn("Instruction:", retry)
        records = self.records()
        self.assertEqual(records[0]["parent_id"], None)
        self.assertEqual(records[1]["parent_id"], records[0]["attempt_id"])
        self.assertEqual(records[1]["retry_number"], 1)
        self.assertTrue(records[0]["router"]["diagnostic_sent_in_later_request"])
        self.assertEqual(records[0]["router"]["sent_in_attempt_id"], records[1]["attempt_id"])
        self.assertNotIn("diagnostic_sent_in_later_request", records[1]["router"])

    def test_repeated_fingerprint_keeps_cycling_until_budget(self) -> None:
        transport = FakeTransport([self.lean(THEOREM), self.lean(THEOREM), self.lean(THEOREM)])

        calls = 0

        def compiler(command, **kwargs):
            nonlocal calls
            calls += 1
            path = Path(command[-1])
            line = 3 if calls == 1 else 9
            text = f"{path}:{line}:2: error: unknown identifier 'Missing.name'\n"
            return subprocess.CompletedProcess(command, 1, stdout=text, stderr="")

        result = run_live(self.task, transport, self.output, compiler_runner=compiler)
        self.assertEqual(result.state, "proof_design_review_required")
        self.assertEqual(len(transport.chat_calls), 3, json.dumps(self.records()))
        records = self.records()
        self.assertEqual(records[1]["router"]["classification"], "repeated_diagnostic")
        self.assertEqual(records[1]["router"]["action"], "targeted_leanstral_retry")
        self.assertEqual(records[1]["repeated_diagnostic_count"], 2)
        self.assertEqual(records[2]["router"]["action"], "stop")
        self.assertIn("retry budget exhausted", records[2]["router"]["reason"])
        self.assertEqual(records[0]["router"]["diagnostic_fingerprints"], records[1]["router"]["diagnostic_fingerprints"])

    def test_compiling_sorry_is_structurally_rejected_without_compilation(self) -> None:
        transport = FakeTransport([self.lean("theorem smoke : True := by sorry")])

        def must_not_compile(command, **kwargs):
            raise AssertionError("forbidden candidate reached compiler")

        result = run_live(self.task, transport, self.output, compiler_runner=must_not_compile)
        record = self.records()[0]
        self.assertEqual(record["router"]["classification"], "forbidden_construct")
        self.assertFalse(record["structural_checks"]["accepted"])
        self.assertIsNone(record["compiler"])
        self.assertNotEqual(result.state, "semantic_review_pending")

    def test_added_premise_is_semantically_rejected_despite_compilation(self) -> None:
        changed = "theorem smoke (n : Nat) (extra : True) : n + 0 = n := by omega"
        transport = FakeTransport([self.lean(changed)])
        result = run_live(self.task, transport, self.output, compiler_runner=self.compiler_success)
        record = self.records()[0]
        self.assertEqual(record["router"]["classification"], "semantic_drift")
        self.assertTrue(record["statement_fidelity"]["added_premises"])
        self.assertEqual(result.state, "semantic_drift_rejected")

    def test_unknown_fidelity_is_not_proved(self) -> None:
        transport = FakeTransport([self.lean("example : True := by trivial")])
        result = run_live(self.task, transport, self.output, compiler_runner=self.compiler_success)
        record = self.records()[0]
        self.assertEqual(record["statement_fidelity"]["status"], "unknown")
        self.assertEqual(record["semantic_review"]["status"], "required")
        self.assertEqual(result.state, "semantic_review_pending")
        self.assertNotIn("proved", record["final_disposition"])

    def test_secrets_never_appear_in_records_markdown_or_errors(self) -> None:
        proxy = "https://secret-proxy.example.invalid"
        key = "sk-secret-unit-key"
        config = EndpointConfig(proxy, key)
        self.assertNotIn(proxy, repr(config))
        self.assertNotIn(key, repr(config))
        def opener(request, timeout):
            if request.full_url.endswith("/v1/models"):
                return FakeResponse({"data": [{"id": "leanstral"}]})
            return FakeResponse({
                "model": "leanstral",
                "choices": [{"message": {"content": self.lean(THEOREM)}, "finish_reason": "stop"}],
                "usage": {"total_tokens": 15},
            })

        transport = HttpTransport(config, opener=opener)
        run_live(self.task, transport, self.output, compiler_runner=self.compiler_success)
        persisted = "\n".join(path.read_text() for path in self.output.iterdir() if path.is_file())
        self.assertNotIn(proxy, persisted)
        self.assertNotIn(key, persisted)
        with self.assertRaises(TransportError) as caught:
            HttpTransport(config, opener=lambda *args, **kwargs: (_ for _ in ()).throw(URLError(f"{proxy} {key}"))).models()
        self.assertNotIn(proxy, str(caught.exception))
        self.assertNotIn(key, str(caught.exception))

    def test_endpoint_unavailable_is_explicit_stop(self) -> None:
        transport = FakeTransport([TransportError("secret failure")])
        result = run_live(self.task, transport, self.output)
        self.assertEqual(result.state, "endpoint_unavailable")
        record = self.records()[0]
        self.assertEqual(record["raw_response"], "")
        self.assertEqual(record["router"]["classification"], "endpoint_unavailable")
        self.assertNotIn("secret failure", json.dumps(record))

    def test_retry_and_response_budgets_are_enforced(self) -> None:
        transport = FakeTransport([self.lean("sorry")] * 3)
        result = run_live(replace(self.task, retry_budget=0), transport, self.output, compiler_runner=self.compiler_success)
        self.assertEqual(len(result.attempts), 1)
        self.assertEqual(result.attempts[0].router["action"], "stop")
        self.assertIn("retry budget exhausted", result.attempts[0].router["reason"])
        def compiler_failure(command, **kwargs):
            return subprocess.CompletedProcess(command, 1, stdout=FIXTURE.read_text(), stderr="")

        transport = FakeTransport([self.lean(THEOREM)] * 2)
        result = run_live(replace(self.task, response_budget=1), transport, self.root / "response-budget", compiler_runner=compiler_failure)
        self.assertEqual(len(result.attempts), 1)
        self.assertIn("response budget exhausted", result.attempts[0].router["reason"])

    def test_multiple_blocks_are_not_concatenated(self) -> None:
        transport = FakeTransport([self.lean(THEOREM) + "\n" + self.lean(THEOREM)])
        result = run_live(self.task, transport, self.output, compiler_runner=self.compiler_success)
        record = self.records()[0]
        self.assertEqual(len(record["extracted_lean_blocks"]), 2)
        self.assertEqual(record["router"]["classification"], "malformed_extraction")
        self.assertIsNone(record["compiler"])
        self.assertNotEqual(result.state, "semantic_review_pending")

    def test_explicit_candidate_index_selects_one_block(self) -> None:
        response = self.lean("bad") + "\n" + self.lean(THEOREM)
        transport = FakeTransport([response])
        result = run_live(self.task, transport, self.output, compiler_runner=self.compiler_success, candidate_index=1)
        record = self.records()[0]
        self.assertEqual(record["candidate_index"], 1)
        self.assertEqual(result.state, "semantic_review_pending", json.dumps(self.records()))

    def test_transport_posts_exact_messages_and_records_usage(self) -> None:
        requests = []

        def opener(request, timeout):
            requests.append((request, timeout))
            return FakeResponse({
                "model": "leanstral-test",
                "choices": [{"message": {"content": "exact response"}, "finish_reason": "length"}],
                "usage": {"total_tokens": 9},
            })

        ticks = iter((1.0, 1.5))
        transport = HttpTransport(EndpointConfig("https://unit.invalid", "key"), opener=opener, clock=lambda: next(ticks))
        messages = [{"role": "user", "content": "fixed"}]
        result = transport.chat(messages, model="model", max_tokens=123)
        payload = json.loads(requests[0][0].data)
        self.assertEqual(requests[0][0].get_header("User-agent"), USER_AGENT)
        self.assertEqual(payload["messages"], messages)
        self.assertEqual(payload["model"], "model")
        self.assertEqual(payload["max_tokens"], 123)
        self.assertEqual(result.messages, messages)
        self.assertEqual(result.content, "exact response")
        self.assertEqual(result.usage, {"total_tokens": 9})
        self.assertEqual(result.finish_reason, "length")
        self.assertEqual(result.latency_seconds, 0.5)

    def test_http_opener_uses_urllib_timeout_keyword(self) -> None:
        observed = {}

        def opener(request, data=None, timeout=None):
            observed.update(data=data, timeout=timeout, user_agent=request.get_header("User-agent"))
            return FakeResponse({"data": [{"id": "leanstral"}]})

        transport = HttpTransport(EndpointConfig("https://unit.invalid", "key"), opener=opener, timeout=17)
        transport.models()
        self.assertIsNone(observed["data"])
        self.assertEqual(observed["timeout"], 17)
        self.assertEqual(observed["user_agent"], USER_AGENT)


class RoutingTests(unittest.TestCase):
    def decision(self, message=None, *, response=None, finish_reason="stop"):
        extraction = extract_response(response if response is not None else f"```lean\n{THEOREM}\n```")
        compilation = None
        if message is not None:
            compilation = CompilationResult(
                "Candidate.lean", ["lake", "env", "lean", "Candidate.lean"], 1,
                f"Candidate.lean:1:1: error: {message}\n", "", 0.1,
                [Diagnostic("error", "Candidate.lean", 1, 1, message, "", classify_diagnostic(message))],
            )
        structural = check_structure(extraction.blocks[0].text) if extraction.blocks else StructuralResult(True)
        return route_candidate(
            extraction=extraction, structural=structural,
            compilation=compilation, fidelity=None, finish_reason=finish_reason,
            repeated_counts={}, retries_remaining=2, responses_remaining=2,
        )

    def test_compiler_categories(self) -> None:
        cases = {
            "unknown identifier 'Foo'": "unknown_identifier",
            "object file '/project/Mathlib.olean' of module Mathlib does not exist": "unknown_identifier",
            "application type mismatch": "application_type_mismatch",
            "parse error: unexpected token": "syntax_error",
            "unsolved goals; try omega": "unsolved_arithmetic",
            "tactic made no progress": "tactic_no_progress",
            "elaboration failed": "other",
        }
        for message, expected in cases.items():
            with self.subTest(message=message):
                decision = self.decision(message)
                self.assertEqual(decision.classification, expected)
                self.assertEqual(decision.action, "targeted_leanstral_retry")

    def test_truncated_and_filtered_responses_retry(self) -> None:
        self.assertEqual(self.decision(finish_reason="length").classification, "response_truncated")
        self.assertEqual(self.decision(finish_reason="content_filter").classification, "malformed_extraction")
        truncated = self.decision(response="```lean\ntheorem incomplete")
        self.assertEqual(truncated.classification, "response_truncated")


if __name__ == "__main__":
    unittest.main()
