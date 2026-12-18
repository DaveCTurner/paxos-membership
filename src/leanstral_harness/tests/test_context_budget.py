from __future__ import annotations

from dataclasses import replace
import json
from pathlib import Path
import tempfile
import unittest

from leanstral_harness.live import completion_cap, estimate_prompt_tokens, run_live
from leanstral_harness.tasks import (
    DEFAULT_CONTEXT_BUDGET,
    DEFAULT_CONTEXT_WINDOW,
    Task,
    TaskValidationError,
    validate_task,
)

from .test_live import REPO, FakeTransport


class ContextBudgetTests(unittest.TestCase):
    def setUp(self) -> None:
        scratch = REPO / ".tmp"
        scratch.mkdir(exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(prefix="leanstral-context-test-", dir=scratch)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.task = replace(
            Task(
                task_id="cap", intended_theorem="theorem t : True := by trivial",
                initial_prompt="Prove it.", retry_budget=2, response_budget=4,
                project_root=self.root, max_tokens=8000,
            ),
            context_window=1000,
        )
        self.messages = [{"role": "user", "content": "x" * 2500}]

    def compiler_success(self, command, **kwargs):
        import subprocess

        return subprocess.CompletedProcess(command, 0, "", "")

    def test_defaults_match_served_window_and_eighty_percent(self) -> None:
        task = replace(self.task, context_window=DEFAULT_CONTEXT_WINDOW, context_budget=DEFAULT_CONTEXT_BUDGET)
        self.assertEqual((task.context_window, task.context_budget), (8192, 0.8))
        # 8192 * 0.8 = 6553; a 2,500-character prompt estimates 1,000 tokens.
        self.assertEqual(completion_cap(task, self.messages), 6553 - 1000)

    def test_cap_leaves_exactly_the_budget_headroom(self) -> None:
        cap = completion_cap(self.task, self.messages)
        self.assertEqual(cap + estimate_prompt_tokens(self.messages), 800)
        self.assertLess(cap, self.task.max_tokens)

    def test_task_max_tokens_still_bounds_small_prompts(self) -> None:
        small = [{"role": "user", "content": "x" * 100}]
        self.assertEqual(completion_cap(self.task, small), 800 - 40)
        self.assertEqual(completion_cap(replace(self.task, max_tokens=64), small), 64)

    def test_server_count_tightens_the_estimate(self) -> None:
        self.assertEqual(estimate_prompt_tokens(self.messages, observed=(1000, 500)), 1250)
        self.assertEqual(estimate_prompt_tokens(self.messages, observed=(1000, 400)), 1000)
        self.assertEqual(estimate_prompt_tokens(self.messages, observed=(0, 0)), 1000)

    def test_oversized_prompt_stops_before_any_model_call(self) -> None:
        task = replace(self.task, initial_prompt="Prove it. " + "x" * 2400)
        transport = FakeTransport(["```lean\ntheorem t : True := by trivial\n```"])
        result = run_live(task, transport, self.root / "attempts", compiler_runner=self.compiler_success)
        self.assertEqual(result.state, "context_budget_exhausted")
        self.assertEqual(transport.chat_calls, [])
        self.assertEqual(result.decisions[-1]["classification"], "context_budget_exhausted")
        self.assertGreater(result.decisions[-1]["estimated_prompt_tokens"], 800)
        self.assertEqual(result.attempts, [])

    def test_request_allowance_is_capped_and_recorded(self) -> None:
        task = replace(self.task, initial_prompt="Prove it. " + "x" * 1500)
        transport = FakeTransport(["```lean\ntheorem t : True := by trivial\n```"])
        result = run_live(task, transport, self.root / "attempts", compiler_runner=self.compiler_success)
        self.assertEqual(result.state, "semantic_review_pending")
        cap = transport.chat_calls[0]["max_tokens"]
        self.assertLess(cap, task.max_tokens)
        self.assertEqual(result.attempts[0].request_max_tokens, cap)
        record = json.loads((self.root / "attempts" / f"{result.attempts[0].attempt_id}.json").read_text())
        self.assertEqual(record["request_max_tokens"], cap)

    def test_legacy_task_is_capped_by_budget_not_by_old_default(self) -> None:
        legacy = Task(
            task_id="smoke", intended_theorem="theorem t : True := by trivial",
            initial_prompt="Prove it.", retry_budget=1, response_budget=2,
            project_root=self.root, max_tokens=1024,
        )
        # The task's own 1,024 limit is below the 5,553-token budget headroom, so it stands.
        self.assertEqual(completion_cap(legacy, self.messages), 1024)

    def test_validation_rejects_bad_window_and_budget(self) -> None:
        document = self.task.to_dict()
        for field, bad in (("context_window", 0), ("context_window", True), ("context_budget", 1.5), ("context_budget", 0)):
            value = dict(document, **{field: bad})
            with self.assertRaisesRegex(TaskValidationError, field):
                validate_task(value)
        self.assertEqual(validate_task(document).context_budget, 0.8)
        del document["context_window"]
        del document["context_budget"]
        loaded = validate_task(document)
        self.assertEqual((loaded.context_window, loaded.context_budget), (8192, 0.8))


if __name__ == "__main__":
    unittest.main()
