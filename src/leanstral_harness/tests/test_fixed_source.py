from __future__ import annotations

from dataclasses import replace
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from leanstral_harness.live import run_live
from leanstral_harness.router import assess_fidelity
from leanstral_harness.tasks import TaskValidationError, load_task, validate_task

from .test_live import REPO, THEOREM, FakeTransport


class FixedSourceTests(unittest.TestCase):
    def setUp(self) -> None:
        scratch = REPO / ".tmp"
        scratch.mkdir(exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(prefix="leanstral-fixed-source-test-", dir=scratch)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.task = replace(
            load_task(REPO / "proof-tasks" / "reachability-001.json"),
            project_root=self.root,
            initial_prompt="Prove the fixed theorem.",
        )

    def lean(self, source: str) -> str:
        return f"```lean\n{source}\n```"

    def compiler_success(self, command, **kwargs):
        return subprocess.CompletedProcess(command, 0, "", "")

    def test_real_task_carries_exact_fixed_definition_and_signature(self) -> None:
        self.assertIn("def acceptorView", self.task.fixed_source)
        self.assertIn("theorem acceptorView_reports {s : Acceptor V} {h : History V}", self.task.fixed_source)
        self.assertIn("(trace : Acceptor.Trace s h) (T : Topology A) (i : Nat) (a : A) (v0 : V)", self.task.fixed_source)
        self.assertEqual(self.task.intended_theorem, "Reachability.acceptorView_reports")
        self.assertEqual(self.task.retry_budget, 2)
        self.assertEqual(self.task.response_budget, 4)
        self.assertEqual(self.task.max_tokens, 8000)

    def test_fixed_source_is_explicit_in_initial_and_truncation_retry_prompts(self) -> None:
        candidate = self.task.fixed_source + "\n:= by\n  trivial"
        transport = FakeTransport(["```lean\ntheorem incomplete", self.lean(candidate)])
        result = run_live(
            self.task, transport, self.root / "attempts",
            compiler_runner=self.compiler_success,
        )
        self.assertEqual(result.state, "semantic_review_pending")
        self.assertEqual(len(transport.chat_calls), 2)
        for call in transport.chat_calls:
            prompt = call["messages"][0]["content"]
            self.assertIn(self.task.fixed_source, prompt)
            self.assertIn("def acceptorView", prompt)
            self.assertIn("theorem acceptorView_reports {s : Acceptor V} {h : History V}", prompt)
        retry = transport.chat_calls[1]["messages"][0]["content"]
        self.assertNotIn("Candidate.lean:\n```lean\n", retry)
        self.assertNotIn("```console", retry)

    def test_retry_shows_the_lake_command_and_its_raw_output_as_a_shell_session(self) -> None:
        candidate = self.task.fixed_source + "\n:= by\n  trivial"
        calls = []

        def runner(command, **kwargs):
            calls.append(command)
            if len(calls) == 1:
                return subprocess.CompletedProcess(command, 1, "/x/Candidate.lean:9:4: error: unsolved goals\n", "")
            return subprocess.CompletedProcess(command, 0, "", "")

        transport = FakeTransport([self.lean(candidate), self.lean(candidate)])
        result = run_live(self.task, transport, self.root / "attempts", compiler_runner=runner)
        self.assertEqual(result.state, "semantic_review_pending")
        retry = transport.chat_calls[1]["messages"][0]["content"]
        self.assertIn("```console\n$ lake env lean", retry)
        self.assertIn("\n/x/Candidate.lean:9:4: error: unsolved goals\n[exit status: 1]\n```", retry)
        self.assertIn("Make the command above exit with status 0", retry)
        self.assertNotIn("Complete exact compiler diagnostic", retry)
        self.assertEqual(result.attempts[1].statement_fidelity["status"], "verified")

    def test_self_referential_true_candidate_is_drift_despite_successful_compile(self) -> None:
        candidate = (
            "theorem Reachability.acceptorView_reports "
            "(h : Reachability.acceptorView_reports) : True := by\n  trivial"
        )
        transport = FakeTransport([self.lean(candidate)])
        result = run_live(
            self.task, transport, self.root / "attempts",
            compiler_runner=self.compiler_success,
        )
        record = result.attempts[0]
        self.assertEqual(record.compiler.exit_code, 0)
        self.assertEqual(record.router["classification"], "semantic_drift")
        self.assertEqual(record.statement_fidelity["status"], "drift")
        self.assertTrue(record.statement_fidelity["added_premises"])
        self.assertEqual(result.state, "semantic_drift_rejected")

    def test_qualified_name_with_exact_fixed_signature_is_verified(self) -> None:
        candidate = self.task.fixed_source.replace(
            "theorem acceptorView_reports", "theorem Reachability.acceptorView_reports", 1
        ) + "\n:= by\n  trivial"
        fidelity = assess_fidelity(
            self.task.intended_theorem, candidate, fixed_source=self.task.fixed_source
        )
        self.assertEqual(fidelity.status, "verified")

    def test_unparseable_fixed_structure_remains_unknown(self) -> None:
        task = replace(self.task, fixed_source="This is not a Lean declaration.")
        candidate = "theorem other : True := by trivial"
        fidelity = assess_fidelity(task.intended_theorem, candidate, fixed_source=task.fixed_source)
        self.assertEqual(fidelity.status, "unknown")
        transport = FakeTransport([self.lean(candidate)])
        result = run_live(task, transport, self.root / "attempts", compiler_runner=self.compiler_success)
        self.assertEqual(result.state, "semantic_review_pending")
        self.assertEqual(result.attempts[0].semantic_review["status"], "required")
        self.assertNotEqual(result.attempts[0].final_disposition, "proved")

    def test_legacy_task_without_fixed_source_remains_green(self) -> None:
        task = replace(
            self.task, fixed_source=None, intended_theorem=THEOREM,
            initial_prompt="Prove the smoke theorem.",
        )
        transport = FakeTransport([self.lean(THEOREM)])
        result = run_live(task, transport, self.root / "attempts", compiler_runner=self.compiler_success)
        self.assertEqual(result.state, "semantic_review_pending")
        self.assertEqual(result.attempts[0].statement_fidelity["status"], "verified")
        self.assertNotIn("Fixed Lean source and context", transport.chat_calls[0]["messages"][0]["content"])
        self.assertIsNone(task.to_dict()["fixed_source"])

    def test_fixed_source_validation_rejects_blank_but_allows_omission(self) -> None:
        document = self.task.to_dict()
        document["fixed_source"] = "  "
        with self.assertRaisesRegex(TaskValidationError, "fixed_source"):
            validate_task(document)
        document["fixed_source"] = None
        self.assertIsNone(validate_task(document).fixed_source)
        del document["fixed_source"]
        self.assertIsNone(validate_task(document).fixed_source)

    def test_reachability_task_json_has_no_extra_mathematical_changes(self) -> None:
        value = json.loads((REPO / "proof-tasks" / "reachability-001.json").read_text())
        self.assertEqual(value["fixed_source"], self.task.fixed_source)
        self.assertIn("import UPaxos.Paxos\nimport UPaxos.Acceptor", value["fixed_source"])
        self.assertTrue(value["initial_prompt"].endswith("not a complete distributed history."))


if __name__ == "__main__":
    unittest.main()
