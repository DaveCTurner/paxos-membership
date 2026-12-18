from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from replay_lab.replay import evaluate_attempt, load_attempts


def attempt(**changes):
    value = {
        "attempt_id": "a1",
        "response": "I accepted the proof.",
        "lean_blocks": [{"index": 0, "language": "lean", "code": "theorem t : True := True.intro"}],
        "compiler_result": {"ran": True, "exit_code": 0, "stdout": "", "stderr": ""},
    }
    value.update(changes)
    return value


class ReplayTests(unittest.TestCase):
    def test_historical_success_and_unknown_actual_action(self):
        result = evaluate_attempt(attempt())
        self.assertEqual(result["lean_blocks"], 1)
        self.assertFalse(result["had_sorry"])
        self.assertTrue(result["compiler_ran"])
        self.assertEqual(result["actual_outcome"], "success")
        self.assertEqual(result["actual_action"], "unknown")
        self.assertEqual(result["router_class"], "accept")
        self.assertEqual(result["router_action"], "accept")
        self.assertIsNone(result["router_correct"])
        self.assertEqual(set(("rollout_says", "artifacts_prove", "router_would_do", "actually_happened")) - set(result), set())

    def test_actual_action_requires_explicit_evidence(self):
        result = evaluate_attempt(attempt(actual_action="accept"))
        self.assertEqual(result["actual_action"], "accept")
        self.assertTrue(result["router_correct"])
        self.assertEqual(result["actually_happened"]["evidence"], {"actual_action": "accept"})

    def test_prose_alone_is_not_an_action(self):
        result = evaluate_attempt(attempt(response="I ran try_omega and it worked."))
        self.assertEqual(result["actual_action"], "unknown")

    def test_nested_extraction_action_evidence(self):
        evidence = {"extraction_evidence": {"action": "reject", "source": "tool-call"}}
        result = evaluate_attempt(attempt(**evidence))
        self.assertEqual(result["actual_action"], "reject")
        self.assertFalse(result["router_correct"])

    def test_placeholders_are_detected(self):
        value = attempt()
        value["lean_blocks"][0]["code"] = "theorem t : True := by sorry"
        result = evaluate_attempt(value)
        self.assertTrue(result["had_sorry"])
        self.assertEqual(result["forbidden_tokens"], {"sorry": [0]})
        self.assertEqual(result["router_action"], "reject")

    def test_recompile_when_historical_compiler_did_not_run(self):
        value = attempt(compiler_result={"ran": False, "exit_code": None, "errors": []})
        compiled = {"ran": True, "success": False, "output": "error: unknown identifier Foo"}
        with patch("replay_lab.replay._recompile", return_value=compiled) as recompile:
            result = evaluate_attempt(value, project_root="project")
        recompile.assert_called_once_with(value, "project")
        self.assertTrue(result["compiler_ran"])
        self.assertEqual(result["actual_outcome"], "failure")
        self.assertEqual(result["router_action"], "namespace_or_import_repair")

    def test_load_attempts_accepts_object_and_array(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "attempts.json"
            path.write_text(json.dumps({"attempts": [attempt()]}), encoding="utf-8")
            self.assertEqual(load_attempts(path)[0]["attempt_id"], "a1")
            path.write_text(json.dumps([attempt()]), encoding="utf-8")
            self.assertEqual(len(load_attempts(path)), 1)

    def test_load_attempts_rejects_wrong_shape(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "attempts.json"
            path.write_text(json.dumps({"attempts": "bad"}), encoding="utf-8")
            with self.assertRaises(ValueError):
                load_attempts(path)


if __name__ == "__main__":
    unittest.main()
