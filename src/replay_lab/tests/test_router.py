from __future__ import annotations

import unittest

from replay_lab.router import route_attempt


def attempt(**changes):
    value = {
        "attempt_id": "a1",
        "lean_blocks": [{"index": 0, "language": "lean", "code": "theorem t : True := True.intro"}],
        "compiler_result": {"ran": True, "exit_code": 0, "stdout": "", "stderr": ""},
    }
    value.update(changes)
    return value


def failed(message):
    return attempt(compiler_result={"ran": True, "exit_code": 1, "stderr": message})


class RouterTests(unittest.TestCase):
    def test_forbidden_token_has_highest_priority(self):
        value = failed("error: unknown identifier Foo\nerror: unknown identifier Foo")
        value["lean_blocks"][0]["code"] = "theorem t : True := by sorry"
        result = route_attempt(value)
        self.assertEqual(result["classification"], "reject")
        self.assertEqual(result["next_action"], "reject")
        self.assertEqual(result["confidence"], 1.0)

    def test_comments_and_strings_do_not_trigger_forbidden_tokens(self):
        value = attempt()
        value["lean_blocks"][0]["code"] = '-- sorry\n/-\naxiom Bad\n-/\ntheorem t : True := trivial\n#eval "admit"'
        self.assertEqual(route_attempt(value)["classification"], "accept")

    def test_same_normalized_error_twice_escalates(self):
        value = failed(
            "lean/A.lean:3:2: error: unknown identifier Foo\n"
            "lean/A.lean:8:4: error: unknown identifier Foo\n"
        )
        result = route_attempt(value)
        self.assertEqual(result["classification"], "escalate_to_leanstral")
        self.assertEqual(len(result["diagnostics"]), 2)

    def test_prior_occurrence_of_current_error_escalates(self):
        value = failed("error: unknown identifier Foo")
        value["previous_diagnostics"] = ["other.lean:1:1: error: unknown identifier Foo"]
        self.assertEqual(route_attempt(value)["classification"], "escalate_to_leanstral")

    def test_response_fenced_blocks_are_counted(self):
        value = attempt(response="```lean\ntheorem t : True := by sorry\n```")
        del value["lean_blocks"]
        self.assertEqual(route_attempt(value)["classification"], "reject")

    def test_unknown_identifier(self):
        self.assertEqual(route_attempt(failed("error: unknown identifier Foo"))["classification"], "namespace_or_import_repair")

    def test_application_type_mismatch(self):
        message = "error: Application type mismatch: argument has type Nat but expected Int"
        self.assertEqual(route_attempt(failed(message))["classification"], "type_projection_repair")

    def test_linear_nat_unsolved_goals(self):
        message = "error: unsolved goals\nn : Nat\n⊢ n + 1 ≤ m * 2\n"
        self.assertEqual(route_attempt(failed(message))["classification"], "try_omega")

    def test_non_numeric_unsolved_goals_do_not_use_omega(self):
        message = "error: unsolved goals\nxs : List Nat\n⊢ xs = []\n"
        self.assertEqual(route_attempt(failed(message))["classification"], "unknown")

    def test_nonlinear_unsolved_goals_do_not_use_omega(self):
        message = "error: unsolved goals\n⊢ n * m = 4\n"
        self.assertEqual(route_attempt(failed(message))["classification"], "unknown")

    def test_elaboration_error(self):
        message = "error: failed to elaborate term\n  Foo.bar"
        self.assertEqual(route_attempt(failed(message))["classification"], "small_model_repair")

    def test_success_with_different_statement_requires_design_review(self):
        value = attempt(statement="theorem t : True", intended_target="theorem t : False")
        self.assertEqual(route_attempt(value)["classification"], "design_review")

    def test_success_with_same_statement_is_accepted(self):
        value = attempt(statement="theorem t : True", intended_target=" theorem  t : True ")
        self.assertEqual(route_attempt(value)["classification"], "accept")

    def test_top_level_compiler_output_is_evidence(self):
        value = attempt(compiler_ran=True, compiler_output="build completed")
        del value["compiler_result"]
        self.assertEqual(route_attempt(value)["classification"], "accept")

    def test_no_compiler_evidence_is_unknown(self):
        value = attempt()
        del value["compiler_result"]
        result = route_attempt(value)
        self.assertEqual(result["classification"], "unknown")
        self.assertEqual(result["confidence"], 0.0)

    def test_cli_writes_action_array(self):
        import json
        import tempfile
        from pathlib import Path

        from replay_lab.router import main

        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "attempts.json"
            output = Path(directory) / "actions.json"
            source.write_text(json.dumps({"attempts": [attempt()]}), encoding="utf-8")
            self.assertEqual(main([str(source), "--output", str(output)]), 0)
            actions = json.loads(output.read_text(encoding="utf-8"))
            self.assertEqual(actions[0]["next_action"], "accept")

    def test_result_is_json_serializable(self):
        import json

        json.dumps(route_attempt(failed("error: unknown identifier Foo")))


if __name__ == "__main__":
    unittest.main()
