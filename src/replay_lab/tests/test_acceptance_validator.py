from __future__ import annotations

import unittest

from replay_lab.acceptance import validate


class AcceptanceValidatorTests(unittest.TestCase):
    def test_historical_shape_passes(self) -> None:
        order = "structure Order : Prop where\n  wf : True\n  total : True"
        a1_code = order + "\ntheorem x := by ho.total _ _ _ h h1"
        a2_code = "def S6 : Prop := ∀ b, (∃ q, True) → S.proposed b\nstructure Inv where\n  s6 : S.S6"
        repair_code = "theorem x := by\n  have prop_of_quorum := True\n  trivial"
        diagnostic = "/repo/lean/Attempts/attempt1.lean:84:20: error: Function expected at\n  ho.total ?a ?b"
        document = {
            "attempts": [
                {
                    "attempt_id": "attempt1_synod_minimal",
                    "lean_blocks": [{"code": a1_code}],
                    "compiler_result": {"exit_code": 1, "diagnostics": diagnostic},
                    "diagnostic_feedback": {"exact_sent": False, "equivalent_sent": True},
                },
                {
                    "attempt_id": "attempt5_bounded_maximum",
                    "lean_blocks": [{"code": "by sorry"}],
                    "forbidden_tokens": {"sorry": [0]},
                    "compiler_ran": True,
                },
                {
                    "attempt_id": "attempt2_quorum_choice",
                    "lean_blocks": [{"code": a2_code}],
                    "compiler_result": {"exit_code": 0},
                },
                {
                    "attempt_id": "repair2_round1",
                    "lean_blocks": [{"code": repair_code}],
                    "compiler_result": {"exit_code": 0},
                    "prompt": "Your code compiles, but it adds an unnecessary invariant.",
                },
            ]
        }
        result = validate(document)
        self.assertTrue(result["passed"], result)


if __name__ == "__main__":
    unittest.main()
