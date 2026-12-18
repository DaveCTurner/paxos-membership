from __future__ import annotations

import unittest

from replay_lab.report import build_report, render_markdown


class ReportTests(unittest.TestCase):
    def test_aggregate_and_evidence_layers(self) -> None:
        replay = {
            "attempts": [
                {
                    "attempt_id": "a1",
                    "prompt": "prove it",
                    "response": "```lean\nby sorry\n```",
                    "lean_blocks": [{"index": 0, "language": "lean", "code": "by sorry"}],
                    "usage": {"prompt_tokens": 10, "completion_tokens": 5},
                    "duration_seconds": 1.5,
                    "compiler_result": {"exit_code": 0, "diagnostics": "declaration uses `sorry`"},
                    "router_class": "forbidden_placeholder",
                    "router_action": "reject",
                    "actual_action": "reject",
                    "router_correct": True,
                    "rollout_says": "model returned code",
                    "artifacts_prove": "compiler warned about sorry",
                    "router_would_do": "reject",
                    "actually_happened": "human rejected",
                },
                {
                    "attempt_id": "a2",
                    "prompt": "route it",
                    "response": "compiled",
                    "lean_blocks": [{"index": 0, "language": "lean", "code": "theorem x : True := trivial"}],
                    "usage": {"prompt_tokens": 20, "completion_tokens": 7},
                    "compiler_result": {"exit_code": 0, "diagnostics": ""},
                    "router_class": "accept",
                    "router_action": "accept",
                    "actual_action": "design_review",
                    "router_correct": False,
                },
            ]
        }
        report = build_report(replay)
        self.assertEqual(report["aggregate"]["attempts"], 2)
        self.assertEqual(report["aggregate"]["compile_successes"], 2)
        self.assertEqual(report["aggregate"]["rejected_placeholders"], 1)
        self.assertEqual(report["aggregate"]["prompt_tokens"], 30)
        self.assertEqual(report["aggregate"]["completion_tokens"], 12)
        self.assertEqual(report["aggregate"]["router_agreement"], 0.5)
        markdown = render_markdown(report)
        self.assertIn("Rollout says", markdown)
        self.assertIn("Local artifacts prove", markdown)
        self.assertIn("Router would do", markdown)
        self.assertIn("Actually happened", markdown)
        self.assertIn("Compilation does not establish fidelity", markdown)


if __name__ == "__main__":
    unittest.main()
