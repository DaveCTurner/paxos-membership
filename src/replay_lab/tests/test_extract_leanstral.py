from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from replay_lab import find_repo_root
from replay_lab.extract_leanstral import extract_attempts


class ExtractLeanstralTests(unittest.TestCase):
    def setUp(self) -> None:
        self.scratch = find_repo_root() / ".tmp" / "replay-lab-tests" / "test-extract"
        self.scratch.mkdir(parents=True, exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(dir=self.scratch)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)

    def event(self, attempt_id: str, prompt: str, response: str) -> dict:
        return {
            "timestamp": "2026-12-18T00:00:00Z",
            "type": "response_item",
            "payload": {"type": "function_call_output", "output": json.dumps({
                "attempt_id": attempt_id,
                "url": "https://api.runpod.ai/v1/chat/completions",
                "model": "leanstral",
                "messages": [{"role": "user", "content": prompt}],
                "response": {"choices": [{"message": {"content": response}}]},
            })},
        }

    def write_rollout(self, events: list[dict]) -> Path:
        path = self.root / "rollout.jsonl"
        path.write_text("\n".join(json.dumps(event) for event in events) + "\n", encoding="utf-8")
        return path

    def test_extracts_attempt_usage_duration_blocks_and_provenance(self) -> None:
        events = [self.event("attempt1", "prove it", "```lean\ntheorem one : True := by trivial\n```")]
        events[0]["payload"]["output"] += "\nattempt1 seconds 9.7 usage {'total_tokens': 12}\n"
        rollout = self.write_rollout(events)
        (self.root / "attempt1.json").write_text(json.dumps({
            "request": {"model": "leanstral", "messages": [{"role": "user", "content": "prove it"}]},
            "usage": {"total_tokens": 12},
        }), encoding="utf-8")
        (self.root / "attempt1.md").write_text("saved", encoding="utf-8")
        records = extract_attempts(rollout, self.root)
        self.assertEqual(len(records), 1)
        record = records[0]
        self.assertEqual(record["attempt_id"], "attempt1")
        self.assertEqual(record["duration_seconds"], 9.7)
        self.assertEqual(record["usage"], {"total_tokens": 12})
        self.assertEqual(record["lean_blocks"][0]["code"], "theorem one : True := by trivial\n")
        self.assertEqual(record["originating_session_event"], events[0])
        self.assertTrue(record["artifact_markdown"].endswith("attempt1.md"))

    def test_missing_build_does_not_mean_compiler_ran(self) -> None:
        rollout = self.write_rollout([self.event("attempt1", "p", "```lean\nsorry\n```")])
        record = extract_attempts(rollout, self.root)[0]
        self.assertFalse(record["compiler_ran"])
        self.assertIsNone(record["compiler_result"]["exit_code"])
        self.assertEqual(record["forbidden_tokens"], {"sorry": [0]})

    def test_compiler_build_variants_and_error_inference(self) -> None:
        variants = ["attempt1.build.txt", "attempt1_repair.build.txt", "proof-attempts/attempt1.build.txt"]
        for name in variants:
            with self.subTest(name=name):
                rollout = self.write_rollout([self.event("attempt1", "p", "```lean\nok\n```")])
                path = self.root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("Attempts/X.lean:1:1: error: bad\n", encoding="utf-8")
                record = extract_attempts(rollout, self.root)[0]
                self.assertTrue(record["compiler_ran"])
                self.assertEqual(record["compiler_result"]["exit_code"], 1)
                self.assertEqual(record["compiler_result"]["errors"], ["Attempts/X.lean:1:1: error: bad"])
                path.unlink()
                if path.parent != self.root:
                    path.parent.rmdir()

    def test_exact_and_path_equivalent_feedback_are_distinct(self) -> None:
        diagnostic = "lean/Attempts/one.lean:3:2: error: type mismatch\n  have := True\n"
        events = [
            self.event("attempt1", "first", "```lean\none\n```"),
            self.event("attempt2", f"compile said:\n{diagnostic}", "```lean\ntwo\n```"),
            self.event("attempt3", "compile said:\n.tmp/proof-attempts/one.lean:3:2: error: type mismatch\n  have := True\n", "```lean\nthree\n```"),
        ]
        rollout = self.write_rollout(events)
        (self.root / "attempt1.build.txt").write_text(diagnostic, encoding="utf-8")
        records = extract_attempts(rollout, self.root)
        feedback = records[0]["diagnostic_feedback"]
        self.assertEqual([(item["kind"], item["later_attempt_id"]) for item in feedback], [("exact", "attempt2"), ("equivalent", "attempt3")])

    def test_artifact_without_rollout_is_retained(self) -> None:
        rollout = self.write_rollout([])
        (self.root / "saved.json").write_text(json.dumps({
            "request": {"model": "leanstral", "prompt": "p"},
            "response": "```lean4\nexact True.intro\n```",
            "usage": {"total_tokens": 3},
        }), encoding="utf-8")
        (self.root / "saved.md").write_text("```lean4\nexact True.intro\n```", encoding="utf-8")
        records = extract_attempts(rollout, self.root)
        self.assertEqual(len(records), 1)
        self.assertEqual(records[0]["attempt_id"], "saved")
        self.assertEqual(records[0]["usage"], {"total_tokens": 3})


if __name__ == "__main__":
    unittest.main()
