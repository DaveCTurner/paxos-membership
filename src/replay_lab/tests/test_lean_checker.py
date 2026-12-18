from __future__ import annotations

import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from replay_lab import find_repo_root
from replay_lab.lean_checker import check_lean, lean_sources, main


class LeanCheckerTests(unittest.TestCase):
    def setUp(self) -> None:
        self.scratch = find_repo_root() / ".tmp" / "replay-lab-tests" / "test-checker"
        self.scratch.mkdir(parents=True, exist_ok=True)
        self.temporary = tempfile.TemporaryDirectory(dir=self.scratch)
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)

    def test_accepts_raw_markdown_and_records(self) -> None:
        expected = "theorem one : True := by trivial\n"
        self.assertEqual(lean_sources(expected)[0]["code"], expected)
        self.assertEqual(lean_sources(f"Text\n```lean\n{expected}```\n")[0]["code"], expected)
        records = [{"attempt_id": "a1", "lean_blocks": [{"code": expected}]}]
        self.assertEqual(lean_sources(records)[0]["attempt_id"], "a1")
        self.assertEqual(lean_sources(json.loads(json.dumps(records)))[0]["code"], expected)

    def test_writes_imports_to_temporary_file_and_captures_result(self) -> None:
        source = "example : True := by trivial\n"
        completed = subprocess.CompletedProcess([], 0, stdout="ok", stderr="")

        def fake_run(command, **kwargs):
            path = Path(command[-1])
            self.assertTrue(path.is_relative_to(self.root / ".tmp"))
            self.assertEqual(path.read_text(encoding="utf-8"), "import Mathlib\n" + source)
            self.assertEqual(kwargs["cwd"], self.root)
            return completed

        with patch("subprocess.run", side_effect=fake_run) as run:
            report = check_lean(source, imports=["Mathlib"], project_root=self.root, timeout=9)
        self.assertEqual(run.call_args.args[0][:3], ["lake", "env", "lean"])
        self.assertEqual(run.call_args.kwargs["timeout"], 9)
        result = report["results"][0]
        self.assertEqual(result["exit_code"], 0)
        self.assertEqual(result["stdout"], "ok")
        self.assertGreaterEqual(result["wall_time_seconds"], 0)
        self.assertFalse(Path(result["file"]).exists())
        self.assertFalse((self.root / "example.lean").exists())

    def test_failure_output_is_captured(self) -> None:
        completed = subprocess.CompletedProcess([], 1, stdout="", stderr="error: bad")
        with patch("subprocess.run", return_value=completed):
            result = check_lean("bad", project_root=self.root)["results"][0]
        self.assertEqual(result["exit_code"], 1)
        self.assertEqual(result["stderr"], "error: bad")

    def test_timeout_is_reported(self) -> None:
        with patch("subprocess.run", side_effect=subprocess.TimeoutExpired(["lean"], 1)):
            result = check_lean("bad", project_root=self.root, timeout=1)["results"][0]
        self.assertIsNone(result["exit_code"])
        self.assertIn("Timed out", result["error"])

    def test_dry_run_prints_commands_without_running_lean(self) -> None:
        path = self.root / "source.lean"
        path.write_text("example : True := by trivial", encoding="utf-8")
        with patch("subprocess.run") as run, patch("builtins.print") as output:
            exit_code = main([str(path), "--project-root", str(self.root), "--dry-run"])
        self.assertEqual(exit_code, 0)
        run.assert_not_called()
        self.assertIn("lake env lean", output.call_args.args[0])


if __name__ == "__main__":
    unittest.main()
