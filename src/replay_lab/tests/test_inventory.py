from __future__ import annotations

import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

from replay_lab.inventory import build_inventory, format_markdown, format_table, main


def row(**changes):
    value = {
        "session_id": "abc-123",
        "start_time": "2026-12-18T01:00:00Z",
        "end_time": "2026-12-18T02:00:00Z",
        "model": {"id": "test-model"},
        "user_count": 2,
        "assistant_count": 3,
        "tool_count": 4,
        "has_compaction": True,
        "file_size": 100,
        "directory": "/work/repo",
    }
    value.update(changes)
    return value


class InventoryTests(unittest.TestCase):
    def test_normalizes_and_resolves_rollout(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            rollout = root / "nested" / "rollout-abc-123.jsonl"
            rollout.parent.mkdir()
            rollout.write_text("{}\n", encoding="utf-8")
            with patch("replay_lab.inventory.run_json_command", return_value=[row()]) as command:
                result = build_inventory(sessions_root=root)
            command.assert_called_once_with(["total-recall", "--harness", "codex", "list", "--json"])
            self.assertEqual(
                result,
                [{
                    "session_id": "abc-123",
                    "start": "2026-12-18T01:00:00Z",
                    "end": "2026-12-18T02:00:00Z",
                    "model": "test-model",
                    "user_count": 2,
                    "assistant_count": 3,
                    "tool_count": 4,
                    "compaction": True,
                    "file_size": 100,
                    "rollout_path": str(rollout),
                }],
            )

    def test_filters_session_dates_cwd_and_size(self):
        rows = [
            row(),
            row(session_id="other", file_size=500, directory="/work/repo/sub"),
            row(session_id="abc-old", start_time="2026-12-17T01:00:00Z", end_time="2026-12-17T02:00:00Z"),
            row(session_id="abc-big", file_size=1000),
            row(session_id="abc-elsewhere", directory="/elsewhere"),
        ]
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for item in rows:
                (root / f"rollout-{item['session_id']}.jsonl").write_text("{}\n", encoding="utf-8")
            with patch("replay_lab.inventory.run_json_command", return_value=rows):
                result = build_inventory(
                    session="abc",
                    start="2026-12-18",
                    end="2026-12-18",
                    cwd="/work/repo",
                    min_size=200,
                    sessions_root=root,
                )
        self.assertEqual([item["session_id"] for item in result], ["abc-big"])

    def test_rejects_invalid_range_and_size(self):
        with patch("replay_lab.inventory.run_json_command", return_value=[]):
            with self.assertRaises(ValueError):
                build_inventory(start="2026-12-19", end="2026-12-18")
            with self.assertRaises(ValueError):
                build_inventory(min_size=-1)

    def test_table_and_markdown_output(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "rollout-abc-123.jsonl").write_text("{}\n", encoding="utf-8")
            with patch("replay_lab.inventory.run_json_command", return_value=[row()]):
                values = build_inventory(sessions_root=root)
        table = format_table(values)
        self.assertIn("session_id", table)
        self.assertIn("abc-123", table)
        markdown = format_markdown(values)
        self.assertTrue(markdown.startswith("| session_id |"))
        self.assertIn("True", markdown)

    def test_cli_json_and_markdown(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "rollout-abc-123.jsonl").write_text("{}\n", encoding="utf-8")
            for flag in ("--json", "--markdown"):
                stdout = io.StringIO()
                with patch("replay_lab.inventory.run_json_command", return_value=[row()]), redirect_stdout(stdout):
                    self.assertEqual(main(["--sessions-root", str(root), flag]), 0)
                if flag == "--json":
                    self.assertEqual(json.loads(stdout.getvalue())[0]["session_id"], "abc-123")
                else:
                    self.assertIn("| session_id |", stdout.getvalue())


if __name__ == "__main__":
    unittest.main()
