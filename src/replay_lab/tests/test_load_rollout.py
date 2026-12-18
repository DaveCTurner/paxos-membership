from __future__ import annotations

import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

from replay_lab.load_rollout import load_rollout, main, normalize_event, write_json_array


class LoadRolloutTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.path = self.root / "rollout.jsonl"

    def tearDown(self):
        self.temporary.cleanup()

    def write_events(self, events):
        self.path.write_text("".join(json.dumps(event) + "\n" for event in events), encoding="utf-8")

    def test_real_response_item_and_event_msg_shapes(self):
        self.write_events([
            {"type": "session_meta", "ordinal": 0, "timestamp": "t0", "payload": {"id": "s1"}},
            {"type": "turn_context", "ordinal": 1, "timestamp": "t1", "payload": {"model": "m1"}},
            {"type": "response_item", "ordinal": 2, "timestamp": "t2", "payload": {"type": "message", "role": "user", "content": [{"type": "input_text", "text": "hello"}]}},
            {"type": "event_msg", "ordinal": 3, "timestamp": "t3", "payload": {"type": "item_completed", "item": {"type": "AgentMessage", "content": [{"type": "Text", "text": "hi"}]}}},
            {"type": "response_item", "ordinal": 4, "timestamp": "t4", "payload": {"type": "function_call", "name": "exec", "arguments": '{"cmd":"pwd"}'}},
            {"type": "response_item", "ordinal": 5, "timestamp": "t5", "payload": {"type": "function_call_output", "call_id": "c1", "output": "/work"}},
            {"type": "event_msg", "ordinal": 6, "timestamp": "t6", "payload": {"type": "item_completed", "item": {"type": "CommandExecution", "command": ["pwd"], "aggregated_output": "/work"}}},
            {"type": "compacted", "ordinal": 7, "timestamp": "t7", "payload": {"message": "summary"}},
            {"type": "turn_context", "ordinal": 8, "timestamp": "t8", "payload": {"model": "m2"}},
            {"type": "world_state", "ordinal": 9, "timestamp": "t9", "payload": {"full": True}},
        ])
        original = self.path.read_bytes()
        records = list(load_rollout(self.path))
        self.assertEqual(self.path.read_bytes(), original)
        self.assertEqual([record["kind"] for record in records], ["other", "model_change", "user", "assistant", "tool", "tool", "tool", "compaction", "model_change", "other"])
        self.assertEqual(records[0]["session_id"], "s1")
        self.assertTrue(all(record["session_id"] == "s1" for record in records))
        self.assertEqual(records[2]["content"], "hello")
        self.assertEqual(records[4]["tool_input"], {"cmd": "pwd"})
        self.assertEqual(records[4]["model"], "m1")
        self.assertEqual(records[6]["tool_output"], "/work")
        self.assertEqual(records[8]["content"], "m1 -> m2")
        self.assertEqual(records[9]["model"], "m2")
        self.assertEqual(records[9]["raw"]["type"], "world_state")
        self.assertEqual([record["ordinal"] for record in records], list(range(10)))

    def test_thinking_is_redacted_everywhere_by_default(self):
        secret = "private chain of thought"
        self.write_events([
            {"type": "response_item", "payload": {"type": "reasoning", "summary": [{"type": "summary_text", "text": secret}], "encrypted_content": "ciphertext"}},
            {"type": "event_msg", "payload": {"type": "item_completed", "item": {"type": "Reasoning", "summary_text": [secret], "raw_content": [secret]}}},
        ])
        serialized = json.dumps(list(load_rollout(self.path)))
        self.assertNotIn(secret, serialized)
        self.assertNotIn("ciphertext", serialized)
        self.assertEqual([record["kind"] for record in json.loads(serialized)], ["thinking", "thinking"])
        self.assertTrue(all(record["thinking"] is None for record in json.loads(serialized)))

        included = json.dumps(list(load_rollout(self.path, include_thinking=True)))
        self.assertIn(secret, included)
        self.assertIn("ciphertext", included)

    def test_event_msg_tool_and_compaction_variants(self):
        event = {"type": "event_msg", "ordinal": 4, "payload": {"type": "item_completed", "item": {"type": "McpToolCall", "server": "browser", "tool": "click", "arguments": '{"x":1}', "result": {"content": [{"type": "text", "text": "ok"}]}}}}
        record, _, _ = normalize_event(event, 4, session_id="fallback", model="m")
        self.assertEqual(record["kind"], "tool")
        self.assertEqual(record["tool_name"], "mcp:browser:click")
        self.assertEqual(record["tool_input"], {"x": 1})
        self.assertEqual(record["tool_output"], "ok")
        compaction = {"type": "event_msg", "payload": {"type": "item_completed", "item": {"type": "ContextCompaction"}}}
        record, _, _ = normalize_event(compaction, 5, session_id="fallback")
        self.assertEqual(record["kind"], "compaction")

    def test_cli_jsonl_json_and_input_overwrite_guard(self):
        self.write_events([{"type": "session_meta", "payload": {"id": "s1"}}])
        original = self.path.read_bytes()
        stdout = io.StringIO()
        with redirect_stdout(stdout):
            self.assertEqual(main([str(self.path)]), 0)
        self.assertEqual(json.loads(stdout.getvalue())["kind"], "other")
        output = self.root / "out.json"
        with redirect_stdout(io.StringIO()):
            self.assertEqual(main([str(self.path), "--format", "json", "--output", str(output)]), 0)
        self.assertEqual(len(json.loads(output.read_text(encoding="utf-8"))), 1)
        self.assertEqual(self.path.read_bytes(), original)

        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            main([str(self.path), "--output", str(self.path)])
        self.assertEqual(self.path.read_bytes(), original)

    def test_streams_json_array(self):
        output = io.StringIO()
        write_json_array(iter([{"kind": "user"}, {"kind": "assistant"}]), output)
        self.assertEqual(json.loads(output.getvalue()), [{"kind": "user"}, {"kind": "assistant"}])

    def test_invalid_json_reports_line(self):
        self.path.write_text('{}\nnot-json\n', encoding="utf-8")
        with self.assertRaisesRegex(ValueError, r"rollout.jsonl:2"):
            list(load_rollout(self.path))


if __name__ == "__main__":
    unittest.main()
