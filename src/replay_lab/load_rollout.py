"""Normalize Codex rollout JSONL into a stable event schema.

This is prior art for replaying raw sessions without trusting assistant prose.
It preserves the raw event, assigns a normalized kind, extracts user text,
assistant text, tool calls, and tool output, and redacts private reasoning by
default.  The result is the evidence layer from which model attempts and
compiler feedback are reconstructed.
"""

from __future__ import annotations

import argparse
import copy
import json
import sys
from pathlib import Path
from typing import Any, Iterator, Sequence

from . import iter_jsonl, parse_tool_input, text_from_content, tool_output_text


KINDS = {"user", "assistant", "tool", "thinking", "model_change", "compaction", "other"}
_THINKING_KEYS = {"thinking", "encrypted_content", "raw_content", "summary_text"}
_THINKING_TYPES = {"thinking", "reasoning"}


def _message_text(value: Any) -> str:
    if isinstance(value, list):
        return "\n".join(
            text_from_content(item)
            for item in value
            if not isinstance(item, dict) or item.get("type") not in _THINKING_TYPES
        )
    return text_from_content(value)


def _redact_raw(value: Any) -> Any:
    """Remove thought text while retaining the raw event's structure and type."""
    if isinstance(value, list):
        return [_redact_raw(item) for item in value]
    if not isinstance(value, dict):
        return value
    is_thinking = str(value.get("type", "")).lower() in _THINKING_TYPES
    redacted: dict[str, Any] = {}
    for key, item in value.items():
        if key in _THINKING_KEYS or (is_thinking and key in {"summary", "content"}):
            redacted[key] = None
        else:
            redacted[key] = _redact_raw(item)
    return redacted


def _base_record(
    event: dict[str, Any],
    index: int,
    session_id: str | None,
    model: str | None,
    raw: dict[str, Any],
) -> dict[str, Any]:
    return {
        "session_id": session_id,
        "ordinal": event.get("ordinal", index),
        "timestamp": event.get("timestamp"),
        "kind": "other",
        "content": "",
        "thinking": None,
        "tool_name": None,
        "tool_input": None,
        "tool_output": None,
        "model": model,
        "raw": raw,
    }


def _thinking_text(value: Any) -> str:
    if isinstance(value, list):
        return "\n".join(_thinking_text(item) for item in value)
    if isinstance(value, dict):
        return text_from_content(value.get("text") or value.get("summary") or value)
    return "" if value is None else str(value)


def _output_text(value: Any) -> str:
    if isinstance(value, dict) and "content" in value:
        return tool_output_text(value["content"])
    return tool_output_text(value)


def _tool_item(record: dict[str, Any], item: dict[str, Any]) -> None:
    item_type = str(item.get("type", ""))
    record["kind"] = "tool"
    if item_type == "CommandExecution":
        record["tool_name"] = "shell"
        record["tool_input"] = {"command": item.get("command", [])}
        record["tool_output"] = item.get("aggregated_output")
    elif item_type == "McpToolCall":
        record["tool_name"] = f"mcp:{item.get('server', '')}:{item.get('tool', '')}"
        record["tool_input"] = parse_tool_input(item.get("arguments"))
        record["tool_output"] = _output_text(item.get("result"))
    elif item_type == "CollabAgentToolCall":
        record["tool_name"] = str(item.get("tool") or "collaboration")
        record["tool_input"] = {
            key: item.get(key)
            for key in ("sender_thread_id", "receiver_thread_ids", "receiver_agents", "agents_states")
            if key in item
        }
        record["tool_output"] = tool_output_text(item.get("result"))
    elif item_type == "FileChange":
        record["tool_name"] = "file_change"
        record["tool_input"] = item.get("changes")
        record["tool_output"] = "\n".join(
            str(item.get(key, "")) for key in ("stdout", "stderr") if item.get(key)
        )
    else:
        record["tool_name"] = item_type or None
        record["tool_input"] = item.get("arguments") or item.get("input")
        record["tool_output"] = _output_text(item.get("result") or item.get("output"))
    if record["tool_output"] is not None and not isinstance(record["tool_output"], str):
        record["tool_output"] = tool_output_text(record["tool_output"])


def normalize_event(
    event: dict[str, Any],
    index: int,
    *,
    session_id: str | None = None,
    model: str | None = None,
    include_thinking: bool = False,
) -> tuple[dict[str, Any], str | None, str | None]:
    """Normalize one event and return ``(record, session_id, model)`` state."""
    raw = event if include_thinking else _redact_raw(copy.deepcopy(event))
    record = _base_record(event, index, session_id, model, raw)
    event_type = str(event.get("type", ""))
    payload = event.get("payload")
    if not isinstance(payload, dict):
        payload = {}
    payload_type = str(payload.get("type", ""))

    if event_type == "session_meta":
        session_id = str(payload.get("session_id") or payload.get("id") or session_id or "")
        record["session_id"] = session_id or None
        model = payload.get("model") or model
    elif event_type == "turn_context":
        next_model = payload.get("model")
        if next_model:
            if next_model != model:
                record["kind"] = "model_change"
                record["content"] = f"{model or '(unset)'} -> {next_model}"
            model = str(next_model)
    elif event_type == "compacted":
        record["kind"] = "compaction"
        record["content"] = _message_text(payload.get("message"))
    elif event_type == "response_item":
        if payload_type == "message":
            role = payload.get("role")
            if role in {"user", "assistant"}:
                record["kind"] = role
                record["content"] = _message_text(payload.get("content"))
        elif payload_type in {"reasoning", "thinking"}:
            record["kind"] = "thinking"
            if include_thinking:
                record["thinking"] = _thinking_text(payload.get("summary") or payload.get("content"))
        elif payload_type in {"function_call", "custom_tool_call", "tool_search_call"}:
            record["kind"] = "tool"
            record["tool_name"] = payload.get("name")
            record["tool_input"] = parse_tool_input(payload.get("input") or payload.get("arguments"))
        elif payload_type in {"function_call_output", "custom_tool_call_output", "tool_search_output"}:
            record["kind"] = "tool"
            record["tool_name"] = payload.get("name")
            record["tool_output"] = tool_output_text(payload.get("output"))
        elif payload_type == "agent_message":
            record["kind"] = "assistant"
            record["content"] = _message_text(payload.get("content") or payload.get("text"))
    elif event_type == "event_msg":
        if payload_type == "item_completed":
            item = payload.get("item")
            if isinstance(item, dict):
                item_type = str(item.get("type", ""))
                if item_type == "UserMessage":
                    record["kind"] = "user"
                    record["content"] = _message_text(item.get("content"))
                elif item_type == "AgentMessage":
                    record["kind"] = "assistant"
                    record["content"] = _message_text(item.get("content"))
                elif item_type == "Reasoning":
                    record["kind"] = "thinking"
                    if include_thinking:
                        record["thinking"] = _thinking_text(
                            item.get("summary_text") or item.get("raw_content") or item.get("summary")
                        )
                elif item_type == "ContextCompaction":
                    record["kind"] = "compaction"
                else:
                    _tool_item(record, item)
        elif payload_type in {"context_compaction", "compaction", "compacted"}:
            record["kind"] = "compaction"
            record["content"] = _message_text(payload.get("message"))
        elif payload_type in {"thread_settings_applied", "task_started"}:
            settings = payload.get("thread_settings")
            if isinstance(settings, dict) and settings.get("model"):
                next_model = str(settings["model"])
                if model and next_model != model:
                    record["kind"] = "model_change"
                    record["content"] = f"{model} -> {next_model}"
                model = next_model

    if record["kind"] not in KINDS:
        raise ValueError(f"Unsupported normalized kind: {record['kind']}")
    if model:
        record["model"] = model
    if not include_thinking and record["kind"] == "thinking":
        record["thinking"] = None
    return record, session_id or None, model


def load_rollout(
    path: str | Path,
    *,
    session_id: str | None = None,
    include_thinking: bool = False,
) -> Iterator[dict[str, Any]]:
    """Yield normalized events without modifying the source rollout."""
    model: str | None = None
    for index, event in enumerate(iter_jsonl(Path(path))):
        record, session_id, model = normalize_event(
            event,
            index,
            session_id=session_id,
            model=model,
            include_thinking=include_thinking,
        )
        yield record


def write_jsonl(records: Iterator[dict[str, Any]], handle: Any) -> None:
    for record in records:
        handle.write(json.dumps(record, ensure_ascii=False) + "\n")


def write_json_array(records: Iterator[dict[str, Any]], handle: Any) -> None:
    """Stream an array rather than materializing the normalized rollout."""
    handle.write("[")
    first = True
    for record in records:
        if not first:
            handle.write(",")
        handle.write("\n" + json.dumps(record, ensure_ascii=False))
        first = False
    handle.write("\n]\n" if not first else "]\n")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rollout", type=Path, help="Codex JSONL rollout to read")
    parser.add_argument("--session-id", help="Fallback session ID if metadata omits it")
    parser.add_argument("--include-thinking", action="store_true", help="Do not redact thought text")
    parser.add_argument("--format", choices=("jsonl", "json"), default="jsonl")
    parser.add_argument("--output", type=Path, help="Write output here instead of stdout")
    args = parser.parse_args(argv)

    source = args.rollout.expanduser().resolve()
    if args.output and args.output.expanduser().resolve() == source:
        parser.exit(1, "error: output must not overwrite the input rollout\n")
    if not source.is_file():
        parser.exit(1, f"error: rollout not found: {source}\n")

    records = load_rollout(source, session_id=args.session_id, include_thinking=args.include_thinking)
    try:
        if args.output:
            output = args.output.expanduser().resolve()
            if output == source:
                parser.exit(1, "error: output must not overwrite the input rollout\n")
            with output.open("w", encoding="utf-8") as handle:
                if args.format == "json":
                    write_json_array(records, handle)
                else:
                    write_jsonl(records, handle)
        elif args.format == "json":
            write_json_array(records, sys.stdout)
        else:
            write_jsonl(records, sys.stdout)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"error: {exc}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
