"""Reconstruct Leanstral attempts from rollouts and saved local artifacts.

This is the bridge between a live RunPod proof session and offline replay.  It
finds the model calls, records prompts, responses, usage, timestamps, and Lean
blocks, then correlates them with saved request/response/build files.  It also
records whether compiler diagnostics were actually sent back in a later request,
instead of assuming that local compilation implies model feedback.
"""

from __future__ import annotations

import argparse
import json
import re
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable

from . import (
    diagnostic_blocks,
    extract_fenced_blocks,
    find_forbidden_tokens,
    find_repo_root,
    iter_jsonl,
    iso_from_mtime,
    read_json,
    text_from_content,
    tool_output_text,
)

DURATION_RE = re.compile(r"(?P<id>[A-Za-z0-9_.-]+)\s+seconds\s+(?P<seconds>\d+(?:\.\d+)?)\s+usage\b")
URL_RE = re.compile(r"https?://[^\s\"'<>]+")
RUNPOD_MARKERS = ("runpod", "/v1/chat/completions", "leanstral_pair", "run_attempts", "repair_rounds")


def _prompt_text(request: dict[str, Any]) -> str:
    messages = request.get("messages")
    if messages is not None:
        if isinstance(messages, list):
            return "\n".join(
                text_from_content(message.get("content", "")) if isinstance(message, dict) else text_from_content(message)
                for message in messages
            )
        return text_from_content(messages)
    return text_from_content(request.get("prompt", ""))


def _response_text(value: Any) -> str:
    if value is None:
        return ""
    if isinstance(value, str):
        return value
    if isinstance(value, dict):
        choices = value.get("choices")
        if isinstance(choices, list) and choices:
            message = choices[0].get("message", choices[0]) if isinstance(choices[0], dict) else {}
            if isinstance(message, dict):
                return text_from_content(message.get("content", message.get("text", "")))
        for key in ("output_text", "response", "content", "text"):
            if key in value:
                return _response_text(value[key])
    return text_from_content(value)


def _lean_blocks(text: str) -> list[dict[str, Any]]:
    return [block for block in extract_fenced_blocks(text) if block["language"] in ("lean", "lean4")]


def _event_tool_text(event: dict[str, Any]) -> str:
    payload = event.get("payload")
    if not isinstance(payload, dict):
        return ""
    payload_type = payload.get("type")
    pieces: list[str] = []
    if payload_type in {"function_call", "custom_tool_call", "tool_search_call"}:
        pieces.append(text_from_content(payload.get("input") or payload.get("arguments")))
    elif payload_type in {"function_call_output", "custom_tool_call_output", "tool_search_output"}:
        pieces.append(tool_output_text(payload.get("output")))
    elif event.get("type") == "event_msg" and payload_type == "item_completed":
        item = payload.get("item")
        if isinstance(item, dict) and item.get("type") in {"CommandExecution", "McpToolCall"}:
            pieces.append(text_from_content(item.get("command")))
            pieces.append(text_from_content(item.get("arguments")))
            pieces.append(tool_output_text(item.get("aggregated_output") or item.get("result")))
    return "\n".join(piece for piece in pieces if piece)


def _event_tool_name(event: dict[str, Any]) -> str | None:
    payload = event.get("payload")
    if not isinstance(payload, dict):
        return None
    if payload.get("name"):
        return str(payload["name"])
    item = payload.get("item")
    if isinstance(item, dict):
        if item.get("type") == "CommandExecution":
            return "shell"
        if item.get("type") == "McpToolCall":
            return f"mcp:{item.get('server', '')}:{item.get('tool', '')}"
    return None


def _artifact_pairs(artifacts_dir: Path) -> list[dict[str, Any]]:
    pairs: list[dict[str, Any]] = []
    for json_path in sorted(artifacts_dir.glob("*.json")):
        try:
            value = read_json(json_path)
        except (ValueError, OSError):
            continue
        if not isinstance(value, dict) or "request" not in value or "usage" not in value:
            continue
        request = value["request"]
        if not isinstance(request, dict):
            continue
        markdown = json_path.with_suffix(".md")
        response = request.get("response", value.get("response"))
        if response is None and markdown.is_file():
            response = markdown.read_text(encoding="utf-8")
        pairs.append(
            {
                "attempt_id": json_path.stem,
                "request": request,
                "response": response,
                "usage": value.get("usage", {}),
                "path": json_path,
                "markdown": markdown,
            }
        )
    return pairs


def _build_file(attempt_id: str, artifacts_dir: Path) -> Path | None:
    candidates = [
        artifacts_dir / f"{attempt_id}.build.txt",
        artifacts_dir / "proof-attempts" / f"{attempt_id}.build.txt",
        *artifacts_dir.glob(f"{attempt_id}_*.build.txt"),
    ]
    files = sorted((path for path in candidates if path.is_file()), key=lambda path: str(path))
    return files[0] if files else None


def _compiler_result(build_path: Path | None) -> dict[str, Any]:
    if build_path is None:
        return {"ran": False, "exit_code": None, "errors": [], "diagnostics": "", "build_file": None}
    text = build_path.read_text(encoding="utf-8", errors="replace")
    errors = [block["exact"] for block in diagnostic_blocks(text)]
    return {
        "ran": True,
        "exit_code": 1 if errors else 0,
        "errors": errors,
        "diagnostics": text,
        "build_file": str(build_path),
    }


def _time_key(value: str) -> tuple[float, str]:
    try:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=timezone.utc)
        return parsed.timestamp(), value
    except (ValueError, AttributeError):
        return float("inf"), value


def _diagnostic_feedback(
    build_path: Path | None,
    ordered_pairs: list[dict[str, Any]],
    current_index: int,
) -> tuple[list[dict[str, Any]], dict[str, bool]]:
    if build_path is None:
        return [], {"exact_sent": False, "equivalent_sent": False}
    diagnostics = diagnostic_blocks(build_path.read_text(encoding="utf-8", errors="replace"))
    evidence: list[dict[str, Any]] = []
    exact_sent = False
    equivalent_sent = False
    for diagnostic in diagnostics:
        for later in ordered_pairs[current_index + 1 :]:
            prompt = later["prompt"]
            exact = diagnostic["exact"] in prompt
            normalized_prompt = re.sub(r"^.*?:\d+:\d+:", "<source>:0:0:", prompt, flags=re.MULTILINE)
            equivalent = not exact and diagnostic["normalized"] in normalized_prompt
            if exact or equivalent:
                exact_sent = exact_sent or exact
                equivalent_sent = equivalent_sent or equivalent
                evidence.append(
                    {
                        "diagnostic": diagnostic["exact"],
                        "kind": "exact" if exact else "equivalent",
                        "later_attempt_id": later["attempt_id"],
                        "source_path": str(build_path),
                    }
                )
    return evidence, {"exact_sent": exact_sent, "equivalent_sent": equivalent_sent}


def _actual_action_evidence(
    current: dict[str, Any],
    later_pairs: list[dict[str, Any]],
) -> tuple[str, dict[str, Any] | None]:
    """Infer an action only when a later request explicitly quotes this attempt."""
    source = "\n".join(block["code"] for block in current["lean_blocks"]).strip()
    source_marker = source[: min(500, len(source))]
    for later in later_pairs:
        prompt = later["prompt"]
        quotes_source = bool(source_marker) and source_marker in prompt
        lowered = prompt.lower()
        if quotes_source and ("unnecessary invariant" in lowered or "your code compiles, but" in lowered):
            return "design_review", {"later_attempt_id": later["attempt_id"], "reason": "later prompt explicitly reviews a compiling but strengthened statement"}
        if quotes_source and "compiler-guided repair" in lowered:
            return "small_model_repair", {"later_attempt_id": later["attempt_id"], "reason": "later compiler-guided repair quotes this source"}
    return "unknown", None


def _embedded_requests(text: str) -> list[dict[str, Any]]:
    """Parse request/response JSON objects embedded in tool output strings."""
    requests: list[dict[str, Any]] = []
    decoder = json.JSONDecoder()
    for match in re.finditer(r"\{", text):
        try:
            value, _ = decoder.raw_decode(text[match.start() :])
        except ValueError:
            continue
        if not isinstance(value, dict):
            continue
        if "messages" not in value and "prompt" not in value:
            continue
        if "model" not in value:
            continue
        if not any(key in value for key in ("response", "output", "choices")):
            continue
        requests.append(value)
    return requests


def _scan_rollout(rollout_path: Path, attempt_ids: set[str]) -> tuple[str, dict[str, dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]]]:
    session_id = ""
    provenance: dict[str, dict[str, Any]] = {}
    runpod_calls: list[dict[str, Any]] = []
    embedded: list[dict[str, Any]] = []
    seen_embedded: set[tuple[str, str, str]] = set()
    for event_number, event in enumerate(iter_jsonl(rollout_path), 1):
        payload = event.get("payload")
        if event.get("type") == "session_meta" and isinstance(payload, dict):
            session_id = str(payload.get("session_id") or payload.get("id") or session_id)
        text = _event_tool_text(event)
        if not text:
            continue
        for request in _embedded_requests(text):
            response = request.get("response", request.get("output"))
            key = (str(request.get("model", "")), _prompt_text(request), _response_text(response))
            if key in seen_embedded:
                continue
            seen_embedded.add(key)
            embedded.append({"request": request, "response": response, "event": event, "event_number": event_number, "call": None})
        lowered = text.lower()
        if not any(marker in lowered for marker in RUNPOD_MARKERS) and not any(attempt_id in text for attempt_id in attempt_ids):
            continue
        matched_ids = sorted(attempt_id for attempt_id in attempt_ids if attempt_id in text)
        urls = sorted(set(URL_RE.findall(text)))
        call = {
            "event_number": event_number,
            "ordinal": event.get("ordinal"),
            "timestamp": event.get("timestamp"),
            "tool_name": _event_tool_name(event),
            "call_id": payload.get("call_id") if isinstance(payload, dict) else None,
            "urls": urls,
            "attempt_ids": matched_ids,
        }
        runpod_calls.append(call)
        for attempt_id in matched_ids:
            existing = provenance.get(attempt_id)
            candidate = {"event": event, "call": call, "duration_seconds": None}
            for match in DURATION_RE.finditer(text):
                if match.group("id") == attempt_id:
                    candidate["duration_seconds"] = float(match.group("seconds"))
                    break
            if existing is None or (existing["duration_seconds"] is None and candidate["duration_seconds"] is not None):
                provenance[attempt_id] = candidate
    return session_id, provenance, runpod_calls, embedded


def extract_attempts(rollout_path: Path | str, artifacts_dir: Path | str | None = None) -> list[dict[str, Any]]:
    """Return one evidence-preserving record per saved or embedded model attempt."""
    rollout_path = Path(rollout_path)
    artifacts_dir = Path(artifacts_dir) if artifacts_dir is not None else find_repo_root() / ".tmp"
    pairs = _artifact_pairs(artifacts_dir)
    session_id, provenance, runpod_calls, embedded = _scan_rollout(rollout_path, {pair["attempt_id"] for pair in pairs})
    known = {(str(pair["request"].get("model", "")), _prompt_text(pair["request"])): index for index, pair in enumerate(pairs)}
    for item in embedded:
        request = item["request"]
        key = (str(request.get("model", "")), _prompt_text(request))
        if key in known:
            target = pairs[known[key]]
            if not _lean_blocks(_response_text(target["response"])) and _lean_blocks(_response_text(item["response"])):
                target["response"] = item["response"]
                target["embedded_event"] = item["event"]
            continue
        known[key] = len(pairs)
        attempt_id = str(request.get("attempt_id") or f"embedded-{item['event_number']}")
        pairs.append(
            {
                "attempt_id": attempt_id,
                "request": request,
                "response": item["response"],
                "usage": request.get("usage", {}),
                "path": None,
                "markdown": None,
                "embedded_event": item["event"],
            }
        )

    records: list[dict[str, Any]] = []
    for pair in pairs:
        attempt_id = pair["attempt_id"]
        response_text = _response_text(pair["response"])
        blocks = _lean_blocks(response_text)
        build_path = _build_file(attempt_id, artifacts_dir)
        origin = provenance.get(attempt_id)
        if origin is None and pair.get("embedded_event") is not None:
            origin = {"event": pair["embedded_event"], "call": None, "duration_seconds": None}
        timestamp = (origin["event"].get("timestamp") if origin else None) or iso_from_mtime(pair["path"] if pair["path"] else rollout_path)
        record = {
            "attempt_id": attempt_id,
            "timestamp": timestamp,
            "prompt_messages": pair["request"].get("messages"),
            "prompt": _prompt_text(pair["request"]),
            "model": pair["request"].get("model"),
            "response": response_text,
            "lean_blocks": blocks,
            "usage": pair["usage"],
            "duration_seconds": origin["duration_seconds"] if origin else None,
            "originating_session_event": origin["event"] if origin else None,
            "originating_tool_call": origin["call"] if origin else None,
            "artifact": str(pair["path"]) if pair["path"] else None,
            "artifact_markdown": str(pair["markdown"]) if pair["markdown"] and pair["markdown"].is_file() else None,
            "compiler_result": _compiler_result(build_path),
            "forbidden_tokens": find_forbidden_tokens(blocks),
            "compiler_ran": build_path is not None,
            "diagnostic_feedback": [],
            "diagnostic_feedback_summary": {"exact_sent": False, "equivalent_sent": False},
            "actual_action": "unknown",
            "actual_action_evidence": None,
        }
        records.append(record)

    records.sort(key=lambda record: (_time_key(record["timestamp"]), record["attempt_id"]))
    for index, record in enumerate(records):
        build_path = Path(record["compiler_result"]["build_file"]) if record["compiler_result"]["build_file"] else None
        feedback, summary = _diagnostic_feedback(build_path, records, index)
        record["diagnostic_feedback"] = feedback
        record["diagnostic_feedback_summary"] = summary
        action, evidence = _actual_action_evidence(record, records[index + 1 :])
        record["actual_action"] = action
        record["actual_action_evidence"] = evidence

    return records


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rollout", type=Path)
    parser.add_argument("--artifacts-dir", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    records = extract_attempts(args.rollout, args.artifacts_dir)
    rendered = json.dumps(records, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered, encoding="utf-8")
    else:
        print(rendered, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
