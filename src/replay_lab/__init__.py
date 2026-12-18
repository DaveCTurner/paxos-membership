"""Shared read-only helpers for the offline proof-session replay lab.

This package is the local foundation of the Leanstral RunPod harness.  It keeps
the small, non-domain operations in one place: repository discovery, JSON and
JSONL loading, command execution, and shared parsing utilities.  Nothing here
changes source files, rollouts, Git state, or remote infrastructure.  The
higher-level modules compose these helpers to reconstruct and replay historical
proof-engineering sessions safely.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
from pathlib import Path
from typing import Any, Iterable, Iterator


def find_repo_root(start: Path | None = None) -> Path:
    current = (start or Path(__file__)).resolve()
    if current.is_file():
        current = current.parent
    for candidate in (current, *current.parents):
        if (candidate / ".git").exists():
            return candidate
    return Path.cwd().resolve()


def read_json(path: Path) -> Any:
    return json.loads(path.read_text(encoding="utf-8"))


def write_json(path: Path, value: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def find_rollout(session_id: str, sessions_root: Path | None = None) -> Path:
    root = sessions_root or Path.home() / ".codex" / "sessions"
    matches = sorted(root.rglob(f"*{session_id}*.jsonl"))
    if not matches:
        raise FileNotFoundError(f"No rollout found for session {session_id} under {root}")
    return matches[-1]


def iter_jsonl(path: Path) -> Iterator[dict[str, Any]]:
    with path.open("r", encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, 1):
            if not line.strip():
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError as exc:
                raise ValueError(f"Invalid JSON at {path}:{line_number}: {exc}") from exc
            if isinstance(obj, dict):
                yield obj


def text_from_content(content: Any) -> str:
    if content is None:
        return ""
    if isinstance(content, str):
        return content
    if isinstance(content, list):
        pieces: list[str] = []
        for item in content:
            if isinstance(item, str):
                pieces.append(item)
            elif isinstance(item, dict):
                for key in ("text", "input_text", "output_text", "summary_text"):
                    value = item.get(key)
                    if isinstance(value, str):
                        pieces.append(value)
                        break
        return "\n".join(pieces)
    if isinstance(content, dict):
        for key in ("text", "input_text", "output_text", "summary_text"):
            value = content.get(key)
            if isinstance(value, str):
                return value
    return str(content)


def parse_tool_input(value: Any) -> dict[str, Any] | str:
    if isinstance(value, dict):
        return value
    if not isinstance(value, str):
        return {}
    try:
        parsed = json.loads(value)
    except json.JSONDecodeError:
        return value
    return parsed if isinstance(parsed, dict) else value


def tool_output_text(value: Any) -> str:
    if value is None:
        return ""
    if isinstance(value, str):
        return value
    if isinstance(value, list):
        return "\n".join(text_from_content(item) for item in value)
    if isinstance(value, dict):
        return text_from_content(value)
    return str(value)


def extract_fenced_blocks(text: str) -> list[dict[str, Any]]:
    pattern = re.compile(r"```([A-Za-z0-9_+-]*)[^\n]*\n(.*?)```", re.DOTALL)
    blocks: list[dict[str, Any]] = []
    for index, match in enumerate(pattern.finditer(text)):
        language = match.group(1).strip().lower()
        blocks.append({"index": index, "language": language, "code": match.group(2)})
    return blocks


def strip_lean_comments_and_strings(source: str) -> str:
    source = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
    source = re.sub(r"--[^\n]*", "", source)
    source = re.sub(r'"(?:\\.|[^"\\])*"', '""', source)
    return source


def find_forbidden_tokens(blocks: Iterable[dict[str, Any]]) -> dict[str, list[int]]:
    found: dict[str, list[int]] = {name: [] for name in ("sorry", "admit", "native_decide", "axiom")}
    for block in blocks:
        code = strip_lean_comments_and_strings(block.get("code", ""))
        for name in found:
            if re.search(rf"\b{re.escape(name)}\b", code):
                found[name].append(block.get("index", 0))
    return {name: indexes for name, indexes in found.items() if indexes}


def diagnostic_blocks(text: str) -> list[dict[str, str]]:
    lines = text.splitlines()
    blocks: list[dict[str, str]] = []
    index = 0
    while index < len(lines):
        if "error:" not in lines[index]:
            index += 1
            continue
        start = index
        index += 1
        while index < len(lines):
            line = lines[index]
            if "error:" in line or line.startswith("warning:"):
                break
            if not line.strip() and index + 1 < len(lines) and "error:" in lines[index + 1]:
                break
            index += 1
        exact = "\n".join(lines[start:index]).strip()
        normalized = re.sub(r"^.*?:\d+:\d+: error:", "error:", exact, flags=re.MULTILINE)
        signature = re.sub(r"\s+", " ", normalized).strip()
        blocks.append({"exact": exact, "normalized": normalized, "signature": signature})
    return blocks


def run_json_command(command: list[str], timeout: int = 60) -> Any:
    result = subprocess.run(command, capture_output=True, text=True, timeout=timeout, check=False)
    if result.returncode != 0:
        raise RuntimeError(f"Command failed ({result.returncode}): {' '.join(command)}\n{result.stderr}")
    return json.loads(result.stdout)


def iso_from_mtime(path: Path) -> str:
    from datetime import datetime, timezone

    return datetime.fromtimestamp(path.stat().st_mtime, tz=timezone.utc).isoformat().replace("+00:00", "Z")


def shell_command(command: list[str], cwd: Path | None = None, timeout: int | None = None) -> dict[str, Any]:
    import time

    started = time.monotonic()
    result = subprocess.run(command, cwd=cwd, capture_output=True, text=True, timeout=timeout, check=False)
    return {
        "command": command,
        "cwd": str(cwd) if cwd else None,
        "exit_code": result.returncode,
        "stdout": result.stdout,
        "stderr": result.stderr,
        "wall_time_seconds": round(time.monotonic() - started, 6),
    }
