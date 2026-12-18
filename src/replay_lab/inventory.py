"""Inventory Codex sessions through Total Recall.

This is prior art for finding candidate Leanstral sessions before extracting
proof attempts.  It reports session identity, model, event counts, compaction,
size, and rollout path, and supports filters for session id, date, cwd, and
minimum size.  The command is read-only; it never edits a rollout.
"""

from __future__ import annotations

import argparse
import json
from datetime import date, datetime, timezone
from pathlib import Path
from typing import Any, Sequence

from . import find_rollout, run_json_command


FIELDS = (
    "session_id",
    "start",
    "end",
    "model",
    "user_count",
    "assistant_count",
    "tool_count",
    "compaction",
    "file_size",
    "rollout_path",
)


def _model_name(value: Any) -> str:
    if isinstance(value, dict):
        return str(value.get("id") or value.get("model") or "")
    return "" if value is None else str(value)


def _boundary(value: str, *, end: bool = False) -> datetime:
    try:
        parsed_date = date.fromisoformat(value)
    except ValueError:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=timezone.utc)
        return parsed.astimezone(timezone.utc)
    return datetime.combine(
        parsed_date,
        datetime.max.time() if end else datetime.min.time(),
        tzinfo=timezone.utc,
    )


def _timestamp(value: Any) -> datetime | None:
    if not isinstance(value, str) or not value:
        return None
    try:
        parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    except ValueError:
        return None
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=timezone.utc)
    return parsed.astimezone(timezone.utc)


def build_inventory(
    *,
    session: str | None = None,
    start: str | None = None,
    end: str | None = None,
    cwd: str | None = None,
    min_size: int | None = None,
    sessions_root: Path | None = None,
    command: Sequence[str] = ("total-recall", "--harness", "codex", "list", "--json"),
) -> list[dict[str, Any]]:
    """Return normalized inventory rows, resolving each local rollout path."""
    rows = run_json_command(list(command))
    if not isinstance(rows, list):
        raise ValueError("total-recall list --json must return a JSON array")

    start_at = _boundary(start) if start else None
    end_at = _boundary(end, end=True) if end else None
    if start_at and end_at and start_at > end_at:
        raise ValueError("--from must not be after --to")
    if min_size is not None and min_size < 0:
        raise ValueError("--min-size must be non-negative")
    cwd_path = Path(cwd).expanduser().resolve() if cwd else None

    inventory: list[dict[str, Any]] = []
    for source in rows:
        if not isinstance(source, dict):
            continue
        session_id = str(source.get("session_id") or source.get("id") or "")
        if not session_id:
            continue
        if session and session not in session_id:
            continue

        started = _timestamp(source.get("start_time") or source.get("started_at"))
        ended = _timestamp(source.get("end_time") or source.get("ended_at"))
        if start_at and ((started or ended) is None or (started or ended) < start_at):
            continue
        if end_at and ((started or ended) is None or (started or ended) > end_at):
            continue

        directory = source.get("directory") or source.get("cwd")
        if cwd_path and directory:
            directory_path = Path(str(directory)).expanduser().resolve()
            if directory_path != cwd_path and cwd_path not in directory_path.parents:
                continue
        elif cwd_path and not directory:
            continue

        try:
            file_size = int(source.get("file_size", 0))
        except (TypeError, ValueError):
            file_size = 0
        if min_size is not None and file_size < min_size:
            continue

        inventory.append(
            {
                "session_id": session_id,
                "start": source.get("start_time") or source.get("started_at"),
                "end": source.get("end_time") or source.get("ended_at"),
                "model": _model_name(source.get("model")),
                "user_count": int(source.get("user_count", 0) or 0),
                "assistant_count": int(source.get("assistant_count", 0) or 0),
                "tool_count": int(source.get("tool_count", 0) or 0),
                "compaction": bool(source.get("has_compaction", False)),
                "file_size": file_size,
                "rollout_path": str(find_rollout(session_id, sessions_root)),
            }
        )
    return inventory


def format_table(rows: list[dict[str, Any]]) -> str:
    """Render a fixed-column plain-text table."""
    values = [[str(row.get(field, "")) for field in FIELDS] for row in rows]
    widths = [len(field) for field in FIELDS]
    for row in values:
        for index, value in enumerate(row):
            widths[index] = max(widths[index], len(value))
    header = "  ".join(field.ljust(widths[index]) for index, field in enumerate(FIELDS))
    lines = [header, "  ".join("-" * width for width in widths)]
    lines.extend("  ".join(value.ljust(widths[index]) for index, value in enumerate(row)) for row in values)
    return "\n".join(lines)


def format_markdown(rows: list[dict[str, Any]]) -> str:
    """Render a GitHub-flavored Markdown table."""
    def cell(value: Any) -> str:
        return str(value if value is not None else "").replace("|", "\\|").replace("\n", " ")

    lines = [
        "| " + " | ".join(FIELDS) + " |",
        "| " + " | ".join("---" for _ in FIELDS) + " |",
    ]
    lines.extend("| " + " | ".join(cell(row.get(field)) for field in FIELDS) + " |" for row in rows)
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--session", help="Only session IDs containing this value")
    parser.add_argument("--from", dest="start", help="Inclusive ISO date or timestamp")
    parser.add_argument("--to", dest="end", help="Inclusive ISO date or timestamp")
    parser.add_argument("--cwd", help="Only sessions in this directory or its descendants")
    parser.add_argument("--min-size", type=int, help="Minimum rollout size in bytes")
    parser.add_argument("--sessions-root", type=Path, help="Override ~/.codex/sessions")
    output = parser.add_mutually_exclusive_group()
    output.add_argument("--json", action="store_true", help="Emit a JSON array")
    output.add_argument("--markdown", action="store_true", help="Emit a Markdown table")
    args = parser.parse_args(argv)

    try:
        rows = build_inventory(
            session=args.session,
            start=args.start,
            end=args.end,
            cwd=args.cwd,
            min_size=args.min_size,
            sessions_root=args.sessions_root,
        )
    except (ValueError, RuntimeError, FileNotFoundError) as exc:
        parser.exit(1, f"error: {exc}\n")

    if args.json:
        print(json.dumps(rows, indent=2, ensure_ascii=False))
    elif args.markdown:
        print(format_markdown(rows))
    else:
        print(format_table(rows))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
