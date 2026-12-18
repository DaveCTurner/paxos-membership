"""Compile extracted Lean candidates in isolated temporary files.

This is the compiler boundary of the harness.  Leanstral supplies candidates,
but Lake and Lean are the authority on whether a candidate elaborates.  Checks
run against an explicit project root with configurable imports and never patch
production proof files in place.  The result records exit status, diagnostics,
duration, and the exact temporary source checked.
"""

from __future__ import annotations

import argparse
import json
import shlex
import tempfile
import time
from pathlib import Path
from typing import Any

from . import extract_fenced_blocks, find_repo_root, read_json


def lean_sources(value: Any) -> list[dict[str, Any]]:
    """Accept attempt records, Markdown/text, or raw Lean and return blocks."""
    if isinstance(value, (str, Path)):
        value = value.read_text(encoding="utf-8") if isinstance(value, Path) else value
        blocks = [block for block in extract_fenced_blocks(value) if block["language"] in ("lean", "lean4")]
        if blocks:
            return blocks
        return [{"index": 0, "language": "lean", "code": value}]
    if isinstance(value, dict) and "attempts" in value:
        value = value["attempts"]
    if isinstance(value, dict):
        value = [value]
    if not isinstance(value, list):
        raise ValueError("Expected JSON attempt records, Markdown/text, or raw Lean")
    sources: list[dict[str, Any]] = []
    for attempt_index, attempt in enumerate(value):
        if not isinstance(attempt, dict):
            raise ValueError("Each attempt must be an object")
        attempt_id = str(attempt.get("attempt_id", attempt_index))
        blocks = attempt.get("lean_blocks", attempt.get("fenced_lean_blocks"))
        if blocks is None:
            response = attempt.get("response", attempt.get("output", ""))
            blocks = lean_sources(response)
        for block in blocks:
            code = block.get("code", "") if isinstance(block, dict) else str(block)
            if code.strip():
                sources.append({"index": len(sources), "attempt_id": attempt_id, "language": "lean", "code": code})
    return sources


def _source_with_imports(code: str, imports: list[str]) -> str:
    header = "".join(f"import {name}\n" for name in imports)
    return header + code


def check_lean(
    source: str | Path | dict[str, Any] | list[Any],
    *,
    imports: list[str] | None = None,
    project_root: str | Path | None = None,
    timeout: int | None = 300,
) -> dict[str, Any]:
    """Write each block to a new temporary file and compile it without patching input."""
    import subprocess

    root = Path(project_root).resolve() if project_root else find_repo_root()
    scratch = root / ".tmp"
    scratch.mkdir(parents=True, exist_ok=True)
    results: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="lean-checker-", dir=scratch) as temporary:
        for block in lean_sources(source):
            path = Path(temporary) / f"Attempt_{block['index']}.lean"
            path.write_text(_source_with_imports(block["code"], imports or []), encoding="utf-8")
            command = ["lake", "env", "lean", str(path)]
            started = time.monotonic()
            try:
                completed = subprocess.run(command, cwd=root, capture_output=True, text=True, timeout=timeout, check=False)
                result = {"exit_code": completed.returncode, "stdout": completed.stdout, "stderr": completed.stderr}
            except subprocess.TimeoutExpired as exc:
                result = {"exit_code": None, "stdout": exc.stdout or "", "stderr": exc.stderr or "", "error": f"Timed out after {timeout} seconds"}
            result.update({"index": block["index"], "attempt_id": block.get("attempt_id"), "file": str(path), "command": command, "wall_time_seconds": round(time.monotonic() - started, 6)})
            results.append(result)
    return {"project_root": str(root), "imports": imports or [], "results": results}


def _load_input(path: Path) -> Any:
    text = path.read_text(encoding="utf-8")
    if path.suffix == ".json":
        return json.loads(text)
    return text


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="+", type=Path, help="Attempt JSON, Markdown, text, or raw Lean files")
    parser.add_argument("--imports", nargs="*", default=[], help="Lean modules to import in each temporary file")
    parser.add_argument("--project-root", type=Path)
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--dry-run", action="store_true", help="Print lake commands without running Lean")
    args = parser.parse_args(argv)
    root = args.project_root.resolve() if args.project_root else find_repo_root()
    reports = []
    for path in args.inputs:
        sources = lean_sources(_load_input(path))
        if args.dry_run:
            commands = [["lake", "env", "lean", f"<temporary>/Attempt_{block['index']}.lean"] for block in sources]
            for command in commands:
                print(shlex.join(command))
            reports.append({"input": str(path), "commands": commands})
        else:
            report = check_lean(_load_input(path), imports=args.imports, project_root=root, timeout=args.timeout)
            report["input"] = str(path)
            reports.append(report)
    if not args.dry_run:
        print(json.dumps(reports, indent=2, ensure_ascii=False))
    return 0 if all(result.get("exit_code") == 0 for report in reports for result in report.get("results", [])) else 1


if __name__ == "__main__":
    raise SystemExit(main())
