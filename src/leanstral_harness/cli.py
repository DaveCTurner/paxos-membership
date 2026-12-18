"""Command-line interface for offline harness primitives."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Sequence

from .extraction import extract_response
from .tasks import TaskValidationError, load_task


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="python -m leanstral_harness", description="Offline Leanstral harness core")
    commands = parser.add_subparsers(dest="command", required=True)
    validate = commands.add_parser("validate-task", help="validate a task JSON document")
    validate.add_argument("path", type=Path)
    extract = commands.add_parser("extract-response", help="extract ordered Lean blocks from a response file")
    extract.add_argument("path", type=Path)
    extract.add_argument("--whole-response", action="store_true", help="allow an unfenced response as one candidate")
    args = parser.parse_args(argv)
    try:
        if args.command == "validate-task":
            result = load_task(args.path).to_dict()
        else:
            result = extract_response(args.path.read_text(encoding="utf-8"), whole_response=args.whole_response).to_dict()
    except (OSError, UnicodeError, TaskValidationError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(result, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
