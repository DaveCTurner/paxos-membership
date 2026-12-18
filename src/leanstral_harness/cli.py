"""Command-line interface for offline primitives and the bounded live loop."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Sequence

from .extraction import extract_response
from .tasks import TaskValidationError, load_task
from .transport import InfrastructureError, TransportError


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="python -m leanstral_harness", description="Leanstral proof-assistant harness")
    commands = parser.add_subparsers(dest="command", required=True)
    validate = commands.add_parser("validate-task", help="validate a task JSON document")
    validate.add_argument("path", type=Path)
    extract = commands.add_parser("extract-response", help="extract ordered Lean blocks from a response file")
    extract.add_argument("path", type=Path)
    extract.add_argument("--whole-response", action="store_true", help="allow an unfenced response as one candidate")
    live = commands.add_parser("live", help="run the bounded live proof loop")
    live.add_argument("--task", type=Path, required=True)
    live.add_argument("--output-dir", type=Path)
    live.add_argument("--state-dir", type=Path)
    live.add_argument("--model")
    live.add_argument("--max-tokens", type=int)
    live.add_argument("--candidate-index", type=int)
    live.add_argument("--temperature", type=float)
    live.add_argument("--reasoning-effort", choices=("none", "low", "medium", "high"))
    live.add_argument("--timeout", type=float, default=1800, help="seconds to wait for each model response")
    args = parser.parse_args(argv)
    try:
        if args.command == "live":
            from .live import run_live
            from .transport import HttpTransport, load_endpoint_config

            task = load_task(args.task)
            repo = Path(__file__).resolve().parents[2]
            output = (args.output_dir or task.output_dir or repo / ".tmp" / "leanstral-live").resolve()
            if not output.is_relative_to((repo / ".tmp").resolve()):
                raise ValueError("live output_dir must be inside the repository's ignored .tmp directory")
            if args.candidate_index is not None and args.candidate_index < 0:
                raise ValueError("candidate-index must be non-negative")
            transport = HttpTransport(load_endpoint_config(args.state_dir or repo / ".runpod" / "state"), timeout=args.timeout)
            result = run_live(
                task, transport, output, model=args.model, max_tokens=args.max_tokens,
                candidate_index=args.candidate_index, temperature=args.temperature,
                reasoning_effort=args.reasoning_effort,
            )
            print(json.dumps(result.to_dict(), indent=2, ensure_ascii=False))
            return 0 if result.state == "semantic_review_pending" else 1
        result = load_task(args.path).to_dict() if args.command == "validate-task" else extract_response(
            args.path.read_text(encoding="utf-8"), whole_response=args.whole_response
        ).to_dict()
    except (OSError, UnicodeError, TaskValidationError, InfrastructureError, TransportError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(result, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
