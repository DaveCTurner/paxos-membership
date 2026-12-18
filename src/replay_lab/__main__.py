"""Dispatch the replay-lab subcommands without coupling the modules together.

Each command maps to one module with its own argparse interface.  This keeps the
harness composable: inventory, extraction, compilation, routing, replay,
reporting, and historical acceptance can be used separately or in a pipeline.
The dispatcher is intentionally thin so that adding a new offline experiment
does not require changing the core evidence model.
"""

from __future__ import annotations

import importlib
import sys


COMMANDS = {
    "inventory": "inventory",
    "load-rollout": "load_rollout",
    "extract": "extract_leanstral",
    "check": "lean_checker",
    "route": "router",
    "replay": "replay",
    "report": "report",
    "acceptance": "acceptance",
}


def main() -> None:
    if len(sys.argv) < 2 or sys.argv[1] in {"-h", "--help"}:
        print("usage: python -m replay_lab <command> [options]")
        print("commands: " + ", ".join(COMMANDS))
        raise SystemExit(0)
    command = sys.argv[1]
    if command not in COMMANDS:
        raise SystemExit(f"unknown command: {command}")
    module = importlib.import_module(f"replay_lab.{COMMANDS[command]}")
    sys.argv = [sys.argv[0], *sys.argv[2:]]
    module.main()


if __name__ == "__main__":
    main()
