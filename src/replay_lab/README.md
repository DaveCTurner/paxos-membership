# Offline proof-session replay lab

`replay_lab` is a read-only, local-first wargame harness for reconstructing
Codex + Leanstral proof-engineering sessions. It replays stored rollouts and
saved request/response/build artifacts, classifies failures, and compares a
deterministic router with what actually happened.

The harness never calls a remote model. Replay is offline by default; the only
external process it invokes is the local Lean toolchain when explicitly asked
to recompile a block.

## Safety model

- Codex rollouts under `~/.codex/sessions/**` are opened read-only.
- Raw events are preserved in each normalized record's `raw` field.
- Private `thinking` records are redacted unless `--include-thinking` is passed.
- Reports never include private reasoning.
- Compiler checks write only to temporary directories.
- No Git operation is performed by the harness.
- Assistant prose is evidence of what was said, not evidence that it was true.

## Requirements

- Python 3.12 or newer
- `total-recall` on `PATH` for inventory
- `lake` and the project's Lean toolchain for optional recompilation

There are no third-party Python dependencies.

## Quick start

Run from the repository root with `PYTHONPATH=src`:

```sh
# Inventory Codex sessions, optionally filtered.
PYTHONPATH=src python3 -m replay_lab inventory \
  --session 01a2869c-5b3f-73e2-8c15-98fed2a6d191 \
  --format markdown

# Normalize a raw rollout without modifying it.
PYTHONPATH=src python3 -m replay_lab load-rollout \
  --session 01a2869c-5b3f-73e2-8c15-98fed2a6d191 \
  --output .tmp/replay-lab/normalized.jsonl

# Reconstruct Leanstral attempts from the rollout plus saved .tmp artifacts.
PYTHONPATH=src python3 -m replay_lab extract \
  --session 01a2869c-5b3f-73e2-8c15-98fed2a6d191 \
  --artifacts-dir .tmp \
  --output .tmp/replay-lab/attempts.json

# Replay router decisions. Add --project-root lean to recompile locally.
PYTHONPATH=src python3 -m replay_lab replay \
  .tmp/replay-lab/attempts.json \
  --output .tmp/replay-lab/replay.json

# Produce JSON and Markdown wargame reports.
PYTHONPATH=src python3 -m replay_lab report \
  .tmp/replay-lab/replay.json \
  --json-out .tmp/replay-lab/report.json \
  --md-out .tmp/replay-lab/report.md

# Run the historical acceptance gate.
PYTHONPATH=src python3 -m replay_lab acceptance .tmp/replay-lab/attempts.json
```

## Evidence layers

Every attempt is reported through four separate layers:

1. **Rollout says** — what the Codex session recorded.
2. **Local artifacts prove** — what saved request/response/build files establish.
3. **Router would do** — the deterministic action proposed by `router.py`.
4. **Actually happened** — the evidence-backed human or agent action, or
   `unknown` when the record is insufficient.

A compiler diagnostic is treated as sent back to Leanstral only when a later
Leanstral request contains the diagnostic verbatim. A recompiled diagnostic
with a different source path is recorded as *equivalent feedback*, not exact
feedback. This distinction prevents the harness from claiming that local
compiler output reached the model when it did not.

## Modules

- `inventory.py` — Total Recall session inventory and filters.
- `load_rollout.py` — streaming raw JSONL normalization.
- `extract_leanstral.py` — RunPod call/artifact reconstruction.
- `lean_checker.py` — temporary-file Lean compilation.
- `router.py` — deterministic failure classification.
- `replay.py` — per-attempt router-versus-reality evaluation.
- `report.py` — Markdown/JSON wargame reporting.

## Tests

```sh
PYTHONPATH=src python3 -m unittest discover -s src/replay_lab/tests -v
```

The acceptance tests reconstruct the historical attempt facts, including the
`ho.total` misuse, the `sorry` in attempt 5, the strengthened quorum-choice
premise, and the corrected pass that removed it.
