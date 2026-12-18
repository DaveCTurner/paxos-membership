# Leanstral harness core

The harness loads a fixed proof task, obtains one candidate at a time from an
OpenAI-compatible endpoint, rejects forbidden constructs, compiles the candidate
with `lake env lean`, and records every attempt as JSON and Markdown. Local
compilation is distinct from mathematical correctness: a compiling candidate is
accepted only into `semantic_review_pending` until its statement and premises
have been reviewed.

Run the bounded live loop with:

```sh
PYTHONPATH=src python3 -m leanstral_harness live --task .tmp/leanstral-smoke-task.json
```

The optional task fields `output_dir` (relative to the task file), `model`, and
`max_tokens` configure live execution. `--output-dir` overrides `output_dir`.
The live loop reads the tracked pod state and API key from `.runpod/state/`.
It never starts, stops, or otherwise mutates pods. Readiness means that
`/v1/models` has returned a nonempty model list, not that a pod is running.
Secrets and endpoint URLs are excluded from attempt files, reports, logs, and
error messages.

`lean`, `lean4`, and unlabelled fenced blocks are extracted in source order and
are never concatenated. Multiple blocks are a routing failure; the operator may
select a block by index with `--candidate-index`. Structural checks reject
`sorry`, `admit`, `native_decide`, and axiom declarations. A later axiom audit
must also be free of `sorryAx`.

Retries are bounded by the task's retry and response budgets. A targeted retry
contains the fixed theorem, the exact failing candidate and compiler output, and
one narrow instruction. Repeating a diagnostic fingerprint stops local retries.
Statement drift is rejected, while uncertainty about statement fidelity remains
`semantic_review_required` and is never reported as proved.
