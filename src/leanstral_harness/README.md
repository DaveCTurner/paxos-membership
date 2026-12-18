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

The optional task fields `output_dir` (relative to the task file), `model`,
`max_tokens`, and `fixed_source` configure live execution. `--output-dir`
overrides `output_dir`. Each request is capped so that the estimated prompt plus
`max_tokens` stays within `context_budget` (default `0.8`) of `context_window`
(default `65536`, matching the tracked pod's served window); a prompt that alone
exceeds that budget stops the run as
`context_budget_exhausted` without calling the model. Each request waits up to
30 minutes (`--timeout`) so long high-effort reasoning runs can finish. `fixed_source` is the complete fixed Lean source/context,
including required imports, definitions, and the theorem declaration through its
conclusion. It is included explicitly in the initial request and every targeted
retry, even when a truncated response produced no candidate. Existing tasks
without `fixed_source` continue to use `intended_theorem` as their fidelity
baseline.
The live loop reads the tracked pod state and API key from `.runpod/state/`.
It never starts, stops, or otherwise mutates pods. Readiness means that
`/v1/models` has returned a nonempty model list, not that a pod is running.
Secrets and endpoint URLs are excluded from attempt files, reports, logs, and
error messages.

`lean`, `lean4`, and unlabelled fenced blocks are extracted in source order and
are never concatenated. Multiple blocks are a routing failure; the operator may
select a block by index with `--candidate-index`. Structural checks reject
`sorry`, `admit`, `native_decide`, and axiom declarations. Compiler diagnostics
retain Lean's optional diagnostic code for both plain and coded severity forms
such as `error(lean.unknownIdentifier):`; codes do not alter fingerprints when
the severity, category, identifiers, and message otherwise match. A later axiom
audit must also be free of `sorryAx`.

Retries are bounded by the task's retry and response budgets. A targeted retry
contains the fixed source, the exact failing candidate and compiler output, and
one narrow instruction. Repeating a diagnostic fingerprint does not stop the
loop early: the retry names the repeat and requires a changed approach, and
only the task's retry/response budget or a terminal condition ends the run.
When `fixed_source` is present, candidate theorem names, binders, premises, and
conclusions are compared with its declaration rather than with a qualified name
alone. Added premises and changed conclusions are semantic drift. Missing or
unparseable fixed structure remains `unknown` and requires semantic review; it
is never reported as proved. Statement fidelity still does not establish
mathematical correctness.
