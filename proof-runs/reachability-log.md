# Reachability live-run log

Durable record of every live harness run against the fixed theorem
`Reachability.acceptorView_reports`. Runtime artifacts (prompts, responses,
compiler output, per-attempt JSON and Markdown) stay in ignored `.tmp/` run
directories; this file records what happened and what was changed because of
each run. Tickets under epic 1170 name each run.

## Runs

| Run | Task | Attempts | Outcome | Evidence (ignored) | Ticket |
| --- | --- | --- | --- | --- | --- |
| `dd802d5bdb4c` | reachability-001 | 3 | Stop: truncation, then self-referential `True` drift | `.tmp/reachability-001-first-live/` | 1177 |
| `19e105b9a295` | reachability-001 | 2 | Stop: unbound `_` placeholders in helper signatures | `.tmp/reachability-001-second-live/` | 1182 |
| `af6a84760c2e` | reachability-001b | 3 | Stop: `sorry` rejected, budget exhausted | `.tmp/reachability-001b-live/` | 1183 |
| `f340426b4c9d` | reachability-001c | 3 | Stop: destructured `h.bound`; coded `lean.projNonPropFromProp` parsed live | `.tmp/reachability-001c-live/` | 1184 |
| `71a8dd694b70` | reachability-001d | 2 | Stop: `hsound.bound` destructuring correct; value arguments omitted | `.tmp/reachability-001d-live/` | 1185 |
| `4cdee38f66dd` | reachability-001e | 2 | Stop: `h_gap` value argument supplied as a proof, repeated | `.tmp/reachability-001e-live/` | 1186 |
| `5b002cd433a5` | reachability-001e | 3 | Stop: two-block prose response not compiled, then `h_gap` repeat | `.tmp/reachability-001e-live-manual/` | 1186 |
| `13d9f2dc8b3a` / `cfffd14e124e` / `687a4e529861` | reachability-001e | 1 | Transport stops while wiring reasoning effort; see below | `.tmp/reachability-001e-live-aligned/` | 1186 |
| `4d62346da439` | reachability-001e | 3 | Stop: first error fixed by the retry, second `rcases` error repeated | `.tmp/reachability-001e-live-shellloop/` | 1186 |

No candidate has ever compiled, so no candidate axiom audit exists. The fixed
theorem, definition, premises, and budgets have not changed across runs; only
the task id and the appended proof-design constraint in the prompt changed.

## Harness changes driven by the runs

| Run evidence | Defect | Fix | Commit |
| --- | --- | --- | --- |
| `dd802d5bdb4c` | Retries carried no fixed source; fidelity could only return `unknown` | `fixed_source` task field; included in every prompt; declaration-level fidelity | `a088da4` |
| `dd802d5bdb4c` | Coded diagnostics (`error(lean.unknownIdentifier)`) unparsed | Coded severity parsing, optional `Diagnostic.code`, code-independent fingerprints | `2af0f3d` |
| smoke runs | Timeout forwarded as request data; default User-Agent blocked by the edge; duplicate `subprocess.check`; missing-module diagnostics unclassified | Fixed all four | `cb143b2` |
| `19e105b9a295` | Request sizes near the served window | Each request capped so prompt plus completion stays at 80% of `context_window` | `6def55e` |
| `5b002cd433a5` | Model saw paraphrased diagnostics; console silent | Retries now embed the `lake` command and raw output as a shell session; every request, response, compile result, and router decision logged to the terminal | `56b74d8` |
| probe runs | Requests used temperature 0, no reasoning channel, no timeout bound | Temperature 1.0, `reasoning_effort`, separate `reasoning` channel, 30-second request timeout | `56b74d8` |

## Serving alignment findings

From the Mistral blog (`mistral.ai/news/leanstral-1-5`) and the Hugging Face
model card:

- Open weights, `mistralai/Leanstral-1.5-119B-A6B`, 119B total parameters MoE.
- Context window 256k, recommended operating length at most 200k.
- Recommended temperature 1.0; reasoning effort `none` or `high` (recommended
  for complex prompts). This server rejects `low` and `medium` with HTTP 400.
- Trained in a multiturn RL environment that submits a proof, receives Lean
  compiler feedback, and refines each attempt until the budget is exhausted;
  also trained as a code agent that runs bash and the Lean language server.
- Field guidance: paste the verbatim failing goal and the exact local
  definitions; fully specified asks produce correct-shape proofs.

Boundaries outside the script: the tracked pod serves `--max-model-len 8192`,
so `reasoning_effort high` exhausts its token budget before emitting an answer;
runs currently use `none`. Raising the window needs a pod recreate, which is a
user lifecycle decision and is not performed by this work.

## Current state

The mathematical milestone is blocked on proof design. The smallest next step
is to let the model see its own repeated `rcases`-on-a-`∀` failure pattern in
the retry: the constraint should state that the components of `SafeReport
h b (some (c, v))` are a `c < b` proof, an `h.voted c v` proof, and a `∀ d w…`
implication, and that `rcases` is only valid on the conjunction, not on any
single component. Raising the pod window to 32k or larger is the separate
infrastructure decision that would allow `reasoning_effort high`.
