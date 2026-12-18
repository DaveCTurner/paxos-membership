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
| `bd2fb86c231f` | reachability-001e | 1 | Stop: Cloudflare HTTP 524 before any model response | `.tmp/reachability-001e-live-64k-full/` | 1186 |
| `4da0926ff0f0` | reachability-001e | 2 | Stop: full files, same `h_gap` value-argument error | `.tmp/reachability-001e-live-64k-retry/` | 1186 |
| `607218e14b9d` | reachability-001e | 1 | **Compiled**, semantic review pending; 21,448 completion tokens (20,755 reasoning), 103.1 s | `.tmp/reachability-001e-live-64k-cycles/` | 1186 |
| `54898854f5a6` | reachability-001e | 3 | Stop on fragment; 16k-token requests and `high` reasoning confirmed on the 64k pod | `.tmp/reachability-001e-live-64k/` | 1186 |
| `13d9f2dc8b3a` / `cfffd14e124e` / `687a4e529861` | reachability-001e | 1 | Transport stops while wiring reasoning effort; see below | `.tmp/reachability-001e-live-aligned/` | 1186 |
| `4d62346da439` | reachability-001e | 3 | Stop: first error fixed by the retry, second `rcases` error repeated | `.tmp/reachability-001e-live-shellloop/` | 1186 |
| `fb83ee632717` | reachability-002 | 6 | Stop: invariant/framing proof-design failures, then malformed multi-block responses | `.tmp/reachability-002-live-none/` | 1190 |
| `ff48415a57d3` | reachability-002a | 12 | Stop: full `1.0 / high` experiment exhausted budget without compiling | `.tmp/reachability-002a-1.0-high-exp1/` | 1190 |
| manual | reachability-002a | — | **Compiled and integrated**; empty-history invariant, axiom-free | `proof-runs/reachability-002a-manual.lean` | 1190 |
| manual | reachability-002b | — | **Compiled and integrated**; global framing after static-alignment correction, `[propext, Classical.choice, Quot.sound]` | `proof-runs/reachability-002b-manual.lean` | 1191 |
| `36e77c455f45` | reachability-003 | 12 | Stop: full `1.0 / none` experiment exhausted budget without compiling; Pipeline epoch/value/maximum guards underspecified | `.tmp/reachability-003-1.0-none-exp1/` | 1192 |
| manual | reachability-003b | — | **Compiled and integrated**; guarded bound-promise preservation, `[propext, Classical.choice, Quot.sound]`; concrete non-vacuity witness preserved | `proof-runs/reachability-003b-manual.lean`, `proof-runs/reachability-003b-witness.lean` | 1192 |
| manual | reachability-004 | — | **Compiled and integrated**; guarded proposal preservation with freshness/quorum/greatest-value guards, `[propext, Classical.choice, Quot.sound]`; empty→promise→proposal witness preserved | `proof-runs/reachability-004-manual.lean`, `proof-runs/reachability-004-witness.lean` | 1193 |

Run `607218e14b9d` produced the first compiling candidate: one request,
21,448 completion tokens of which 20,755 were reasoning, 103.1 seconds, with
statement fidelity verified, structural checks clean, and a candidate axiom
audit of `[propext, Quot.sound]` (no `sorryAx`). The candidate is preserved at
`proof-runs/reachability-001e-607218e14b9d.lean` and is integrated in production
as `lean/UPaxos/Reachability.lean`.

## Harness changes driven by the runs

| Run evidence | Defect | Fix | Commit |
| --- | --- | --- | --- |
| `dd802d5bdb4c` | Retries carried no fixed source; fidelity could only return `unknown` | `fixed_source` task field; included in every prompt; declaration-level fidelity | `a088da4` |
| `dd802d5bdb4c` | Coded diagnostics (`error(lean.unknownIdentifier)`) unparsed | Coded severity parsing, optional `Diagnostic.code`, code-independent fingerprints | `2af0f3d` |
| smoke runs | Timeout forwarded as request data; default User-Agent blocked by the edge; duplicate `subprocess.check`; missing-module diagnostics unclassified | Fixed all four | `cb143b2` |
| `19e105b9a295` | Request sizes near the served window | Each request capped so prompt plus completion stays at 80% of `context_window` | `6def55e` |
| `5b002cd433a5` | Model saw paraphrased diagnostics; console silent | Retries now embed the `lake` command and raw output as a shell session; every request, response, compile result, and router decision logged to the terminal | `56b74d8` |
| probe runs | Requests used temperature 0, no reasoning channel, no timeout bound | Temperature 1.0, `reasoning_effort`, separate `reasoning` channel, 30-second request timeout | `56b74d8` |
| `4da0926ff0f0` | Repeated fingerprint stopped the loop at cycle 2 with 10 retries unused | Repeats now request a changed approach and continue to the task budget | pending |
| `54898854f5a6` | Task clipped completions at 16,000 | Task raised to 65,536; effective cap 50,890 under the 80% rule | `fadf7f8` |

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

Boundaries outside the script: the tracked pod originally served
`--max-model-len 8192`, so `reasoning_effort high` exhausted its token budget
before emitting an answer. The user ordered a pod recreate at 64k
(`b660cf7`): run `runpodctl pod update` cannot change docker args, so the pod
was stopped, deleted, and recreated as `kjemc812jqz5fs` with
`--max-model-len 65536`. Run `54898854f5a6` then confirmed 16,000-token
completion requests with `high` reasoning complete on the server (two
`length` stops at 16k, one finished answer of 8,491 tokens at 39.6 seconds),
so the window change is proven in production. The remaining failure is again
proof-design: the finished candidate omitted the fixed import and definition
preamble.

## Current state

The first milestone is proved and integrated under ticket 1179. The candidate
`607218e14b9d` is preserved at
`proof-runs/reachability-001e-607218e14b9d.lean` and now lives in production as
`lean/UPaxos/Reachability.lean`. It is structurally clean, statement fidelity is
verified, and its axiom audit is `[propext, Quot.sound]`. The full Lake build
passes 479 jobs and the delayed-ballot regression is intact. The proof uses
`Acceptor.trace_sound trace`, `hsound.free`, `hsound.bound`, and `h_gap` exactly
as the fixed milestone specifies.

Milestone 2 is now proved and integrated. The empty-history theorem was repaired manually after the exhausted experiment and is axiom-free. The framing theorem required one specification correction: `Step` now requires the source history to use the fixed protocol's static fields, without which `StaticFrame` is false. `Reachability.emptyHistory_inv` and `Reachability.step_frames` are in `lean/UPaxos/GlobalFrame.lean`; the full build passes 480 jobs, the delayed-ballot regression is intact, and neither audit contains `sorryAx`. Global transition preservation and acceptor-trace composition remain unproved.
