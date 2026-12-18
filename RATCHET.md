# Proof–harness ratchet

## Outcome

Build the Leanstral proof-assistant harness only as far as it helps close the UPaxos reachability gap, and use each real reachability attempt as evidence for the next harness improvement. The target is a reviewed Lean development that models the actual message transitions, proves preservation of the existing history invariants, and connects local acceptor traces to global history while retaining all current safety proofs and the delayed-ballot regression. The harness is scaffolding; the mathematical result is the product.

## Durable evidence

Process, task definitions, mathematical plans, selected proofs, and validation results belong in Git. This file is the durable execution methodology and handover. `docs/leanstral-harness-brief.md` is the requirements contract. `REACHABILITY.md` will define the dependency-ordered mathematical milestones and semantic-review criteria. `proof-tasks/` will contain fixed, secret-free task documents for real harness runs. Source code belongs in `src/leanstral_harness/` and the existing `src/replay_lab/`; production proofs belong in `lean/UPaxos/` only after explicit human selection.

`.tmp/` is disposable runtime scratch only: generated candidates, attempt records, compiler output, extracted transcripts, and test logs. No methodology, fixed task definition, selected theorem statement, or continuation/handover knowledge may exist only there. Runtime decision and attempt records are transient evidence; durable conclusions and validation summaries are promoted into Git. Private reasoning is never copied into durable reports.

## Current baseline

Harness scope is frozen by user direction: the committed live loop is the tool to be used. Tickets 1173 (replay/tuning extension) and 1178 (decision-model fallback) are cancelled; no further harness machinery will be added.

The harness is committed under `src/leanstral_harness/`: offline core `cbe3486`, live loop `cb143b2`, fixed-source fidelity `a088da4`, coded diagnostics `2af0f3d`, the 80%-of-context request cap `6def55e`, and the shell-session compiler feedback with per-request terminal logging `56b74d8`. The harness gate is 78 tests; the replay-lab gate is 48. The reachability plan is `f45efb4` and the proof tasks now include `reachability-002.json` and the split empty-history task `reachability-002a.json` (`17f4a6d`). The run log is `proof-runs/reachability-log.md`.

The first reachability milestone is proved and integrated. The candidate from run `607218e14b9d` is in `lean/UPaxos/Reachability.lean`, imported by `lean/PaxosMembership.lean`, and audited in `lean/Audit.lean`. Statement fidelity is verified, structural checks are clean, and the axiom audit is `[propext, Quot.sound]` with no `sorryAx`. The full Lake build passes 480 jobs after milestone 2, the delayed-ballot regression remains intact, and the harness/replay gates pass 78/48 tests.

Milestone 2 is proved and integrated in `lean/UPaxos/GlobalFrame.lean`. The exhausted 002a experiment was repaired manually into an axiom-free `Reachability.emptyHistory_inv`. `Reachability.step_frames` is also proved; its specification required the source history to use the fixed protocol's static fields, so `Step` now carries that alignment conjunct. The framing audit is `[propext, Classical.choice, Quot.sound]` with no `sorryAx`. `Reachability.freePromise_inv`, `Reachability.boundPromise_inv`, `Reachability.proposal_inv`, and `Reachability.acceptance_inv` are proved and integrated in `lean/UPaxos/PromiseTransitions.lean`. `Reachability.multiPromise_inv`, the pipeline-level suffix-promise preservation with the corrected `i ≤ known` epoch guard, is proved and integrated in `lean/UPaxos/PipelineTransitions.lean` (axiom-free). The build passes 482 jobs and the five transition audits have no `sorryAx`. The bound-promise theorem makes its global value and maximum-report guards explicit; the proposal theorem requires ballot freshness, a phase-I promise quorum, and greatest-report value selection; the acceptance theorem requires an already-proposed ballot and promises only at or below it. Concrete non-vacuity witnesses are preserved in `proof-runs/reachability-003b-witness.lean`, `proof-runs/reachability-003c-witness.lean`, `proof-runs/reachability-004-witness.lean`, and `proof-runs/reachability-005-witness.lean`. The remaining proof work is ticketed: 1197 acceptor-trace composition (part 1, the single-acceptor projection, is proved in `lean/UPaxos/AcceptorTrace.lean`; the multi-acceptor overlay remains). Milestones 6 and 7 are proved and integrated: `Reachability.choice_inv` (`lean/UPaxos/PromiseTransitions.lean`), the Paxos-level guarded reachability `Reachability.GStep`/`Reachability.Reachable`/`reachable_inv`/`reachable_agreement` (`lean/UPaxos/ReachableHistory.lean`), and the pipeline-level transition layer `Reachability.pFreePromise_inv`/`pBoundPromise_inv`/`pProposal_inv`/`pAcceptance_inv`/`pChoice_inv` plus `Reachability.PGStep`/`PReachable`/`preachable_inv`/`preachable_agreement` (`lean/UPaxos/PipelineTransitions.lean`). The pipeline transition guards are stated against `Pipeline.expanded` promises, which is what makes suffix promises usable as phase-I quorum replies; the pipeline induction carries `Reachability.EraMono` as a static protocol premise. The build passes 484 jobs and all transition audits have no `sorryAx`; witnesses are preserved in `proof-runs/reachability-006-witness.lean` (Paxos chain through choice) and `proof-runs/reachability-007-witness.lean` (pipeline chain whose proposal quorum cites the suffix promise, plus the `suffix_unbounded` expansion to instance 5).

Handoff decision: the 1190 `1.0 / high` experiment finished without compiling and PID 65517 is stopped. The user then authorized direct manual repair as well as harness use. Milestones 2a and 2b were repaired manually, audited, and integrated; no further experiment is needed for those results.

Serving alignment against the published model card (`mistralai/Leanstral-1.5-119B-A6B`, 256k context, temperature 1.0, reasoning effort `none` or `high`): the harness sends temperature 1.0 and `reasoning_effort`, reads the separate `reasoning` channel, caps requests at 80% of the window, and waits up to 30 minutes per request. The tracked pod was recreated at the user's direction with `--max-model-len 65536` (`b660cf7`); run `607218e14b9d` used 21,448 completion tokens, of which 20,755 were reasoning, and compiled in 103.1 seconds.

The tracked pod `kjemc812jqz5fs` was stopped by explicit user direction at 2026-12-18T12:34:20Z and must not be restarted without new user authorization. Endpoint and bearer material remain only in ignored `.runpod/` state and must never enter logs, tasks, commits, tickets, or reports.

## Ratchet method

1. Establish the thinnest deterministic live loop that reuses the tracked endpoint, waits for actual model readiness, compiles one candidate, records the exact evidence, and performs bounded targeted retries. Deterministic rules handle known failures; ambiguous cases escalate conservatively until real evidence justifies decision-model routing.
2. In parallel with that harness work, prepare the real reachability work package: source-referenced transition and invariant inventories, a dependency-ordered milestone ladder, the first fixed theorem and premises, semantic-review criteria, and a validated secret-free task document. This is mathematical planning, not permission to weaken the problem.
3. Run the first fixed theorem through the live harness. Do not simulate the attempt, call Leanstral outside the harness, edit the harness in the proof lane, or alter the fixed statement. Preserve the complete request/response/compiler/router chain in disposable runtime artifacts and return the evidence for review.
4. Classify every unsuccessful attempt as a proof-design problem, a harness defect or missing capability, an infrastructure state, semantic drift, or an exhausted budget. Create the smallest follow-up that addresses the evidenced blocker. Do not create speculative enhancements and do not hide a negative result behind a successful operational ticket.
5. Before committing a harness change, run its scoped tests and the relevant offline replay regression. Replay makes zero network calls and zero RunPod mutations. Once real attempts exist, include the motivating failure as a regression and evaluate tuning on held-out attempts as well as rule-writing examples.
6. Treat compilation, structural cleanliness, semantic fidelity, and historical fact as different states. A compiling candidate remains `compiled_pending_semantic_review` until its exact theorem, premises, and mathematical argument are reviewed. Forbidden placeholders, new axioms, `sorryAx`, changed statements, and added premises are rejection evidence, never successful proofs.
7. Integrate one selected candidate at a time. Integration must preserve existing safety proofs and the delayed-ballot regression, pass the complete Lake build and axiom audit, and update the mathematical account of what is proved and what remains missing.
8. Repeat the cycle with the next dependency-ordered milestone. Each pass must either strengthen the verified mathematics or add a measured harness capability demonstrated by a real proof task. Merely running an experiment is not completion of a mathematical milestone.

## Proof experiment policy

Proof convergence is tested in whole experiments, not individual requests. An experiment uses the task's full retry/response budget and runs until the candidate compiles or the budget is exhausted; only then does the next experiment start.

Use up to three whole experiments per temperature/reasoning rung, in this order:

1. `1.0 / none` — direct attempt, expected to be cheap and possibly lucky.
2. `1.0 / high` — Mistral's recommended reasoning mode for complex prompts; at temperature 1.0 repeated experiments are expected to be similar.
3. `0.9 / none`, then `0.9 / high` — lower temperature introduces stochastic search.
4. Continue to lower-temperature rungs only while the user authorizes further experiments.

A rung is unsuccessful only after its whole experiments have been reviewed. A compiling candidate still requires structural checks, statement fidelity, and a candidate-specific axiom audit before selection. A negative experiment is evidence, not success. The current handoff decision stops after the already-completed 1190 experiment; no further experiments are authorized.

## Scheduling and delegation

Use low parallelism: at most two active lanes, normally one harness lane and one proof-planning or proof-execution lane. Never run two tickets that edit the same files concurrently. One delegatee carries exactly one ticket, and the orchestrator reviews the diff, reruns the gate, and commits each green lane before dependent work starts. Delegatees do not commit, branch, create worktrees, or spawn further agents.

A successfully finished warm delegatee may receive the next compatible ticket. If a delegatee crashes, becomes incoherent, or reaches a deadhead, mine its transcript with Total Recall, write a factual continuation without private reasoning, and start a fresh delegatee on exactly one ticket. Do not duplicate an active delegatee's files or work.

The first real proof attempt has priority over optional harness sophistication. Offline replay and tuning support that attempt but do not block it. Decision-model fallback is evidence-triggered by a named ambiguous route from live or replay data. Production integration waits for explicit human selection regardless of compilation success.

## Stop conditions

Stop a live attempt on structural success pending semantic review, exhausted retry or response budget, semantic drift, or endpoint unavailability. A repeated diagnostic fingerprint requests a changed proof approach and continues within the remaining budget; it is not an early stop by itself. Stop a lane on an architectural contradiction, missing mathematical premise, secret exposure risk, unexpected concurrent file overlap, or a requirement to broaden the theorem or model beyond the ticket. Escalation means a precise human/proof-design decision or a new bounded ticket, never silent scope expansion.
