# Proof–harness ratchet

## Outcome

Build the Leanstral proof-assistant harness only as far as it helps close the UPaxos reachability gap, and use each real reachability attempt as evidence for the next harness improvement. The target is a reviewed Lean development that models the actual message transitions, proves preservation of the existing history invariants, and connects local acceptor traces to global history while retaining all current safety proofs and the delayed-ballot regression. The harness is scaffolding; the mathematical result is the product.

## Durable evidence

Process, task definitions, mathematical plans, selected proofs, and validation results belong in Git. This file is the durable execution methodology and handover. `docs/leanstral-harness-brief.md` is the requirements contract. `REACHABILITY.md` will define the dependency-ordered mathematical milestones and semantic-review criteria. `proof-tasks/` will contain fixed, secret-free task documents for real harness runs. Source code belongs in `src/leanstral_harness/` and the existing `src/replay_lab/`; production proofs belong in `lean/UPaxos/` only after explicit human selection.

`.tmp/` is disposable runtime scratch only: generated candidates, attempt records, compiler output, extracted transcripts, and test logs. No methodology, fixed task definition, selected theorem statement, or continuation/handover knowledge may exist only there. Runtime decision and attempt records are transient evidence; durable conclusions and validation summaries are promoted into Git. Private reasoning is never copied into durable reports.

## Current baseline

The offline core is committed at `cbe3486`; the deterministic live loop is committed at `cb143b2`; fixed-source prompt/fidelity repair is committed at `a088da4`; coded-diagnostic parsing is committed at `2af0f3d`. The current harness gate is 69 tests, and the replay-lab gate is 48 tests. The real reachability plan and first fixed task are committed at `f45efb4`; subsequent narrow proof-design task artifacts through `proof-tasks/reachability-001d.json` are committed at `ef9de4e`.

The first reachability milestone remains blocked after several genuine bounded attempts. No candidate has compiled or been integrated. Latest run `71a8dd694b70` correctly destructures `hsound.bound` but still omits vote-value arguments in `hsound.free` and `h_gap`, and uses the wrong acceptance witness. Its complete runtime evidence is in `.tmp/reachability-001d-live/`; structural checks and statement fidelity passed, exact diagnostics were resent, the repeated-fingerprint stop fired, and the secret scan was clean.

The next queued task is `proof-tasks/reachability-001e.json` with exact complete applications and witness choices. The ticket database is authoritative for its assignment. No delegatee is running at this checkpoint.

The existing replay lab remains the prior art for offline reconstruction, router-versus-history comparisons, and reporting. The tracked RunPod pod is already running and must be reused; no duplicate pod may be created and the pod must not be stopped as part of this work. Endpoint and bearer material remain only in ignored `.runpod/` state and must never enter logs, tasks, commits, tickets, or reports.

## Ratchet method

1. Establish the thinnest deterministic live loop that reuses the tracked endpoint, waits for actual model readiness, compiles one candidate, records the exact evidence, and performs bounded targeted retries. Deterministic rules handle known failures; ambiguous cases escalate conservatively until real evidence justifies decision-model routing.
2. In parallel with that harness work, prepare the real reachability work package: source-referenced transition and invariant inventories, a dependency-ordered milestone ladder, the first fixed theorem and premises, semantic-review criteria, and a validated secret-free task document. This is mathematical planning, not permission to weaken the problem.
3. Run the first fixed theorem through the live harness. Do not simulate the attempt, call Leanstral outside the harness, edit the harness in the proof lane, or alter the fixed statement. Preserve the complete request/response/compiler/router chain in disposable runtime artifacts and return the evidence for review.
4. Classify every unsuccessful attempt as a proof-design problem, a harness defect or missing capability, an infrastructure state, semantic drift, or an exhausted budget. Create the smallest follow-up that addresses the evidenced blocker. Do not create speculative enhancements and do not hide a negative result behind a successful operational ticket.
5. Before committing a harness change, run its scoped tests and the relevant offline replay regression. Replay makes zero network calls and zero RunPod mutations. Once real attempts exist, include the motivating failure as a regression and evaluate tuning on held-out attempts as well as rule-writing examples.
6. Treat compilation, structural cleanliness, semantic fidelity, and historical fact as different states. A compiling candidate remains `compiled_pending_semantic_review` until its exact theorem, premises, and mathematical argument are reviewed. Forbidden placeholders, new axioms, `sorryAx`, changed statements, and added premises are rejection evidence, never successful proofs.
7. Integrate one explicitly human-selected candidate at a time. Integration must preserve existing safety proofs and the delayed-ballot regression, pass the complete Lake build and axiom audit, and update the mathematical account of what is proved and what remains missing.
8. Repeat the cycle with the next dependency-ordered milestone. Each pass must either strengthen the verified mathematics or add a measured harness capability demonstrated by a real proof task. Merely running an experiment is not completion of a mathematical milestone.

## Scheduling and delegation

Use low parallelism: at most two active lanes, normally one harness lane and one proof-planning or proof-execution lane. Never run two tickets that edit the same files concurrently. One delegatee carries exactly one ticket, and the orchestrator reviews the diff, reruns the gate, and commits each green lane before dependent work starts. Delegatees do not commit, branch, create worktrees, or spawn further agents.

A successfully finished warm delegatee may receive the next compatible ticket. If a delegatee crashes, becomes incoherent, or reaches a deadhead, mine its transcript with Total Recall, write a factual continuation without private reasoning, and start a fresh delegatee on exactly one ticket. Do not duplicate an active delegatee's files or work.

The first real proof attempt has priority over optional harness sophistication. Offline replay and tuning support that attempt but do not block it. Decision-model fallback is evidence-triggered by a named ambiguous route from live or replay data. Production integration waits for explicit human selection regardless of compilation success.

## Stop conditions

Stop a live attempt on structural success pending semantic review, repeated diagnostic fingerprint, exhausted retry or response budget, semantic drift, or endpoint unavailability. Stop a lane on an architectural contradiction, missing mathematical premise, secret exposure risk, unexpected concurrent file overlap, or a requirement to broaden the theorem or model beyond the ticket. Escalation means a precise human/proof-design decision or a new bounded ticket, never silent scope expansion.
