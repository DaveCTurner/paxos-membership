# Proof campaign method

## Outcome

A reviewed Lean development that models the actual message transitions, proves
preservation of the existing history invariants, and connects local acceptor
traces to global history while retaining all current safety proofs and the
delayed-ballot regression.

## Durable evidence

Process, mathematical plans, selected proofs, and validation results belong in
Git. `.tmp/` is disposable runtime scratch only: generated candidates, compiler
output, and extracted transcripts. No methodology, fixed task definition,
selected theorem statement, or continuation knowledge may exist only there.
Runtime decision records are transient evidence; durable conclusions and
validation summaries are promoted into Git. Private reasoning is never copied
into durable reports.

## Method

1. Plan the proof work as a dependency-ordered milestone ladder: source-referenced
   transition and invariant inventories, the first fixed theorem and premises,
   and semantic-review criteria before any attempt. This is mathematical
   planning, not permission to weaken the problem.
2. Run one fixed theorem at a time. Never alter the fixed statement to make an
   attempt pass. Preserve the complete request/response/compiler chain and
   return the evidence for review.
3. Classify every unsuccessful attempt as a proof-design problem, a missing
   capability, an infrastructure state, semantic drift, or an exhausted budget.
   Create the smallest follow-up that addresses the evidenced blocker. Do not
   hide a negative result behind a successful operational ticket.
4. Treat compilation, structural cleanliness, semantic fidelity, and historical
   fact as different states. A compiling candidate remains
   `compiled_pending_semantic_review` until its exact theorem, premises, and
   mathematical argument are reviewed. Forbidden placeholders, new axioms,
   `sorryAx`, changed statements, and added premises are rejection evidence,
   never successful proofs.
5. Integrate one selected candidate at a time. Integration must preserve
   existing safety proofs and the delayed-ballot regression, pass the complete
   Lake build and axiom audit, and update the mathematical account of what is
   proved and what remains missing.
6. Repeat with the next dependency-ordered milestone. Merely running an
   experiment is not completion of a mathematical milestone.

## Completion record

- Milestone 1 (`607218e14b9d`): `Reachability.lean`, imported by
  `PaxosMembership.lean`, audited in `Audit.lean`; axiom audit
  `[propext, Quot.sound]`, no `sorryAx`; full Lake build green.
- Milestone 2: `Reachability.emptyHistory_inv` and `Reachability.step_frames`
  in `lean/UPaxos/GlobalFrame.lean` (`Step` carries the static-field alignment
  conjunct); framing audit `[propext, Classical.choice, Quot.sound]`.
- Milestones 3-5: `freePromise_inv`, `boundPromise_inv`, `proposal_inv`,
  `acceptance_inv` in `lean/UPaxos/PromiseTransitions.lean`;
  `multiPromise_inv` (corrected `i ≤ known` epoch guard) in
  `lean/UPaxos/PipelineTransitions.lean`, axiom-free. The bound-promise theorem
  makes its global value and maximum-report guards explicit; the proposal
  theorem requires ballot freshness, a phase-I promise quorum, and
  greatest-report value selection; the acceptance theorem requires an
  already-proposed ballot and promises only at or below it.
- Milestones 6-7: `choice_inv`; Paxos-level guarded reachability
  (`GStep`/`Reachable`/`reachable_inv`/`reachable_agreement`) in
  `lean/UPaxos/ReachableHistory.lean`; pipeline-level transitions
  (`p*` lemmas) and `PGStep`/`PReachable`/`preachable_inv`/`preachable_agreement`
  in `lean/UPaxos/PipelineTransitions.lean`. Pipeline guards are stated against
  `Pipeline.expanded` promises, which is what makes suffix promises usable as
  phase-I quorum replies; the pipeline induction carries `EraMono` as a static
  protocol premise.
- Milestone 8: single-acceptor projection and multi-acceptor overlay in
  `lean/UPaxos/AcceptorTrace.lean`; trace merge and composed execution in
  `lean/UPaxos/TraceMerge.lean` and `lean/UPaxos/GlobalExecution.lean`.
  `merged_agreement` is the end-to-end theorem: the composed multi-acceptor
  execution agrees, with local premises discharged and 2a provenance entering
  as schedule ordering.
