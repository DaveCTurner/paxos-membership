# UPaxos in Lean

This is a Lean 4 proof development for David Turner’s *Unbounded Pipelining in
Dynamically Reconfigurable Paxos Clusters*. It follows the Isabelle source in
`isabelle/` and checks the acceptor rule against Lamport’s TLA+ proof in
`tla/paxos-made-simple/`.

The proof separates the source argument into its actual layers:

- `UPaxos/Synod.lean` proves agreement by well-founded ballot induction from
  Turner’s six message-history invariants. The greatest bound-report witness is
  local to one proposal, so no global finite-proposal premise is needed.
- `UPaxos/Topology.lean` proves the same-era/adjacent-era quorum reduction. It
  uses the three required read/write overlaps and no phase-I/phase-I overlap.
- `UPaxos/Paxos.lean` reduces each instance to Synod and proves per-instance
  agreement. Its `CoreInv` omits the promise-era bound that `Pipeline` derives.
- `UPaxos/Pipeline.lean` proves that a suffix promise at `j` applies at every
  later instance and derives the proposal-era bound from the promise rules.
- `UPaxos/QuorumChoice.lean` carries values in votes and uses Lamport’s
  quorum-of-votes definition of choice. Its agreement theorem concludes that
  the two voted values are equal, using Turner’s induction and the one-value-
  per-ballot proposal rule. `UPaxos/Reconfiguration.lean` states the epoch
  condition for recognising a vote quorum as a phase-II choice.
- `UPaxos/Acceptor.lean` proves Lamport’s local register and report invariants
  by induction on acceptor traces. Phase 1 requires a strictly higher ballot.
  Phase 2 permits an equal or higher ballot and updates both `maxBal` and the
  highest vote. The concrete theorem checks `100:b`, delayed `1:a`, and prepare
  `101`, which promises and reports `100:b`.
- `UPaxos/Ballot.lean` supplies the era/round lexicographic ballot order and a
  larger-ballot existence theorem. `UPaxos/AppendOnly.lean` proves that two
  extensions of a known prefix agree on everything that prefix knows.

The development proves the safety reduction and the local acceptor invariants.
On top of those, the reachability layer (below) constructs global histories from
guarded message transitions and proves per-instance agreement end to end for
the composed multi-acceptor execution. It does not claim a full temporal
liveness proof or a complete transition-system refinement of the TLA+
specification.

## Reachability layer

The layer that closes the gap between conditional history theorems and
executions, in dependency order:

- `UPaxos/GlobalFrame.lean` fixes the static protocol, the empty history
  (`emptyHistory_inv`), the six `Event` kinds, and the `Step`/`MessageFrame`
  shapes (`step_frames`).
- `UPaxos/PromiseTransitions.lean` proves that each of the five guarded core
  events preserves `Paxos.Inv` under alignment with the fixed protocol
  (`freePromise_inv`, `boundPromise_inv`, `proposal_inv`, `acceptance_inv`,
  `choice_inv`).
- `UPaxos/ReachableHistory.lean` defines `GStep` (one guarded global event,
  carrying exactly the transition guards) and `Reachable` (the empty history
  closed under `GStep`), and proves `reachable_inv` and per-instance
  `reachable_agreement` with no history premises at the top level.
- `UPaxos/PipelineTransitions.lean` lifts the same transitions to the
  pipeline: one private generic lift (`coreStep_inv` over the
  `coreStep_expanded` bridge) replaces per-event boilerplate, `PGStep` /
  `PReachable` mirror the global relations, `preachable_inv` and
  `preachable_agreement` hold under monotone instance epochs (`EraMono`), and
  `PFused` / `fused_inv` / `fused_reachable` model the fused envelope: a
  finite slab of guarded steps whose head guard is the entry assertion, whose
  body preserves the invariant per slot, and whose finite count gives the
  tail — accept the first, accept them all, by induction over the slab.
- `UPaxos/AcceptorTrace.lean` connects one real acceptor: `project` /
  `projectAt` project a guarded acceptor trace into the global predicates
  (single-instance projection; the all-slots projection is false by design),
  `overlay` merges acceptors with `overlay_inv`, the local-step alignment
  lemmas (`promise_alignment`, `bound_promise_alignment`, `accept_alignment`)
  prove each local step IS a global `GStep`, and `guarded_reachable` composes
  a whole `GuardedTrace` into `Reachable`. Proposal 2a provenance stays an
  explicit premise: it is supplied by the execution layer.
- `UPaxos/GlobalExecution.lean` defines `Exec`: any finite schedule of
  guarded event steps — existential over schedules, no fairness, no fixed
  scheduler; each acceptance is admissible only after an earlier proposal
  established its ballot. `exec_from_reachable` extends any reachable
  history, `exec_reachable` runs a schedule from the empty history, and
  `exec_agreement` concludes per-instance value agreement.
- `UPaxos/TraceMerge.lean` is the final join: `TraceSegment` mirrors a guarded
  acceptor trace with its global event list attached, `trace_exec` /
  `two_trace_exec` / `merged_exec` interleave acceptor segments with leader
  events into one `Exec`, `merged_exec_leader` appends the leader tail (whose
  proposal quorum guard needs the merged promises — this is where 2a
  provenance enters, as schedule ordering), and `merged_agreement` is the
  end-to-end theorem: the composed multi-acceptor execution agrees, with the
  local premises discharged.

Executable witnesses for each stage are in `../proof-runs/`:
`reachability-003c` (pipeline multi-promise), `reachability-006` (global
reachability), `reachability-007` (pipeline reachability), `reachability-008`
(existential schedule: two promises, proposal, two acceptances),
`reachability-009` (full merge: two acceptor traces, leader proposal,
acceptances, choice — `Reachable`, `chosen`, agreement applied).

`REACHABILITY.md` at the repository root records the original milestone plan
and the completion status of this layer.

## Build and audit

With [elan](https://github.com/leanprover/elan) installed:

```bash
cd lean
lake build
lake env lean Audit.lean
```

The toolchain is Lean 4.33.1. `lakefile.toml` pins Mathlib 4.33.1 for proof
tooling. Build products and downloaded dependencies live under `lean/.lake/`.

`Audit.lean` prints the axioms of the main theorems. `Synod.theorem8`,
`Votes.agreement`, `Pipeline.suffix_unbounded`, `ballotOrder`,
`next_ballot`, and the axiom-free reachability results
(`Reachability.emptyHistory_inv`, `multiPromise_inv`, `pempty_inv`,
`AcceptorTrace.overlay_*`, `AcceptorTrace.project_inv`) use no axioms. The
other arithmetic proofs use only Lean's standard `propext` and `Quot.sound`;
the reachability and trace-merge theorems additionally use `Classical.choice`.
There are no `sorry` placeholders or `native_decide` proofs.

The comparison report is `PROOF-SESSION.md`. Rejected model drafts, repair sources, and build logs are kept outside the library in `.tmp/proof-attempts/`.
