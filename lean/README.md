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
It does not claim a full temporal liveness proof, a complete transition-system
refinement of the TLA+ specification, or a port of every administrative lemma
in Isabelle’s `Invariants.thy` and `Weight.thy`.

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
`Votes.agreement`, `Pipeline.suffix_unbounded`, `ballotOrder`, and
`next_ballot` use no axioms. The other arithmetic proofs use only Lean’s
standard `propext` and `Quot.sound`. There are no `sorry` placeholders or
`native_decide` proofs.

The comparison report is `PROOF-SESSION.md`. Rejected model drafts, repair sources, and build logs are kept outside the library in `.tmp/proof-attempts/`.
