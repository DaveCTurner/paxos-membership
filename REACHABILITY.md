# Reachability proof plan

## Scope and current boundary

The committed Lean development proves safety for explicitly constrained message
histories and proves the local invariants of guarded acceptor executions. It
does not yet construct those global histories from message transitions. This
plan closes that reachability gap without adding liveness, a full TLA+
refinement, weighted-majority results, learning, or other protocol extensions.

The source of truth for the existing proof is the committed `lean/UPaxos/`
modules. Turner's transition arguments are in `isabelle/Invariants.thy`, with
history and topology definitions in `isabelle/Paxos.thy`,
`isabelle/Synod.thy`, `isabelle/Topology.thy`, and `isabelle/PropNo.thy`.
Lamport's message steps are in `tla/paxos-made-simple/Paxos.tla`.

## Current safety results

| Module | Exact result |
| --- | --- |
| `lean/UPaxos/Synod.lean:65-112` | `lemma6` excludes an intermediate vote below a bound report; `lemma7` proves value agreement for a chosen earlier ballot and a later proposal by well-founded induction; `theorem8` proves agreement of any two chosen ballots. |
| `lean/UPaxos/Topology.lean:23-35` | `overlap` derives intersection of a later proposal's phase-I quorum and the instance's phase-II quorum from ballot-era monotonicity and the same-era or adjacent-era bounds. |
| `lean/UPaxos/Paxos.lean:66-90` | `proposal_choice_overlap` establishes `CoreInv`'s quorum condition; `atSlot_inv` reduces each slot to `Synod.Inv`; `agreement` proves per-instance agreement. |
| `lean/UPaxos/Pipeline.lean:32-57` | `promise_epoch` derives the promise-era bound; `core_inv` lifts `Pipeline.Inv` to `Paxos.Inv`; `agreement` proves expanded-history agreement; `suffix_unbounded` proves that one suffix promise applies at every later slot. |
| `lean/UPaxos/QuorumChoice.lean:58-99` | `synod_inv` translates vote-carrying invariants to Synod; `Votes.agreement` proves equality of the values named by two vote quorums. |
| `lean/UPaxos/Reconfiguration.lean:25-65` | `Reconfiguration.agreement` proves vote-quorum agreement under the explicit `ChoiceTopology` epoch condition. |
| `lean/UPaxos/Acceptor.lean:60-189` | `current_safe`, `higher_accept_rejects_lower`, `vote_preserves_report`, and `trace_sound` prove the guarded acceptor's report, floor, and delayed-ballot behaviour. `delayed_ballot_regression` checks accept `100:b`, reject delayed `1:a`, then prepare `101` and report `100:b`. |
| `lean/UPaxos/Ballot.lean:20-62` | `ballotOrder` proves the era/round order laws; `era_mono` and `next_ballot` prove era monotonicity and later-ballot existence. |
| `lean/UPaxos/AppendOnly.lean:12-33` | `preservesPrefix` and `prefix_stable_under_extension` prove the common-prefix fact for append-only epoch/configuration sequences. |

These are conditional history theorems. In particular, no current theorem starts
with a distributed transition system and derives `Paxos.Inv`,
`Pipeline.Inv`, `Votes.Inv`, or `Reconfiguration.ChoiceTopology`.

## Baseline validation

Run from `lean/` with the pinned Lean 4.33.1 toolchain:

```sh
lake build
lake env lean Audit.lean
```

`lake build` checks every production theorem, including
`Acceptor.delayed_ballot_regression`. `Audit.lean` prints the axiom dependencies
of the main safety results and the delayed-ballot regression. The audited
baseline has no `sorryAx`: `Synod.theorem8`, `Votes.agreement`,
`Pipeline.suffix_unbounded`, `ballotOrder`, and `next_ballot` are axiom-free;
the other listed proofs use only `propext` and/or `Quot.sound`.

Validation performed for this plan on 2026-12-18:

- `lake build`: succeeded, 478 jobs.
- `lake env lean Audit.lean`: succeeded; no `sorryAx` appeared.
- A scratch import of `PaxosMembership` restating and applying
  `Acceptor.delayed_ballot_regression`: compiled successfully.

## Turner transition inventory

Turner's empty history is `isabelle/Invariants.thy:33-76`. It assumes a nonempty
initial epoch and quorum sequence, makes all six message predicates false, and
chooses the default value when no proposal is chosen.

| Transition | Source | Message step and preservation obligation |
| --- | --- | --- |
| Multi-promise | `isabelle/Invariants.thy:141-184`, wrapper `:883-893` | Add `multi_promised i0 a0 p0`. The acceptor has no acceptance at any `j >= i0`; the new promise's topology version is at most the epoch of `instance_with_epoch i0`. Existing free, bound, proposal, acceptance, and choice facts are preserved. |
| Free promise | `isabelle/Invariants.thy:188-224`, wrapper `:895-905` | Add `promised_free i0 a0 p0`. The acceptor has no acceptance at `i0`; the topology bound holds. Existing multi-promise and bound-promise facts are preserved. |
| Bound promise | `isabelle/Invariants.thy:226-300`, wrapper `:907-918` | Add `promised_prev i0 a0 p0 p'0`, where `p'0` is accepted, is the greatest accepted ballot at that acceptor/slot, is below `p0`, and satisfies the topology bound. This establishes the bound report and its gap. |
| Proposal | `isabelle/Invariants.thy:311-344` and `:448-488`, wrapper `:920-932` | Add a previously unproposed ballot after a phase-I quorum of promises. If no quorum reply is bound, choose a free value; otherwise choose the value of the greatest forced ballot. The proposal and one-value-per-ballot facts must be established. |
| Acceptance | `isabelle/Invariants.thy:347-380`, wrapper `:934-945` | Add `accepted i0 a0 p0` only for an already proposed ballot and only when every promise known to that acceptor is at or below `p0`. This preserves free/bound promise exclusions and acceptance provenance. |
| Choice | `isabelle/Invariants.thy:525-881`, wrapper `:947-958` | Add `chosen i0 p0` after a phase-II quorum accepted `p0`, with `epoch i0 <= Suc (prop_topology_version p0)` and `i0 < i_max`. The proof also updates the chosen-value prefix and preserves append-only epoch/quorum sequences. |

The corresponding Lamport steps are `Phase1a` and `Phase1b`
(`tla/paxos-made-simple/Paxos.tla:49-73`), `Phase2a` (`:75-95`), and `Phase2b`
(`:97-110`). Lamport defines choice by a quorum of `2b` votes (`:117-134`); the
Lean choice transition must therefore supply a quorum certificate rather than
treat a single success message as sufficient.

## Lean premise-to-transition map

The table lists every history premise used by the current safety layer. Static
parameters are distinguished from facts that message transitions must prove.

| Lean premise | Source | Obligation that must establish it |
| --- | --- | --- |
| `Synod.Order` / `Paxos.CoreInv.order` | `lean/UPaxos/Synod.lean:36-40`; `lean/UPaxos/Paxos.lean:33-36` | Fix a well-founded strict total ballot order and frame it in every transition. This is a protocol parameter, not a message-history fact. |
| `Paxos.CoreInv.ballotEraMono` | `lean/UPaxos/Paxos.lean:37` | Frame the ballot/epoch functions and require later ballots to have nondecreasing eras. This corresponds to `prop_topology_version_mono` in `isabelle/Paxos.thy:5-10`. |
| `CoreInv.free` | `lean/UPaxos/Paxos.lean:38` | Free-promise addition establishes `SafeReport ... none`; every later acceptance must be at or above that promise ballot. Multi-promises enter through `Pipeline.expanded`. |
| `CoreInv.previous` | `lean/UPaxos/Paxos.lean:39-41` | Bound-promise addition establishes the accepted greatest vote, `c < b`, and the no-intermediate-vote gap; acceptance steps preserve the gap. |
| `CoreInv.proposal` | `lean/UPaxos/Paxos.lean:42-48` | Proposal addition supplies the phase-I quorum, a free or bound promise from every member, and a greatest bound-report witness whose value is the proposal value. |
| `CoreInv.acceptance` | `lean/UPaxos/Paxos.lean:49` | Acceptance addition requires `proposed i b`; proposal steps must have established it. |
| `CoreInv.choiceEpoch` | `lean/UPaxos/Paxos.lean:50` | Choice addition supplies Turner's `epoch i <= ballotEra b + 1` side condition. |
| `CoreInv.choice` | `lean/UPaxos/Paxos.lean:51-52` | Choice addition supplies a phase-II quorum whose members accepted the chosen ballot. |
| `CoreInv.nonemptyI` / `nonemptyII` | `lean/UPaxos/Paxos.lean:53-54` | Carry nonempty read/write quorums in the topology parameter; all transitions frame that parameter. |
| `Paxos.Inv.promisedTopology` | `lean/UPaxos/Paxos.lean:59-63` | Each multi-, free-, or bound-promise step supplies `ballotEra b <= slotEra i`. |
| `Pipeline.Inv.core` | `lean/UPaxos/Pipeline.lean:18` | The union of all `CoreInv` obligations above, applied to `Pipeline.expanded`; suffix promises must be included in the free-promise reasoning. |
| `Pipeline.Inv.eras` | `lean/UPaxos/Pipeline.lean:19` | Instance epochs are monotone; choice-driven sequence extension must preserve this. |
| `Pipeline.Inv.suffix` | `lean/UPaxos/Pipeline.lean:21-23` | A multi-promise at `j` supplies the suffix-era bound and forbids lower acceptances at every later instance. |
| `Pipeline.Inv.free` / `bound` | `lean/UPaxos/Pipeline.lean:24-27` | Free- and bound-promise steps supply their era bounds relative to `min i known`. |
| `Votes.Inv.quorum` | `lean/UPaxos/QuorumChoice.lean:44` | Derived from the same promise-era and choice-epoch obligations as `Synod.S1`; no separate transition fact is needed once those hold. |
| `Votes.Inv.free` / `bound` / `proposal` | `lean/UPaxos/QuorumChoice.lean:45-54` | Same promise and proposal obligations as `CoreInv.free`, `previous`, and `proposal`, with vote witnesses carried explicitly. |
| `Votes.Inv.proposed` | `lean/UPaxos/QuorumChoice.lean:55` | Every `2b` vote comes from a `2a` proposal in the same ballot. |
| `Votes.Inv.voteValue` | `lean/UPaxos/QuorumChoice.lean:56` | Proposal creation fixes one value per ballot; acceptance emits exactly that value. This is the Lean counterpart of Lamport's `2a` uniqueness and `MsgInv`. |
| `Reconfiguration.ChoiceTopology` | `lean/UPaxos/Reconfiguration.lean:18-22` | Same epoch side condition as `CoreInv.choiceEpoch`, stated for quorum-defined choice. |
| `Acceptor.Sound` | `lean/UPaxos/Acceptor.lean:51-57` | Already proved from `Acceptor.Trace` by `trace_sound`; the remaining task is to connect these local reports and votes to the corresponding global predicates. |

## Separate acceptor-trace connection

`Acceptor.Trace` (`lean/UPaxos/Acceptor.lean:27-36`) describes one acceptor's
`maxBal`, last vote, and emitted `free`, `bound`, and `voted` predicates.
`trace_sound` proves that each emitted report is safe. It does not mention
instances, ballots shared with other acceptors, leaders, quorums, proposals,
choices, epoch functions, or a global message set.

Consequently, local trace soundness is not global reachability. A separate
connection theorem must construct or justify a global history in which:

1. each local `free b` becomes the appropriate global free or suffix promise;
2. each local `bound b c v` becomes a global bound promise reporting the same
   accepted ballot and value;
3. each local `voted b v` becomes a global acceptance carrying the proposal
   value;
4. events from different acceptor traces are interleaved without changing the
   local report facts; and
5. quorum, proposal, choice, and epoch facts are supplied by the global message
   steps, not inferred from a single acceptor.

The selected first milestone below proves only the report-to-history part of
item 1 and 2 for one fixed acceptor and slot. It deliberately does not claim
items 3-5.

## Dependency-ordered milestones

1. **Local report projection.** Map one acceptor history into the existing
   `Paxos` free/bound/acceptance predicates and prove the exact `CoreInv.free`
   and `CoreInv.previous` clauses from `Acceptor.trace_sound`.
2. **Global event frame and empty history.** Define the global one-step event
   relation and history updates, prove untouched fields are framed, and prove
   the empty-history invariant from explicit static protocol parameters.
3. **Promise transitions.** Prove multi-promise, free-promise, and bound-promise
   updates preserve the report clauses and establish all promise-era and suffix
   obligations.
4. **Proposal transition.** Prove quorum collection, greatest forced-value
   selection, one proposal value per ballot, and preservation of existing
   history fields.
5. **Acceptance transition.** Prove guarded acceptance preserves free/bound
   reports and establishes acceptance provenance and vote-value provenance.
6. **Choice transition.** Prove quorum choice, the choice-epoch bound, and the
   append-only epoch/configuration update facts.
7. **Reachable-history induction.** Apply the event preservation lemmas by
   induction to obtain `Paxos.Inv` and `Pipeline.Inv` for every reachable global
   history, then derive the existing agreement results without adding history
   premises at the top level.
8. **Acceptor-trace composition.** Lift the selected projection to collections
   of local traces, align local events with global message events, and prove
   that the resulting global histories satisfy the transition relation and the
   invariants from milestone 7.

## Selected first milestone

**Status: proved and integrated.** The human-selected candidate from live run
`607218e14b9d` is in `lean/UPaxos/Reachability.lean`, imported by
`lean/PaxosMembership.lean`, and included in `lean/Audit.lean`. It proves the two
report clauses for the partial single-acceptor view. It does not prove global
transition reachability or compose acceptor traces into a distributed history;
those remain the later milestones below.

### Why this slice

The local acceptor induction already exists, while no global transition system
exists. Inventing the complete distributed state model before proving the
local-to-global report interface would make the first attempt unnecessarily
broad. The selected theorem is the smallest non-vacuous vertical slice: it uses
the existing concrete transition semantics in `Acceptor.Trace`, reuses
`trace_sound`, and proves the exact two global report clauses that a promise
transition must preserve. It also makes the missing proposal, value, choice,
and epoch obligations visible instead of assuming them.

### Fixed definitions and statement

The candidate must use these definitions and this theorem statement exactly.
The proof body is not prescribed.

```lean
import UPaxos.Paxos
import UPaxos.Acceptor

namespace Reachability

variable {A V : Type}

/-- One fixed acceptor and slot viewed as a partial Paxos history.  Proposal,
choice, and value facts are intentionally not asserted by this view. -/
def acceptorView (T : Topology A) (i : Nat) (a : A)
    (h : History V) (v0 : V) : Paxos A Nat V where
  lt := Nat.lt
  topology := T
  epochs := ⟨id, fun _ => i⟩
  promisedFree := fun _ x b => x = a ∧ h.free b
  promisedPrev := fun _ x b c => x = a ∧ ∃ v, h.bound b c v
  proposed := fun _ _ => False
  accepted := fun _ x b => x = a ∧ ∃ v, h.voted b v
  chosen := fun _ _ => False
  value := fun _ _ => v0

/-- The report clauses of `CoreInv`, for the partial single-acceptor view. -/
theorem acceptorView_reports {s : Acceptor V} {h : History V}
    (trace : Acceptor.Trace s h) (T : Topology A) (i : Nat) (a : A) (v0 : V) :
    let P := acceptorView T i a h v0
    (∀ j x b c, P.promisedFree j x b → c < b → ¬ P.accepted j x c) ∧
    (∀ j x b c, P.promisedPrev j x b c →
      c < b ∧ P.accepted j x c ∧
      ∀ d, c < d → d < b → ¬ P.accepted j x d)
```

Required context is only the two imports above and the `Reachability`
namespace. The proof is expected to obtain `Acceptor.trace_sound trace` and use
its `free` and `bound` fields. No new axioms, history premises, or changes to
existing propositions are permitted.

### Semantic-review checklist

- The definitions of `acceptorView` and the theorem signature are unchanged.
- The view is explicitly one acceptor and one slot; it is not presented as a
  complete distributed history or as reachability.
- `promisedFree` and `promisedPrev` mention only the fixed acceptor.
- `accepted` is exactly the existence of a local vote, with no invented value
  equality or proposal fact.
- The free clause uses the `none` report from `Acceptor.Sound.free`.
- The previous clause uses the `some (c, v)` report from
  `Acceptor.Sound.bound`, including both `c < b` and the intermediate-vote gap.
- `v0` is only the arbitrary total value required by `Paxos`; it is not used to
  establish a vote, report, proposal, choice, or value-agreement claim.
- No `sorry`, `admit`, `native_decide`, new axiom, or added premise appears.
- The candidate compiles with `lake env lean`, and an axiom audit contains no
  `sorryAx`.

### Integration criteria

1. A human selects the candidate after semantic review; compilation alone is
   insufficient.
2. The selected source is placed in a new `lean/UPaxos/Reachability.lean` module
   and imported by `lean/PaxosMembership.lean`; no existing theorem is rewritten
   or weakened.
3. `lake build`, `lake env lean Audit.lean`, and the delayed-ballot regression
   all pass.
4. The new theorem is added to the axiom audit and contains no `sorryAx`.
5. This document is updated to distinguish the proved report projection from
   the still-missing global transition and trace-composition results.

The fixed harness task for this milestone is
`proof-tasks/reachability-001.json`. It contains no endpoint, credential, or
secret material.
