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

**Status: proved and integrated.** The candidate from live run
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

## Selected second milestone

**Status: proved and integrated.** `Reachability.emptyHistory_inv` and `Reachability.step_frames` are in `lean/UPaxos/GlobalFrame.lean`, imported by `lean/PaxosMembership.lean`, and audited in `lean/Audit.lean`. The empty-history theorem is axiom-free; framing uses `[propext, Classical.choice, Quot.sound]` from the existing classical value update. No `sorryAx` is present.

### Source boundary

This milestone uses the committed Lean types in `lean/UPaxos/Paxos.lean:4-13`,
`lean/UPaxos/Synod.lean:36-40`, and `lean/UPaxos/Topology.lean:4-18`. The
corresponding Turner sources are:

- `isabelle/PropNo.thy:5-16`: strict ballot order, well-foundedness,
  transitivity, totality, and derived irreflexivity;
- `isabelle/Topology.thy:5-26,40-48`: static epoch/quorum sequences,
  phase-I/phase-II quorums, and their nonemptiness;
- `isabelle/Paxos.thy:5-10,64-90`: ballot-era monotonicity and the promise and
  choice epoch bounds;
- `isabelle/Invariants.thy:33-76`: the empty-history construction;
- `isabelle/Invariants.thy:883-958`: the exact single-fact additions underlying
  the six global updates.

Turner's empty-history proof assumes a nonempty initial epoch and a quorum
sequence covering that epoch (`Invariants.thy:36-37`). The Lean `Topology`
instead takes total epoch-indexed quorum functions and nonemptiness as explicit
parameters. Therefore this milestone does **not** invent sequence lengths or
infer topology from an empty history: `StaticProtocol` carries the topology,
both quorum-nonemptiness clauses, total epoch functions, ballot-era monotonicity,
and the ballot order. Its `default : V` supplies the total `Paxos.value`
function when no proposal exists; it makes no value-agreement claim.

### Exact global frame

`BallotOrder` records exactly the four laws used by `CoreInv.order`.
`StaticProtocol` records the order, topology, epoch functions, era monotonicity,
phase-I/phase-II nonemptiness, and default value. `emptyHistory` sets every
message predicate present in `Paxos` to `False` and every proposal value to
`default`. It does not establish `Pipeline.Inv`; instance-era monotonicity and
suffix-promise obligations remain later work.

`Event` has six payloads: multi-promise `(i,a,b)`, free promise `(i,a,b)`,
bound promise `(i,a,b,c)`, proposal `(i,b,v)`, acceptance `(i,a,b)`, and choice
`(i,b)`. `update S P e` copies the static fields from `S` and otherwise follows
Turner's single-fact additions:

| Event | Written fields and exact addition |
| --- | --- |
| `multiPromise i a b` | None of the six fields in `Paxos`. This is intentional: `Paxos` has no `multi_promised` field. The suffix-promise representation belongs to milestone 3. |
| `freePromise i a b` | `promisedFree j x c` becomes `P.promisedFree j x c ∨ (j = i ∧ x = a ∧ c = b)`. |
| `boundPromise i a b c` | `promisedPrev j x d k` becomes `P.promisedPrev j x d k ∨ (j = i ∧ x = a ∧ d = b ∧ k = c)`. |
| `proposal i b v` | `proposed j c` becomes `P.proposed j c ∨ (j = i ∧ c = b)`; `value j c` becomes `v` exactly at `(i,b)` and is unchanged elsewhere. |
| `acceptance i a b` | `accepted j x c` becomes `P.accepted j x c ∨ (j = i ∧ x = a ∧ c = b)`. |
| `choice i b` | `chosen j c` becomes `P.chosen j c ∨ (j = i ∧ c = b)`. Epoch/quorum-sequence extension is deferred to milestone 6. |

`Step S P Q` requires `P` to use `S`'s static order, topology, and epoch functions, then is exactly `∃ e, Q = update S P e`. The static-alignment conjunct is necessary because `update` installs `S`'s static fields; without it, `StaticFrame P Q` would be false for arbitrary `P`. It is the **raw global event relation**, not yet the guarded protocol relation: no quorum, no-acceptance, freshness, acceptance-guard, choice-epoch, or maximum-bound-report premise is asserted. Those guards and preservation proofs are milestones 3-6. In
particular, multi-promise is a typed event but currently has no history effect;
it must not be cited as a suffix-promise proof.

`StaticFrame P Q` states equality of `lt`, `topology`, and `epochs`.
`MessageFrame e P Q` states equality of exactly the fields not written by `e`.
The proposal writes `proposed` and `value`, so both are excluded from its frame;
every other event excludes only its own message predicate. The framing theorem
returns the event witness as well as both frame predicates, so review does not
have to trust an existential whose event has been discarded.

### Fixed definitions and statements

The following source and statements are fixed. Only proof bodies may vary.
Helper lemmas are allowed only if these declarations remain unchanged.

```lean
import UPaxos.Paxos

namespace Reachability

variable {A B V : Type}

/-- The strict ballot-order laws required by `Paxos.CoreInv.order`. -/
structure BallotOrder (B : Type) where
  lt : B → B → Prop
  wf : WellFounded lt
  trans : ∀ a b c, lt a b → lt b c → lt a c
  irrefl : ∀ a, ¬ lt a a
  total : ∀ a b, lt a b ∨ a = b ∨ lt b a

/-- Static protocol parameters. The order and quorum clauses are parameters,
not consequences of an empty message history. -/
structure StaticProtocol (A B V : Type) where
  order : BallotOrder B
  topology : Topology A
  epochs : Topology.Epochs B
  ballotEraMono : ∀ b c, order.lt c b → epochs.ballot c ≤ epochs.ballot b
  nonemptyI : ∀ e q, topology.QI e q → ∃ a, q a
  nonemptyII : ∀ e q, topology.QII e q → ∃ a, q a
  default : V

/-- The empty global history, with a total default-valued proposal function. -/
def emptyHistory (S : StaticProtocol A B V) : Paxos A B V where
  lt := S.order.lt
  topology := S.topology
  epochs := S.epochs
  promisedFree := fun _ _ _ => False
  promisedPrev := fun _ _ _ _ => False
  proposed := fun _ _ => False
  accepted := fun _ _ _ => False
  chosen := fun _ _ => False
  value := fun _ _ => S.default

/-- Global event payloads. Guards and preservation are later obligations. -/
inductive Event (A B V : Type) where
  | multiPromise (i : Nat) (a : A) (b : B)
  | freePromise (i : Nat) (a : A) (b : B)
  | boundPromise (i : Nat) (a : A) (b c : B)
  | proposal (i : Nat) (b : B) (v : V)
  | acceptance (i : Nat) (a : A) (b : B)
  | choice (i : Nat) (b : B)

/-- The raw global history update for one event payload. -/
noncomputable def update (S : StaticProtocol A B V) (P : Paxos A B V)
    (e : Event A B V) : Paxos A B V where
  lt := S.order.lt
  topology := S.topology
  epochs := S.epochs
  promisedFree := match e with
    | .freePromise i a b => fun j x c =>
        P.promisedFree j x c ∨ (j = i ∧ x = a ∧ c = b)
    | _ => P.promisedFree
  promisedPrev := match e with
    | .boundPromise i a b c => fun j x d k =>
        P.promisedPrev j x d k ∨ (j = i ∧ x = a ∧ d = b ∧ k = c)
    | _ => P.promisedPrev
  proposed := match e with
    | .proposal i b _ => fun j c => P.proposed j c ∨ (j = i ∧ c = b)
    | _ => P.proposed
  accepted := match e with
    | .acceptance i a b => fun j x c =>
        P.accepted j x c ∨ (j = i ∧ x = a ∧ c = b)
    | _ => P.accepted
  chosen := match e with
    | .choice i b => fun j c => P.chosen j c ∨ (j = i ∧ c = b)
    | _ => P.chosen
  value := match e with
    | .proposal i b v => fun j c =>
        @ite V (j = i ∧ c = b) (Classical.propDecidable _) v (P.value j c)
    | _ => P.value

/-- The raw one-step global relation. The source history must already use the
fixed protocol's static fields; message-level guards remain later obligations. -/
def Step (S : StaticProtocol A B V) (P Q : Paxos A B V) : Prop :=
  P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs ∧
    ∃ e, Q = update S P e

/-- The static order, topology, and epoch functions are framed. -/
def StaticFrame (P Q : Paxos A B V) : Prop :=
  P.lt = Q.lt ∧ P.topology = Q.topology ∧ P.epochs = Q.epochs

/-- Exactly the message fields not written by the event are framed. -/
def MessageFrame (e : Event A B V) (P Q : Paxos A B V) : Prop :=
  match e with
  | .multiPromise _ _ _ =>
      Q.promisedFree = P.promisedFree ∧ Q.promisedPrev = P.promisedPrev ∧
      Q.proposed = P.proposed ∧ Q.accepted = P.accepted ∧
      Q.chosen = P.chosen ∧ Q.value = P.value
  | .freePromise _ _ _ =>
      Q.promisedPrev = P.promisedPrev ∧ Q.proposed = P.proposed ∧
      Q.accepted = P.accepted ∧ Q.chosen = P.chosen ∧ Q.value = P.value
  | .boundPromise _ _ _ _ =>
      Q.promisedFree = P.promisedFree ∧ Q.proposed = P.proposed ∧
      Q.accepted = P.accepted ∧ Q.chosen = P.chosen ∧ Q.value = P.value
  | .proposal _ _ _ =>
      Q.promisedFree = P.promisedFree ∧ Q.promisedPrev = P.promisedPrev ∧
      Q.accepted = P.accepted ∧ Q.chosen = P.chosen
  | .acceptance _ _ _ =>
      Q.promisedFree = P.promisedFree ∧ Q.promisedPrev = P.promisedPrev ∧
      Q.proposed = P.proposed ∧ Q.chosen = P.chosen ∧ Q.value = P.value
  | .choice _ _ =>
      Q.promisedFree = P.promisedFree ∧ Q.promisedPrev = P.promisedPrev ∧
      Q.proposed = P.proposed ∧ Q.accepted = P.accepted ∧ Q.value = P.value

/-- Every raw step preserves the static frame and all untouched message fields. -/
theorem step_frames {S : StaticProtocol A B V} {P Q : Paxos A B V}
    (h : Step S P Q) : ∃ e, Q = update S P e ∧ StaticFrame P Q ∧ MessageFrame e P Q

/-- The empty global history satisfies the existing Paxos invariant. -/
theorem emptyHistory_inv (S : StaticProtocol A B V) :
    (emptyHistory (A := A) (B := B) (V := V) S).Inv
```

The intended theorem for automated fidelity is `Reachability.emptyHistory_inv`.
`Reachability.step_frames` is an additional required theorem; fidelity automation
checks only the intended declaration, so the reviewer must compare both headers.
The proof must construct the existing `Paxos.CoreInv` and `Paxos.Inv` directly.
No new invariant, no altered `CoreInv`, and no added premise is permitted.

### Semantic-review checklist

- All fixed imports, definitions, constructors, binders, and theorem statements
  are unchanged; both required theorems are present.
- `Step` is described as raw and unguarded. No promise, proposal, acceptance,
  choice, suffix, liveness, or agreement preservation is inferred from it.
- All static laws are explicit fields of `StaticProtocol`; the empty history
  does not manufacture topology, order, era monotonicity, or nonempty quorums.
- `default` is used only to totalize `value`; it does not establish a proposal,
  vote value, choice, or value agreement.
- `emptyHistory_inv` proves the existing `Paxos.Inv`; its report, proposal,
  acceptance, and choice clauses follow from false message predicates.
- The multi-promise update is a no-op on the current `Paxos` fields and is not
  presented as a suffix-promise representation.
- Each non-multi event adds only its stated triple or quadruple; old facts are
  disjoined, never replaced. Proposal value changes only at `(i,b)`.
- `step_frames` returns the event witness and frames every field not written by
  that event, including all three static fields.
- No `sorry`, `admit`, `native_decide`, new axiom, or added premise appears.
  The candidate compiles with `lake env lean`, and an axiom audit of both new
  theorems contains no `sorryAx`.
- `Reachability.acceptorView_reports` and all milestone-1 statements remain
  byte-for-byte unchanged.

### Integration criteria

1. Both theorem statements pass semantic review against the checklist before integration;
   compilation and automated fidelity of the intended theorem alone are not
   sufficient.
2. The selected source is placed in a new module, for example
   `lean/UPaxos/GlobalFrame.lean`, and imported by `lean/PaxosMembership.lean`.
   `lean/UPaxos/Reachability.lean` is not rewritten or weakened.
3. `lake build`, `lake env lean Audit.lean`, and the existing delayed-ballot
   regression pass.
4. Both new theorems are added to `lean/Audit.lean`; neither audit contains
   `sorryAx`.
5. This document changes the milestone status only after integration and records
   that promise guards, proposal/acceptance/choice preservation, epoch updates,
   reachable-history induction, and acceptor-trace composition remain open.

## Selected third milestone: guarded promise transitions

**Status: partially proved and integrated.**
`Reachability.freePromise_inv` and `Reachability.boundPromise_inv` are proved in
`lean/UPaxos/PromiseTransitions.lean`, imported by `lean/PaxosMembership.lean`,
and audited in `lean/Audit.lean`. Both audits are
`[propext, Classical.choice, Quot.sound]` with no `sorryAx`.

The free-promise statement follows Turner's guarded addition exactly: the
acceptor has no acceptance in the slot, and the promise's ballot era is bounded
by the slot.

The bound-promise statement follows Turner's guarded addition and makes two
additional global conditions explicit:

- `valueEq : P.value i b = P.value i c`, tying the reported accepted ballot to
  the proposal ballot's value;
- `promiseMax`, requiring every earlier bound report for the same ballot `b` to
  be at or below `c`.

These guards are necessary for the **global** invariant. Turner's local
`greatest` condition bounds only the reporting acceptor's acceptances; it
cannot bound another acceptor's earlier bound report for the same ballot, and
`CoreInv.proposal` requires a maximum across the collected quorum reports.
The guard records the protocol order in which a bound report may be added to a
history that already contains a proposal for that ballot.

A concrete non-vacuity witness is preserved at
`proof-runs/reachability-003b-witness.lean`. It builds a one-acceptor
`Unit/Nat/Unit` protocol, applies the guarded bound-promise transition, proves
the updated history satisfies `Inv`, and proves the new `promisedPrev` report is
present. Its audit has no `sorryAx`.

The multi-promise half of milestone 3 is proved and integrated as the
pipeline-level suffix transition. `Reachability.multiPromise_inv` and
`Reachability.addMultiPromise` are proved in `lean/UPaxos/PipelineTransitions.lean`,
imported by `lean/PaxosMembership.lean`, and audited in `lean/Audit.lean`; its
audit is axiom-free. The theorem carries the corrected active-instance guard
`i ≤ known` (so the Turner era bound at `slot i` is exactly the
`Pipeline.Inv` bound at `slot (min i known)`) plus the no-acceptance guard
`∀ j c, i ≤ j → ¬ accepted j a c`, which the first `1.0/none` experiment's
counterexample (`36e77c455f45`) showed was required. A non-vacuity witness is
preserved in `proof-runs/reachability-003c-witness.lean`: it builds an
empty-suffix pipeline over the free-promise history, applies the guarded
multi-promise at instance 0, proves the updated pipeline satisfies `Inv`, and
demonstrates the pipelining mechanism — the suffix promise expands to
`promisedFree` at instance 5 via `Pipeline.suffix_unbounded`. No Pipeline
candidate from the experiment was integrated; the production theorem is the
manual proof.

## Selected fourth milestone: proposal transition

**Status: proved and integrated.** `Reachability.proposal_inv` is proved in
`lean/UPaxos/PromiseTransitions.lean`, imported by `lean/PaxosMembership.lean`,
and audited in `lean/Audit.lean`. Its audit is
`[propext, Classical.choice, Quot.sound]` with no `sorryAx`.

The statement follows Turner's guarded proposal addition:

- `fresh`: the ballot is not already proposed in that instance;
- `quorum`: a phase-I quorum from the ballot's epoch has promised the ballot;
- `promises`: every quorum member supplied either a free promise for the
  ballot or a bound report for it;
- `greatest`: if any collected report is bound, the proposed value is the
  value of a greatest bound report from that quorum.

Freshness is necessary for the global value update. A proposal writes the
value at `(i,b)`, while an earlier proposal in the same instance may have used
ballot `b` as its greatest bound report. Since a bound report's ballot is
accepted and acceptance implies proposal, freshness excludes that interference;
the proof makes this argument explicit rather than silently changing an old
proposal's value.

A concrete reachability witness is preserved at
`proof-runs/reachability-004-witness.lean`. It starts from the empty history,
adds a guarded free promise, then adds a proposal, and proves the final
history satisfies `Inv`, contains the new `proposed` fact, and carries the new
proposal value. Its audit has no `sorryAx`.

## Selected fifth milestone: acceptance transition

**Status: proved and integrated.** `Reachability.acceptance_inv` is proved in
`lean/UPaxos/PromiseTransitions.lean`, imported by `lean/PaxosMembership.lean`,
and audited in `lean/Audit.lean`. Its audit is
`[propext, Classical.choice, Quot.sound]` with no `sorryAx`.

The statement follows Turner's guarded acceptance addition:

- `proposed`: the accepted ballot is already proposed in that instance;
- `freeLe`: every free promise by that acceptor in that slot is for the same
  ballot or a lower one;
- `boundLe`: every bound promise by that acceptor in that slot is for the same
  ballot or a lower one.

These guards are exactly what the free-promise exclusion and bound-report gap
need when a new acceptance is added. The proof preserves every other field,
reuses the old report facts, and contradicts a forbidden new acceptance using
ballot transitivity and irreflexivity.

A concrete reachability witness is preserved at
`proof-runs/reachability-005-witness.lean`. It extends the empty → free
promise → proposal chain with a guarded acceptance and proves the final
history satisfies `Inv` and contains the new `accepted` fact. Its audit has no
`sorryAx`.

## Selected sixth milestone: choice transition

**Status: proved and integrated.** `Reachability.choice_inv` is proved in
`lean/UPaxos/PromiseTransitions.lean`, imported by `lean/PaxosMembership.lean`,
and audited in `lean/Audit.lean` with `[propext, Classical.choice, Quot.sound]`
and no `sorryAx`. The guards are Turner's phase-II quorum certificate (a QII
quorum of the slot's epoch whose members accepted the chosen ballot) and the
epoch side condition `slot i ≤ ballot b + 1`. The static epochs/topology
framing covers the append-only epoch/configuration obligations, since epochs
are a static protocol parameter in this model.

## Selected seventh milestone: reachable-history induction

**Status: proved and integrated at both levels.**

Paxos level (`lean/UPaxos/ReachableHistory.lean`): `Reachability.GStep` is the
inductive guarded one-step relation whose six constructors carry exactly the
guards of the five transition theorems (multi-promise is the static-field
no-op `multi_noop_inv`); `Reachability.Reachable` is its inductive closure
from `emptyHistory`; `reachable_inv` proves every reachable history satisfies
`Paxos.Inv` and uses the fixed protocol's static fields, and
`reachable_agreement` derives per-instance agreement with no history
premises at the top level. Witness: `proof-runs/reachability-006-witness.lean`
(empty → free promise → proposal → acceptance → choice).

Pipeline level (`lean/UPaxos/PipelineTransitions.lean`): the five core-event
pipeline transitions `pFreePromise_inv`, `pBoundPromise_inv`, `pProposal_inv`,
`pAcceptance_inv`, `pChoice_inv` preserve `Pipeline.Inv` with their guards
stated against `Pipeline.expanded` promises — so suffix promises count as
phase-I quorum replies, which is the pipelining mechanism — and the
promise events additionally require the active instance `i ≤ known`.
`Reachability.PGStep`/`PReachable` close the induction under
`Reachability.EraMono` (monotone instance epochs, a static protocol premise):
`preachable_inv` and `preachable_agreement` hold for every reachable
pipeline. Witness: `proof-runs/reachability-007-witness.lean` — a chain whose
proposal quorum cites the suffix promise and whose final pipeline expands the
suffix promise to instance 5 via `Pipeline.suffix_unbounded`.

## Separate acceptor-trace connection (part 1)

`lean/UPaxos/AcceptorTrace.lean` projects one acceptor trace into the global
predicates (`project`, defeq to `Reachability.acceptorView`) and proves the
exact `CoreInv.free`/`CoreInv.previous` report clauses from
`Acceptor.trace_sound` (`AcceptorTrace.reports`, audit
`[propext, Quot.sound]`). The multi-acceptor overlay
(`AcceptorTrace.overlay`, `overlay_reports`/`overlay_core`/`overlay_inv`,
all axiom-free) unions every acceptor's projected facts into one global
history and proves it satisfies the milestone-7 invariant, with the
promise-era bound as an explicit premise.

Local-event alignment (the transition-relation half) is proved for the
free-promise event: `AcceptorTrace.toProtocol` fixes the static protocol,
`projectAt` is the single-instance projection (the all-slots projection would
make alignment false — a local event cannot be a global event at every
instance at once), and `promise_alignment` proves that a vote-free acceptor's
local `Trace.promise` step IS a `Reachability.GStep.freePromise` on the
projected history, with the no-acceptance guard discharged from
`trace_sound`'s `LastVote` and the era guard as the `b ≤ i` premise. The
propositional bridge `promise_step_update` carries the local report shape
`(p = b ∧ last = none)` to the global update.

> Status update 2026-12-19: the "Remaining" items above are done. See the
> completion record in the next section.

## Completion record (2026-12-19)

The reachability plan is complete: the development now constructs global
histories from guarded message transitions and proves per-instance agreement
end to end for the composed multi-acceptor execution. All gates below run
green at `9c4b81c`: `lake build` (486 jobs), `lake env lean Audit.lean`
(no `sorryAx`), and the delayed-ballot regression.

| Module | Result |
| --- | --- |
| `lean/UPaxos/GlobalFrame.lean` | `emptyHistory_inv`, `Step`/`MessageFrame` shapes, `step_frames` (commits `911656b`, `1385ce1`). |
| `lean/UPaxos/PromiseTransitions.lean` | The five guarded core events preserve `Paxos.Inv`: `freePromise_inv` (`1f0d43d`), `boundPromise_inv`/`multiPromise_inv` (`c822f3d`), `acceptance_inv` (`720739b`), `proposal_inv`, `choice_inv` (`719c569`). |
| `lean/UPaxos/ReachableHistory.lean` | `GStep`/`Reachable`, `reachable_inv`, `reachable_agreement` (`1385ce1`). |
| `lean/UPaxos/PipelineTransitions.lean` | Pipeline-level transitions under one generic `coreStep_inv` lift (`de33b47`), `PGStep`/`PReachable`, `preachable_inv`/`preachable_agreement` under `EraMono` (`70d0025`), and the fused envelope `PFused`/`fused_inv`/`fused_reachable` — the repetitive-construct reading: head guard, per-slot body, finite-count tail; accept the first, accept them all (`965e710`). |
| `lean/UPaxos/AcceptorTrace.lean` | `project`/`reports`/`project_inv` (`7806a54`); multi-acceptor `overlay`/`overlay_inv` (`77d6ac4`); local-step alignment `promise_alignment` (`4290f9e`), `bound_promise_alignment`, `accept_alignment` (2a provenance as explicit premise), `GuardedTrace`/`guarded_reachable` (`6f4a3bd`). |
| `lean/UPaxos/GlobalExecution.lean` | `Exec`: any finite schedule of guarded steps, existential over schedules, no fairness; `exec_from_reachable`, `exec_reachable`, `exec_agreement` (`178173b`). |
| `lean/UPaxos/TraceMerge.lean` | `TraceSegment` (a data-carrying mirror of `GuardedTrace`), `trace_exec`, `two_trace_exec`, `merged_exec`, `merged_exec_leader` (the leader tail supplies 2a provenance as schedule ordering), `merged_agreement` — the end-to-end theorem (`9c4b81c`). |

Executable witnesses: `proof-runs/reachability-003c-witness.lean`,
`reachability-006-witness.lean`, `reachability-007-witness.lean`,
`reachability-008-witness.lean` (existential schedule: two promises, proposal,
two acceptances), `reachability-009-witness.lean` (full merge: two acceptor
traces, leader proposal, two acceptances, choice — `Reachable`, `chosen 0 5`,
agreement applied).

Design decisions that the proofs forced:

- The multi-promise era guard is `i ≤ H.known` (the original era guard was
  formally refuted: `Pipeline.Inv` needs `slot (min i known)`).
- The acceptor projection is single-instance (`projectAt`); the all-slots
  projection makes alignment false.
- Proposal 2a provenance cannot come from a bare local trace; it enters the
  global execution as schedule ordering (the leader's proposal event precedes
  any acceptance of that ballot), which is exactly the premise
  `merged_exec_leader` discharges.
- Choice alignment over acceptor traces is comment-only by design: acceptor
  traces carry no chosen messages; leader choice events live in the
  execution layer.
