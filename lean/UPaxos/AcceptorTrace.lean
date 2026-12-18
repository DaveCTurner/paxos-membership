import UPaxos.Paxos
import UPaxos.Acceptor
import UPaxos.Reachability

/-!
# One acceptor trace as a partial global history

The local half of REACHABILITY.md milestone 8. `Acceptor.Trace` records one
acceptor's emitted `free`, `bound`, and `voted` messages. `project` places
them into the global `Paxos` history predicates (the milestone-1 projection),
and `reports` proves the exact `Paxos.CoreInv.free` and
`Paxos.CoreInv.previous` obligations from `Acceptor.trace_sound`.

What one trace cannot supply is recorded as explicit premises of
`project_core` and `project_inv`: proposal provenance for a vote (the view
asserts no proposals, so the acceptance clause holds only when the trace cast
no vote), the static quorum nonemptinesses, and the promise-era bound that a
guarded promise transition supplies.
-/

namespace AcceptorTrace

variable {A B V : Type}

/-- One fixed acceptor viewed as a partial Paxos history at every slot.
Proposal, choice, and value facts are intentionally not asserted by this
view; `project_eq_acceptorView` records that this is the milestone-1
projection. -/
def project (T : Topology A) (i : Nat) (a : A) (h : History V) (v0 : V) :
    Paxos A Nat V where
  lt := Nat.lt
  topology := T
  epochs := ⟨id, fun _ => i⟩
  promisedFree := fun _ x b => x = a ∧ h.free b
  promisedPrev := fun _ x b c => x = a ∧ ∃ v, h.bound b c v
  proposed := fun _ _ => False
  accepted := fun _ x b => x = a ∧ ∃ v, h.voted b v
  chosen := fun _ _ => False
  value := fun _ _ => v0

/-- The projection is exactly the integrated milestone-1 view. -/
theorem project_eq_acceptorView (T : Topology A) (i : Nat) (a : A)
    (h : History V) (v0 : V) :
    project T i a h v0 = Reachability.acceptorView T i a h v0 := rfl

/-- The exact `Paxos.CoreInv.free` and `Paxos.CoreInv.previous` clause types,
isolated as the report interface that one acceptor trace establishes for a
global history. -/
structure Reports (P : Paxos A B V) : Prop where
  free : ∀ i a b c, P.promisedFree i a b → P.lt c b → ¬ P.accepted i a c
  previous : ∀ i a b c, P.promisedPrev i a b c →
    P.lt c b ∧ P.accepted i a c ∧
    ∀ d, P.lt c d → P.lt d b → ¬ P.accepted i a d

/-- One acceptor trace establishes the exact report clauses of `CoreInv`:
every free report excludes a lower vote, and every bound report names an
accepted ballot below the promise with no intermediate vote. -/
theorem reports {s : Acceptor V} {h : History V}
    (trace : Acceptor.Trace s h) (T : Topology A) (i : Nat) (a : A) (v0 : V) :
    Reports (project T i a h v0) := by
  have hsound := Acceptor.trace_sound trace
  refine ⟨?_, ?_⟩
  · intro j x b c hpromised hlt hacc
    rcases hpromised with ⟨_, hfree⟩
    rcases hacc with ⟨_, v, hvoted⟩
    exact hsound.free b hfree c v hlt hvoted
  · intro j x b c hpromised
    rcases hpromised with ⟨hx, v, hbound⟩
    have report := hsound.bound b c v hbound
    rcases report with ⟨hlt, hvoted, hgap⟩
    have haccept : (project T i a h v0).accepted j x c := ⟨hx, v, hvoted⟩
    refine ⟨hlt, haccept, ?_⟩
    intro d hcd hdb hacc
    rcases hacc with ⟨_, w, hvoted_d⟩
    exact hgap d w hcd hdb hvoted_d

/-- The projected view satisfies every `CoreInv` clause except the two
global-only obligations, which appear as explicit premises:

- `haccept` is the global proposal provenance for this acceptor's votes. The
  view itself asserts no proposals, so for the view alone the premise holds
  exactly when the trace cast no vote; a composed global history must supply
  each vote's proposal instead.
- `hnonemptyI`/`hnonemptyII` are the static quorum-nonemptiness parameters,
  which a bare `Topology` does not carry. -/
theorem project_core {s : Acceptor V} {h : History V}
    (trace : Acceptor.Trace s h) (T : Topology A) (i : Nat) (a : A) (v0 : V)
    (haccept : ∀ j x b, (project T i a h v0).accepted j x b →
      (project T i a h v0).proposed j b)
    (hnonemptyI : ∀ e q, T.QI e q → ∃ x, q x)
    (hnonemptyII : ∀ e q, T.QII e q → ∃ x, q x) :
    (project T i a h v0).CoreInv := by
  refine {
    order := by
      exact ⟨Nat.lt_wfRel.wf,
        fun _ _ _ hxy hyz => Nat.lt_trans hxy hyz,
        fun a h => Nat.lt_asymm h h,
        fun x y => Nat.lt_trichotomy x y⟩
    ballotEraMono := fun b c hbc => Nat.le_of_lt hbc
    free := (reports trace T i a v0).free
    previous := (reports trace T i a v0).previous
    proposal := fun _ _ hprop => False.elim hprop
    acceptance := haccept
    choiceEpoch := fun _ _ hchosen => False.elim hchosen
    choice := fun _ _ hchosen => False.elim hchosen
    nonemptyI := fun _ _ hq => hnonemptyI _ _ hq
    nonemptyII := fun _ _ hq => hnonemptyII _ _ hq
  }

/-- The projected view satisfies `Paxos.Inv` once its `CoreInv` holds and the
promise-era guard of the promise transitions is supplied: every ballot the
acceptor promised lies at most at the fixed slot's epoch `i` (here the ballot
era is the ballot itself and every slot's epoch is `i`). -/
theorem project_inv (T : Topology A) (i : Nat) (a : A) (hist : History V) (v0 : V)
    (core : (project T i a hist v0).CoreInv)
    (era : ∀ b, (hist.free b ∨ ∃ c v, hist.bound b c v) → b ≤ i) :
    (project T i a hist v0).Inv := by
  refine ⟨core, ?_⟩
  intro j x b hpromised
  rcases hpromised with (⟨_, hfree⟩ | ⟨c, _, v, hbound⟩)
  · exact era b (Or.inl hfree)
  · exact era b (Or.inr ⟨c, v, hbound⟩)

-- ## Part 2: the multi-acceptor overlay

/-- The union of every acceptor's projected facts, all at one fixed instance
epoch `i`. This is the global overlay of a collection of local traces: each
acceptor contributes its own free/bound reports and votes, and nothing else
is asserted. -/ 
def overlay (T : Topology A) (i : Nat) (v0 : V)
    (s : A → Acceptor V) (tr : A → History V) : Paxos A Nat V where
  lt := Nat.lt
  topology := T
  epochs := ⟨fun b => b, fun _ => i⟩
  promisedFree := fun _ x b => (tr x).free b
  promisedPrev := fun _ x b c => ∃ v, (tr x).bound b c v
  proposed := fun _ _ => False
  accepted := fun _ x b => ∃ v, (tr x).voted b v
  chosen := fun _ _ => False
  value := fun _ _ => v0

/-- Every acceptor's own soundness supplies the overlay's report clauses:
free reports exclude lower votes, bound reports carry their vote and gap. -/ 
theorem overlay_reports (T : Topology A) (i : Nat) (v0 : V)
    (s : A → Acceptor V) (tr : A → History V)
    (hsound : ∀ x, Acceptor.Sound (s x) (tr x)) :
    Reports (overlay T i v0 s tr) where
  free := by
    intro j x b c hp hltc hacc
    obtain ⟨v, hv⟩ := hacc
    exact (hsound x).free b hp c v hltc hv
  previous := by
    intro j x b c hp
    obtain ⟨v, hbound⟩ := hp
    obtain ⟨lower, actual, gap⟩ := (hsound x).bound b c v hbound
    refine ⟨lower, ⟨v, actual⟩, ?_⟩
    intro d hcd hdb hacc
    obtain ⟨w, hw⟩ := hacc
    exact gap d w hcd hdb hw

/-- The overlay satisfies the core invariant; the proposal and choice clauses
are vacuous because the overlay asserts no proposals or choices. -/ 
theorem overlay_core (T : Topology A) (i : Nat) (v0 : V)
    (s : A → Acceptor V) (tr : A → History V)
    (hsound : ∀ x, Acceptor.Sound (s x) (tr x))
    (haccept : ∀ j x b, (overlay T i v0 s tr).accepted j x b →
      (overlay T i v0 s tr).proposed j b)
    (hnonemptyI : ∀ e q, T.QI e q → ∃ a, q a)
    (hnonemptyII : ∀ e q, T.QII e q → ∃ a, q a) :
    (overlay T i v0 s tr).CoreInv where
  order := ⟨Nat.lt_wfRel.wf,
    fun _ _ _ hxy hyz => Nat.lt_trans hxy hyz,
    fun a h => Nat.lt_asymm h h,
    fun x y => Nat.lt_trichotomy x y⟩
  ballotEraMono := fun _ _ hbc => Nat.le_of_lt hbc
  free := (overlay_reports T i v0 s tr hsound).free
  previous := (overlay_reports T i v0 s tr hsound).previous
  proposal := fun _ _ hprop => False.elim hprop
  acceptance := haccept
  choiceEpoch := fun _ _ hchosen => False.elim hchosen
  choice := fun _ _ hchosen => False.elim hchosen
  nonemptyI := fun _ _ hq => hnonemptyI _ _ hq
  nonemptyII := fun _ _ hq => hnonemptyII _ _ hq

/-- The overlay satisfies the full Paxos invariant once every promised ballot
lies at most at the fixed instance epoch `i`. -/ 
theorem overlay_inv (T : Topology A) (i : Nat) (v0 : V)
    (s : A → Acceptor V) (tr : A → History V)
    (core : (overlay T i v0 s tr).CoreInv)
    (hfloor : ∀ x b, (tr x).free b ∨ (∃ c v, (tr x).bound b c v) → b ≤ i) :
    (overlay T i v0 s tr).Inv := by
  refine ⟨core, ?_⟩
  intro j x b hpromised
  rcases hpromised with hfree | ⟨c, v, hbound⟩
  · exact hfloor x b (Or.inl hfree)
  · exact hfloor x b (Or.inr ⟨c, v, hbound⟩)

end AcceptorTrace
