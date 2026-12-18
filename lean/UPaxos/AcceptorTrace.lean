import UPaxos.Paxos
import UPaxos.Acceptor
import UPaxos.Reachability
import UPaxos.ReachableHistory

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

-- ## Part 3: local-event alignment

/-- The static protocol built from a topology, the fixed instance epoch `i`,
and the default value: ballot order `Nat.lt` with the standard order laws,
the identity ballot-era function, and every slot at epoch `i`. Quorum
nonemptiness is a static parameter, so it stays an explicit premise. -/
def toProtocol (T : Topology A) (i : Nat) (v0 : V)
    (hI : ∀ e q, T.QI e q → ∃ x, q x)
    (hII : ∀ e q, T.QII e q → ∃ x, q x) :
    Reachability.StaticProtocol A Nat V where
  order :=
    ⟨Nat.lt, Nat.lt_wfRel.wf,
      fun _ _ _ hxy hyz => Nat.lt_trans hxy hyz,
      fun a h => Nat.lt_asymm h h,
      fun x y => Nat.lt_trichotomy x y⟩
  topology := T
  epochs := ⟨fun b => b, fun _ => i⟩
  ballotEraMono := fun b c hbc => Nat.le_of_lt hbc
  nonemptyI := hI
  nonemptyII := hII
  default := v0

/-- One acceptor's history projected at ONE fixed instance `k`. The all-slots
`project` replicates a local event at every instance, while a global event
writes a single instance, so local-event alignment uses this single-instance
projection; the alignment below holds at every instance index `k`. -/
def projectAt (T : Topology A) (i k : Nat) (a : A) (h : History V) (v0 : V) :
    Paxos A Nat V where
  lt := Nat.lt
  topology := T
  epochs := ⟨fun b => b, fun _ => i⟩
  promisedFree := fun j x b => j = k ∧ x = a ∧ h.free b
  promisedPrev := fun j x b c => j = k ∧ x = a ∧ ∃ v, h.bound b c v
  proposed := fun _ _ => False
  accepted := fun j x b => j = k ∧ x = a ∧ ∃ v, h.voted b v
  chosen := fun _ _ => False
  value := fun _ _ => v0

/-- The history extension of one promise step: ballot `b` is reported free or
bound according to `last`, and old messages survive. -/
def promiseHistory (h : History V) (b : Nat) (last : Option (Nat × V)) :
    History V where
  free := fun p => (p = b ∧ last = none) ∨ h.free p
  bound := fun p q v => (p = b ∧ last = some (q, v)) ∨ h.bound p q v
  voted := h.voted

/-- The `Acceptor.Trace.promise` constructor's history is `promiseHistory`. -/
theorem promise_history_def (h : History V) (s : Acceptor V) (b : Nat) :
    { h with
        free := fun p => (p = b ∧ s.last = none) ∨ h.free p
        bound := fun p q v => (p = b ∧ s.last = some (q, v)) ∨ h.bound p q v } =
    promiseHistory h b s.last := rfl

/-- Field-wise equality of `Paxos` histories, used to bridge the projected
local step to the global event update. -/
theorem paxos_ext {P Q : Paxos A B V}
    (hlt : P.lt = Q.lt) (htopology : P.topology = Q.topology)
    (hepochs : P.epochs = Q.epochs)
    (hfree : P.promisedFree = Q.promisedFree)
    (hprev : P.promisedPrev = Q.promisedPrev)
    (hproposed : P.proposed = Q.proposed)
    (haccepted : P.accepted = Q.accepted)
    (hchosen : P.chosen = Q.chosen)
    (hvalue : P.value = Q.value) : P = Q := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := P
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := Q
  simp only [Paxos.mk.injEq]
  exact ⟨hlt, htopology, hepochs, hfree, hprev, hproposed, haccepted, hchosen, hvalue⟩

/-- A vote-free promise's projected history extension equals the global
free-promise update at the same instance. The equality is propositional, not
definitional: the local history records the free report as
`(p = b ∧ last = none)`, which becomes the single new global fact only under
the premise `last = none`. -/
theorem promise_step_update (T : Topology A) (i k : Nat) (a : A)
    (h : History V) (v0 : V)
    (hI : ∀ e q, T.QI e q → ∃ x, q x)
    (hII : ∀ e q, T.QII e q → ∃ x, q x)
    {b : Nat} {last : Option (Nat × V)} (noLast : last = none) :
    projectAt T i k a (promiseHistory h b last) v0 =
      Reachability.update (toProtocol T i v0 hI hII)
        (projectAt T i k a h v0) (.freePromise k a b) := by
  subst noLast
  refine paxos_ext rfl rfl rfl ?_ ?_ rfl rfl rfl rfl
  · funext j x c
    show (j = k ∧ x = a ∧ ((c = b ∧ none = none) ∨ h.free c)) =
      ((j = k ∧ x = a ∧ h.free c) ∨ (j = k ∧ x = a ∧ c = b))
    apply propext
    constructor
    · intro hh
      rcases hh with ⟨h1, h2, h3⟩
      rcases h3 with ⟨h3, _⟩ | h3
      · exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
    · intro hh
      rcases hh with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, Or.inr h3⟩
      · exact ⟨h1, h2, Or.inl ⟨h3, rfl⟩⟩
  · funext j x d e
    show (j = k ∧ x = a ∧ ∃ v, ((d = b ∧ none = some (e, v)) ∨ h.bound d e v)) =
      (j = k ∧ x = a ∧ ∃ v, h.bound d e v)
    apply propext
    constructor
    · intro hh
      obtain ⟨h1, h2, v, hv⟩ := hh
      rcases hv with ⟨_, h4⟩ | h5
      · simp at h4
      · exact ⟨h1, h2, v, h5⟩
    · intro hh
      obtain ⟨h1, h2, v, hv⟩ := hh
      exact ⟨h1, h2, v, Or.inr hv⟩

/-- Local-event alignment for a vote-free acceptor promise: the projected
histories before and after the local promise step are related by the guarded
global free-promise event at the same instance. The free-promise guards are
discharged from the local trace alone: `noLast` plus `LastVote` excludes every
vote, so the projection has no acceptance for this acceptor, and the era
premise `b ≤ i` is exactly the promise-era guard (the ballot era is the
ballot itself and every slot's epoch is the fixed `i`). -/
theorem promise_alignment {s s' : Acceptor V} {b : Nat} {h : History V}
    (T : Topology A) (i k : Nat) (a : A) (v0 : V)
    (hI : ∀ e q, T.QI e q → ∃ x, q x) (hII : ∀ e q, T.QII e q → ∃ x, q x)
    (trace : Acceptor.Trace s h) (_step : promise s b = some s')
    (_nextTrace : Acceptor.Trace s' (promiseHistory h b s.last))
    (noLast : s.last = none) (era : b ≤ i) :
    Reachability.GStep (toProtocol T i v0 hI hII)
      (projectAt T i k a h v0)
      (projectAt T i k a (promiseHistory h b s.last) v0) := by
  have hsound := Acceptor.trace_sound trace
  have noVotes : ∀ d w, ¬ h.voted d w := by
    have hlast := hsound.last
    rw [noLast] at hlast
    simpa only [Acceptor.LastVote] using hlast
  rw [promise_step_update T i k a h v0 hI hII noLast]
  refine Reachability.GStep.freePromise ?_ ?_
  · intro c hacc
    obtain ⟨_, _, v, hv⟩ := hacc
    exact noVotes c v hv
  · exact era

-- ### Bound-promise alignment

/-- A bound promise's projected history extension equals the global
bound-promise update at the same instance. As with the free case the
equality is propositional, not definitional: the local history records the
report as `(p = b ∧ last = some (q, v))` with the value carried by `last`,
while the global event adds the value-free fact `(p = b ∧ q = c)`. -/
theorem bound_promise_step_update (T : Topology A) (i k : Nat) (a : A)
    (h : History V) (v0 : V)
    (hI : ∀ e q, T.QI e q → ∃ x, q x)
    (hII : ∀ e q, T.QII e q → ∃ x, q x)
    {b c : Nat} {v : V} {last : Option (Nat × V)}
    (lastEq : last = some (c, v)) :
    projectAt T i k a (promiseHistory h b last) v0 =
      Reachability.update (toProtocol T i v0 hI hII)
        (projectAt T i k a h v0) (.boundPromise k a b c) := by
  subst lastEq
  refine paxos_ext rfl rfl rfl ?_ ?_ rfl rfl rfl rfl
  · funext j x p
    show (j = k ∧ x = a ∧ ((p = b ∧ some (c, v) = none) ∨ h.free p)) =
      (j = k ∧ x = a ∧ h.free p)
    apply propext
    constructor
    · intro hh
      rcases hh with ⟨h1, h2, h3⟩
      rcases h3 with ⟨_, h4⟩ | h3
      · simp at h4
      · exact ⟨h1, h2, h3⟩
    · intro hh
      obtain ⟨h1, h2, h3⟩ := hh
      exact ⟨h1, h2, Or.inr h3⟩
  · funext j x p q
    show (j = k ∧ x = a ∧ ∃ w, ((p = b ∧ some (c, v) = some (q, w)) ∨ h.bound p q w)) =
      ((j = k ∧ x = a ∧ ∃ w, h.bound p q w) ∨ (j = k ∧ x = a ∧ p = b ∧ q = c))
    apply propext
    constructor
    · intro hh
      obtain ⟨h1, h2, w, hw⟩ := hh
      rcases hw with ⟨h3, h4⟩ | h5
      · simp only [Option.some.injEq, Prod.mk.injEq] at h4
        exact Or.inr ⟨h1, h2, h3, h4.1.symm⟩
      · exact Or.inl ⟨h1, h2, w, h5⟩
    · intro hh
      rcases hh with ⟨h1, h2, w, h5⟩ | ⟨h1, h2, h3, h4⟩
      · exact ⟨h1, h2, w, Or.inr h5⟩
      · exact ⟨h1, h2, v, Or.inl ⟨h3, by rw [h4]⟩⟩

/-- Local-event alignment for a bound acceptor promise: the projected
histories before and after a promise reporting the last vote `(c, v)` are
related by the guarded global bound-promise event at the same instance.
Every guard is discharged from the local trace: the reported vote exists and
is greatest (`LastVote`), it lies below the promised ballot (`Sound.floor`
plus the promise precondition `s.maxBal < b`), every other bound report at
`b` is at or below `c` (`Sound.bound` and `LastVote`), the value guard is the
constant default (`rfl`), and the era guard is the premise `b ≤ i`. -/
theorem bound_promise_alignment {s s' : Acceptor V} {b c : Nat} {v : V} {h : History V}
    (T : Topology A) (i k : Nat) (a : A) (v0 : V)
    (hI : ∀ e q, T.QI e q → ∃ x, q x) (hII : ∀ e q, T.QII e q → ∃ x, q x)
    (trace : Acceptor.Trace s h) (_step : promise s b = some s')
    (_nextTrace : Acceptor.Trace s' (promiseHistory h b s.last))
    (lastEq : s.last = some (c, v)) (era : b ≤ i) :
    Reachability.GStep (toProtocol T i v0 hI hII)
      (projectAt T i k a h v0)
      (projectAt T i k a (promiseHistory h b s.last) v0) := by
  have hsound := Acceptor.trace_sound trace
  have hlast : Acceptor.LastVote h (some (c, v)) := by
    rw [← lastEq]; exact hsound.last
  simp only [promise] at _step
  split at _step
  · rename_i higher
    rw [bound_promise_step_update T i k a h v0 hI hII lastEq]
    have hvote : (projectAt T i k a h v0).accepted k a c := ⟨rfl, rfl, v, hlast.1⟩
    refine Reachability.GStep.boundPromise hvote ?_ ?_ rfl ?_ ?_
    · intro d hacc
      obtain ⟨_, _, w, hw⟩ := hacc
      exact Nat.eq_or_lt_of_le (hlast.2 d w hw)
    · exact Nat.lt_of_le_of_lt (hsound.floor c v hlast.1) higher
    · intro x d hpromised
      obtain ⟨_, _, w, hbound⟩ := hpromised
      obtain ⟨_, hvoted, _⟩ := hsound.bound b d w hbound
      exact Nat.eq_or_lt_of_le (hlast.2 d w hvoted)
    · exact era
  · contradiction

-- ### Acceptance alignment

/-- The history extension of one accept step: ballot `b` gains the vote
`(b, v)` and old messages survive. -/
def acceptHistory (h : History V) (b : Nat) (v : V) : History V where
  free := h.free
  bound := h.bound
  voted := fun p w => (p = b ∧ w = v) ∨ h.voted p w

/-- The `Acceptor.Trace.accept` constructor's history is `acceptHistory`. -/
theorem accept_history_def (h : History V) (b : Nat) (v : V) :
    { h with voted := fun p w => (p = b ∧ w = v) ∨ h.voted p w } =
    acceptHistory h b v := rfl

/-- A vote's projected history extension equals the global acceptance update
at the same instance; the projected witness value is forgotten, exactly as
the global event records the ballot only. -/
theorem accept_step_update (T : Topology A) (i k : Nat) (a : A)
    (h : History V) (v0 : V)
    (hI : ∀ e q, T.QI e q → ∃ x, q x)
    (hII : ∀ e q, T.QII e q → ∃ x, q x)
    {b : Nat} {v : V} :
    projectAt T i k a (acceptHistory h b v) v0 =
      Reachability.update (toProtocol T i v0 hI hII)
        (projectAt T i k a h v0) (.acceptance k a b) := by
  refine paxos_ext rfl rfl rfl rfl rfl rfl ?_ rfl rfl
  funext j x c
  show (j = k ∧ x = a ∧ ∃ w, ((c = b ∧ w = v) ∨ h.voted c w)) =
    ((j = k ∧ x = a ∧ ∃ w, h.voted c w) ∨ (j = k ∧ x = a ∧ c = b))
  apply propext
  constructor
  · intro hh
    obtain ⟨h1, h2, w, hw⟩ := hh
    rcases hw with ⟨h3, _⟩ | h5
    · exact Or.inr ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, w, h5⟩
  · intro hh
    rcases hh with ⟨h1, h2, w, h5⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, w, Or.inr h5⟩
    · exact ⟨h1, h2, v, Or.inl ⟨h3, rfl⟩⟩

/- Local-event alignment for an acceptor vote: the projected histories
before and after a local accept step are related by the guarded global
acceptance event at the same instance. The `freeLe`/`boundLe` guards come
from `Sound.freeFloor`/`Sound.boundFloor` and the accept precondition
`s.maxBal ≤ b`. The `proposed` guard is NOT derivable from the trace — a
local vote has no local phase-2a proposal — so it appears as the explicit
premise `hproposed`, exactly the proposal-provenance premise of
`project_core`. For the bare single-acceptor projection this premise is
unsatisfiable (`projectAt` asserts no proposals), so no local accept step
composes into a guarded global step on the projection alone; in a composed
global history the premise is the 2a provenance supplied by the leader's
proposal event. -/
theorem accept_alignment {s s' : Acceptor V} {b : Nat} {v : V} {h : History V}
    (T : Topology A) (i k : Nat) (a : A) (v0 : V)
    (hI : ∀ e q, T.QI e q → ∃ x, q x) (hII : ∀ e q, T.QII e q → ∃ x, q x)
    (trace : Acceptor.Trace s h) (_step : accept s b v = some s')
    (_nextTrace : Acceptor.Trace s' (acceptHistory h b v))
    (hproposed : (projectAt T i k a h v0).proposed k b) :
    Reachability.GStep (toProtocol T i v0 hI hII)
      (projectAt T i k a h v0)
      (projectAt T i k a (acceptHistory h b v) v0) := by
  have hsound := Acceptor.trace_sound trace
  simp only [accept] at _step
  split at _step
  · rename_i allowed
    rw [accept_step_update T i k a h v0 hI hII]
    refine Reachability.GStep.acceptance hproposed ?_ ?_
    · intro c hpromised
      obtain ⟨_, _, hfree⟩ := hpromised
      exact Nat.eq_or_lt_of_le (Nat.le_trans (hsound.freeFloor c hfree) allowed)
    · intro c d hpromised
      obtain ⟨_, _, w, hbound⟩ := hpromised
      exact Nat.eq_or_lt_of_le (Nat.le_trans (hsound.boundFloor c d w hbound) allowed)
  · contradiction

/- Choice alignment: an acceptor trace has no `chosen` messages — phase-II
quorums are leader-side facts — so the choice event is not a local step and
no local alignment theorem for `Reachability.GStep.choice` is stated. The
quorum certificate and the epoch side condition of the choice event must be
supplied by the global side when composing acceptor traces into a
distributed history. -/

-- ### Whole-trace composition

/-- The composable acceptor traces: vote-free executions whose every promise
ballot is bounded by the fixed instance epoch. Accept steps are excluded
because a local vote has no local 2a proposal (see `accept_alignment`), and
bound promises cannot occur because `last` becomes non-`none` only by an
accept (`guarded_last`). -/
inductive GuardedTrace (i : Nat) : Acceptor V → History V → Prop where
  | init : GuardedTrace i (initial V)
      ⟨fun _ => False, fun _ _ _ => False, fun _ _ => False⟩
  | freePromise {s : Acceptor V} {h : History V} {b : Nat} {s' : Acceptor V}
      (prev : GuardedTrace i s h) (step : promise s b = some s')
      (noLast : s.last = none) (era : b ≤ i) :
      GuardedTrace i s' (promiseHistory h b s.last)

/-- Every composable trace is vote-free at every step: `last` stays `none`,
so bound promises never arise. -/
theorem guarded_last {i : Nat} {s : Acceptor V} {h : History V}
    (gt : GuardedTrace i s h) : s.last = none := by
  induction gt with
  | init => rfl
  | @freePromise s0 h0 b s' _prev step noLast _era _ih =>
    simp only [promise] at step
    split at step
    · obtain ⟨rfl⟩ := Option.some.inj step
      exact noLast
    · contradiction

/-- Every composable trace is an acceptor trace. -/
theorem toTrace {i : Nat} {s : Acceptor V} {h : History V}
    (gt : GuardedTrace i s h) : Acceptor.Trace s h := by
  induction gt with
  | init => exact Acceptor.Trace.init
  | @freePromise s0 h0 b s' prev step _noLast _era ih =>
    exact Acceptor.Trace.promise ih step

/-- The projected empty history is the global empty history. -/
theorem projectAt_empty (T : Topology A) (i k : Nat) (a : A) (v0 : V)
    (hI : ∀ e q, T.QI e q → ∃ x, q x) (hII : ∀ e q, T.QII e q → ∃ x, q x) :
    projectAt T i k a ⟨fun _ => False, fun _ _ _ => False, fun _ _ => False⟩ v0 =
      Reachability.emptyHistory (toProtocol T i v0 hI hII) := by
  refine paxos_ext rfl rfl rfl ?_ ?_ rfl ?_ rfl rfl
  · funext j x c
    apply propext
    constructor
    · intro hh
      obtain ⟨_, _, h3⟩ := hh
      exact h3
    · intro hh
      exact False.elim hh
  · funext j x d e
    apply propext
    constructor
    · intro hh
      obtain ⟨_, _, w, h3⟩ := hh
      exact h3
    · intro hh
      exact False.elim hh
  · funext j x c
    apply propext
    constructor
    · intro hh
      obtain ⟨_, _, w, h3⟩ := hh
      exact h3
    · intro hh
      exact False.elim hh

/-- Whole-trace composition: the single-instance projection of a composable
trace is reachable from the global empty history by guarded global
free-promise steps. Each local promise becomes exactly one global event, so
the local induction mirrors the global reachability induction. -/
theorem guarded_reachable {i : Nat} {s : Acceptor V} {h : History V}
    (gt : GuardedTrace i s h) (T : Topology A) (k : Nat) (a : A) (v0 : V)
    (hI : ∀ e q, T.QI e q → ∃ x, q x) (hII : ∀ e q, T.QII e q → ∃ x, q x) :
    Reachability.Reachable (toProtocol T i v0 hI hII) (projectAt T i k a h v0) := by
  induction gt with
  | init =>
    rw [projectAt_empty T i k a v0 hI hII]
    exact Reachability.Reachable.empty
  | @freePromise s0 h0 b s' prev step noLast era ih =>
    refine Reachability.Reachable.step ih ?_
    exact promise_alignment T i k a v0 hI hII (toTrace prev) step
      (Acceptor.Trace.promise (toTrace prev) step) noLast era

end AcceptorTrace
