import UPaxos.GlobalExecution

namespace Reachability
namespace ExecWitness

abbrev A := Nat
abbrev B := Nat
abbrev V := Nat

/-- Two acceptors (0 and 1); a quorum must contain both. -/
def topo : Topology A where
  QI := fun _ q => q 0 ∧ q 1
  QII := fun _ q => q 0 ∧ q 1
  same := fun _ _ _ h1 h2 => ⟨0, h1.1, h2.1⟩
  next := fun _ _ _ h1 h2 => ⟨0, h1.1, h2.1⟩

/-- A toy protocol: `Nat.lt` ballots, every ballot and slot in era 0. -/
def proto : StaticProtocol A B V where
  order := {
    lt := Nat.lt
    wf := Nat.lt_wfRel.wf
    trans := fun _ _ _ h1 h2 => Nat.lt_trans h1 h2
    irrefl := fun _ h => Nat.lt_irrefl _ h
    total := fun a b => by
      rcases Nat.lt_or_ge a b with h | h
      · exact Or.inl h
      · rcases Nat.eq_or_lt_of_le h with h | h
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h)
  }
  topology := topo
  epochs := ⟨fun _ => 0, fun _ => 0⟩
  ballotEraMono := fun _ _ _ => Nat.le_refl 0
  nonemptyI := fun _ _ hq => ⟨0, hq.1⟩
  nonemptyII := fun _ _ hq => ⟨0, hq.1⟩
  default := 0

/-- The schedule: both acceptors promise ballot 5 at instance 0, then the
leader proposes 5 with value 42, then both acceptors accept. -/
noncomputable def P0 : Paxos A B V := Reachability.emptyHistory proto
noncomputable def P1 : Paxos A B V := update proto P0 (.freePromise 0 0 5)
noncomputable def P2 : Paxos A B V := update proto P1 (.freePromise 0 1 5)
noncomputable def P3 : Paxos A B V := update proto P2 (.proposal 0 5 42)
noncomputable def P4 : Paxos A B V := update proto P3 (.acceptance 0 0 5)
noncomputable def P5 : Paxos A B V := update proto P4 (.acceptance 0 1 5)

/-- The phase-I quorum: both acceptors. -/
def quorum : A → Prop := fun x => x = 0 ∨ x = 1

theorem step1 : GStep proto P0 (update proto P0 (.freePromise 0 0 5)) :=
  GStep.freePromise (fun _c h => h) (Nat.le_refl 0)

theorem step2 : GStep proto P1 (update proto P1 (.freePromise 0 1 5)) :=
  GStep.freePromise (fun _c h => h) (Nat.le_refl 0)

theorem P2_free0 : P2.promisedFree 0 0 5 :=
  Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)

theorem P2_free1 : P2.promisedFree 0 1 5 :=
  Or.inr ⟨rfl, rfl, rfl⟩

theorem step3 : GStep proto P2 (update proto P2 (.proposal 0 5 42)) :=
  GStep.proposal (q := quorum)
    (fun h => h)
    ⟨Or.inl rfl, Or.inr rfl⟩
    (by
      intro x hx
      rcases hx with rfl | rfl
      · exact Or.inl P2_free0
      · exact Or.inl P2_free1)
    (by
      intro hbound
      rcases hbound with ⟨_x, _c, _hq, hp⟩
      exact False.elim hp)

theorem step4 : GStep proto P3 (update proto P3 (.acceptance 0 0 5)) :=
  GStep.acceptance
    (Or.inr ⟨rfl, rfl⟩)
    (by
      intro c hp
      rcases hp with (hp | ⟨_, _, hc⟩) | ⟨_, _, hc⟩
      · exact False.elim hp
      · exact Or.inl hc
      · exact Or.inl hc)
    (fun _c _d hp => False.elim hp)

theorem step5 : GStep proto P4 (update proto P4 (.acceptance 0 1 5)) :=
  GStep.acceptance
    (Or.inr ⟨rfl, rfl⟩)
    (by
      intro c hp
      rcases hp with (hp | ⟨_, _, hc⟩) | ⟨_, _, hc⟩
      · exact False.elim hp
      · exact Or.inl hc
      · exact Or.inl hc)
    (fun _c _d hp => False.elim hp)

/-- The three-event core schedule — proposal then two acceptances — is an
explicit guarded execution on the two-promise-primed history. -/
theorem exec3 : Exec proto P2
    [.proposal 0 5 42, .acceptance 0 0 5, .acceptance 0 1 5] :=
  Exec.cons step3 (Exec.cons step4 (Exec.cons step5 Exec.nil))

/-- The full five-event schedule is a guarded global execution from the
empty history. -/
theorem exec5 : Exec proto P0
    [.freePromise 0 0 5, .freePromise 0 1 5,
     .proposal 0 5 42, .acceptance 0 0 5, .acceptance 0 1 5] :=
  Exec.cons step1 (Exec.cons step2 exec3)

/-- The proposal's classical value write does reduce on the concrete
schedule: the folded history's value at `(0, 5)` is the proposed `42`. -/
theorem execFold_value :
    (execFold proto
      [.freePromise 0 0 5, .freePromise 0 1 5,
       .proposal 0 5 42, .acceptance 0 0 5, .acceptance 0 1 5]).value 0 5 = 42 := by
  simp [execFold, execFrom, Reachability.update]

/-- The interleaved execution lands in a reachable history whose core facts
are the schedule's own: the ballot is proposed, both acceptors accepted, and
the proposal value is in place. -/
theorem exec_reachable_witness :
    Reachable proto (execFold proto
      [.freePromise 0 0 5, .freePromise 0 1 5,
       .proposal 0 5 42, .acceptance 0 0 5, .acceptance 0 1 5]) ∧
    (execFold proto
      [.freePromise 0 0 5, .freePromise 0 1 5,
       .proposal 0 5 42, .acceptance 0 0 5, .acceptance 0 1 5]).proposed 0 5 ∧
    (execFold proto
      [.freePromise 0 0 5, .freePromise 0 1 5,
       .proposal 0 5 42, .acceptance 0 0 5, .acceptance 0 1 5]).accepted 0 0 5 ∧
    (execFold proto
      [.freePromise 0 0 5, .freePromise 0 1 5,
       .proposal 0 5 42, .acceptance 0 0 5, .acceptance 0 1 5]).accepted 0 1 5 :=
  ⟨exec_reachable exec5, Or.inr ⟨rfl, rfl⟩, Or.inl (Or.inr ⟨rfl, rfl, rfl⟩),
    Or.inr ⟨rfl, rfl, rfl⟩⟩

end ExecWitness
end Reachability

#print axioms Reachability.ExecWitness.exec_reachable_witness
