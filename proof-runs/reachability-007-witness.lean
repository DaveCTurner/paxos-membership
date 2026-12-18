import UPaxos.PipelineTransitions

namespace Reachability
namespace PipelineWitness

abbrev A := Unit
abbrev B := Nat
abbrev V := Unit

def topo : Topology A where
  QI := fun _ q => q ()
  QII := fun _ q => q ()
  same := fun _ _ _ h1 h2 => ⟨(), h1, h2⟩
  next := fun _ _ _ h1 h2 => ⟨(), h1, h2⟩

def eras : Topology.Epochs B where
  ballot := id
  slot := fun i => i + 1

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
  epochs := eras
  ballotEraMono := fun _ _ h => Nat.le_of_lt h
  nonemptyI := fun _ _ hq => ⟨(), hq⟩
  nonemptyII := fun _ _ hq => ⟨(), hq⟩
  default := ()

theorem hmono : Reachability.EraMono proto := fun _i _j hij => Nat.succ_le_succ hij

def H0 : Pipeline A B V where
  core := Reachability.emptyHistory proto
  known := 100
  suffix := fun _ _ _ => False

noncomputable def H1 : Pipeline A B V :=
  Reachability.coreStep proto H0 (.freePromise 0 () 0)

noncomputable def H2 : Pipeline A B V :=
  Reachability.addMultiPromise H1 0 () 1

noncomputable def H3 : Pipeline A B V :=
  Reachability.coreStep proto H2 (.proposal 0 1 ())

noncomputable def H4 : Pipeline A B V :=
  Reachability.coreStep proto H3 (.acceptance 0 () 1)

noncomputable def H5 : Pipeline A B V :=
  Reachability.coreStep proto H4 (.choice 0 1)

theorem s1 : Reachability.PGStep proto H0 H1 :=
  .freePromise (Nat.zero_le 100) (fun _c h => h) (Nat.le_succ 0)

theorem s2 : Reachability.PGStep proto H1 H2 :=
  .multiPromise (Nat.zero_le 100) (fun _j _c _hij h => h) (Nat.le_refl 1)

/-- The proposal's phase-I quorum cites the suffix promise: the pipelining
mechanism in action. -/
theorem s3 : Reachability.PGStep proto H2 H3 :=
  .proposal (fun h => h)
    (q := fun _ => True)
    trivial
    (fun x _ => Or.inl (Or.inr ⟨0, Nat.le_refl 0, Or.inr ⟨rfl, by cases x; rfl, rfl⟩⟩))
    (fun bound => by
      rcases bound with ⟨x, _c, _, hp⟩
      exact False.elim hp)

theorem s4 : Reachability.PGStep proto H3 H4 :=
  .acceptance (Or.inr ⟨rfl, rfl⟩)
    (fun c hp => by
      rcases hp with hp | ⟨k, _hk, hs⟩
      · rcases hp with hp | ⟨_, _, hcb⟩
        · exact False.elim hp
        · rw [hcb]
          exact Or.inr (Nat.lt_succ_self 0)
      · rcases hs with hs | ⟨_, _, hcb⟩
        · exact False.elim hs
        · rw [hcb]
          exact Or.inl rfl)
    (fun c d hp => False.elim hp)

theorem s5 : Reachability.PGStep proto H4 H5 :=
  .choice (q := fun _ => True)
    trivial
    (fun x _ => Or.inr ⟨rfl, by cases x; rfl, rfl⟩)
    (Nat.le_succ 1)

theorem chain : Reachability.PReachable proto 100 H5 :=
  .step (.step (.step (.step (.step .empty s1) s2) s3) s4) s5

theorem pipeline_choice_is_reachable :
    H5.Inv ∧ H5.core.chosen 0 1 ∧ H5.expanded.promisedFree 5 () 1 :=
  ⟨(Reachability.preachable_inv hmono chain).1, Or.inr ⟨rfl, rfl⟩,
    H5.suffix_unbounded (Or.inr ⟨rfl, rfl, rfl⟩) 5⟩

end PipelineWitness
end Reachability

#print axioms Reachability.PipelineWitness.pipeline_choice_is_reachable
