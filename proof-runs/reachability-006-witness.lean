import UPaxos.ReachableHistory

namespace Reachability
namespace ReachableWitness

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

def P0 : Paxos A B V := Reachability.emptyHistory proto

noncomputable def P1 : Paxos A B V :=
  Reachability.update proto P0 (.freePromise 0 () 0)

noncomputable def P2 : Paxos A B V :=
  Reachability.update proto P1 (.proposal 0 0 ())

noncomputable def P3 : Paxos A B V :=
  Reachability.update proto P2 (.acceptance 0 () 0)

noncomputable def P4 : Paxos A B V :=
  Reachability.update proto P3 (.choice 0 0)

theorem s1 : Reachability.GStep proto P0 P1 :=
  .freePromise (fun _c h => h) (Nat.le_succ 0)

theorem s2 : Reachability.GStep proto P1 P2 :=
  .proposal (fun h => h)
    (q := fun _ => True)
    trivial
    (fun x _ => Or.inl (Or.inr ⟨rfl, by cases x; rfl, rfl⟩))
    (fun bound => by
      rcases bound with ⟨x, _c, _, hp⟩
      exact False.elim hp)

theorem s3 : Reachability.GStep proto P2 P3 :=
  .acceptance (Or.inr ⟨rfl, rfl⟩)
    (fun c hp => by
      rcases hp with hold | hnew
      · exact False.elim hold
      · exact Or.inl hnew.2.2)
    (fun c d hp => False.elim hp)

theorem s4 : Reachability.GStep proto P3 P4 :=
  .choice (q := fun _ => True)
    trivial
    (fun x _ => Or.inr ⟨rfl, rfl, rfl⟩)
    (Nat.le_refl 1)

theorem chain : Reachability.Reachable proto P4 :=
  .step (.step (.step (.step .empty s1) s2) s3) s4

theorem choice_is_reachable :
    P4.Inv ∧ P4.chosen 0 0 ∧ P4.lt = proto.order.lt :=
  ⟨(Reachability.reachable_inv chain).1, Or.inr ⟨rfl, rfl⟩,
    (Reachability.reachable_inv chain).2.1⟩

end ReachableWitness
end Reachability

#print axioms Reachability.ReachableWitness.choice_is_reachable
