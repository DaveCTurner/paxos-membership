import UPaxos.PromiseTransitions

namespace Reachability
namespace AcceptanceWitness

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

theorem P0_inv : P0.Inv := Reachability.emptyHistory_inv proto

theorem P1_inv : P1.Inv :=
  Reachability.freePromise_inv P0_inv ⟨rfl, rfl, rfl⟩
    (fun _c h => h) (Nat.le_succ 0)

theorem P2_inv : P2.Inv :=
  Reachability.proposal_inv (q := fun _ => True) P1_inv ⟨rfl, rfl, rfl⟩
    (fun h => h)
    trivial
    (fun x _ => Or.inl (Or.inr ⟨rfl, by cases x; rfl, rfl⟩))
    (fun bound => by
      rcases bound with ⟨x, _c, _, hp⟩
      exact False.elim hp)

theorem proposal_is_reachable :
    P2.Inv ∧ P2.proposed 0 0 ∧ P2.value 0 0 = () :=
  ⟨P2_inv, Or.inr ⟨rfl, rfl⟩, rfl⟩

noncomputable def P3 : Paxos A B V :=
  Reachability.update proto P2 (.acceptance 0 () 0)

theorem P3_inv : P3.Inv :=
  Reachability.acceptance_inv P2_inv ⟨rfl, rfl, rfl⟩
    (Or.inr ⟨rfl, rfl⟩)
    (fun c hp => by
      rcases hp with hold | hnew
      · exact False.elim hold
      · exact Or.inl hnew.2.2)
    (fun c d hp => False.elim hp)

theorem acceptance_is_reachable :
    P3.Inv ∧ P3.accepted 0 () 0 :=
  ⟨P3_inv, Or.inr ⟨rfl, rfl, rfl⟩⟩

end AcceptanceWitness
end Reachability

#print axioms Reachability.AcceptanceWitness.acceptance_is_reachable
