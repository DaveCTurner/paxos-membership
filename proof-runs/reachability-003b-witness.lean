import UPaxos.PromiseTransitions

namespace Reachability
namespace Witness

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

def P : Paxos A B V where
  lt := Nat.lt
  topology := topo
  epochs := eras
  promisedFree := fun j _ c => j = 0 ∧ c = 0
  promisedPrev := fun _ _ _ _ => False
  proposed := fun j c => j = 0 ∧ c = 0
  accepted := fun j _ c => j = 0 ∧ c = 0
  chosen := fun _ _ => False
  value := fun _ _ => ()

theorem P_inv : P.Inv := by
  refine ⟨
    {
      order := ⟨Nat.lt_wfRel.wf, fun _ _ _ => Nat.lt_trans,
        fun _ h => Nat.lt_irrefl _ h,
        fun a b => by
          rcases Nat.lt_or_ge a b with h | h
          · exact Or.inl h
          · rcases Nat.eq_or_lt_of_le h with h | h
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr h)⟩
      ballotEraMono := fun _ _ h => Nat.le_of_lt h
      free := by
        intro i a b c h hb hacc
        rcases h with ⟨rfl, rfl⟩
        exact absurd hb (Nat.not_lt_zero c)
      previous := fun _ _ _ _ h => False.elim h
      proposal := by
        intro i b h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨fun _ => True, trivial, fun _ _ => Or.inl ⟨rfl, rfl⟩, ?_⟩
        intro ⟨x, c, _, hc⟩
        exact False.elim hc
      acceptance := by
        intro i a b h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      choiceEpoch := fun _ _ h => False.elim h
      choice := fun _ _ h => False.elim h
      nonemptyI := fun _ _ hq => ⟨(), hq⟩
      nonemptyII := fun _ _ hq => ⟨(), hq⟩
    },
    fun i a b h => by
      rcases h with (⟨rfl, rfl⟩ | h')
      · exact Nat.le_succ 0
      · rcases h' with ⟨c, hc⟩
        exact False.elim hc
  ⟩

theorem bound_report_is_reachable :
    (Reachability.update proto P (.boundPromise 0 () 1 0)).Inv ∧
    (Reachability.update proto P (.boundPromise 0 () 1 0)).promisedPrev 0 () 1 0 :=
  ⟨Reachability.boundPromise_inv P_inv ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun _ h => Or.inl h.2) (Nat.lt_succ_self 0) rfl (fun _ _ h => False.elim h)
      (Nat.le_refl 1),
    Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

end Witness
end Reachability

#print axioms Reachability.Witness.bound_report_is_reachable
