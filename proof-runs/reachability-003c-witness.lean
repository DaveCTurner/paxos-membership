import UPaxos.PromiseTransitions
import UPaxos.PipelineTransitions

namespace Reachability
namespace MultiPromiseWitness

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

theorem P0_inv : P0.Inv := Reachability.emptyHistory_inv proto

theorem P1_inv : P1.Inv :=
  Reachability.freePromise_inv P0_inv ⟨rfl, rfl, rfl⟩
    (fun _c h => h) (Nat.le_succ 0)

/-- The empty-suffix pipeline over `P1` with every instance up to 100 known. -/ 
noncomputable def H0 : Pipeline A B V where
  core := P1
  known := 100
  suffix := fun _ _ _ => False

theorem H0_inv : H0.Inv := by
  have hc := P1_inv.core
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine {
      order := hc.order
      ballotEraMono := hc.ballotEraMono
      free := ?_
      previous := fun _ _ _ _ hp => False.elim hp
      proposal := by
        intro j d hprop
        have hprop' : P1.proposed j d := hprop
        obtain ⟨q, hq, hpromises, hmax⟩ := hc.proposal j d hprop'
        refine ⟨q, hq, ?_, ?_⟩
        · intro x hx
          rcases hpromises x hx with hp | hp
          · exact Or.inl (Or.inl hp)
          · exact Or.inr hp
        · intro hbound
          obtain ⟨m, hm, hmaxm, hval⟩ := hmax hbound
          exact ⟨m, hm, hmaxm, hval⟩
      acceptance := hc.acceptance
      choiceEpoch := hc.choiceEpoch
      choice := hc.choice
      nonemptyI := hc.nonemptyI
      nonemptyII := hc.nonemptyII
    }
    intro i x d c hp hltc hacc
    have hp' : P1.promisedFree i x d ∨ (∃ k, k ≤ i ∧ H0.suffix k x d) := hp
    rcases hp' with hp | ⟨_k, _hkj, hs⟩
    · exact hc.free i x d c hp hltc hacc
    · exact False.elim hs
  · intro i j hij
    show eras.slot i ≤ eras.slot j
    exact Nat.succ_le_succ hij
  · intro j x c hs
    exact False.elim hs
  · intro i x c hp
    show eras.ballot c ≤ eras.slot (min i 100)
    rcases Nat.lt_or_ge i 100 with h | h
    · rw [Nat.min_eq_left (Nat.le_of_lt h)]
      exact P1_inv.promisedTopology i x c (Or.inl hp)
    · rcases hp with h0 | ⟨hji, _hxa, _hcb⟩
      · exact False.elim h0
      · rw [hji] at h
        exact absurd h (Nat.not_succ_le_zero 99)
  · intro i x c d hp
    show eras.ballot c ≤ eras.slot (min i 100)
    rcases Nat.lt_or_ge i 100 with h | h
    · rw [Nat.min_eq_left (Nat.le_of_lt h)]
      exact P1_inv.promisedTopology i x c (Or.inr ⟨d, hp⟩)
    · exact False.elim hp

/-- One suffix promise at the active instance 0 with ballot 1. -/ 
noncomputable def H1 : Pipeline A B V :=
  Reachability.addMultiPromise H0 0 () 1

theorem H1_inv : H1.Inv :=
  Reachability.multiPromise_inv H0_inv 0 () 1
    (Nat.zero_le 100)
    (fun _j _c _hij hacc => False.elim hacc)
    (Nat.le_refl 1)

theorem multipromise_is_reachable :
    H1.Inv ∧ H1.suffix 0 () 1 ∧ H1.expanded.promisedFree 5 () 1 := by
  have hs0 : H1.suffix 0 () 1 := Or.inr ⟨rfl, rfl, rfl⟩
  exact ⟨H1_inv, hs0, H1.suffix_unbounded hs0 5⟩

end MultiPromiseWitness
end Reachability

#print axioms Reachability.MultiPromiseWitness.multipromise_is_reachable
