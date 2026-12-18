import UPaxos.Pipeline

namespace Reachability

variable {A B V : Type}

/-- Add one suffix promise without changing the core history. -/ 
def addMultiPromise (H : Pipeline A B V) (i : Nat) (a : A) (b : B) :
    Pipeline A B V where
  core := H.core
  known := H.known
  suffix := fun j x c => H.suffix j x c ∨ (j = i ∧ x = a ∧ c = b)

/-- A suffix multi-promise preserves the pipeline invariant. The promised
instance is active (`i ≤ known`, so the Turner era guard is exactly the
`Pipeline.Inv` bound at `min i known`), and the acceptor has no acceptance at
any instance from the promised one onward. -/ 
theorem multiPromise_inv {H : Pipeline A B V} (h : H.Inv)
    (i : Nat) (a : A) (b : B)
    (active : i ≤ H.known)
    (noAccept : ∀ j c, i ≤ j → ¬ H.core.accepted j a c)
    (era : H.core.epochs.ballot b ≤ H.core.epochs.slot i) :
    (addMultiPromise H i a b).Inv := by
  have hc := h.core
  refine ⟨?_, h.eras, ?_, h.free, h.bound⟩
  · refine {
      order := hc.order
      ballotEraMono := hc.ballotEraMono
      free := ?_
      previous := hc.previous
      proposal := ?_
      acceptance := hc.acceptance
      choiceEpoch := hc.choiceEpoch
      choice := hc.choice
      nonemptyI := hc.nonemptyI
      nonemptyII := hc.nonemptyII
    }
    · intro j x d c hp hltc hacc
      have hp' : H.core.promisedFree j x d ∨
          (∃ k, k ≤ j ∧ (H.suffix k x d ∨ (k = i ∧ x = a ∧ d = b))) := hp
      rcases hp' with hp' | ⟨k, hkj, hp' | ⟨hki, hxa, hdb⟩⟩
      · have hold : H.expanded.promisedFree j x d := Or.inl hp'
        exact hc.free j x d c hold hltc hacc
      · have hold : H.expanded.promisedFree j x d := Or.inr ⟨k, hkj, hp'⟩
        exact hc.free j x d c hold hltc hacc
      · rw [hxa] at hacc
        exact noAccept j c (hki ▸ hkj) hacc
    · intro j d hprop
      have hprop' : H.expanded.proposed j d := hprop
      obtain ⟨q, hq, hpromises, hmax⟩ := hc.proposal j d hprop'
      refine ⟨q, hq, ?_, ?_⟩
      · intro x hx
        rcases hpromises x hx with hp | hp
        · rcases hp with hp | ⟨k, hkj, hs⟩
          · exact Or.inl (Or.inl hp)
          · have hs' : (addMultiPromise H i a b).suffix k x d := Or.inl hs
            have hnew : (addMultiPromise H i a b).expanded.promisedFree j x d :=
              Or.inr ⟨k, hkj, hs'⟩
            exact Or.inl hnew
        · exact Or.inr hp
      · intro hbound
        obtain ⟨m, hm, hmaxm, hval⟩ := hmax hbound
        exact ⟨m, hm, hmaxm, hval⟩
  · intro j x c hs
    have hs' : H.suffix j x c ∨ (j = i ∧ x = a ∧ c = b) := hs
    rcases hs' with hs | ⟨hji, hxa, hcb⟩
    · exact h.suffix j x c hs
    · refine ⟨?_, ?_⟩
      · rw [hcb]
        show H.core.epochs.ballot b ≤ H.core.epochs.slot (min j H.known)
        rw [hji, Nat.min_eq_left active]
        exact era
      · intro k c' hjk _
        rw [hxa]
        exact noAccept k c' (hji ▸ hjk)

end Reachability
