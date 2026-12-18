import UPaxos.GlobalFrame

namespace Reachability

variable {A B V : Type}

/-- A free-promise event preserves the history invariant when the acceptor has
no acceptance in that slot and the promise's ballot era is bounded by the slot. -/
theorem freePromise_inv {S : StaticProtocol A B V} {P : Paxos A B V}
    (hP : P.Inv)
    (aligned : P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs)
    {i : Nat} {a : A} {b : B}
    (noAccept : ∀ c, ¬ P.accepted i a c)
    (era : S.epochs.ballot b ≤ S.epochs.slot i) :
    (update S P (.freePromise i a b)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have horder := hP.core.order
  have hmono := hP.core.ballotEraMono
  have hproposal := hP.core.proposal
  have hchoiceEpoch := hP.core.choiceEpoch
  have hchoice := hP.core.choice
  have hnonemptyI := hP.core.nonemptyI
  have hnonemptyII := hP.core.nonemptyII
  rw [hlt] at horder
  rw [hlt, hepochs] at hmono
  rw [htopology, hepochs] at hproposal
  rw [hepochs] at hchoiceEpoch
  rw [htopology, hepochs] at hchoice
  rw [htopology] at hnonemptyI
  rw [htopology] at hnonemptyII
  have hltQ : (update S P (.freePromise i a b)).lt = S.order.lt := rfl
  have htopologyQ : (update S P (.freePromise i a b)).topology = S.topology := rfl
  have hepochsQ : (update S P (.freePromise i a b)).epochs = S.epochs := rfl
  have hfreeQ : (update S P (.freePromise i a b)).promisedFree =
      (fun j x c => P.promisedFree j x c ∨ (j = i ∧ x = a ∧ c = b)) := rfl
  have hprevQ : (update S P (.freePromise i a b)).promisedPrev = P.promisedPrev := rfl
  have hproposedQ : (update S P (.freePromise i a b)).proposed = P.proposed := rfl
  have hacceptedQ : (update S P (.freePromise i a b)).accepted = P.accepted := rfl
  have hchosenQ : (update S P (.freePromise i a b)).chosen = P.chosen := rfl
  have hvalueQ : (update S P (.freePromise i a b)).value = P.value := rfl
  refine ⟨?_, ?_⟩
  · refine {
      order := by simpa only [hltQ] using horder
      ballotEraMono := by simpa only [hltQ, hepochsQ] using hmono
      free := ?_
      previous := ?_
      proposal := ?_
      acceptance := ?_
      choiceEpoch := by simpa only [hepochsQ, hacceptedQ, hchosenQ] using hchoiceEpoch
      choice := by simpa only [htopologyQ, hepochsQ, hacceptedQ, hchosenQ] using hchoice
      nonemptyI := by simpa only [htopologyQ] using hnonemptyI
      nonemptyII := by simpa only [htopologyQ] using hnonemptyII
    }
    · intro j x d c hp hltc hacc
      simp only [hfreeQ, hacceptedQ, hltQ] at hp hltc hacc ⊢
      rw [← hlt] at hltc
      rcases hp with hp | ⟨rfl, rfl, rfl⟩
      · exact hP.core.free j x d c hp hltc hacc
      · exact noAccept c hacc
    · intro j x d c hp
      simp only [hprevQ, hacceptedQ, hltQ] at hp ⊢
      have old := hP.core.previous j x d c hp
      rcases old with ⟨hcd, hacc, hgap⟩
      refine ⟨?_, hacc, ?_⟩
      · rw [← hlt]
        exact hcd
      · intro d hcd hdb hacc
        exact hgap d (by simpa only [← hlt] using hcd) (by simpa only [← hlt] using hdb) hacc
    · intro j d hprop
      simp only [hproposedQ, htopologyQ, hepochsQ, hprevQ, hvalueQ, hltQ] at hprop ⊢
      obtain ⟨q, hq, hpromises, hmax⟩ := hproposal j d hprop
      refine ⟨q, hq, ?_, ?_⟩
      · intro x hx
        rcases hpromises x hx with hold | ⟨c, hbound⟩
        · apply Or.inl
          rw [hfreeQ]
          exact Or.inl hold
        · apply Or.inr
          exact ⟨c, hbound⟩
      · intro hbound
        simpa only [← hlt] using hmax hbound
    · intro j x d hacc
      simp only [hacceptedQ, hproposedQ] at hacc ⊢
      exact hP.core.acceptance j x d hacc
  · simp only [hfreeQ, hprevQ, hepochsQ]
    intro j x d hp
    change (P.promisedFree j x d ∨ (j = i ∧ x = a ∧ d = b)) ∨
      ∃ c, P.promisedPrev j x d c at hp
    rcases hp with (hp | ⟨rfl, rfl, rfl⟩) | ⟨c, hp⟩
    · simpa only [← hepochs] using hP.promisedTopology j x d (Or.inl hp)
    · exact era
    · simpa only [← hepochs] using hP.promisedTopology j x d (Or.inr ⟨c, hp⟩)

end Reachability
