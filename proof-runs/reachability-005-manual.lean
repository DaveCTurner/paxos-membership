import UPaxos.PromiseTransitions

namespace Reachability
variable {A B V : Type}

/-- An acceptance event preserves the invariant when the ballot is already
proposed and every promise by that acceptor in that slot is at or below the
accepted ballot. -/
theorem acceptance_inv {S : StaticProtocol A B V} {P : Paxos A B V}
    (hP : P.Inv)
    (aligned : P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs)
    {i : Nat} {a : A} {b : B}
    (proposed : P.proposed i b)
    (freeLe : ∀ c, P.promisedFree i a c → c = b ∨ P.lt c b)
    (boundLe : ∀ c d, P.promisedPrev i a c d → c = b ∨ P.lt c b) :
    (update S P (.acceptance i a b)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have horder := hP.core.order
  have hmono := hP.core.ballotEraMono
  have hfree := hP.core.free
  have hprevious := hP.core.previous
  have hproposal := hP.core.proposal
  have hchoiceEpoch := hP.core.choiceEpoch
  have hchoice := hP.core.choice
  rw [hlt] at horder
  rw [hlt, hepochs] at hmono
  rw [htopology, hepochs] at hproposal
  rw [hepochs] at hchoiceEpoch
  rw [htopology, hepochs] at hchoice
  have hfreeQ : (update S P (.acceptance i a b)).promisedFree = P.promisedFree := rfl
  have hprevQ : (update S P (.acceptance i a b)).promisedPrev = P.promisedPrev := rfl
  have hacceptedQ : (update S P (.acceptance i a b)).accepted =
      (fun j x c => P.accepted j x c ∨ (j = i ∧ x = a ∧ c = b)) := rfl
  have hproposedQ : (update S P (.acceptance i a b)).proposed = P.proposed := rfl
  have hchosenQ : (update S P (.acceptance i a b)).chosen = P.chosen := rfl
  have hvalueQ : (update S P (.acceptance i a b)).value = P.value := rfl
  have hltQ : (update S P (.acceptance i a b)).lt = S.order.lt := rfl
  have hepochsQ : (update S P (.acceptance i a b)).epochs = S.epochs := rfl
  have htopologyQ : (update S P (.acceptance i a b)).topology = S.topology := rfl
  refine ⟨?_, ?_⟩
  · refine {
      order := by simpa only [hltQ] using horder
      ballotEraMono := by simpa only [hltQ, hepochsQ] using hmono
      free := ?_
      previous := ?_
      proposal := by
        intro j d hprop
        simpa only [hproposedQ, hfreeQ, hprevQ, htopologyQ, hepochsQ, hvalueQ, hlt, hltQ] using
          hproposal j d hprop
      acceptance := ?_
      choiceEpoch := by simpa only [hepochsQ, hchosenQ] using hchoiceEpoch
      choice := by
        intro j d hchosen
        obtain ⟨q, hq, hacc⟩ := hchoice j d hchosen
        refine ⟨q, by simpa only [htopologyQ, hepochsQ] using hq, ?_⟩
        intro x hx
        simp only [hacceptedQ]
        exact Or.inl (hacc x hx)
      nonemptyI := by simpa only [htopologyQ, ← htopology] using hP.core.nonemptyI
      nonemptyII := by simpa only [htopologyQ, ← htopology] using hP.core.nonemptyII
    }
    · intro j x d c hp hltc hacc
      simp only [hfreeQ, hacceptedQ, hltQ] at hp hltc hacc ⊢
      rw [← hlt] at hltc
      rcases hacc with hacc | hnew
      · exact hfree j x d c hp hltc hacc
      · obtain ⟨hji, hxa, hcb⟩ := hnew
        rw [hji, hxa] at hp
        rw [hcb] at hltc
        rcases freeLe d hp with heq | hlt
        · subst d
          exact (hP.core.order.2.2.1 b) hltc
        · exact (hP.core.order.2.2.1 d)
            (hP.core.order.2.1 d b d hlt hltc)
    · intro j x d k hp
      simp only [hprevQ, hacceptedQ, hltQ] at hp ⊢
      have old := hprevious j x d k hp
      refine ⟨by simpa only [hlt] using old.1, Or.inl old.2.1, ?_⟩
      intro e hce heb hacc
      rcases hacc with hacc | hnew
      · exact old.2.2 e (by simpa only [hlt] using hce)
          (by simpa only [hlt] using heb) hacc
      · obtain ⟨hji, hxa, hcb⟩ := hnew
        rw [hji, hxa] at hp
        rw [hcb] at hce heb
        rw [← hlt] at hce heb
        rcases boundLe d k hp with heq | hlt
        · subst d
          exact (hP.core.order.2.2.1 b) heb
        · exact (hP.core.order.2.2.1 b)
            (hP.core.order.2.1 b d b heb hlt)
    · intro j x d hacc
      simp only [hacceptedQ, hproposedQ] at hacc ⊢
      rcases hacc with hacc | hnew
      · exact hP.core.acceptance j x d hacc
      · rw [hnew.1, hnew.2.2]
        exact proposed
  · intro j x d hp
    simpa only [hfreeQ, hprevQ, hepochsQ, ← hepochs] using
      hP.promisedTopology j x d hp

#print axioms Reachability.acceptance_inv
end Reachability
