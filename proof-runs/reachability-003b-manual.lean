import UPaxos.PromiseTransitions

namespace Reachability
variable {A B V : Type}

/-- A bound-promise event preserves the invariant. Its payload is accepted,
greatest at that acceptor and instance, and strictly below the promised ballot. -/
theorem boundPromise_inv {S : StaticProtocol A B V} {P : Paxos A B V}
    (hP : P.Inv)
    (aligned : P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs)
    {i : Nat} {a : A} {b c : B}
    (accepted : P.accepted i a c)
    (greatest : ∀ d, P.accepted i a d → d = c ∨ P.lt d c)
    (lower : P.lt c b)
    (valueEq : P.value i b = P.value i c)
    (promiseMax : ∀ x k, P.promisedPrev i x b k → k = c ∨ P.lt k c)
    (era : S.epochs.ballot b ≤ S.epochs.slot i) :
    (update S P (.boundPromise i a b c)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have horder := hP.core.order
  have hmono := hP.core.ballotEraMono
  have hprevious := hP.core.previous
  have hproposal := hP.core.proposal
  have hchoiceEpoch := hP.core.choiceEpoch
  have hchoice := hP.core.choice
  rw [hlt] at horder
  rw [hlt, hepochs] at hmono
  rw [htopology, hepochs] at hproposal
  rw [hepochs] at hchoiceEpoch
  rw [htopology, hepochs] at hchoice
  have hfreeQ : (update S P (.boundPromise i a b c)).promisedFree = P.promisedFree := rfl
  have hprevQ : (update S P (.boundPromise i a b c)).promisedPrev =
      (fun j x d k => P.promisedPrev j x d k ∨ (j = i ∧ x = a ∧ d = b ∧ k = c)) := rfl
  have hacceptedQ : (update S P (.boundPromise i a b c)).accepted = P.accepted := rfl
  have hproposedQ : (update S P (.boundPromise i a b c)).proposed = P.proposed := rfl
  have hchosenQ : (update S P (.boundPromise i a b c)).chosen = P.chosen := rfl
  have hvalueQ : (update S P (.boundPromise i a b c)).value = P.value := rfl
  have hltQ : (update S P (.boundPromise i a b c)).lt = S.order.lt := rfl
  have hepochsQ : (update S P (.boundPromise i a b c)).epochs = S.epochs := rfl
  have htopologyQ : (update S P (.boundPromise i a b c)).topology = S.topology := rfl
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
      nonemptyI := by simpa only [htopologyQ, ← htopology] using hP.core.nonemptyI
      nonemptyII := by simpa only [htopologyQ, ← htopology] using hP.core.nonemptyII
    }
    · intro j x d c hp hltc hacc
      simp only [hfreeQ, hacceptedQ, hltQ] at hp hltc hacc ⊢
      rw [← hlt] at hltc
      exact hP.core.free j x d c hp hltc hacc
    · intro j x d k hp
      simp only [hprevQ, hacceptedQ, hltQ] at hp ⊢
      rcases hp with hp | ⟨hj, hx, hd, hk⟩
      · have old := hprevious j x d k hp
        refine ⟨by simpa only [hlt] using old.1, old.2.1, ?_⟩
        intro e hce heb hacc
        exact old.2.2 e (by simpa only [hlt] using hce) (by simpa only [hlt] using heb) hacc
      · subst j
        subst x
        subst d
        subst k
        refine ⟨by simpa only [hlt] using lower, accepted, ?_⟩
        intro e hce heb hae
        rcases greatest e hae with heq | helt
        · subst e
          exact (hP.core.order.2.2.1 c) (by simpa only [hlt] using hce)
        · exact (hP.core.order.2.2.1 c) (hP.core.order.2.1 c e c
            (by simpa only [hlt] using hce) (by simpa only [hlt] using helt))
    · intro j d hprop
      simp only [hproposedQ, htopologyQ, hepochsQ, hprevQ, hvalueQ, hltQ] at hprop ⊢
      obtain ⟨q, hq, hpromises, hmax⟩ := hproposal j d hprop
      refine ⟨q, hq, ?_, ?_⟩
      · intro x hx
        rcases hpromises x hx with hold | ⟨k, hbound⟩
        · apply Or.inl
          rw [hfreeQ]
          exact hold
        · apply Or.inr
          exact ⟨k, Or.inl hbound⟩
      · intro hbound
        have hmaxP : (∃ a c, q a ∧ P.promisedPrev j a d c) →
            ∃ m, (∃ a, q a ∧ P.promisedPrev j a d m) ∧
              (∀ a c, q a → P.promisedPrev j a d c → ¬ P.lt m c) ∧
              P.value j d = P.value j m := by
          simpa only [← hlt] using hmax
        by_cases fresh : ∃ x k, q x ∧ (j = i ∧ x = a ∧ d = b ∧ k = c)
        · obtain ⟨x, k, hx, hj, hxa, hd, hk⟩ := fresh
          subst j
          subst d
          subst k
          subst x
          refine ⟨c, ⟨a, hx, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩, ?_, valueEq⟩
          · intro x y hx hp hltck
            rw [← hlt] at hltck
            have hPck : P.lt c y := hltck
            rcases hp with hp | hnew
            · rcases promiseMax x y hp with heq | helt
              · subst y
                exact (hP.core.order.2.2.1 c) hPck
              · exact (hP.core.order.2.2.1 y)
                  (hP.core.order.2.1 y c y helt hPck)
            · obtain ⟨_, _, _, rfl⟩ := hnew
              exact (hP.core.order.2.2.1 y) hPck
        · have hold : ∃ x k, q x ∧ P.promisedPrev j x d k := by
            rcases hbound with ⟨x, k, hx, hp | hnew⟩
            · exact ⟨x, k, hx, hp⟩
            · exact False.elim (fresh ⟨x, k, hx, hnew⟩)
          obtain ⟨m, ⟨x, hx, hm⟩, hmaxm, hval⟩ := hmaxP hold
          refine ⟨m, ⟨x, hx, Or.inl hm⟩, ?_, hval⟩
          intro x k hx hp
          rcases hp with hp | hnew
          · simpa only [hlt] using hmaxm x k hx hp
          · exact False.elim (fresh ⟨x, k, hx, hnew⟩)
    · intro j x d hacc
      simp only [hacceptedQ, hproposedQ] at hacc ⊢
      exact hP.core.acceptance j x d hacc
  · simp only [hfreeQ, hprevQ, hepochsQ]
    intro j x d hp
    change P.promisedFree j x d ∨ ∃ k, (P.promisedPrev j x d k ∨
      (j = i ∧ x = a ∧ d = b ∧ k = c)) at hp
    rcases hp with hp | ⟨k, hp | ⟨rfl, rfl, rfl, rfl⟩⟩
    · simpa only [← hepochs] using hP.promisedTopology j x d (Or.inl hp)
    · simpa only [← hepochs] using hP.promisedTopology j x d (Or.inr ⟨k, hp⟩)
    · exact era

#print axioms Reachability.boundPromise_inv
end Reachability
