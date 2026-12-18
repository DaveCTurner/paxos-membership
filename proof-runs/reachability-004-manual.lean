import UPaxos.PromiseTransitions

namespace Reachability
variable {A B V : Type}

/-- A proposal event preserves the invariant when the ballot is previously
unproposed, a phase-I quorum has promised it, and, whenever any collected
report is bound, the proposed value is the value of a greatest bound report. -/
theorem proposal_inv {S : StaticProtocol A B V} {P : Paxos A B V}
    (hP : P.Inv)
    (aligned : P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs)
    {q : A → Prop} {i : Nat} {b : B} {v : V}
    (fresh : ¬ P.proposed i b)
    (quorum : S.topology.QI (S.epochs.ballot b) q)
    (promises : ∀ x, q x → P.promisedFree i x b ∨ ∃ c, P.promisedPrev i x b c)
    (greatest : (∃ x c, q x ∧ P.promisedPrev i x b c) →
      ∃ m, (∃ x, q x ∧ P.promisedPrev i x b m) ∧
        (∀ x c, q x → P.promisedPrev i x b c → ¬ P.lt m c) ∧
        P.value i m = v) :
    (update S P (.proposal i b v)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have horder := hP.core.order
  have hmono := hP.core.ballotEraMono
  have hproposal := hP.core.proposal
  have hchoiceEpoch := hP.core.choiceEpoch
  have hchoice := hP.core.choice
  rw [hlt] at horder
  rw [hlt, hepochs] at hmono
  rw [htopology, hepochs] at hproposal
  rw [hepochs] at hchoiceEpoch
  rw [htopology, hepochs] at hchoice
  have hfreeQ : (update S P (.proposal i b v)).promisedFree = P.promisedFree := rfl
  have hprevQ : (update S P (.proposal i b v)).promisedPrev = P.promisedPrev := rfl
  have hacceptedQ : (update S P (.proposal i b v)).accepted = P.accepted := rfl
  have hchosenQ : (update S P (.proposal i b v)).chosen = P.chosen := rfl
  have hproposedQ : (update S P (.proposal i b v)).proposed =
      (fun j c => P.proposed j c ∨ (j = i ∧ c = b)) := rfl
  have hltQ : (update S P (.proposal i b v)).lt = S.order.lt := rfl
  have hepochsQ : (update S P (.proposal i b v)).epochs = S.epochs := rfl
  have htopologyQ : (update S P (.proposal i b v)).topology = S.topology := rfl
  have hvalueOld : ∀ j c, ¬ (j = i ∧ c = b) →
      (update S P (.proposal i b v)).value j c = P.value j c := by
    intro j c hnc
    simp only [update, hnc, if_false]
  refine ⟨?_, ?_⟩
  · refine {
      order := by simpa only [hltQ] using horder
      ballotEraMono := by simpa only [hltQ, hepochsQ] using hmono
      free := by
        intro j x d c hp hltc hacc
        simp only [hfreeQ, hacceptedQ, hltQ] at hp hltc hacc ⊢
        rw [← hlt] at hltc
        exact hP.core.free j x d c hp hltc hacc
      previous := by
        intro j x d k hp
        simp only [hprevQ, hacceptedQ, hltQ] at hp ⊢
        have old := hP.core.previous j x d k hp
        refine ⟨by simpa only [hlt] using old.1, old.2.1, ?_⟩
        intro e hce heb hacc
        exact old.2.2 e (by simpa only [hlt] using hce) (by simpa only [hlt] using heb) hacc
      proposal := ?_
      acceptance := by
        intro j x d hacc
        simp only [hacceptedQ, hproposedQ] at hacc ⊢
        exact Or.inl (hP.core.acceptance j x d hacc)
      choiceEpoch := by simpa only [hepochsQ, hacceptedQ, hchosenQ] using hchoiceEpoch
      choice := by simpa only [htopologyQ, hepochsQ, hacceptedQ, hchosenQ] using hchoice
      nonemptyI := by simpa only [htopologyQ, ← htopology] using hP.core.nonemptyI
      nonemptyII := by simpa only [htopologyQ, ← htopology] using hP.core.nonemptyII
    }
    intro j d hprop
    simp only [hproposedQ] at hprop
    rcases hprop with hprop | hnew
    · obtain ⟨q', hq', hpromises', hmax'⟩ := hproposal j d hprop
      refine ⟨q', by simpa only [htopologyQ, hepochsQ] using hq', ?_, ?_⟩
      · intro x hx
        rcases hpromises' x hx with hp | hp
        · exact Or.inl hp
        · exact Or.inr hp
      · intro hbound'
        obtain ⟨m, hm, hmax, hval⟩ := hmax' hbound'
        have hlocd : ¬ (j = i ∧ d = b) := by
          intro hloc
          rw [hloc.1, hloc.2] at hprop
          exact fresh hprop
        have hlocm : ¬ (j = i ∧ m = b) := by
          intro hloc
          obtain ⟨x, hx, hprev⟩ := hm
          have hacc := (hP.core.previous j x d m hprev).2.1
          have hpropm := hP.core.acceptance j x m hacc
          rw [hloc.1, hloc.2] at hpropm
          exact fresh hpropm
        refine ⟨m, hm, by simpa only [hlt, hltQ, hprevQ] using hmax, ?_⟩
        rw [hvalueOld j d hlocd, hvalueOld j m hlocm]
        exact hval
    · obtain ⟨hji, hdb⟩ := hnew
      rw [hji, hdb]
      refine ⟨q, by simpa only [htopologyQ, hepochsQ] using quorum, ?_, ?_⟩
      · intro x hx
        rcases promises x hx with hp | hp
        · exact Or.inl hp
        · exact Or.inr hp
      · intro hbound
        obtain ⟨m, hm, hmax, hval⟩ := greatest hbound
        refine ⟨m, hm, by simpa only [hlt, hltQ, hprevQ] using hmax, ?_⟩
        by_cases hmb : m = b
        · subst hmb
          simp only [update, and_self, if_true]
        · rw [hvalueOld i m (fun h => hmb h.2)]
          simp only [update, and_self, if_true]
          exact hval.symm
  · intro j x d hp
    simpa only [hfreeQ, hprevQ, hepochsQ, ← hepochs] using
      hP.promisedTopology j x d hp

#print axioms Reachability.proposal_inv
end Reachability
