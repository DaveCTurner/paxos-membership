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

/-- A bound-promise event preserves the invariant. Its payload is accepted,
greatest at that acceptor and instance, and strictly below the promised ballot.
The value guard ties the report to the proposal ballot's value, and the report
guard bounds every earlier bound report for the same ballot; the acceptor-local
greatest condition alone cannot bound other acceptors' reports. -/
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

/-- A choice event preserves the invariant when a phase-II quorum of the
slot's epoch has accepted the ballot and the slot's epoch is at most one
above the ballot's era. -/
theorem choice_inv {S : StaticProtocol A B V} {P : Paxos A B V}
    (hP : P.Inv)
    (aligned : P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs)
    {q : A → Prop} {i : Nat} {b : B}
    (quorum : S.topology.QII (S.epochs.slot i) q)
    (votes : ∀ x, q x → P.accepted i x b)
    (epoch : S.epochs.slot i ≤ S.epochs.ballot b + 1) :
    (update S P (.choice i b)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have horder := hP.core.order
  have hmono := hP.core.ballotEraMono
  have hfree := hP.core.free
  have hprevious := hP.core.previous
  have hproposal := hP.core.proposal
  have hacceptance := hP.core.acceptance
  have hchoiceEpoch := hP.core.choiceEpoch
  have hchoice := hP.core.choice
  rw [hlt] at horder
  rw [hlt, hepochs] at hmono
  rw [htopology, hepochs] at hproposal
  rw [hepochs] at hchoiceEpoch
  rw [htopology, hepochs] at hchoice
  have hfreeQ : (update S P (.choice i b)).promisedFree = P.promisedFree := rfl
  have hprevQ : (update S P (.choice i b)).promisedPrev = P.promisedPrev := rfl
  have hacceptedQ : (update S P (.choice i b)).accepted = P.accepted := rfl
  have hproposedQ : (update S P (.choice i b)).proposed = P.proposed := rfl
  have hchosenQ : (update S P (.choice i b)).chosen =
      (fun j c => P.chosen j c ∨ (j = i ∧ c = b)) := rfl
  have hvalueQ : (update S P (.choice i b)).value = P.value := rfl
  have hltQ : (update S P (.choice i b)).lt = S.order.lt := rfl
  have hepochsQ : (update S P (.choice i b)).epochs = S.epochs := rfl
  have htopologyQ : (update S P (.choice i b)).topology = S.topology := rfl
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
      acceptance := by
        intro j x d hacc
        simpa only [hacceptedQ, hproposedQ] using hacceptance j x d hacc
      choiceEpoch := by
        intro j c hchosen
        simp only [hchosenQ] at hchosen
        rcases hchosen with hchosen | ⟨hji, hcb⟩
        · simpa only [hepochsQ] using hchoiceEpoch j c hchosen
        · rw [hji, hcb]
          simpa only [hepochsQ] using epoch
      choice := by
        intro j c hchosen
        simp only [hchosenQ] at hchosen
        rcases hchosen with hchosen | ⟨hji, hcb⟩
        · obtain ⟨q', hq', hacc⟩ := hchoice j c hchosen
          refine ⟨q', by simpa only [htopologyQ, hepochsQ] using hq', ?_⟩
          intro x hx
          simp only [hacceptedQ]
          exact hacc x hx
        · rw [hji, hcb]
          refine ⟨q, by simpa only [htopologyQ, hepochsQ] using quorum, ?_⟩
          intro x hx
          simp only [hacceptedQ]
          exact votes x hx
      nonemptyI := by simpa only [htopologyQ, ← htopology] using hP.core.nonemptyI
      nonemptyII := by simpa only [htopologyQ, ← htopology] using hP.core.nonemptyII
    }
    · intro j x d c hp hltc hacc
      simp only [hfreeQ, hacceptedQ, hltQ] at hp hltc hacc ⊢
      rw [← hlt] at hltc
      exact hfree j x d c hp hltc hacc
    · intro j x d k hp
      simp only [hprevQ, hacceptedQ, hltQ] at hp ⊢
      have old := hprevious j x d k hp
      refine ⟨by simpa only [hlt] using old.1, old.2.1, ?_⟩
      intro e hce heb hacc
      exact old.2.2 e (by simpa only [hlt] using hce) (by simpa only [hlt] using heb) hacc
  · intro j x d hp
    simpa only [hfreeQ, hprevQ, hepochsQ, ← hepochs] using
      hP.promisedTopology j x d hp

end Reachability
