import UPaxos.GlobalFrame

namespace Reachability

variable {A B V : Type}

/-- The old core's clauses restated in the protocol's static form: the
alignment equalities are applied once here, not once per transition. -/
private theorem core_S {S : StaticProtocol A B V} {P : Paxos A B V}
    (hc : P.CoreInv)
    (aligned : P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs) :
    (WellFounded S.order.lt ∧
      (∀ x y z, S.order.lt x y → S.order.lt y z → S.order.lt x z) ∧
      (∀ x, ¬ S.order.lt x x) ∧
      (∀ x y, S.order.lt x y ∨ x = y ∨ S.order.lt y x)) ∧
    (∀ b c, S.order.lt c b → S.epochs.ballot c ≤ S.epochs.ballot b) ∧
    (∀ j x b c, P.promisedFree j x b → S.order.lt c b → ¬ P.accepted j x c) ∧
    (∀ j x b c, P.promisedPrev j x b c →
      S.order.lt c b ∧ P.accepted j x c ∧
      ∀ d, S.order.lt c d → S.order.lt d b → ¬ P.accepted j x d) ∧
    (∀ j b, P.proposed j b → ∃ q, S.topology.QI (S.epochs.ballot b) q ∧
      (∀ x, q x → P.promisedFree j x b ∨ ∃ c, P.promisedPrev j x b c) ∧
      ((∃ x c, q x ∧ P.promisedPrev j x b c) →
        ∃ m, (∃ x, q x ∧ P.promisedPrev j x b m) ∧
          (∀ x c, q x → P.promisedPrev j x b c → ¬ S.order.lt m c) ∧
          P.value j b = P.value j m)) ∧
    (∀ j x b, P.accepted j x b → P.proposed j b) ∧
    (∀ j b, P.chosen j b → S.epochs.slot j ≤ S.epochs.ballot b + 1) ∧
    (∀ j b, P.chosen j b → ∃ q, S.topology.QII (S.epochs.slot j) q ∧
      ∀ x, q x → P.accepted j x b) ∧
    (∀ e q, S.topology.QI e q → ∃ x, q x) ∧
    (∀ e q, S.topology.QII e q → ∃ x, q x) := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have horder := hc.order
  have hmono := hc.ballotEraMono
  have hfree := hc.free
  have hprevious := hc.previous
  have hproposal := hc.proposal
  have hacceptance := hc.acceptance
  have hchoiceEpoch := hc.choiceEpoch
  have hchoice := hc.choice
  have hnonemptyI := hc.nonemptyI
  have hnonemptyII := hc.nonemptyII
  rw [hlt] at horder hfree hprevious
  rw [hlt, hepochs] at hmono
  rw [htopology, hepochs, hlt] at hproposal
  rw [hepochs] at hchoiceEpoch
  rw [htopology, hepochs] at hchoice
  rw [htopology] at hnonemptyI hnonemptyII
  exact ⟨horder, hmono, hfree, hprevious, hproposal, hacceptance, hchoiceEpoch, hchoice,
    hnonemptyI, hnonemptyII⟩

/-- Generic lift: the updated history satisfies `Inv` once its per-event
`CoreInv` obligations and the promised-topology clause are supplied; `Inv`
is exactly `CoreInv` plus `promisedTopology`, so this is the whole invariant
side of every transition. -/
private theorem update_inv {S : StaticProtocol A B V} {P : Paxos A B V} {e : Event A B V}
    (hcore : (update S P e).CoreInv)
    (hpt : ∀ j x b, ((update S P e).promisedFree j x b ∨
        ∃ c, (update S P e).promisedPrev j x b c) →
      S.epochs.ballot b ≤ S.epochs.slot j) :
    (update S P e).Inv :=
  ⟨hcore, hpt⟩

/-- A free-promise event preserves the history invariant when the acceptor has
no acceptance in that slot and the promise's ballot era is bounded by the slot. -/
theorem freePromise_inv {S : StaticProtocol A B V} {P : Paxos A B V}
    (hP : P.Inv)
    (aligned : P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs)
    {i : Nat} {a : A} {b : B}
    (noAccept : ∀ c, ¬ P.accepted i a c)
    (era : S.epochs.ballot b ≤ S.epochs.slot i) :
    (update S P (.freePromise i a b)).Inv := by
  obtain ⟨horder, hmono, hfree, hprevious, hproposal, hacceptance, hchoiceEpoch, hchoice,
    hnonemptyI, hnonemptyII⟩ := core_S hP.core aligned
  rcases aligned with ⟨_hlt, _htopology, hepochs⟩
  refine update_inv ?_ ?_
  · refine {
      order := horder, ballotEraMono := hmono, free := ?_, previous := hprevious,
      proposal := ?_, acceptance := hacceptance, choiceEpoch := hchoiceEpoch,
      choice := hchoice, nonemptyI := hnonemptyI, nonemptyII := hnonemptyII
    }
    · intro j x d c hp hltc hacc
      rcases hp with hp | ⟨rfl, rfl, rfl⟩
      · exact hfree j x d c hp hltc hacc
      · exact noAccept c hacc
    · intro j d hprop
      obtain ⟨q, hq, hpromises, hmax⟩ := hproposal j d hprop
      refine ⟨q, hq, ?_, hmax⟩
      intro x hx
      rcases hpromises x hx with hp | ⟨c, hbound⟩
      · exact Or.inl (Or.inl hp)
      · exact Or.inr ⟨c, hbound⟩
  · intro j x d hp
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
  obtain ⟨horder, hmono, hfree, hprevious, hproposal, hacceptance, hchoiceEpoch, hchoice,
    hnonemptyI, hnonemptyII⟩ := core_S hP.core aligned
  rcases aligned with ⟨hlt, _htopology, hepochs⟩
  refine update_inv ?_ ?_
  · refine {
      order := horder, ballotEraMono := hmono, free := hfree, previous := ?_,
      proposal := ?_, acceptance := hacceptance, choiceEpoch := hchoiceEpoch,
      choice := hchoice, nonemptyI := hnonemptyI, nonemptyII := hnonemptyII
    }
    · intro j x d k hp
      rcases hp with hp | ⟨hji, hxa, hdb, hkc⟩
      · exact hprevious j x d k hp
      · rw [hji, hxa, hdb, hkc]
        have lower' : S.order.lt c b := by simpa only [hlt] using lower
        refine ⟨lower', accepted, ?_⟩
        intro e hce heb hae
        rcases greatest e hae with heq | helt
        · rw [heq] at hce
          exact horder.2.2.1 c hce
        · exact horder.2.2.1 e
            (horder.2.1 e c e (by simpa only [hlt] using helt) hce)
    · intro j d hprop
      obtain ⟨q, hq, hpromises, hmax⟩ := hproposal j d hprop
      refine ⟨q, hq, ?_, ?_⟩
      · intro x hx
        rcases hpromises x hx with hp | ⟨k, hbound⟩
        · exact Or.inl hp
        · exact Or.inr ⟨k, Or.inl hbound⟩
      · intro hbound
        by_cases fresh : ∃ x k, q x ∧ (j = i ∧ x = a ∧ d = b ∧ k = c)
        · obtain ⟨x, k, hx, hji, hxa, hdb, hkc⟩ := fresh
          rw [hji, hdb] at ⊢
          rw [hxa] at hx
          refine ⟨c, ⟨a, hx, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩, ?_, valueEq⟩
          · intro x' y hx' hp hltck
            rcases hp with hp | hnew
            · rcases promiseMax x' y hp with heq | helt
              · rw [heq] at hltck
                exact horder.2.2.1 c hltck
              · exact horder.2.2.1 y
                  (horder.2.1 y c y (by simpa only [hlt] using helt) hltck)
            · obtain ⟨_, _, _, hy⟩ := hnew
              rw [hy] at hltck
              exact horder.2.2.1 c hltck
        · have hold : ∃ x k, q x ∧ P.promisedPrev j x d k := by
            rcases hbound with ⟨x, k, hx, hp | hnew⟩
            · exact ⟨x, k, hx, hp⟩
            · exact False.elim (fresh ⟨x, k, hx, hnew⟩)
          obtain ⟨m, ⟨x, hx, hm⟩, hmaxm, hval⟩ := hmax hold
          refine ⟨m, ⟨x, hx, Or.inl hm⟩, ?_, hval⟩
          intro x' k hx' hp
          rcases hp with hp | hnew
          · exact hmaxm x' k hx' hp
          · exact False.elim (fresh ⟨x', k, hx', hnew⟩)
  · intro j x d hp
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
  obtain ⟨horder, hmono, hfree, hprevious, hproposal, hacceptance, hchoiceEpoch, hchoice,
    hnonemptyI, hnonemptyII⟩ := core_S hP.core aligned
  rcases aligned with ⟨hlt, _htopology, hepochs⟩
  have hvalueOld : ∀ j c, ¬ (j = i ∧ c = b) →
      (update S P (.proposal i b v)).value j c = P.value j c := by
    intro j c hnc
    simp only [update, hnc, if_false]
  refine update_inv ?_ ?_
  · refine {
      order := horder, ballotEraMono := hmono, free := hfree, previous := hprevious,
      proposal := ?_, acceptance := ?_, choiceEpoch := hchoiceEpoch, choice := hchoice,
      nonemptyI := hnonemptyI, nonemptyII := hnonemptyII
    }
    · intro j d hprop
      rcases hprop with hprop | ⟨hji, hdb⟩
      · obtain ⟨q, hq, hpromises, hmax⟩ := hproposal j d hprop
        refine ⟨q, hq, hpromises, ?_⟩
        intro hbound
        obtain ⟨m, hm, hmaxm, hval⟩ := hmax hbound
        have hlocd : ¬ (j = i ∧ d = b) := by
          intro hloc
          rw [hloc.1, hloc.2] at hprop
          exact fresh hprop
        have hlocm : ¬ (j = i ∧ m = b) := by
          intro hloc
          obtain ⟨x, hx, hprev⟩ := hm
          have hacc := (hprevious j x d m hprev).2.1
          have hpropm := hacceptance j x m hacc
          rw [hloc.1, hloc.2] at hpropm
          exact fresh hpropm
        refine ⟨m, hm, hmaxm, ?_⟩
        rw [hvalueOld j d hlocd, hvalueOld j m hlocm]
        exact hval
      · rw [hji, hdb]
        refine ⟨q, quorum, promises, ?_⟩
        intro hbound
        obtain ⟨m, hm, hmaxm, hval⟩ := greatest hbound
        have hmaxm' : ∀ x c, q x →
            (update S P (.proposal i b v)).promisedPrev i x b c → ¬ S.order.lt m c :=
          fun x c hx hp => by simpa only [hlt] using hmaxm x c hx hp
        refine ⟨m, hm, hmaxm', ?_⟩
        by_cases hmb : m = b
        · subst hmb
          simp only [update, and_self, if_true]
        · rw [hvalueOld i m (fun h => hmb h.2)]
          simp only [update, and_self, if_true]
          exact hval.symm
    · intro j x d hacc
      exact Or.inl (hacceptance j x d hacc)
  · intro j x d hp
    simpa only [← hepochs] using hP.promisedTopology j x d hp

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
  obtain ⟨horder, hmono, hfree, hprevious, hproposal, hacceptance, hchoiceEpoch, hchoice,
    hnonemptyI, hnonemptyII⟩ := core_S hP.core aligned
  rcases aligned with ⟨hlt, _htopology, hepochs⟩
  refine update_inv ?_ ?_
  · refine {
      order := horder, ballotEraMono := hmono, free := ?_, previous := ?_,
      proposal := hproposal, acceptance := ?_, choiceEpoch := hchoiceEpoch, choice := ?_,
      nonemptyI := hnonemptyI, nonemptyII := hnonemptyII
    }
    · intro j x d c hp hltc hacc
      rcases hacc with hacc | ⟨hji, hxa, hcb⟩
      · exact hfree j x d c hp hltc hacc
      · rw [hji, hxa] at hp
        rw [hcb] at hltc
        rcases freeLe d hp with heq | hltb
        · rw [heq] at hltc
          exact horder.2.2.1 b hltc
        · exact horder.2.2.1 d
            (horder.2.1 d b d (by simpa only [hlt] using hltb) hltc)
    · intro j x d k hp
      have old := hprevious j x d k hp
      refine ⟨old.1, Or.inl old.2.1, ?_⟩
      intro e hce heb hacc
      rcases hacc with hacc | ⟨hji, hxa, hcb⟩
      · exact old.2.2 e hce heb hacc
      · rw [hji, hxa] at hp
        rw [hcb] at hce heb
        rcases boundLe d k hp with heq | hltb
        · rw [heq] at heb
          exact horder.2.2.1 b heb
        · exact horder.2.2.1 b
            (horder.2.1 b d b heb (by simpa only [hlt] using hltb))
    · intro j x d hacc
      rcases hacc with hacc | ⟨hji, hxa, hcb⟩
      · exact hacceptance j x d hacc
      · rw [hji, hcb]
        exact proposed
    · intro j d hchosen
      obtain ⟨q, hq, hacc⟩ := hchoice j d hchosen
      exact ⟨q, hq, fun x hx => Or.inl (hacc x hx)⟩
  · intro j x d hp
    simpa only [← hepochs] using hP.promisedTopology j x d hp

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
  obtain ⟨horder, hmono, hfree, hprevious, hproposal, hacceptance, hchoiceEpoch, hchoice,
    hnonemptyI, hnonemptyII⟩ := core_S hP.core aligned
  rcases aligned with ⟨_hlt, _htopology, hepochs⟩
  refine update_inv ?_ ?_
  · refine {
      order := horder, ballotEraMono := hmono, free := hfree, previous := hprevious,
      proposal := hproposal, acceptance := hacceptance, choiceEpoch := ?_, choice := ?_,
      nonemptyI := hnonemptyI, nonemptyII := hnonemptyII
    }
    · intro j c hchosen
      rcases hchosen with hchosen | ⟨hji, hcb⟩
      · exact hchoiceEpoch j c hchosen
      · rw [hji, hcb]
        exact epoch
    · intro j c hchosen
      rcases hchosen with hchosen | ⟨hji, hcb⟩
      · exact hchoice j c hchosen
      · rw [hji, hcb]
        exact ⟨q, quorum, votes⟩
  · intro j x d hp
    simpa only [← hepochs] using hP.promisedTopology j x d hp

end Reachability
