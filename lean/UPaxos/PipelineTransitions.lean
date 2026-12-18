import UPaxos.PromiseTransitions
import UPaxos.Pipeline

namespace Reachability

variable {A B V : Type}

/-- Instance epochs are monotone in the fixed protocol. -/ 
def EraMono (S : StaticProtocol A B V) : Prop :=
  ∀ i j, i ≤ j → S.epochs.slot i ≤ S.epochs.slot j

/-- Apply one core event to a pipeline, keeping the known bound and suffix. -/ 
noncomputable def coreStep (S : StaticProtocol A B V) (H : Pipeline A B V) (e : Event A B V) :
    Pipeline A B V where
  core := update S H.core e
  known := H.known
  suffix := H.suffix

/-- A free-promise core event preserves the pipeline invariant. The promised
instance is active and the acceptor has no acceptance there; the new core
promise gets its pipeline era bound from the active instance. -/ 
theorem pFreePromise_inv {S : StaticProtocol A B V} {H : Pipeline A B V}
    (h : H.Inv)
    (aligned : H.core.lt = S.order.lt ∧ H.core.topology = S.topology ∧
      H.core.epochs = S.epochs)
    {i : Nat} {a : A} {b : B}
    (active : i ≤ H.known)
    (noAccept : ∀ c, ¬ H.core.accepted i a c)
    (era : S.epochs.ballot b ≤ S.epochs.slot i) :
    (coreStep S H (.freePromise i a b)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have hc := h.core
  have horder : WellFounded H.core.lt ∧
      (∀ x y z, H.core.lt x y → H.core.lt y z → H.core.lt x z) ∧
      (∀ x, ¬ H.core.lt x x) ∧
      (∀ x y, H.core.lt x y ∨ x = y ∨ H.core.lt y x) := hc.order
  rw [hlt] at horder
  have hmono : ∀ x y, H.core.lt y x → H.core.epochs.ballot y ≤ H.core.epochs.ballot x :=
    hc.ballotEraMono
  rw [hlt, hepochs] at hmono
  have hprevious : ∀ j x d k, H.core.promisedPrev j x d k →
      H.core.lt k d ∧ H.core.accepted j x k ∧
      ∀ e, H.core.lt k e → H.core.lt e d → ¬ H.core.accepted j x e := hc.previous
  rw [hlt] at hprevious
  have hproposal : ∀ j d, H.core.proposed j d → ∃ q,
      H.core.topology.QI (H.core.epochs.ballot d) q ∧
      (∀ x, q x → H.expanded.promisedFree j x d ∨ ∃ c, H.core.promisedPrev j x d c) ∧
      ((∃ x c, q x ∧ H.core.promisedPrev j x d c) →
        ∃ m, (∃ x, q x ∧ H.core.promisedPrev j x d m) ∧
          (∀ x c, q x → H.core.promisedPrev j x d c → ¬ H.core.lt m c) ∧
          H.core.value j d = H.core.value j m) := hc.proposal
  rw [htopology, hepochs, hlt] at hproposal
  have hacceptance : ∀ j x d, H.core.accepted j x d → H.core.proposed j d := hc.acceptance
  have hchoiceEpoch : ∀ j d, H.core.chosen j d →
      H.core.epochs.slot j ≤ H.core.epochs.ballot d + 1 := hc.choiceEpoch
  rw [hepochs] at hchoiceEpoch
  have hchoice : ∀ j d, H.core.chosen j d → ∃ q,
      H.core.topology.QII (H.core.epochs.slot j) q ∧
      ∀ x, q x → H.core.accepted j x d := hc.choice
  rw [htopology, hepochs] at hchoice
  have heras : ∀ x y, x ≤ y → S.epochs.slot x ≤ S.epochs.slot y := by
    have h0 := h.eras
    rw [hepochs] at h0
    exact h0
  have hbound : ∀ j x c d, H.core.promisedPrev j x c d →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
    have h0 := h.bound
    rw [hepochs] at h0
    exact h0
  have hsuffix : ∀ j x c, H.suffix j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) ∧
      ∀ j' c', j ≤ j' → S.order.lt c' c → ¬ H.core.accepted j' x c' := by
    have h0 := h.suffix
    rw [hepochs, hlt] at h0
    exact h0
  have hnonemptyI : ∀ e q, H.core.topology.QI e q → ∃ x, q x := hc.nonemptyI
  have hnonemptyII : ∀ e q, H.core.topology.QII e q → ∃ x, q x := hc.nonemptyII
  rw [htopology] at hnonemptyI hnonemptyII
  have hltQ : (coreStep S H (.freePromise i a b)).expanded.lt = S.order.lt := rfl
  have htopologyQ : (coreStep S H (.freePromise i a b)).expanded.topology = S.topology := rfl
  have hepochsQ : (coreStep S H (.freePromise i a b)).expanded.epochs = S.epochs := rfl
  have hprevQ : (coreStep S H (.freePromise i a b)).expanded.promisedPrev = H.core.promisedPrev := rfl
  have hproposedQ : (coreStep S H (.freePromise i a b)).expanded.proposed = H.core.proposed := rfl
  have hacceptedQ : (coreStep S H (.freePromise i a b)).expanded.accepted = H.core.accepted := rfl
  have hchosenQ : (coreStep S H (.freePromise i a b)).expanded.chosen = H.core.chosen := rfl
  have hvalueQ : (coreStep S H (.freePromise i a b)).expanded.value = H.core.value := rfl
  refine ⟨?_, heras, hsuffix, ?_, hbound⟩
  · refine {
      order := by simpa only [hltQ] using horder
      ballotEraMono := by simpa only [hltQ, hepochsQ] using hmono
      free := ?_
      previous := by simpa only [hprevQ, hacceptedQ, hltQ] using hprevious
      proposal := by
        intro j d hprop
        have hprop' : H.core.proposed j d := hprop
        obtain ⟨q, hq, hpromises, hmax⟩ := hproposal j d hprop'
        refine ⟨q, hq, ?_, ?_⟩
        · intro x hx
          rcases hpromises x hx with hp | hp
          · rcases hp with hp | ⟨k, hkj, hs⟩
            · have hcorep : (coreStep S H (.freePromise i a b)).core.promisedFree j x d :=
                Or.inl hp
              have hpnew : (coreStep S H (.freePromise i a b)).expanded.promisedFree j x d :=
                Or.inl hcorep
              exact Or.inl hpnew
            · have hs' : (coreStep S H (.freePromise i a b)).suffix k x d := hs
              have hpnew : (coreStep S H (.freePromise i a b)).expanded.promisedFree j x d :=
                Or.inr ⟨k, hkj, hs'⟩
              exact Or.inl hpnew
          · exact Or.inr hp
        · intro hbound'
          obtain ⟨m, hm, hmaxm, hval⟩ := hmax hbound'
          exact ⟨m, hm, hmaxm, hval⟩
      acceptance := by simpa only [hacceptedQ, hproposedQ] using hacceptance
      choiceEpoch := by simpa only [hepochsQ, hchosenQ] using hchoiceEpoch
      choice := by simpa only [htopologyQ, hepochsQ, hacceptedQ, hchosenQ] using hchoice
      nonemptyI := by simpa only [htopologyQ] using hnonemptyI
      nonemptyII := by simpa only [htopologyQ] using hnonemptyII
    }
    · intro j x d c hp hltc hacc
      rw [hltQ, ← hlt] at hltc
      have hp' : (H.core.promisedFree j x d ∨ (j = i ∧ x = a ∧ d = b)) ∨
          (∃ k, k ≤ j ∧ H.suffix k x d) := hp
      rcases hp' with (hp' | hp') | ⟨k, hkj, hs⟩
      · have hold : H.expanded.promisedFree j x d := Or.inl hp'
        exact hc.free j x d c hold hltc hacc
      · obtain ⟨rfl, rfl, rfl⟩ := hp'
        exact noAccept c hacc
      · have hold : H.expanded.promisedFree j x d := Or.inr ⟨k, hkj, hs⟩
        exact hc.free j x d c hold hltc hacc
  · intro j x c hp
    have hfree0 : ∀ j x c, H.core.promisedFree j x c →
        S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
      have h0 := h.free
      rw [hepochs] at h0
      exact h0
    have hp' : H.core.promisedFree j x c ∨ (j = i ∧ x = a ∧ c = b) := hp
    rcases hp' with hp' | ⟨hji, hxa, hcb⟩
    · exact hfree0 j x c hp'
    · rw [hcb]
      show S.epochs.ballot b ≤ S.epochs.slot (min j H.known)
      rw [hji, Nat.min_eq_left active]
      exact era

/-- A bound-promise core event preserves the pipeline invariant. The payload
report is accepted, greatest, strictly below the promise, tied to the proposal
value, and maximal among that ballot's earlier reports; the promised instance
is active. -/ 
theorem pBoundPromise_inv {S : StaticProtocol A B V} {H : Pipeline A B V}
    (h : H.Inv)
    (aligned : H.core.lt = S.order.lt ∧ H.core.topology = S.topology ∧
      H.core.epochs = S.epochs)
    {i : Nat} {a : A} {b c : B}
    (active : i ≤ H.known)
    (accepted : H.core.accepted i a c)
    (greatest : ∀ d, H.core.accepted i a d → d = c ∨ H.core.lt d c)
    (lower : H.core.lt c b)
    (valueEq : H.core.value i b = H.core.value i c)
    (promiseMax : ∀ x k, H.core.promisedPrev i x b k → k = c ∨ H.core.lt k c)
    (era : S.epochs.ballot b ≤ S.epochs.slot i) :
    (coreStep S H (.boundPromise i a b c)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have hc := h.core
  have horder : WellFounded H.core.lt ∧
      (∀ x y z, H.core.lt x y → H.core.lt y z → H.core.lt x z) ∧
      (∀ x, ¬ H.core.lt x x) ∧
      (∀ x y, H.core.lt x y ∨ x = y ∨ H.core.lt y x) := hc.order
  rw [hlt] at horder
  have hmono : ∀ x y, H.core.lt y x → H.core.epochs.ballot y ≤ H.core.epochs.ballot x :=
    hc.ballotEraMono
  rw [hlt, hepochs] at hmono
  have hprevious : ∀ j x d k, H.core.promisedPrev j x d k →
      H.core.lt k d ∧ H.core.accepted j x k ∧
      ∀ e, H.core.lt k e → H.core.lt e d → ¬ H.core.accepted j x e := hc.previous
  rw [hlt] at hprevious
  have hproposal : ∀ j d, H.core.proposed j d → ∃ q,
      H.core.topology.QI (H.core.epochs.ballot d) q ∧
      (∀ x, q x → H.expanded.promisedFree j x d ∨ ∃ c', H.core.promisedPrev j x d c') ∧
      ((∃ x c', q x ∧ H.core.promisedPrev j x d c') →
        ∃ m, (∃ x, q x ∧ H.core.promisedPrev j x d m) ∧
          (∀ x c', q x → H.core.promisedPrev j x d c' → ¬ H.core.lt m c') ∧
          H.core.value j d = H.core.value j m) := hc.proposal
  rw [htopology, hepochs, hlt] at hproposal
  have hacceptance : ∀ j x d, H.core.accepted j x d → H.core.proposed j d := hc.acceptance
  have hchoiceEpoch : ∀ j d, H.core.chosen j d →
      H.core.epochs.slot j ≤ H.core.epochs.ballot d + 1 := hc.choiceEpoch
  rw [hepochs] at hchoiceEpoch
  have hchoice : ∀ j d, H.core.chosen j d → ∃ q,
      H.core.topology.QII (H.core.epochs.slot j) q ∧
      ∀ x, q x → H.core.accepted j x d := hc.choice
  rw [htopology, hepochs] at hchoice
  have hnonemptyI : ∀ e q, H.core.topology.QI e q → ∃ x, q x := hc.nonemptyI
  have hnonemptyII : ∀ e q, H.core.topology.QII e q → ∃ x, q x := hc.nonemptyII
  rw [htopology] at hnonemptyI hnonemptyII
  have heras : ∀ x y, x ≤ y → S.epochs.slot x ≤ S.epochs.slot y := by
    have h0 := h.eras
    rw [hepochs] at h0
    exact h0
  have hfree0 : ∀ j x c, H.core.promisedFree j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
    have h0 := h.free
    rw [hepochs] at h0
    exact h0
  have hbound0 : ∀ j x c d, H.core.promisedPrev j x c d →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
    have h0 := h.bound
    rw [hepochs] at h0
    exact h0
  have hsuffix : ∀ j x c, H.suffix j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) ∧
      ∀ j' c', j ≤ j' → S.order.lt c' c → ¬ H.core.accepted j' x c' := by
    have h0 := h.suffix
    rw [hepochs, hlt] at h0
    exact h0
  have hltQ : (coreStep S H (.boundPromise i a b c)).expanded.lt = S.order.lt := rfl
  have htopologyQ : (coreStep S H (.boundPromise i a b c)).expanded.topology = S.topology := rfl
  have hepochsQ : (coreStep S H (.boundPromise i a b c)).expanded.epochs = S.epochs := rfl
  have hprevQ : (coreStep S H (.boundPromise i a b c)).expanded.promisedPrev =
      (fun j x d k => H.core.promisedPrev j x d k ∨ (j = i ∧ x = a ∧ d = b ∧ k = c)) := rfl
  have hproposedQ : (coreStep S H (.boundPromise i a b c)).expanded.proposed = H.core.proposed := rfl
  have hacceptedQ : (coreStep S H (.boundPromise i a b c)).expanded.accepted = H.core.accepted := rfl
  have hchosenQ : (coreStep S H (.boundPromise i a b c)).expanded.chosen = H.core.chosen := rfl
  have hvalueQ : (coreStep S H (.boundPromise i a b c)).expanded.value = H.core.value := rfl
  refine ⟨?_, heras, hsuffix, hfree0, ?_⟩
  · refine {
      order := by simpa only [hltQ] using horder
      ballotEraMono := by simpa only [hltQ, hepochsQ] using hmono
      free := by
        intro j x d c' hp hltc hacc
        rw [hltQ, ← hlt] at hltc
        have hp' : H.expanded.promisedFree j x d := hp
        exact hc.free j x d c' hp' hltc hacc
      previous := ?_
      proposal := ?_
      acceptance := by simpa only [hacceptedQ, hproposedQ] using hacceptance
      choiceEpoch := by simpa only [hepochsQ, hchosenQ] using hchoiceEpoch
      choice := by simpa only [htopologyQ, hepochsQ, hacceptedQ, hchosenQ] using hchoice
      nonemptyI := by simpa only [htopologyQ] using hnonemptyI
      nonemptyII := by simpa only [htopologyQ] using hnonemptyII
    }
    · intro j x d k hp
      simp only [hprevQ] at hp
      rcases hp with hp | ⟨hj, hx, hd, hk⟩
      · have old := hprevious j x d k hp
        refine ⟨old.1, old.2.1, ?_⟩
        intro e hce heb hacc
        exact old.2.2 e hce heb hacc
      · rw [hj, hx, hd, hk]
        refine ⟨by simpa only [hltQ, hlt] using lower, accepted, ?_⟩
        intro e hce heb hae
        rcases greatest e hae with heq | helt
        · subst e
          exact (horder.2.2.1 c) hce
        · exact (horder.2.2.1 c) (horder.2.1 c e c
            hce (by simpa only [hlt] using helt))
    · intro j d hprop
      have hprop' : H.core.proposed j d := hprop
      obtain ⟨q, hq, hpromises, hmax⟩ := hproposal j d hprop'
      refine ⟨q, hq, ?_, ?_⟩
      · intro x hx
        rcases hpromises x hx with hp | ⟨k, hbound⟩
        · exact Or.inl hp
        · exact Or.inr ⟨k, Or.inl hbound⟩
      · intro hbound'
        by_cases fresh : ∃ x k, q x ∧ (j = i ∧ x = a ∧ d = b ∧ k = c)
        · obtain ⟨x, k, hx, hj, hxa, hd, hk⟩ := fresh
          subst j
          subst x
          subst d
          subst k
          refine ⟨c, ⟨a, hx, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩, ?_, valueEq⟩
          · intro x y hx' hp hltck
            rw [hltQ] at hltck
            rcases hp with hp | hnew
            · rcases promiseMax x y hp with heq | helt
              · subst y
                exact (horder.2.2.1 c) hltck
              · exact (horder.2.2.1 y) (horder.2.1 y c y
                  (by simpa only [hlt] using helt) hltck)
            · obtain ⟨_, _, _, hy⟩ := hnew
              subst y
              exact (horder.2.2.1 c) hltck
        · have hold : ∃ x k, q x ∧ H.core.promisedPrev j x d k := by
            rcases hbound' with ⟨x, k, hx, hp | hnew⟩
            · exact ⟨x, k, hx, hp⟩
            · exact False.elim (fresh ⟨x, k, hx, hnew⟩)
          obtain ⟨m, ⟨x, hx, hm⟩, hmaxm, hval⟩ := hmax hold
          refine ⟨m, ⟨x, hx, Or.inl hm⟩, ?_, hval⟩
          intro x k hx' hp
          rcases hp with hp | hnew
          · exact hmaxm x k hx' hp
          · exact False.elim (fresh ⟨x, k, hx', hnew⟩)
  · intro j x d k hp
    have hp' : H.core.promisedPrev j x d k ∨ (j = i ∧ x = a ∧ d = b ∧ k = c) := hp
    rcases hp' with hp' | ⟨hj, _hx, hd, _hk⟩
    · exact hbound0 j x d k hp'
    · rw [hj, hd]
      show S.epochs.ballot b ≤ S.epochs.slot (min i H.known)
      rw [Nat.min_eq_left active]
      exact era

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

/-- A proposal core event preserves the pipeline invariant. The ballot is
previously unproposed, a phase-I quorum promised it (free promises may be
suffix promises, which is the pipelining mechanism), and any greatest bound
report fixes the proposed value. -/ 
theorem pProposal_inv {S : StaticProtocol A B V} {H : Pipeline A B V}
    (h : H.Inv)
    (aligned : H.core.lt = S.order.lt ∧ H.core.topology = S.topology ∧
      H.core.epochs = S.epochs)
    {q : A → Prop} {i : Nat} {b : B} {v : V}
    (fresh : ¬ H.core.proposed i b)
    (quorum : S.topology.QI (S.epochs.ballot b) q)
    (promises : ∀ x, q x → H.expanded.promisedFree i x b ∨ ∃ c, H.core.promisedPrev i x b c)
    (greatest : (∃ x c, q x ∧ H.core.promisedPrev i x b c) →
      ∃ m, (∃ x, q x ∧ H.core.promisedPrev i x b m) ∧
        (∀ x c, q x → H.core.promisedPrev i x b c → ¬ H.core.lt m c) ∧
        H.core.value i m = v) :
    (coreStep S H (.proposal i b v)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have hc := h.core
  have horder : WellFounded H.core.lt ∧
      (∀ x y z, H.core.lt x y → H.core.lt y z → H.core.lt x z) ∧
      (∀ x, ¬ H.core.lt x x) ∧
      (∀ x y, H.core.lt x y ∨ x = y ∨ H.core.lt y x) := hc.order
  rw [hlt] at horder
  have hmono : ∀ x y, H.core.lt y x → H.core.epochs.ballot y ≤ H.core.epochs.ballot x :=
    hc.ballotEraMono
  rw [hlt, hepochs] at hmono
  have hprevious : ∀ j x d k, H.core.promisedPrev j x d k →
      H.core.lt k d ∧ H.core.accepted j x k ∧
      ∀ e, H.core.lt k e → H.core.lt e d → ¬ H.core.accepted j x e := hc.previous
  rw [hlt] at hprevious
  have hproposal : ∀ j d, H.core.proposed j d → ∃ q,
      H.core.topology.QI (H.core.epochs.ballot d) q ∧
      (∀ x, q x → H.expanded.promisedFree j x d ∨ ∃ c, H.core.promisedPrev j x d c) ∧
      ((∃ x c, q x ∧ H.core.promisedPrev j x d c) →
        ∃ m, (∃ x, q x ∧ H.core.promisedPrev j x d m) ∧
          (∀ x c, q x → H.core.promisedPrev j x d c → ¬ H.core.lt m c) ∧
          H.core.value j d = H.core.value j m) := hc.proposal
  rw [htopology, hepochs, hlt] at hproposal
  have hacceptance : ∀ j x d, H.core.accepted j x d → H.core.proposed j d := hc.acceptance
  have hchoiceEpoch : ∀ j d, H.core.chosen j d →
      H.core.epochs.slot j ≤ H.core.epochs.ballot d + 1 := hc.choiceEpoch
  rw [hepochs] at hchoiceEpoch
  have hchoice : ∀ j d, H.core.chosen j d → ∃ q,
      H.core.topology.QII (H.core.epochs.slot j) q ∧
      ∀ x, q x → H.core.accepted j x d := hc.choice
  rw [htopology, hepochs] at hchoice
  have hnonemptyI : ∀ e q, H.core.topology.QI e q → ∃ x, q x := hc.nonemptyI
  have hnonemptyII : ∀ e q, H.core.topology.QII e q → ∃ x, q x := hc.nonemptyII
  rw [htopology] at hnonemptyI hnonemptyII
  have heras : ∀ x y, x ≤ y → S.epochs.slot x ≤ S.epochs.slot y := by
    have h0 := h.eras
    rw [hepochs] at h0
    exact h0
  have hfree0 : ∀ j x c, H.core.promisedFree j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
    have h0 := h.free
    rw [hepochs] at h0
    exact h0
  have hbound0 : ∀ j x c d, H.core.promisedPrev j x c d →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
    have h0 := h.bound
    rw [hepochs] at h0
    exact h0
  have hsuffix : ∀ j x c, H.suffix j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) ∧
      ∀ j' c', j ≤ j' → S.order.lt c' c → ¬ H.core.accepted j' x c' := by
    have h0 := h.suffix
    rw [hepochs, hlt] at h0
    exact h0
  have hltQ : (coreStep S H (.proposal i b v)).expanded.lt = S.order.lt := rfl
  have htopologyQ : (coreStep S H (.proposal i b v)).expanded.topology = S.topology := rfl
  have hepochsQ : (coreStep S H (.proposal i b v)).expanded.epochs = S.epochs := rfl
  have hproposedQ : (coreStep S H (.proposal i b v)).expanded.proposed =
      (fun j c => H.core.proposed j c ∨ (j = i ∧ c = b)) := rfl
  have hvalueOld : ∀ j c, ¬ (j = i ∧ c = b) →
      (coreStep S H (.proposal i b v)).expanded.value j c = H.core.value j c := by
    intro j c hnc
    show (update S H.core (.proposal i b v)).value j c = H.core.value j c
    simp only [update, hnc, if_false]
  have hvalueNew : (coreStep S H (.proposal i b v)).expanded.value i b = v := by
    show (update S H.core (.proposal i b v)).value i b = v
    simp only [update, and_self, if_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine {
      order := by simpa only [hltQ] using horder
      ballotEraMono := by simpa only [hltQ, hepochsQ] using hmono
      free := by
        intro j x d c hp hltc hacc
        rw [hltQ, ← hlt] at hltc
        have hp' : H.expanded.promisedFree j x d := hp
        exact hc.free j x d c hp' hltc hacc
      previous := by
        intro j x d k hp
        have hp' : H.core.promisedPrev j x d k := hp
        exact hprevious j x d k hp'
      proposal := ?_
      acceptance := by
        intro j x d hacc
        have hacc' : H.core.accepted j x d := hacc
        exact Or.inl (hacceptance j x d hacc')
      choiceEpoch := by
        intro j d hchosen
        have hchosen' : H.core.chosen j d := hchosen
        exact hchoiceEpoch j d hchosen'
      choice := by
        intro j d hchosen
        have hchosen' : H.core.chosen j d := hchosen
        obtain ⟨q, hq, hacc⟩ := hchoice j d hchosen'
        refine ⟨q, hq, ?_⟩
        intro x hx
        exact hacc x hx
      nonemptyI := by simpa only [htopologyQ] using hnonemptyI
      nonemptyII := by simpa only [htopologyQ] using hnonemptyII
    }
    intro j d hprop
    have hprop' : H.core.proposed j d ∨ (j = i ∧ d = b) := hprop
    rcases hprop' with hprop' | ⟨hji, hdb⟩
    · obtain ⟨q', hq', hpromises', hmax'⟩ := hproposal j d hprop'
      refine ⟨q', hq', ?_, ?_⟩
      · intro x hx
        rcases hpromises' x hx with hp | hp
        · exact Or.inl hp
        · exact Or.inr hp
      · intro hbound'
        obtain ⟨m, hm, hmax, hval⟩ := hmax' hbound'
        have hlocd : ¬ (j = i ∧ d = b) := by
          intro hloc
          rw [hloc.1, hloc.2] at hprop'
          exact fresh hprop'
        have hlocm : ¬ (j = i ∧ m = b) := by
          intro hloc
          obtain ⟨x, hx, hprev⟩ := hm
          have haccm := (hprevious j x d m hprev).2.1
          have hpropm := hacceptance j x m haccm
          rw [hloc.1, hloc.2] at hpropm
          exact fresh hpropm
        refine ⟨m, hm, hmax, ?_⟩
        rw [hvalueOld j d hlocd, hvalueOld j m hlocm]
        exact hval
    · rw [hji, hdb]
      refine ⟨q, quorum, ?_, ?_⟩
      · intro x hx
        rcases promises x hx with hp | hp
        · exact Or.inl hp
        · exact Or.inr hp
      · intro hbound'
        obtain ⟨m, hm, hmax, hval⟩ := greatest hbound'
        have hmax' : ∀ x c, q x →
            (coreStep S H (.proposal i b v)).expanded.promisedPrev i x b c →
            ¬ (coreStep S H (.proposal i b v)).expanded.lt m c := by
          intro x c' hx hp
          have hp' : H.core.promisedPrev i x b c' := hp
          rw [hltQ, ← hlt]
          exact hmax x c' hx hp'
        refine ⟨m, hm, hmax', ?_⟩
        by_cases hmb : m = b
        · subst m
          rfl
        · rw [hvalueNew, hvalueOld i m (fun hc => hmb hc.2)]
          exact hval.symm

  · exact heras
  · intro j x c hs
    exact hsuffix j x c hs
  · intro j x c hp
    exact hfree0 j x c hp
  · intro j x c d hp
    exact hbound0 j x c d hp

/-- An acceptance core event preserves the pipeline invariant. The ballot is
already proposed and every promise by that acceptor in that slot — including
suffix promises — is at or below the accepted ballot. -/ 
theorem pAcceptance_inv {S : StaticProtocol A B V} {H : Pipeline A B V}
    (h : H.Inv)
    (aligned : H.core.lt = S.order.lt ∧ H.core.topology = S.topology ∧
      H.core.epochs = S.epochs)
    {i : Nat} {a : A} {b : B}
    (proposed : H.core.proposed i b)
    (freeLe : ∀ c, H.expanded.promisedFree i a c → c = b ∨ H.core.lt c b)
    (boundLe : ∀ c d, H.core.promisedPrev i a c d → c = b ∨ H.core.lt c b) :
    (coreStep S H (.acceptance i a b)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have hc := h.core
  have horder : WellFounded H.core.lt ∧
      (∀ x y z, H.core.lt x y → H.core.lt y z → H.core.lt x z) ∧
      (∀ x, ¬ H.core.lt x x) ∧
      (∀ x y, H.core.lt x y ∨ x = y ∨ H.core.lt y x) := hc.order
  rw [hlt] at horder
  have hmono : ∀ x y, H.core.lt y x → H.core.epochs.ballot y ≤ H.core.epochs.ballot x :=
    hc.ballotEraMono
  rw [hlt, hepochs] at hmono
  have hprevious : ∀ j x d k, H.core.promisedPrev j x d k →
      H.core.lt k d ∧ H.core.accepted j x k ∧
      ∀ e, H.core.lt k e → H.core.lt e d → ¬ H.core.accepted j x e := hc.previous
  rw [hlt] at hprevious
  have hproposal : ∀ j d, H.core.proposed j d → ∃ q,
      H.core.topology.QI (H.core.epochs.ballot d) q ∧
      (∀ x, q x → H.expanded.promisedFree j x d ∨ ∃ c, H.core.promisedPrev j x d c) ∧
      ((∃ x c, q x ∧ H.core.promisedPrev j x d c) →
        ∃ m, (∃ x, q x ∧ H.core.promisedPrev j x d m) ∧
          (∀ x c, q x → H.core.promisedPrev j x d c → ¬ H.core.lt m c) ∧
          H.core.value j d = H.core.value j m) := hc.proposal
  rw [htopology, hepochs, hlt] at hproposal
  have hacceptance : ∀ j x d, H.core.accepted j x d → H.core.proposed j d := hc.acceptance
  have hchoiceEpoch : ∀ j d, H.core.chosen j d →
      H.core.epochs.slot j ≤ H.core.epochs.ballot d + 1 := hc.choiceEpoch
  rw [hepochs] at hchoiceEpoch
  have hchoice : ∀ j d, H.core.chosen j d → ∃ q,
      H.core.topology.QII (H.core.epochs.slot j) q ∧
      ∀ x, q x → H.core.accepted j x d := hc.choice
  rw [htopology, hepochs] at hchoice
  have hnonemptyI : ∀ e q, H.core.topology.QI e q → ∃ x, q x := hc.nonemptyI
  have hnonemptyII : ∀ e q, H.core.topology.QII e q → ∃ x, q x := hc.nonemptyII
  rw [htopology] at hnonemptyI hnonemptyII
  have heras : ∀ x y, x ≤ y → S.epochs.slot x ≤ S.epochs.slot y := by
    have h0 := h.eras
    rw [hepochs] at h0
    exact h0
  have hfree0 : ∀ j x c, H.core.promisedFree j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
    have h0 := h.free
    rw [hepochs] at h0
    exact h0
  have hbound0 : ∀ j x c d, H.core.promisedPrev j x c d →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
    have h0 := h.bound
    rw [hepochs] at h0
    exact h0
  have hsuffix : ∀ j x c, H.suffix j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) ∧
      ∀ j' c', j ≤ j' → S.order.lt c' c → ¬ H.core.accepted j' x c' := by
    have h0 := h.suffix
    rw [hepochs, hlt] at h0
    exact h0
  have hltQ : (coreStep S H (.acceptance i a b)).expanded.lt = S.order.lt := rfl
  have htopologyQ : (coreStep S H (.acceptance i a b)).expanded.topology = S.topology := rfl
  have hepochsQ : (coreStep S H (.acceptance i a b)).expanded.epochs = S.epochs := rfl
  have hacceptedQ : (coreStep S H (.acceptance i a b)).expanded.accepted =
      (fun j x c => H.core.accepted j x c ∨ (j = i ∧ x = a ∧ c = b)) := rfl
  have hproposedQ : (coreStep S H (.acceptance i a b)).expanded.proposed = H.core.proposed := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine {
      order := by simpa only [hltQ] using horder
      ballotEraMono := by simpa only [hltQ, hepochsQ] using hmono
      free := ?_
      previous := ?_
      proposal := by
        intro j d hprop
        have hprop' : H.core.proposed j d := hprop
        obtain ⟨q', hq', hpromises', hmax'⟩ := hproposal j d hprop'
        refine ⟨q', hq', ?_, ?_⟩
        · intro x hx
          rcases hpromises' x hx with hp | hp
          · exact Or.inl hp
          · exact Or.inr hp
        · intro hbound'
          obtain ⟨m, hm, hmax, hval⟩ := hmax' hbound'
          exact ⟨m, hm, hmax, hval⟩
      acceptance := ?_
      choiceEpoch := by
        intro j d hchosen
        have hchosen' : H.core.chosen j d := hchosen
        exact hchoiceEpoch j d hchosen'
      choice := by
        intro j d hchosen
        have hchosen' : H.core.chosen j d := hchosen
        obtain ⟨q, hq, hacc⟩ := hchoice j d hchosen'
        refine ⟨q, hq, ?_⟩
        intro x hx
        simp only [hacceptedQ]
        exact Or.inl (hacc x hx)
      nonemptyI := by simpa only [htopologyQ] using hnonemptyI
      nonemptyII := by simpa only [htopologyQ] using hnonemptyII
    }
    · intro j x d c hp hltc hacc
      have hacc' : H.core.accepted j x c ∨ (j = i ∧ x = a ∧ c = b) := hacc
      rcases hacc' with hacc' | ⟨hji, hxa, hcb⟩
      · rw [hltQ, ← hlt] at hltc
        have hp' : H.expanded.promisedFree j x d := hp
        exact hc.free j x d c hp' hltc hacc'
      · rw [hltQ] at hltc
        rw [hji, hxa] at hp
        rw [hcb] at hltc
        have hp' : H.expanded.promisedFree i a d := hp
        rcases freeLe d hp' with heq | hlt'
        · subst d
          exact (horder.2.2.1 b) hltc
        · exact (horder.2.2.1 d) (horder.2.1 d b d
            (by simpa only [hlt] using hlt') hltc)
    · intro j x d k hp
      have hp' : H.core.promisedPrev j x d k := hp
      have old := hprevious j x d k hp'
      refine ⟨old.1, ?_, ?_⟩
      · exact Or.inl old.2.1
      · intro e hce heb hacc
        have hacc' : H.core.accepted j x e ∨ (j = i ∧ x = a ∧ e = b) := hacc
        rcases hacc' with hacc' | ⟨hji, hxa, hcb⟩
        · exact old.2.2 e hce heb hacc'
        · rw [hji, hxa] at hp'
          rw [hcb] at hce heb
          rcases boundLe d k hp' with heq | hlt'
          · subst d
            exact (horder.2.2.1 b) heb
          · exact (horder.2.2.1 b) (horder.2.1 b d b
              heb (by simpa only [hlt] using hlt'))
    · intro j x d hacc
      have hacc' : H.core.accepted j x d ∨ (j = i ∧ x = a ∧ d = b) := hacc
      rcases hacc' with hacc' | ⟨hji, _, hdb⟩
      · exact hacceptance j x d hacc'
      · rw [hji, hdb]
        exact proposed

  · exact heras
  · intro j x c hs
    have hs' : H.suffix j x c := hs
    refine ⟨?_, ?_⟩
    · exact (hsuffix j x c hs').1
    · intro j' c' hjj' hltc' hacc
      have hacc' : H.core.accepted j' x c' ∨ (j' = i ∧ x = a ∧ c' = b) := hacc
      rcases hacc' with hacc' | ⟨hj'i, hxa, hc'b⟩
      · exact (hsuffix j x c hs').2 j' c' hjj' hltc' hacc'
      · subst j'
        subst x
        subst c'
        have hp' : H.expanded.promisedFree i a c := Or.inr ⟨j, hjj', hs'⟩
        rcases freeLe c hp' with heq | hltcb
        · subst c
          exact (horder.2.2.1 b) hltc'
        · exact (horder.2.2.1 b) (horder.2.1 b c b
            hltc' (by simpa only [hlt] using hltcb))
  · intro j x c hp
    exact hfree0 j x c hp
  · intro j x c d hp
    exact hbound0 j x c d hp

/-- A choice core event preserves the pipeline invariant when a phase-II quorum
of the slot's epoch has accepted the ballot and the slot's epoch is at most
one above the ballot's era. -/ 
theorem pChoice_inv {S : StaticProtocol A B V} {H : Pipeline A B V}
    (h : H.Inv)
    (aligned : H.core.lt = S.order.lt ∧ H.core.topology = S.topology ∧
      H.core.epochs = S.epochs)
    {q : A → Prop} {i : Nat} {b : B}
    (quorum : S.topology.QII (S.epochs.slot i) q)
    (votes : ∀ x, q x → H.core.accepted i x b)
    (epoch : S.epochs.slot i ≤ S.epochs.ballot b + 1) :
    (coreStep S H (.choice i b)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have hc := h.core
  have horder : WellFounded H.core.lt ∧
      (∀ x y z, H.core.lt x y → H.core.lt y z → H.core.lt x z) ∧
      (∀ x, ¬ H.core.lt x x) ∧
      (∀ x y, H.core.lt x y ∨ x = y ∨ H.core.lt y x) := hc.order
  rw [hlt] at horder
  have hmono : ∀ x y, H.core.lt y x → H.core.epochs.ballot y ≤ H.core.epochs.ballot x :=
    hc.ballotEraMono
  rw [hlt, hepochs] at hmono
  have hprevious : ∀ j x d k, H.core.promisedPrev j x d k →
      H.core.lt k d ∧ H.core.accepted j x k ∧
      ∀ e, H.core.lt k e → H.core.lt e d → ¬ H.core.accepted j x e := hc.previous
  rw [hlt] at hprevious
  have hproposal : ∀ j d, H.core.proposed j d → ∃ q,
      H.core.topology.QI (H.core.epochs.ballot d) q ∧
      (∀ x, q x → H.expanded.promisedFree j x d ∨ ∃ c, H.core.promisedPrev j x d c) ∧
      ((∃ x c, q x ∧ H.core.promisedPrev j x d c) →
        ∃ m, (∃ x, q x ∧ H.core.promisedPrev j x d m) ∧
          (∀ x c, q x → H.core.promisedPrev j x d c → ¬ H.core.lt m c) ∧
          H.core.value j d = H.core.value j m) := hc.proposal
  rw [htopology, hepochs, hlt] at hproposal
  have hacceptance : ∀ j x d, H.core.accepted j x d → H.core.proposed j d := hc.acceptance
  have hchoiceEpoch : ∀ j d, H.core.chosen j d →
      H.core.epochs.slot j ≤ H.core.epochs.ballot d + 1 := hc.choiceEpoch
  rw [hepochs] at hchoiceEpoch
  have hchoice : ∀ j d, H.core.chosen j d → ∃ q,
      H.core.topology.QII (H.core.epochs.slot j) q ∧
      ∀ x, q x → H.core.accepted j x d := hc.choice
  rw [htopology, hepochs] at hchoice
  have hnonemptyI : ∀ e q, H.core.topology.QI e q → ∃ x, q x := hc.nonemptyI
  have hnonemptyII : ∀ e q, H.core.topology.QII e q → ∃ x, q x := hc.nonemptyII
  rw [htopology] at hnonemptyI hnonemptyII
  have heras : ∀ x y, x ≤ y → S.epochs.slot x ≤ S.epochs.slot y := by
    have h0 := h.eras
    rw [hepochs] at h0
    exact h0
  have hfree0 : ∀ j x c, H.core.promisedFree j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
    have h0 := h.free
    rw [hepochs] at h0
    exact h0
  have hbound0 : ∀ j x c d, H.core.promisedPrev j x c d →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
    have h0 := h.bound
    rw [hepochs] at h0
    exact h0
  have hsuffix : ∀ j x c, H.suffix j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) ∧
      ∀ j' c', j ≤ j' → S.order.lt c' c → ¬ H.core.accepted j' x c' := by
    have h0 := h.suffix
    rw [hepochs, hlt] at h0
    exact h0
  have hltQ : (coreStep S H (.choice i b)).expanded.lt = S.order.lt := rfl
  have htopologyQ : (coreStep S H (.choice i b)).expanded.topology = S.topology := rfl
  have hepochsQ : (coreStep S H (.choice i b)).expanded.epochs = S.epochs := rfl
  have hchosenQ : (coreStep S H (.choice i b)).expanded.chosen =
      (fun j c => H.core.chosen j c ∨ (j = i ∧ c = b)) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine {
      order := by simpa only [hltQ] using horder
      ballotEraMono := by simpa only [hltQ, hepochsQ] using hmono
      free := by
        intro j x d c hp hltc hacc
        rw [hltQ, ← hlt] at hltc
        have hp' : H.expanded.promisedFree j x d := hp
        exact hc.free j x d c hp' hltc hacc
      previous := by
        intro j x d k hp
        have hp' : H.core.promisedPrev j x d k := hp
        exact hprevious j x d k hp'
      proposal := by
        intro j d hprop
        have hprop' : H.core.proposed j d := hprop
        obtain ⟨q', hq', hpromises', hmax'⟩ := hproposal j d hprop'
        refine ⟨q', hq', ?_, ?_⟩
        · intro x hx
          rcases hpromises' x hx with hp | hp
          · exact Or.inl hp
          · exact Or.inr hp
        · intro hbound'
          obtain ⟨m, hm, hmax, hval⟩ := hmax' hbound'
          exact ⟨m, hm, hmax, hval⟩
      acceptance := by
        intro j x d hacc
        have hacc' : H.core.accepted j x d := hacc
        exact hacceptance j x d hacc'
      choiceEpoch := ?_
      choice := ?_
      nonemptyI := by simpa only [htopologyQ] using hnonemptyI
      nonemptyII := by simpa only [htopologyQ] using hnonemptyII
    }
    · intro j d hchosen
      have hchosen' : H.core.chosen j d ∨ (j = i ∧ d = b) := hchosen
      rcases hchosen' with hchosen' | ⟨hji, hdb⟩
      · exact hchoiceEpoch j d hchosen'
      · rw [hji, hdb]
        exact epoch
    · intro j d hchosen
      have hchosen' : H.core.chosen j d ∨ (j = i ∧ d = b) := hchosen
      rcases hchosen' with hchosen' | ⟨hji, hdb⟩
      · obtain ⟨q, hq, hacc⟩ := hchoice j d hchosen'
        exact ⟨q, hq, hacc⟩
      · rw [hji, hdb]
        exact ⟨q, quorum, votes⟩

  · exact heras
  · intro j x c hs
    exact hsuffix j x c hs
  · intro j x c hp
    exact hfree0 j x c hp
  · intro j x c d hp
    exact hbound0 j x c d hp

/-- One guarded pipeline event step. Each constructor carries exactly the
guards of the corresponding pipeline transition theorem. -/ 
inductive PGStep (S : StaticProtocol A B V) :
    Pipeline A B V → Pipeline A B V → Prop where
  | freePromise {H : Pipeline A B V} {i : Nat} {a : A} {b : B}
      (active : i ≤ H.known)
      (noAccept : ∀ c, ¬ H.core.accepted i a c)
      (era : S.epochs.ballot b ≤ S.epochs.slot i) :
      PGStep S H (coreStep S H (.freePromise i a b))
  | boundPromise {H : Pipeline A B V} {i : Nat} {a : A} {b c : B}
      (active : i ≤ H.known)
      (accepted : H.core.accepted i a c)
      (greatest : ∀ d, H.core.accepted i a d → d = c ∨ H.core.lt d c)
      (lower : H.core.lt c b)
      (valueEq : H.core.value i b = H.core.value i c)
      (promiseMax : ∀ x k, H.core.promisedPrev i x b k → k = c ∨ H.core.lt k c)
      (era : S.epochs.ballot b ≤ S.epochs.slot i) :
      PGStep S H (coreStep S H (.boundPromise i a b c))
  | proposal {H : Pipeline A B V} {q : A → Prop} {i : Nat} {b : B} {v : V}
      (fresh : ¬ H.core.proposed i b)
      (quorum : S.topology.QI (S.epochs.ballot b) q)
      (promises : ∀ x, q x → H.expanded.promisedFree i x b ∨
        ∃ c, H.core.promisedPrev i x b c)
      (greatest : (∃ x c, q x ∧ H.core.promisedPrev i x b c) →
        ∃ m, (∃ x, q x ∧ H.core.promisedPrev i x b m) ∧
          (∀ x c, q x → H.core.promisedPrev i x b c → ¬ H.core.lt m c) ∧
          H.core.value i m = v) :
      PGStep S H (coreStep S H (.proposal i b v))
  | acceptance {H : Pipeline A B V} {i : Nat} {a : A} {b : B}
      (proposed : H.core.proposed i b)
      (freeLe : ∀ c, H.expanded.promisedFree i a c → c = b ∨ H.core.lt c b)
      (boundLe : ∀ c d, H.core.promisedPrev i a c d → c = b ∨ H.core.lt c b) :
      PGStep S H (coreStep S H (.acceptance i a b))
  | choice {H : Pipeline A B V} {q : A → Prop} {i : Nat} {b : B}
      (quorum : S.topology.QII (S.epochs.slot i) q)
      (votes : ∀ x, q x → H.core.accepted i x b)
      (epoch : S.epochs.slot i ≤ S.epochs.ballot b + 1) :
      PGStep S H (coreStep S H (.choice i b))
  | multiPromise {H : Pipeline A B V} {i : Nat} {a : A} {b : B}
      (active : i ≤ H.known)
      (noAccept : ∀ j c, i ≤ j → ¬ H.core.accepted j a c)
      (era : S.epochs.ballot b ≤ S.epochs.slot i) :
      PGStep S H (addMultiPromise H i a b)

/-- The reachable pipelines: the empty suffix over the empty history at a
fixed known bound, then guarded pipeline steps. -/ 
inductive PReachable (S : StaticProtocol A B V) (k : Nat) :
    Pipeline A B V → Prop where
  | empty : PReachable S k
      { core := emptyHistory S, known := k, suffix := fun _ _ _ => False }
  | step {H H' : Pipeline A B V} : PReachable S k H → PGStep S H H' →
      PReachable S k H'

/-- The base pipeline satisfies the pipeline invariant whenever the fixed
protocol has monotone instance epochs. -/ 
theorem pempty_inv {S : StaticProtocol A B V} (hmono : EraMono S) (k : Nat) :
    ({ core := emptyHistory S, known := k, suffix := fun _ _ _ => False } :
      Pipeline A B V).Inv := by
  have hc := (emptyHistory_inv S).core
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine {
      order := by exact hc.order
      ballotEraMono := by exact hc.ballotEraMono
      free := by
        intro i a b c hp _hltc _hacc
        have hp' : (emptyHistory S).promisedFree i a b ∨
            (∃ j, j ≤ i ∧ (fun _ _ _ => False) j a b) := hp
        rcases hp' with hp | ⟨_j, _hji, hs⟩
        · exact False.elim hp
        · exact False.elim hs
      previous := by
        intro i a b c hp
        exact False.elim hp
      proposal := by
        intro i b hprop
        exact False.elim hprop
      acceptance := by
        intro i a b hacc
        exact False.elim hacc
      choiceEpoch := by
        intro i b hchosen
        exact False.elim hchosen
      choice := by
        intro i b hchosen
        exact False.elim hchosen
      nonemptyI := by exact hc.nonemptyI
      nonemptyII := by exact hc.nonemptyII
    }
  · intro i j hij
    exact hmono i j hij
  · intro j x c hs
    exact False.elim hs
  · intro j x c hp
    exact False.elim hp
  · intro j x c d hp
    exact False.elim hp

/-- Every reachable pipeline satisfies the pipeline invariant, and its core
uses the fixed protocol's static fields. -/ 
theorem preachable_inv {S : StaticProtocol A B V} {k : Nat} (hmono : EraMono S)
    {H : Pipeline A B V} (h : PReachable S k H) :
    H.Inv ∧ H.core.lt = S.order.lt ∧ H.core.topology = S.topology ∧
      H.core.epochs = S.epochs := by
  induction h with
  | empty => exact ⟨pempty_inv hmono k, rfl, rfl, rfl⟩
  | @step H' _ _ hs ih =>
    obtain ⟨hP, hlt, htopology, hepochs⟩ := ih
    have aligned : H'.core.lt = S.order.lt ∧ H'.core.topology = S.topology ∧
        H'.core.epochs = S.epochs := ⟨hlt, htopology, hepochs⟩
    rcases hs with
      ⟨active, noAccept, era⟩ |
      ⟨active, accepted, greatest, lower, valueEq, promiseMax, era⟩ |
      ⟨fresh, quorum, promises, greatest⟩ |
      ⟨proposed, freeLe, boundLe⟩ |
      ⟨quorum, votes, epoch⟩ |
      ⟨active, noAccept, era⟩
    · exact ⟨pFreePromise_inv hP aligned active noAccept era, rfl, rfl, rfl⟩
    · exact ⟨pBoundPromise_inv hP aligned active accepted greatest lower
        valueEq promiseMax era, rfl, rfl, rfl⟩
    · exact ⟨pProposal_inv hP aligned fresh quorum promises greatest, rfl, rfl, rfl⟩
    · exact ⟨pAcceptance_inv hP aligned proposed freeLe boundLe, rfl, rfl, rfl⟩
    · exact ⟨pChoice_inv hP aligned quorum votes epoch, rfl, rfl, rfl⟩
    · rename_i i a b
      exact ⟨multiPromise_inv hP i a b active noAccept (by rw [hepochs]; exact era),
        hlt, htopology, hepochs⟩

/-- Per-instance agreement holds for every reachable pipeline with no history
premises at the top level. -/ 
theorem preachable_agreement {S : StaticProtocol A B V} {k : Nat} (hmono : EraMono S)
    {H : Pipeline A B V} (h : PReachable S k H) {i : Nat} {b c : B}
    (hb : H.core.chosen i b) (hc : H.core.chosen i c) :
    H.core.value i b = H.core.value i c :=
  Pipeline.agreement (preachable_inv hmono h).1 hb hc

end Reachability
