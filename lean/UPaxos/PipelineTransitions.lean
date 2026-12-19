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


/-- Field-wise equality of Paxos histories. -/
private theorem paxos_ext {P Q : Paxos A B V}
    (hlt : P.lt = Q.lt) (htopology : P.topology = Q.topology)
    (hepochs : P.epochs = Q.epochs)
    (hfree : P.promisedFree = Q.promisedFree)
    (hprev : P.promisedPrev = Q.promisedPrev)
    (hproposed : P.proposed = Q.proposed)
    (haccepted : P.accepted = Q.accepted)
    (hchosen : P.chosen = Q.chosen)
    (hvalue : P.value = Q.value) : P = Q := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := P
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := Q
  simp only [Paxos.mk.injEq]
  exact ⟨hlt, htopology, hepochs, hfree, hprev, hproposed, haccepted, hchosen, hvalue⟩

/-- The expanded view of a core step is the Paxos-level update of the
expanded history; only the free-promise event needs a propositional
(associativity/commutativity of `Or`) adjustment. -/
private theorem coreStep_expanded (S : StaticProtocol A B V) (H : Pipeline A B V)
    (e : Event A B V) :
    (coreStep S H e).expanded = update S H.expanded e := by
  cases e with
  | multiPromise _ _ _ => exact paxos_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | freePromise i a b =>
    refine paxos_ext rfl rfl rfl ?_ rfl rfl rfl rfl rfl
    funext j x c
    show ((H.core.promisedFree j x c ∨ (j = i ∧ x = a ∧ c = b)) ∨
        ∃ k, k ≤ j ∧ H.suffix k x c) =
      ((H.core.promisedFree j x c ∨ ∃ k, k ≤ j ∧ H.suffix k x c) ∨
        (j = i ∧ x = a ∧ c = b))
    apply propext
    constructor
    · intro h
      rcases h with (h | h) | ⟨k, hk, hs⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨k, hk, hs⟩)
    · intro h
      rcases h with (h | ⟨k, hk, hs⟩) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨k, hk, hs⟩
      · exact Or.inl (Or.inr h)
  | boundPromise _ _ _ _ => exact paxos_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | proposal _ _ _ => exact paxos_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | acceptance _ _ _ => exact paxos_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | choice _ _ => exact paxos_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Generic lifting lemma: a core event whose Paxos-level update of the
expanded history satisfies `CoreInv`, together with the pipeline-level
era/suffix/free/bound obligations, yields the pipeline invariant. -/
private theorem coreStep_inv {S : StaticProtocol A B V} {H : Pipeline A B V} {e : Event A B V}
    (hcore : (update S H.expanded e).CoreInv)
    (eras : ∀ i j, i ≤ j → S.epochs.slot i ≤ S.epochs.slot j)
    (suffix : ∀ j a b, H.suffix j a b →
      S.epochs.ballot b ≤ S.epochs.slot (min j H.known) ∧
      ∀ i c, j ≤ i → S.order.lt c b → ¬ (update S H.core e).accepted i a c)
    (free : ∀ i a b, (update S H.core e).promisedFree i a b →
      S.epochs.ballot b ≤ S.epochs.slot (min i H.known))
    (bound : ∀ i a b c, (update S H.core e).promisedPrev i a b c →
      S.epochs.ballot b ≤ S.epochs.slot (min i H.known)) :
    (coreStep S H e).Inv := by
  refine ⟨?_, eras, suffix, free, bound⟩
  rw [coreStep_expanded]
  exact hcore

/-- The static alignment transfers to the expanded history. -/
private theorem expanded_aligned {S : StaticProtocol A B V} {H : Pipeline A B V}
    (hlt : H.core.lt = S.order.lt) (htopology : H.core.topology = S.topology)
    (hepochs : H.core.epochs = S.epochs) :
    H.expanded.lt = S.order.lt ∧ H.expanded.topology = S.topology ∧
      H.expanded.epochs = S.epochs := by
  refine ⟨?_, ?_, ?_⟩
  · show H.core.lt = S.order.lt
    exact hlt
  · show H.core.topology = S.topology
    exact htopology
  · show H.core.epochs = S.epochs
    exact hepochs

/-- The era-monotonicity obligation frames through the static epochs. -/
private theorem eras_frame {S : StaticProtocol A B V} {H : Pipeline A B V}
    (hepochs : H.core.epochs = S.epochs) (h : H.Inv) :
    ∀ i j, i ≤ j → S.epochs.slot i ≤ S.epochs.slot j := by
  intro i j hij
  have h0 := h.eras i j hij
  rw [hepochs] at h0
  exact h0

/-- The suffix obligation frames when the event adds no acceptance. -/
private theorem suffix_frame {S : StaticProtocol A B V} {H : Pipeline A B V}
    {e : Event A B V}
    (hlt : H.core.lt = S.order.lt) (hepochs : H.core.epochs = S.epochs) (h : H.Inv)
    (frame : ∀ i a b, (update S H.core e).accepted i a b → H.core.accepted i a b) :
    ∀ j a b, H.suffix j a b →
      S.epochs.ballot b ≤ S.epochs.slot (min j H.known) ∧
      ∀ i c, j ≤ i → S.order.lt c b → ¬ (update S H.core e).accepted i a c := by
  intro j a b hs
  have h0 := h.suffix j a b hs
  rw [hepochs, hlt] at h0
  exact ⟨h0.1, fun i c hij hlt' hacc => h0.2 i c hij hlt' (frame i a c hacc)⟩

/-- The free-promise era obligation frames when the event adds no free
promise. -/
private theorem free_frame {S : StaticProtocol A B V} {H : Pipeline A B V}
    {e : Event A B V}
    (hepochs : H.core.epochs = S.epochs) (h : H.Inv)
    (frame : ∀ i a b, (update S H.core e).promisedFree i a b → H.core.promisedFree i a b) :
    ∀ i a b, (update S H.core e).promisedFree i a b →
      S.epochs.ballot b ≤ S.epochs.slot (min i H.known) := by
  intro i a b hp
  have h0 := h.free i a b (frame i a b hp)
  rw [hepochs] at h0
  exact h0

/-- The bound-promise era obligation frames when the event adds no bound
promise. -/
private theorem bound_frame {S : StaticProtocol A B V} {H : Pipeline A B V}
    {e : Event A B V}
    (hepochs : H.core.epochs = S.epochs) (h : H.Inv)
    (frame : ∀ i a b c, (update S H.core e).promisedPrev i a b c → H.core.promisedPrev i a b c) :
    ∀ i a b c, (update S H.core e).promisedPrev i a b c →
      S.epochs.ballot b ≤ S.epochs.slot (min i H.known) := by
  intro i a b c hp
  have h0 := h.bound i a b c (frame i a b c hp)
  rw [hepochs] at h0
  exact h0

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
  have hcore : (update S H.expanded (.freePromise i a b)).CoreInv :=
    (freePromise_inv (Pipeline.core_inv h) (expanded_aligned hlt htopology hepochs)
      noAccept era).core
  have hfree : ∀ j x c, (update S H.core (.freePromise i a b)).promisedFree j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) := by
    intro j x c hp
    rcases hp with hp | ⟨hji, _hxa, hcb⟩
    · have h0 := h.free j x c hp
      rw [hepochs] at h0
      exact h0
    · rw [hcb, hji, Nat.min_eq_left active]
      exact era
  exact coreStep_inv hcore (eras_frame hepochs h)
    (suffix_frame hlt hepochs h (fun _ _ _ h => h)) hfree
    (bound_frame hepochs h (fun _ _ _ _ h => h))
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
  have hcore : (update S H.expanded (.boundPromise i a b c)).CoreInv :=
    (boundPromise_inv (Pipeline.core_inv h) (expanded_aligned hlt htopology hepochs)
      accepted greatest lower valueEq promiseMax era).core
  have hbound : ∀ j x d k, (update S H.core (.boundPromise i a b c)).promisedPrev j x d k →
      S.epochs.ballot d ≤ S.epochs.slot (min j H.known) := by
    intro j x d k hp
    rcases hp with hp | ⟨hji, _hxa, hdb, hkc⟩
    · have h0 := h.bound j x d k hp
      rw [hepochs] at h0
      exact h0
    · rw [hdb, hji, Nat.min_eq_left active]
      exact era
  exact coreStep_inv hcore (eras_frame hepochs h)
    (suffix_frame hlt hepochs h (fun _ _ _ h => h))
    (free_frame hepochs h (fun _ _ _ h => h)) hbound
/-- Add one suffix promise without changing the core history. -/ 
def addMultiPromise (H : Pipeline A B V) (i : Nat) (a : A) (b : B) :
    Pipeline A B V where
  core := H.core
  known := H.known
  suffix := fun j x c => H.suffix j x c ∨ (j = i ∧ x = a ∧ c = b)

/-- A suffix multi-promise preserves the pipeline invariant. The promised
instance is active (`i ≤ known`, so the Isabelle era guard is exactly the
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
  have hcore : (update S H.expanded (.proposal i b v)).CoreInv :=
    (proposal_inv (Pipeline.core_inv h) (expanded_aligned hlt htopology hepochs)
      fresh quorum promises greatest).core
  exact coreStep_inv hcore (eras_frame hepochs h)
    (suffix_frame hlt hepochs h (fun _ _ _ h => h))
    (free_frame hepochs h (fun _ _ _ h => h))
    (bound_frame hepochs h (fun _ _ _ _ h => h))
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
  have hcore : (update S H.expanded (.acceptance i a b)).CoreInv :=
    (acceptance_inv (Pipeline.core_inv h) (expanded_aligned hlt htopology hepochs)
      proposed freeLe boundLe).core
  have hsuffix : ∀ j x c, H.suffix j x c →
      S.epochs.ballot c ≤ S.epochs.slot (min j H.known) ∧
      ∀ j' c', j ≤ j' → S.order.lt c' c →
        ¬ (update S H.core (.acceptance i a b)).accepted j' x c' := by
    intro j x c hs
    have h0 := h.suffix j x c hs
    rw [hepochs, hlt] at h0
    refine ⟨h0.1, ?_⟩
    intro j' c' hjj hlt' hacc
    rcases hacc with hacc | ⟨hji, hxa, hcb⟩
    · exact h0.2 j' c' hjj hlt' hacc
    · have hjj' : j + (j' - j) = j' := Nat.add_sub_cancel' hjj
      have hexp : H.expanded.promisedFree j' x c := by
        have h1 := Pipeline.suffix_unbounded hs (j' - j)
        rw [hjj'] at h1
        exact h1
      have haccb : (update S H.expanded (.acceptance i a b)).accepted j' x c' :=
        Or.inr ⟨hji, hxa, hcb⟩
      exact hcore.free j' x c c' hexp hlt' haccb
  exact coreStep_inv hcore (eras_frame hepochs h) hsuffix
    (free_frame hepochs h (fun _ _ _ h => h))
    (bound_frame hepochs h (fun _ _ _ _ h => h))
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
  have hcore : (update S H.expanded (.choice i b)).CoreInv :=
    (choice_inv (Pipeline.core_inv h) (expanded_aligned hlt htopology hepochs)
      quorum votes epoch).core
  exact coreStep_inv hcore (eras_frame hepochs h)
    (suffix_frame hlt hepochs h (fun _ _ _ h => h))
    (free_frame hepochs h (fun _ _ _ h => h))
    (bound_frame hepochs h (fun _ _ _ _ h => h))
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

/-- One guarded pipeline event step preserves the pipeline invariant and keeps
the core aligned with the fixed protocol. The six constructor cases are the
shared step obligation of the reachability induction and the fused slab. -/ 
private theorem pstep_inv {S : StaticProtocol A B V} {H H' : Pipeline A B V}
    (h : H.Inv)
    (halt : H.core.lt = S.order.lt ∧ H.core.topology = S.topology ∧
      H.core.epochs = S.epochs)
    (hs : PGStep S H H') :
    H'.Inv ∧ H'.core.lt = S.order.lt ∧ H'.core.topology = S.topology ∧
      H'.core.epochs = S.epochs := by
  rcases hs with
    ⟨active, noAccept, era⟩ |
    ⟨active, accepted, greatest, lower, valueEq, promiseMax, era⟩ |
    ⟨fresh, quorum, promises, greatest⟩ |
    ⟨proposed, freeLe, boundLe⟩ |
    ⟨quorum, votes, epoch⟩ |
    ⟨active, noAccept, era⟩
  · exact ⟨pFreePromise_inv h halt active noAccept era, rfl, rfl, rfl⟩
  · exact ⟨pBoundPromise_inv h halt active accepted greatest lower
      valueEq promiseMax era, rfl, rfl, rfl⟩
  · exact ⟨pProposal_inv h halt fresh quorum promises greatest, rfl, rfl, rfl⟩
  · exact ⟨pAcceptance_inv h halt proposed freeLe boundLe, rfl, rfl, rfl⟩
  · exact ⟨pChoice_inv h halt quorum votes epoch, rfl, rfl, rfl⟩
  · rename_i i a b
    exact ⟨multiPromise_inv h i a b active noAccept (by rw [halt.2.2]; exact era),
      halt.1, halt.2.1, halt.2.2⟩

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
  | @step _ _ _ hs ih =>
    obtain ⟨hP, hlt, htopology, hepochs⟩ := ih
    exact pstep_inv hP ⟨hlt, htopology, hepochs⟩ hs

/-- Per-instance agreement holds for every reachable pipeline with no history
premises at the top level. -/
theorem preachable_agreement {S : StaticProtocol A B V} {k : Nat} (hmono : EraMono S)
    {H : Pipeline A B V} (h : PReachable S k H) {i : Nat} {b c : B}
    (hb : H.core.chosen i b) (hc : H.core.chosen i c) :
    H.core.value i b = H.core.value i c :=
  Pipeline.agreement (preachable_inv hmono h).1 hb hc

/-- A fused slab of guarded pipeline steps: the envelope's head event guard is
the entry assertion, each body step is one packed operation through the
ordinary accept path, and the finite operation count gives the tail. The slab
cannot be interrupted mid-fold, so the telescoping collapses the permutation
space: the induction is over the slab, not over interleavings.

This is Hoare's Rule of Iteration (`hoare1969'): {P} at entry, {P ∧ B} S {P}
per body step, {P ∧ ¬B} at exit, with termination from the finite slab length
rather than a loop guard. Paper: paxos-reconf.tex §3.4 "Fully concurrent
configuration changes" (\label{fully-concurrent}, line 1046), 2nd paragraph
(lines 1057-1066): one phase-I quorum of promises for ballot b covers every
instance i ≥ i0, so the whole pipeline is proposed without per-slot phase 1. -/
inductive PFused (S : StaticProtocol A B V) :
    Pipeline A B V → Pipeline A B V → Prop where
  | nil (H : Pipeline A B V) : PFused S H H
  | cons {H H' H'' : Pipeline A B V} :
      PGStep S H H' → PFused S H' H'' → PFused S H H''

/-- Accept the first, accept them all: a fused slab applied to an
invariant-satisfying, aligned pipeline ends invariant-satisfying and aligned.
No era-monotonicity premise is needed; the per-slot preservation and the
finite slab length carry the induction.

Telescoping: if the first slot of the slab is accepted, every later slot is
accepted too (the promise at the head ballot covers them all), so a packed
batch commits in a single round trip instead of stepping through each slot.
Paper: paxos-reconf.tex §3.4 (\label{fully-concurrent}), 2nd paragraph. -/
theorem fused_inv {S : StaticProtocol A B V}
    {H H' : Pipeline A B V} (hf : PFused S H H') (h : H.Inv)
    (halt : H.core.lt = S.order.lt ∧ H.core.topology = S.topology ∧
      H.core.epochs = S.epochs) :
    H'.Inv ∧ H'.core.lt = S.order.lt ∧ H'.core.topology = S.topology ∧
      H'.core.epochs = S.epochs := by
  revert h halt
  induction hf with
  | nil => intro h halt; exact ⟨h, halt⟩
  | cons hs _ ih =>
    intro h halt
    obtain ⟨h1, a1⟩ := pstep_inv h halt hs
    exact ih h1 a1

/-- A fused slab extends any reachable pipeline to a reachable pipeline. -/
theorem fused_reachable {S : StaticProtocol A B V} {k : Nat}
    {H H' : Pipeline A B V} (hf : PFused S H H')
    (hr : PReachable S k H) : PReachable S k H' := by
  revert hr
  induction hf with
  | nil => intro hr; exact hr
  | cons hs _ ih => intro hr; exact ih (PReachable.step hr hs)

end Reachability
