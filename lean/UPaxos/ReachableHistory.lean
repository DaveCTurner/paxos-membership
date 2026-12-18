import UPaxos.PromiseTransitions

namespace Reachability

variable {A B V : Type}

/-- The multi-promise event has no history effect at the Paxos level: it only
normalizes the static fields, so it preserves the invariant under alignment. -/ 
theorem multi_noop_inv {S : StaticProtocol A B V} {P : Paxos A B V}
    (hP : P.Inv)
    (aligned : P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs)
    {i : Nat} {a : A} {b : B} :
    (update S P (.multiPromise i a b)).Inv := by
  rcases aligned with ⟨hlt, htopology, hepochs⟩
  have hc := hP.core
  have horder := hc.order
  have hmono := hc.ballotEraMono
  have hproposal := hc.proposal
  have hchoiceEpoch := hc.choiceEpoch
  have hchoice := hc.choice
  rw [hlt] at horder
  rw [hlt, hepochs] at hmono
  rw [htopology, hepochs] at hproposal
  rw [hepochs] at hchoiceEpoch
  rw [htopology, hepochs] at hchoice
  have hltQ : (update S P (.multiPromise i a b)).lt = S.order.lt := rfl
  have htopologyQ : (update S P (.multiPromise i a b)).topology = S.topology := rfl
  have hepochsQ : (update S P (.multiPromise i a b)).epochs = S.epochs := rfl
  have hfreeQ : (update S P (.multiPromise i a b)).promisedFree = P.promisedFree := rfl
  have hprevQ : (update S P (.multiPromise i a b)).promisedPrev = P.promisedPrev := rfl
  have hproposedQ : (update S P (.multiPromise i a b)).proposed = P.proposed := rfl
  have hacceptedQ : (update S P (.multiPromise i a b)).accepted = P.accepted := rfl
  have hchosenQ : (update S P (.multiPromise i a b)).chosen = P.chosen := rfl
  have hvalueQ : (update S P (.multiPromise i a b)).value = P.value := rfl
  refine ⟨?_, ?_⟩
  · refine {
      order := by simpa only [hltQ] using horder
      ballotEraMono := by simpa only [hltQ, hepochsQ] using hmono
      free := by simpa only [hfreeQ, hacceptedQ, hltQ, ← hlt] using hc.free
      previous := by simpa only [hprevQ, hacceptedQ, hltQ, ← hlt] using hc.previous
      proposal := by
        simpa only [hproposedQ, htopologyQ, hepochsQ, hfreeQ, hprevQ, hvalueQ, hltQ, ← hlt]
          using hproposal
      acceptance := by simpa only [hacceptedQ, hproposedQ] using hc.acceptance
      choiceEpoch := by simpa only [hepochsQ, hchosenQ] using hchoiceEpoch
      choice := by simpa only [htopologyQ, hepochsQ, hacceptedQ, hchosenQ] using hchoice
      nonemptyI := by simpa only [htopologyQ, ← htopology] using hc.nonemptyI
      nonemptyII := by simpa only [htopologyQ, ← htopology] using hc.nonemptyII
    }
  · intro j x d hp
    simpa only [hfreeQ, hprevQ, hepochsQ, ← hepochs] using
      hP.promisedTopology j x d hp

/-- One guarded global event step. Each constructor carries exactly the guards
of the corresponding transition theorem, so every `GStep` preserves `Inv`. -/ 
inductive GStep (S : StaticProtocol A B V) : Paxos A B V → Paxos A B V → Prop where
  | freePromise {P : Paxos A B V} {i : Nat} {a : A} {b : B}
      (noAccept : ∀ c, ¬ P.accepted i a c)
      (era : S.epochs.ballot b ≤ S.epochs.slot i) :
      GStep S P (update S P (.freePromise i a b))
  | boundPromise {P : Paxos A B V} {i : Nat} {a : A} {b c : B}
      (accepted : P.accepted i a c)
      (greatest : ∀ d, P.accepted i a d → d = c ∨ P.lt d c)
      (lower : P.lt c b)
      (valueEq : P.value i b = P.value i c)
      (promiseMax : ∀ x k, P.promisedPrev i x b k → k = c ∨ P.lt k c)
      (era : S.epochs.ballot b ≤ S.epochs.slot i) :
      GStep S P (update S P (.boundPromise i a b c))
  | proposal {P : Paxos A B V} {q : A → Prop} {i : Nat} {b : B} {v : V}
      (fresh : ¬ P.proposed i b)
      (quorum : S.topology.QI (S.epochs.ballot b) q)
      (promises : ∀ x, q x → P.promisedFree i x b ∨ ∃ c, P.promisedPrev i x b c)
      (greatest : (∃ x c, q x ∧ P.promisedPrev i x b c) →
        ∃ m, (∃ x, q x ∧ P.promisedPrev i x b m) ∧
          (∀ x c, q x → P.promisedPrev i x b c → ¬ P.lt m c) ∧
          P.value i m = v) :
      GStep S P (update S P (.proposal i b v))
  | acceptance {P : Paxos A B V} {i : Nat} {a : A} {b : B}
      (proposed : P.proposed i b)
      (freeLe : ∀ c, P.promisedFree i a c → c = b ∨ P.lt c b)
      (boundLe : ∀ c d, P.promisedPrev i a c d → c = b ∨ P.lt c b) :
      GStep S P (update S P (.acceptance i a b))
  | choice {P : Paxos A B V} {q : A → Prop} {i : Nat} {b : B}
      (quorum : S.topology.QII (S.epochs.slot i) q)
      (votes : ∀ x, q x → P.accepted i x b)
      (epoch : S.epochs.slot i ≤ S.epochs.ballot b + 1) :
      GStep S P (update S P (.choice i b))
  | multiPromise {P : Paxos A B V} {i : Nat} {a : A} {b : B} :
      GStep S P (update S P (.multiPromise i a b))

/-- The reachable global histories: the empty history and every finite chain of
guarded event steps. -/ 
inductive Reachable (S : StaticProtocol A B V) : Paxos A B V → Prop where
  | empty : Reachable S (emptyHistory S)
  | step {P Q : Paxos A B V} : Reachable S P → GStep S P Q → Reachable S Q

/-- Every reachable global history satisfies the Paxos invariant and uses the
fixed protocol's static fields. -/ 
theorem reachable_inv {S : StaticProtocol A B V} {P : Paxos A B V}
    (h : Reachable S P) :
    P.Inv ∧ P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs := by
  induction h with
  | empty => exact ⟨emptyHistory_inv S, rfl, rfl, rfl⟩
  | @step P' Q' _ hs ih =>
    obtain ⟨hP, hlt, htopology, hepochs⟩ := ih
    have aligned : P'.lt = S.order.lt ∧ P'.topology = S.topology ∧ P'.epochs = S.epochs :=
      ⟨hlt, htopology, hepochs⟩
    rcases hs with
      ⟨noAccept, era⟩ | ⟨accepted, greatest, lower, valueEq, promiseMax, era⟩ |
      ⟨fresh, quorum, promises, greatest⟩ | ⟨proposed, freeLe, boundLe⟩ |
      ⟨quorum, votes, epoch⟩ | ⟨i, a, b⟩
    · exact ⟨freePromise_inv hP aligned noAccept era, rfl, rfl, rfl⟩
    · exact ⟨boundPromise_inv hP aligned accepted greatest lower valueEq promiseMax era,
        rfl, rfl, rfl⟩
    · exact ⟨proposal_inv hP aligned fresh quorum promises greatest, rfl, rfl, rfl⟩
    · exact ⟨acceptance_inv hP aligned proposed freeLe boundLe, rfl, rfl, rfl⟩
    · exact ⟨choice_inv hP aligned quorum votes epoch, rfl, rfl, rfl⟩
    · exact ⟨multi_noop_inv hP aligned, rfl, rfl, rfl⟩

/-- Per-instance agreement holds for every reachable global history with no
history premises at the top level. -/ 
theorem reachable_agreement {S : StaticProtocol A B V} {P : Paxos A B V}
    (h : Reachable S P) {i : Nat} {b c : B}
    (hb : P.chosen i b) (hc : P.chosen i c) :
    P.value i b = P.value i c :=
  Paxos.agreement (reachable_inv h).1 hb hc

end Reachability
