import UPaxos.Paxos

/-- The suffix-promise part of Figure 2. One promise made at `start` applies
at every later instance, which is the mechanism behind unbounded pipelining.
Paper: paxos-reconf.tex §3.4 (\label{fully-concurrent}), 2nd paragraph
(lines 1057-1066) - a phase-I quorum for ballot b covers all instances
i ≥ i0, so no per-slot phase 1 is needed. See `suffix_unbounded`. -/
structure Pipeline (A B V : Type) where
  core : Paxos A B V
  known : Nat
  suffix : Nat → A → B → Prop

namespace Pipeline
variable {A B V : Type} (H : Pipeline A B V)

def expanded : Paxos A B V :=
  { H.core with promisedFree := fun i a b =>
      H.core.promisedFree i a b ∨ ∃ j, j ≤ i ∧ H.suffix j a b }

/-- Figure 2's promise-era and promise-acceptance conditions. -/
structure Inv : Prop where
  core : H.expanded.CoreInv
  eras : ∀ i j, i ≤ j → H.core.epochs.slot i ≤ H.core.epochs.slot j
  suffix : ∀ j a b, H.suffix j a b →
    H.core.epochs.ballot b ≤ H.core.epochs.slot (min j H.known) ∧
    ∀ i c, j ≤ i → H.core.lt c b → ¬ H.core.accepted i a c
  free : ∀ i a b, H.core.promisedFree i a b →
    H.core.epochs.ballot b ≤ H.core.epochs.slot (min i H.known)
  bound : ∀ i a b c, H.core.promisedPrev i a b c →
    H.core.epochs.ballot b ≤ H.core.epochs.slot (min i H.known)

variable {H}

/-- Every kind of promise is bounded by the instance's epoch. -/
theorem promise_epoch (h : H.Inv) {i : Nat} {a : A} {b : B}
    (promise : H.expanded.promisedFree i a b ∨ ∃ c, H.core.promisedPrev i a b c) :
    H.core.epochs.ballot b ≤ H.core.epochs.slot i := by
  rcases promise with (free | ⟨j, earlier, suffix⟩) | ⟨c, bound⟩
  · exact Nat.le_trans (h.free i a b free) (h.eras _ _ (Nat.min_le_left _ _))
  · exact Nat.le_trans (h.suffix j a b suffix).1
      (h.eras _ _ (Nat.le_trans (Nat.min_le_left _ _) earlier))
  · exact Nat.le_trans (h.bound i a b c bound) (h.eras _ _ (Nat.min_le_left _ _))

/-- The suffix machinery supplies Turner’s epoch bound instead of assuming it. -/
theorem core_inv (h : H.Inv) : H.expanded.Inv :=
  { core := h.core
    promisedTopology := fun _ _ _ promise => promise_epoch h promise }

/-- Agreement for the expanded suffix-promise history. -/
theorem agreement (h : H.Inv) {i : Nat} {b c : B}
    (hb : H.core.chosen i b) (hc : H.core.chosen i c) :
    H.core.value i b = H.core.value i c :=
  Paxos.agreement (core_inv h) hb hc

/-- One finite suffix promise is evidence for an arbitrarily distant instance.
This proves the pipelining mechanism, not eventual completion of its slots. -/
theorem suffix_unbounded {j : Nat} {a : A} {b : B}
    (promise : H.suffix j a b) (distance : Nat) :
    H.expanded.promisedFree (j + distance) a b :=
  Or.inr ⟨j, Nat.le_add_right _ _, promise⟩

end Pipeline
