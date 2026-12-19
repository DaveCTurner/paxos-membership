import UPaxos.Topology

/-- A history of one pipelined Paxos execution, with no bound on instances.
Paper: paxos-reconf.tex §3 "The Paxos algorithm" (\label{paxos-text}, line 842)
for the instance/era/ballot machinery, and the appendix "Consistency of the
Paxos algorithm" (\label{paxos-invariants}, line 1590) for invariants P1-P7. -/
structure Paxos (A : Type) (B V : Type) where
  lt : B → B → Prop
  topology : Topology A
  epochs : Topology.Epochs B
  promisedFree : Nat → A → B → Prop
  promisedPrev : Nat → A → B → B → Prop
  proposed : Nat → B → Prop
  accepted : Nat → A → B → Prop
  chosen : Nat → B → Prop
  value : Nat → B → V

namespace Paxos
variable {A B V : Type} (P : Paxos A B V)

/-- The Synod history visible at one instance. -/
def atSlot (i : Nat) : Synod A B V where
  lt := P.lt
  QI b := P.topology.QI (P.epochs.ballot b)
  QII _ := P.topology.QII (P.epochs.slot i)
  promised := P.promisedFree i
  promisedV := P.promisedPrev i
  proposed := P.proposed i
  accepted := P.accepted i
  chosen := P.chosen i
  v := P.value i

/-- Figure 2's invariants, except that epoch monotonicity and promise topology
are carried separately in the suffix-promise layer. -/
structure CoreInv : Prop where
  order : WellFounded P.lt ∧
    (∀ a b c, P.lt a b → P.lt b c → P.lt a c) ∧
    (∀ a, ¬ P.lt a a) ∧
    (∀ a b, P.lt a b ∨ a = b ∨ P.lt b a)
  ballotEraMono : ∀ b c, P.lt c b → P.epochs.ballot c ≤ P.epochs.ballot b
  free : ∀ i a b c, P.promisedFree i a b → P.lt c b → ¬ P.accepted i a c
  previous : ∀ i a b c, P.promisedPrev i a b c →
    P.lt c b ∧ P.accepted i a c ∧
    ∀ d, P.lt c d → P.lt d b → ¬ P.accepted i a d
  proposal : ∀ i b, P.proposed i b → ∃ q,
    P.topology.QI (P.epochs.ballot b) q ∧
    (∀ a, q a → P.promisedFree i a b ∨ ∃ c, P.promisedPrev i a b c) ∧
    ((∃ a c, q a ∧ P.promisedPrev i a b c) →
      ∃ m, (∃ a, q a ∧ P.promisedPrev i a b m) ∧
        (∀ a c, q a → P.promisedPrev i a b c → ¬ P.lt m c) ∧
        P.value i b = P.value i m)
  acceptance : ∀ i a b, P.accepted i a b → P.proposed i b
  choiceEpoch : ∀ i b, P.chosen i b → P.epochs.slot i ≤ P.epochs.ballot b + 1
  choice : ∀ i b, P.chosen i b →
    ∃ q, P.topology.QII (P.epochs.slot i) q ∧ ∀ a, q a → P.accepted i a b
  nonemptyI : ∀ e q, P.topology.QI e q → ∃ a, q a
  nonemptyII : ∀ e q, P.topology.QII e q → ∃ a, q a

variable {P}

/-- The epoch bound supplied by the promise rules. -/
structure Inv : Prop where
  core : P.CoreInv
  promisedTopology : ∀ i a b,
    (P.promisedFree i a b ∨ ∃ c, P.promisedPrev i a b c) →
    P.epochs.ballot b ≤ P.epochs.slot i

/-- A later proposal must meet a quorum from the choice's epoch. -/
theorem proposal_choice_overlap (h : P.Inv) {i : Nat} {b c : B}
    (proposed : P.proposed i b) (chosen : P.chosen i c) (later : P.lt c b) :
    Frown (P.topology.QI (P.epochs.ballot b))
      (P.topology.QII (P.epochs.slot i)) := by
  obtain ⟨q, quorum, promises, _⟩ := h.core.proposal i b proposed
  obtain ⟨a, ha⟩ := h.core.nonemptyI _ _ quorum
  have bound := h.promisedTopology i a b (promises a ha)
  exact P.topology.overlap h.core.ballotEraMono bound (CoreInv.choiceEpoch h.core i c chosen) later

/-- The Isabelle development reduces every instance to the Synod invariants. -/
theorem atSlot_inv (h : P.Inv) (i : Nat) : (P.atSlot i).Inv where
  s1 := fun _ _ proposed chosen later => proposal_choice_overlap h proposed chosen later
  s2 := h.core.free i
  s3 := h.core.previous i
  s4 := h.core.proposal i
  s5 := h.core.acceptance i
  s6 := fun b chosen => h.core.choice i b chosen

/-- Per-instance agreement holds with no bound on the pipeline. -/
theorem agreement (h : P.Inv) {i : Nat} {b c : B}
    (hb : P.chosen i b) (hc : P.chosen i c) : P.value i b = P.value i c := by
  have order : (P.atSlot i).Order :=
    ⟨h.core.order.1, h.core.order.2.1, h.core.order.2.2.1, h.core.order.2.2.2⟩
  exact Synod.theorem8 order (atSlot_inv h i)
    (fun _ _ quorum => h.core.nonemptyII _ _ quorum) hb hc
