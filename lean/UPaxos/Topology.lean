import UPaxos.Synod

/-- Turner's three quorum overlaps. There is no phase-I/phase-I condition.
Paper: paxos-reconf.tex §2.2 "Per-phase quorums" (\label{per-phase-quorums},
line 816) and the weights appendix (line 1471): same-era and adjacent-era
frowns QI_e ⌢ QII_e ⌢ QII_{e+1}. -/
structure Topology (A : Type) where
  QI : Nat → QSys A
  QII : Nat → QSys A
  same : ∀ e, Frown (QI e) (QII e)
  next : ∀ e, Frown (QI e) (QII (e + 1))

namespace Topology

variable {A : Type} (T : Topology A)

/-- The ballot/instance epoch constraints which Turner uses to reduce each
instance to Synod. The instance era is already chosen in the second premise. -/
structure Epochs (B : Type) where
  ballot : B → Nat
  slot : Nat → Nat

variable {B : Type}

/-- The two possible relationships between a later proposal and a choice. -/
theorem overlap {E : Epochs B} {lt : B → B → Prop}
    (mono : ∀ b c, lt c b → E.ballot c ≤ E.ballot b)
    {i : Nat} {proposal choice : B}
    (proposal_le : E.ballot proposal ≤ E.slot i)
    (choice_le : E.slot i ≤ E.ballot choice + 1)
    (later : lt choice proposal) :
    Frown (T.QI (E.ballot proposal)) (T.QII (E.slot i)) := by
  have earlier : E.ballot choice ≤ E.ballot proposal := mono _ _ later
  rcases Nat.eq_or_lt_of_le proposal_le with same | before
  · rw [← same]
    exact T.same _
  · have next : E.slot i = E.ballot proposal + 1 := by omega
    rw [next]
    exact T.next _

end Topology
