import UPaxos.Synod

/-- A concrete ballot for the paper’s liveness ballot-existence requirement:
configuration era first, then a round within that era. -/
abbrev Ballot := Nat × Nat

/-- Era-first lexicographic order. -/
def ballotLt (a b : Ballot) : Prop := Prod.Lex (· < ·) (· < ·) a b

/-- A ballot’s configuration era. -/
def era (b : Ballot) : Nat := b.1

/-- The order needed by the Synod proof. -/
structure Order : Prop where
  wf : WellFounded ballotLt
  trans : ∀ a b c, ballotLt a b → ballotLt b c → ballotLt a c
  irrefl : ∀ a, ¬ ballotLt a a
  total : ∀ a b, ballotLt a b ∨ a = b ∨ ballotLt b a

theorem ballotOrder : Order where
  wf := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  trans := by
    intro a b c ab bc
    cases ab with
    | left _ _ h => cases bc with
      | left _ _ h' => exact Prod.Lex.left _ _ (Nat.lt_trans h h')
      | right _ h' => exact Prod.Lex.left _ _ h
    | right _ h => cases bc with
      | left _ _ h' => exact Prod.Lex.left _ _ h'
      | right _ h' => exact Prod.Lex.right _ (Nat.lt_trans h h')
  irrefl := by
    intro a h
    cases h with
    | left _ _ h => exact Nat.lt_irrefl _ h
    | right _ h => exact Nat.lt_irrefl _ h
  total := by
    intro a b
    rcases a with ⟨era, round⟩
    rcases b with ⟨era', round'⟩
    rcases Nat.lt_trichotomy era era' with lower | equal | higher
    · exact Or.inl (Prod.Lex.left _ _ lower)
    · subst era'
      rcases Nat.lt_trichotomy round round' with lower | equal | higher
      · exact Or.inl (Prod.Lex.right _ lower)
      · exact Or.inr (Or.inl (by rw [equal]))
      · exact Or.inr (Or.inr (Prod.Lex.right _ higher))
    · exact Or.inr (Or.inr (Prod.Lex.left _ _ higher))

/-- A later ballot never belongs to an earlier configuration era. -/
theorem era_mono {b c : Ballot} (later : ballotLt c b) : era c ≤ era b := by
  cases later with
  | left _ _ h => exact Nat.le_of_lt h
  | right _ _ => exact Nat.le_refl _

/-- Every era has arbitrarily large ballots. -/
theorem next_ballot (b : Ballot) (e : Nat) (above : era b ≤ e) :
    ∃ c, ballotLt b c ∧ era c = e := by
  refine ⟨(e, b.2 + 1), ?_, rfl⟩
  rcases Nat.eq_or_lt_of_le above with equal | lower
  · subst e
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ lower
