import Mathlib.Data.List.Induction
/-- The invariant behind the Isabelle epoch and configuration sequences:
extending the chosen-value prefix can append knowledge, never revise it. -/
structure AppendOnly (V X : Type) where
  sequence : List V → List X
  append : ∀ values value, ∃ rest, sequence (values ++ [value]) = sequence values ++ rest

namespace AppendOnly
variable {V X : Type} (A : AppendOnly V X)

/-- Every extension preserves the old sequence as a prefix. -/
theorem preservesPrefix (base rest : List V) :
    ∃ suffix, A.sequence (base ++ rest) = A.sequence base ++ suffix := by
  induction rest using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton rest value ih =>
    obtain ⟨old, hold⟩ := ih
    obtain ⟨new, hnew⟩ := A.append (base ++ rest) value
    rw [← List.append_assoc, hnew, hold, List.append_assoc]
    exact ⟨old ++ new, rfl⟩

/-- Two extensions of one known prefix agree on everything that prefix knows. -/
theorem prefix_stable_under_extension {base left right : List V}
    (leftExtends : ∃ rest, left = base ++ rest)
    (rightExtends : ∃ rest, right = base ++ rest)
    {n : Nat} (known : n ≤ (A.sequence base).length) :
    (A.sequence left).take n = (A.sequence right).take n := by
  obtain ⟨rest, rfl⟩ := leftExtends
  obtain ⟨rightRest, rfl⟩ := rightExtends
  obtain ⟨leftSuffix, leftSequence⟩ := A.preservesPrefix base rest
  obtain ⟨rightSuffix, rightSequence⟩ := A.preservesPrefix base rightRest
  rw [leftSequence, rightSequence, List.take_append_of_le_length known,
    List.take_append_of_le_length known]

end AppendOnly
