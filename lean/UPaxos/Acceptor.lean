import UPaxos.Synod

/-- Lamport's acceptor: `none` is the absent highest vote. -/
structure Acceptor (V : Type) where
  maxBal : Nat
  last : Option (Nat × V)
  deriving Inhabited

def initial (V : Type) : Acceptor V := ⟨0, none⟩

/-- Phase 1b: a strictly higher ballot raises the floor and reports the last vote. -/
def promise (s : Acceptor V) (b : Nat) : Option (Acceptor V) :=
  if s.maxBal < b then some { s with maxBal := b } else none

/-- Phase 2b: an equal or higher ballot votes and raises the floor. -/
def accept (s : Acceptor V) (b : Nat) (v : V) : Option (Acceptor V) :=
  if s.maxBal ≤ b then some ⟨b, some (b, v)⟩ else none

/-- Message predicates emitted by this acceptor. -/
structure History (V : Type) where
  free : Nat → Prop
  bound : Nat → Nat → V → Prop
  voted : Nat → V → Prop

namespace Acceptor

inductive Trace {V : Type} : Acceptor V → History V → Prop where
  | init : Trace (initial V) ⟨fun _ => False, fun _ _ _ => False, fun _ _ => False⟩
  | promise {s : Acceptor V} {h : History V} {b : Nat} {s'} :
      Trace s h → promise s b = some s' →
      Trace s' { h with
        free := fun p => (p = b ∧ s.last = none) ∨ h.free p
        bound := fun p q v => (p = b ∧ s.last = some (q, v)) ∨ h.bound p q v }
  | accept {s : Acceptor V} {h : History V} {b : Nat} {v : V} {s'} :
      Trace s h → accept s b v = some s' →
      Trace s' { h with voted := fun p w => (p = b ∧ w = v) ∨ h.voted p w }

/-- The Isabelle S2/S3 invariants for a promise at ballot `b`. -/
def SafeReport {V : Type} (h : History V) (b : Nat) (last : Option (Nat × V)) : Prop :=
  match last with
  | none => ∀ c v, c < b → ¬ h.voted c v
  | some (c, v) => c < b ∧ h.voted c v ∧
      ∀ d w, c < d → d < b → ¬ h.voted d w

/-- `last` is exactly the greatest vote in the history. -/
def LastVote {V : Type} (h : History V) (last : Option (Nat × V)) : Prop :=
  match last with
  | none => ∀ b v, ¬ h.voted b v
  | some (b, v) => h.voted b v ∧ ∀ c w, h.voted c w → c ≤ b

structure Sound (s : Acceptor V) (h : History V) : Prop where
  last : LastVote h s.last
  floor : ∀ b v, h.voted b v → b ≤ s.maxBal
  freeFloor : ∀ b, h.free b → b ≤ s.maxBal
  boundFloor : ∀ b c v, h.bound b c v → b ≤ s.maxBal
  free : ∀ b, h.free b → SafeReport h b none
  bound : ∀ b c v, h.bound b c v → SafeReport h b (some (c, v))

/-- A promise with no vote is free; a promise with a vote is bound to it. -/
theorem current_safe {V : Type} (s : Acceptor V) (h : History V)
    (last : LastVote h s.last) (floor : ∀ b v, h.voted b v → b ≤ s.maxBal)
    {b : Nat} (higher : s.maxBal < b) : SafeReport h b s.last := by
  cases state : s.last with
  | none =>
    simp only [SafeReport]
    intro c v _ vote
    have noVotes : ∀ c v, ¬ h.voted c v := by simpa [state, LastVote] using last
    exact noVotes c v vote
  | some vote =>
    obtain ⟨c, v⟩ := vote
    have actual : LastVote h (some (c, v)) := by simpa [state] using last
    refine ⟨Nat.lt_of_le_of_lt (floor c v actual.1) higher, actual.1, ?_⟩
    intro d w lower upper other
    have greatest := actual.2 d w other
    omega

/-- A successful higher acceptance rejects a later lower acceptance. -/
theorem higher_accept_rejects_lower {V : Type} (s : Acceptor V) {b c : Nat}
    {v w : V} {t : Acceptor V} (higher : accept s b v = some t)
    (lower : c < b) : accept t c w = none := by
  simp only [accept] at higher ⊢
  split at higher
  · obtain ⟨rfl⟩ := Option.some.inj higher
    simp only [if_neg (Nat.not_le.mpr lower)]
  · contradiction


/-- A vote at or above an old report’s ballot preserves that report. -/
theorem vote_preserves_report {V : Type} {h : History V} {p b : Nat} {w : V}
    {r : Option (Nat × V)} (report : SafeReport h p r) (atOrAbove : p ≤ b) :
    SafeReport { h with voted := fun q x => (q = b ∧ x = w) ∨ h.voted q x } p r := by
  cases r with
  | none =>
    intro c v lower vote
    rcases vote with ⟨rfl, _⟩ | old
    · exact (Nat.not_le.mpr lower) atOrAbove
    · exact report c v lower old
  | some vote =>
    obtain ⟨c, v⟩ := vote
    obtain ⟨lower, actual, gap⟩ := report
    refine ⟨lower, Or.inr actual, ?_⟩
    intro d x above below newVote
    rcases newVote with ⟨rfl, _⟩ | old
    · exact (Nat.not_le.mpr below) atOrAbove
    · exact gap d x above below old

/-- Every promise in a reachable execution has the required report. -/
theorem trace_sound {V : Type} {s : Acceptor V} {h : History V}
    (trace : Trace s h) : Sound s h := by
  induction trace with
  | init => exact {
      last := by simp [LastVote, initial]
      floor := by simp [initial]
      freeFloor := by simp [initial]
      boundFloor := by simp [initial]
      free := by simp
      bound := by simp }
  | @promise s h b s' previous step ih =>
    simp only [promise] at step
    split at step
    · rename_i higher
      obtain ⟨rfl⟩ := Option.some.inj step
      have newest := current_safe s h ih.last ih.floor higher
      refine {
        last := ih.last
        floor := fun c v vote => Nat.le_trans (ih.floor c v vote) (Nat.le_of_lt higher)
        freeFloor := ?_
        boundFloor := ?_
        free := ?_
        bound := ?_ }
      · intro p report
        rcases report with ⟨rfl, _⟩ | old
        · exact Nat.le_refl _
        · exact Nat.le_trans (ih.freeFloor p old) (Nat.le_of_lt higher)
      · intro p c v report
        rcases report with (⟨rfl, _⟩ | old)
        · exact Nat.le_refl _
        · exact Nat.le_trans (ih.boundFloor p c v old) (Nat.le_of_lt higher)
      · intro p report
        rcases report with ⟨rfl, empty⟩ | old
        · rw [← empty]
          exact newest
        · exact ih.free p old
      · intro p c v report
        rcases report with (⟨rfl, last⟩ | old)
        · rw [← last]
          exact newest
        · exact ih.bound p c v old
    · contradiction
  | @accept s h b v s' previous step ih =>
    simp only [accept] at step
    split at step
    · rename_i allowed
      obtain ⟨rfl⟩ := Option.some.inj step
      have freeFloor : ∀ p, h.free p → p ≤ b := fun p report =>
        Nat.le_trans (ih.freeFloor p report) allowed
      have boundFloor : ∀ p c v, h.bound p c v → p ≤ b := fun p c v report =>
        Nat.le_trans (ih.boundFloor p c v report) allowed
      refine {
        last := ?_
        floor := ?_
        freeFloor := freeFloor
        boundFloor := boundFloor
        free := ?_
        bound := ?_ }
      · refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
        intro c w vote
        rcases vote with ⟨rfl, _⟩ | old
        · exact Nat.le_refl _
        · exact Nat.le_trans (ih.floor c w old) allowed
      · intro c w vote
        rcases vote with ⟨rfl, _⟩ | old
        · exact Nat.le_refl _
        · exact Nat.le_trans (ih.floor c w old) allowed
      · intro p report
        exact vote_preserves_report (ih.free p report) (freeFloor p report)
      · intro p c w report
        exact vote_preserves_report (ih.bound p c w report) (boundFloor p c w report)
    · contradiction

/-- Lamport's concrete delayed-ballot case. -/
theorem delayed_ballot_regression :
    let s0 := initial Nat
    let s1 := (accept s0 100 1).get!
    let rejected := accept s1 1 0
    let s2 := (promise s1 101).get!
    s1 = ⟨100, some (100, 1)⟩ ∧ rejected = none ∧
      s2 = ⟨101, some (100, 1)⟩ := by
  simp [initial, accept, promise]

end Acceptor
