/-- Compiled candidate from live run 607218e14b9d, task reachability-001e.
Recorded in proof-runs/reachability-log.md; not integrated into production. -/
import UPaxos.Paxos
import UPaxos.Acceptor

namespace Reachability

variable {A V : Type}

/-- One fixed acceptor and slot viewed as a partial Paxos history.  Proposal,
choice, and value facts are intentionally not asserted by this view. -/
def acceptorView (T : Topology A) (i : Nat) (a : A)
    (h : History V) (v0 : V) : Paxos A Nat V where
  lt := Nat.lt
  topology := T
  epochs := ⟨id, fun _ => i⟩
  promisedFree := fun _ x b => x = a ∧ h.free b
  promisedPrev := fun _ x b c => x = a ∧ ∃ v, h.bound b c v
  proposed := fun _ _ => False
  accepted := fun _ x b => x = a ∧ ∃ v, h.voted b v
  chosen := fun _ _ => False
  value := fun _ _ => v0

/-- The report clauses of `CoreInv`, for the partial single-acceptor view. -/
theorem acceptorView_reports {s : Acceptor V} {h : History V}
    (trace : Acceptor.Trace s h) (T : Topology A) (i : Nat) (a : A) (v0 : V) :
    let P := acceptorView T i a h v0
    (∀ j x b c, P.promisedFree j x b → c < b → ¬ P.accepted j x c) ∧
    (∀ j x b c, P.promisedPrev j x b c →
      c < b ∧ P.accepted j x c ∧
      ∀ d, c < d → d < b → ¬ P.accepted j x d) :=
by
  intro P
  have hsound := Acceptor.trace_sound trace
  refine ⟨?_, ?_⟩
  · intro j x b c hpromised hlt
    rcases hpromised with ⟨hx, hfree⟩
    intro hacc
    rcases hacc with ⟨hx', hvoted⟩
    rcases hvoted with ⟨v, hv⟩
    exact hsound.free b hfree c v hlt hv
  · intro j x b c hpromised
    rcases hpromised with ⟨hx, v, hbound'⟩
    have report := hsound.bound b c v hbound'
    rcases report with ⟨h_lt, h_voted, h_gap⟩
    have h_accept : P.accepted j x c := by
      refine ⟨hx, ?_⟩
      exact ⟨v, h_voted⟩
    refine ⟨h_lt, h_accept, ?_⟩
    intro d hcd hdb hacc_d
    rcases hacc_d with ⟨hx_d, voted_d, hvoted_d'⟩
    exact h_gap d voted_d hcd hdb hvoted_d'
