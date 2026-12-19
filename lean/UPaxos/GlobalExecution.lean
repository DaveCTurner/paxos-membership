import UPaxos.ReachableHistory

namespace Reachability

variable {A B V : Type}

noncomputable def execFrom (S : StaticProtocol A B V) (P : Paxos A B V) :
    List (Event A B V) → Paxos A B V
  | [] => P
  | e :: es => execFrom S (update S P e) es

noncomputable def execFold (S : StaticProtocol A B V) (es : List (Event A B V)) : Paxos A B V :=
  execFrom S (emptyHistory S) es

/-- A global execution: ANY finite schedule of guarded event steps, with no
fairness and no fixed scheduler. The interleaving is existential over
schedules; `nil` sits at an arbitrary history (a schedule may be extended
from any already-reached state), and each `cons` requires the head event's
guards to hold at the folded state. The guards carry the progressive 2a
provenance: an acceptance is admissible only after the schedule's earlier
proposal events established the ballot. -/
inductive Exec (S : StaticProtocol A B V) :
    Paxos A B V → List (Event A B V) → Prop where
  | nil {P : Paxos A B V} : Exec S P []
  | cons {P : Paxos A B V} {e : Event A B V} {es : List (Event A B V)}
      (step : GStep S P (update S P e)) (rest : Exec S (update S P e) es) :
      Exec S P (e :: es)

/-- An execution extends any reachable history to a reachable history: each
head `GStep` is exactly one reachability step. -/
theorem exec_from_reachable {S : StaticProtocol A B V} {P : Paxos A B V}
    {es : List (Event A B V)} (h : Exec S P es) (hr : Reachable S P) :
    Reachable S (execFrom S P es) := by
  revert hr
  induction h with
  | nil => intro hr; exact hr
  | cons step _rest ih => intro hr; exact ih (Reachable.step hr step)

/-- Every guarded global execution from the empty history lands in a
reachable history. -/
theorem exec_reachable {S : StaticProtocol A B V} {es : List (Event A B V)}
    (h : Exec S (emptyHistory S) es) : Reachable S (execFold S es) :=
  exec_from_reachable h Reachable.empty

/-- Per-instance value agreement holds for every guarded global execution,
with no history premises at the top level. -/
theorem exec_agreement {S : StaticProtocol A B V} {es : List (Event A B V)}
    (h : Exec S (emptyHistory S) es) {i : Nat} {b c : B}
    (hb : (execFold S es).chosen i b) (hc : (execFold S es).chosen i c) :
    (execFold S es).value i b = (execFold S es).value i c :=
  reachable_agreement (exec_reachable h) hb hc

end Reachability
