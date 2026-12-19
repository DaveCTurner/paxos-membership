import UPaxos.TraceMerge

namespace Reachability
namespace MergeWitness

abbrev A := Nat
abbrev B := Nat
abbrev V := Nat

/-- Two acceptors (0 and 1); a quorum must contain both. -/
def topo : Topology A where
  QI := fun _ q => q 0 ∧ q 1
  QII := fun _ q => q 0 ∧ q 1
  same := fun _ _ _ h1 h2 => ⟨0, h1.1, h2.1⟩
  next := fun _ _ _ h1 h2 => ⟨0, h1.1, h2.1⟩

/-- The trace-merge protocol: `Nat.lt` ballots, ballot era the ballot, every
slot at epoch 5 (so ballots up to 5 are promisable). -/
def proto : StaticProtocol A B V :=
  AcceptorTrace.toProtocol topo 5 0
    (fun _ _ hq => ⟨0, hq.1⟩) (fun _ _ hq => ⟨0, hq.1⟩)

/-- Acceptor 0's local trace: one free promise at ballot 5 at instance 0. -/
def h0 : History V := ⟨fun _ => False, fun _ _ _ => False, fun _ _ => False⟩
def s1 : Acceptor V := ⟨5, none⟩
def h1 : History V := AcceptorTrace.promiseHistory h0 5 none

theorem segm1 : TraceSegment 5 0 0 s1 h1 [Event.freePromise 0 0 5] :=
  TraceSegment.cons TraceSegment.nil (by simp [promise, initial, s1]) rfl (Nat.le_refl 5)

/-- The local trace is a guarded trace (the AcceptorTrace level) and its
global event is a guarded step at the empty history. -/
example : AcceptorTrace.GuardedTrace 5 s1 h1 := segment_trace segm1

/-- Stage A: the trace's event merges into the empty execution, the merged
history is reachable, and it contains the trace's promise at its instance. -/
theorem stageA :
    Exec proto (emptyHistory proto) ([] ++ [Event.freePromise 0 0 5]) ∧
    Reachable proto (execFold proto ([] ++ [Event.freePromise 0 0 5])) ∧
    (execFrom proto (emptyHistory proto) [Event.freePromise 0 0 5]).promisedFree 0 0 5 :=
  ⟨trace_exec Exec.nil segm1 (fun _c h => h),
    exec_reachable (trace_exec Exec.nil segm1 (fun _c h => h)),
    segment_promisedFree segm1 _ 5 (Or.inl ⟨rfl, rfl⟩)⟩

/-- Acceptor 1's local trace: one free promise at ballot 5 at instance 0. -/
def s2 : Acceptor V := ⟨5, none⟩
def h2 : History V := AcceptorTrace.promiseHistory h0 5 none

theorem segm2 : TraceSegment 5 0 1 s2 h2 [Event.freePromise 0 1 5] :=
  TraceSegment.cons TraceSegment.nil (by simp [promise, initial, s2]) rfl (Nat.le_refl 5)

/-- Stage B: both acceptors' traces merge into one execution from the empty
history; the merged history is reachable and contains both traces' promises
at their instances. -/
theorem stageB :
    Exec proto (emptyHistory proto)
      ([] ++ [Event.freePromise 0 0 5] ++ [Event.freePromise 0 1 5]) ∧
    Reachable proto (execFold proto
      ([] ++ [Event.freePromise 0 0 5] ++ [Event.freePromise 0 1 5])) ∧
    (execFold proto
      ([] ++ [Event.freePromise 0 0 5] ++ [Event.freePromise 0 1 5])).promisedFree 0 0 5 ∧
    (execFold proto
      ([] ++ [Event.freePromise 0 0 5] ++ [Event.freePromise 0 1 5])).promisedFree 0 1 5 :=
  ⟨two_trace_exec Exec.nil segm1 segm2 (fun _c h => h) (fun _c h => h),
    exec_reachable (two_trace_exec Exec.nil segm1 segm2 (fun _c h => h) (fun _c h => h)),
    (two_trace_promisedFree segm1 segm2).1 5 (Or.inl ⟨rfl, rfl⟩),
    (two_trace_promisedFree segm1 segm2).2 5 (Or.inl ⟨rfl, rfl⟩)⟩

/-- The placements: both acceptors' traces at instance 0, merged after the
empty prefix. -/
def placements : List (Placement (execFrom proto (emptyHistory proto)
    ([] : List (Event A B V))) 5) :=
  [⟨0, 0, s1, h1, [Event.freePromise 0 0 5], segm1, fun _c h => h⟩,
   ⟨1, 0, s2, h2, [Event.freePromise 0 1 5], segm2, fun _c h => h⟩]

/-- The state after the merge. -/
noncomputable def Q1 : Paxos A B V :=
  execFrom proto (emptyHistory proto) ([] ++ placementsEvents placements)

theorem hp0 : Q1.promisedFree 0 0 5 := Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)
theorem hp1 : Q1.promisedFree 0 1 5 := Or.inr ⟨rfl, rfl, rfl⟩

noncomputable def Q2 : Paxos A B V := update proto Q1 (Event.proposal 0 5 42)
noncomputable def Q3 : Paxos A B V := update proto Q2 (Event.acceptance 0 0 5)
noncomputable def Q4 : Paxos A B V := update proto Q3 (Event.acceptance 0 1 5)

theorem stepP : GStep proto Q1 (update proto Q1 (Event.proposal 0 5 42)) :=
  GStep.proposal (q := fun x => x = 0 ∨ x = 1)
    (fun h => h)
    ⟨Or.inl rfl, Or.inr rfl⟩
    (by
      intro x hx
      rcases hx with rfl | rfl
      · exact Or.inl hp0
      · exact Or.inl hp1)
    (by
      intro hbound
      rcases hbound with ⟨_x, _c, _hq, hp⟩
      exact False.elim hp)

theorem stepA0 : GStep proto Q2 (update proto Q2 (Event.acceptance 0 0 5)) :=
  GStep.acceptance
    (Or.inr ⟨rfl, rfl⟩)
    (by
      intro c hp
      rcases hp with (hp | ⟨_, _, hc⟩) | ⟨_, _, hc⟩
      · exact False.elim hp
      · exact Or.inl hc
      · exact Or.inl hc)
    (fun _c _d hp => False.elim hp)

theorem stepA1 : GStep proto Q3 (update proto Q3 (Event.acceptance 0 1 5)) :=
  GStep.acceptance
    (Or.inr ⟨rfl, rfl⟩)
    (by
      intro c hp
      rcases hp with (hp | ⟨_, _, hc⟩) | ⟨_, _, hc⟩
      · exact False.elim hp
      · exact Or.inl hc
      · exact Or.inl hc)
    (fun _c _d hp => False.elim hp)

theorem stepC : GStep proto Q4 (update proto Q4 (Event.choice 0 5)) :=
  GStep.choice (q := fun x => x = 0 ∨ x = 1)
    ⟨Or.inl rfl, Or.inr rfl⟩
    (by
      intro x hx
      rcases hx with rfl | rfl
      · exact Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact Or.inr ⟨rfl, rfl, rfl⟩)
    (Nat.le_succ 5)

theorem hls : Exec proto Q1
    [Event.proposal 0 5 42, Event.acceptance 0 0 5, Event.acceptance 0 1 5,
     Event.choice 0 5] :=
  Exec.cons stepP (Exec.cons stepA0 (Exec.cons stepA1 (Exec.cons stepC Exec.nil)))

/-- Stage C: the merged execution — both traces, then the leader tail — is
one execution from the empty history; it is reachable, it chooses ballot 5
at instance 0, and value agreement holds at the chosen ballot. -/
theorem stageC :
    Exec proto (emptyHistory proto)
      (([] ++ placementsEvents placements) ++
       [Event.proposal 0 5 42, Event.acceptance 0 0 5, Event.acceptance 0 1 5,
        Event.choice 0 5]) ∧
    Reachable proto (execFold proto
      (([] ++ placementsEvents placements) ++
       [Event.proposal 0 5 42, Event.acceptance 0 0 5, Event.acceptance 0 1 5,
        Event.choice 0 5])) ∧
    (execFold proto
      (([] ++ placementsEvents placements) ++
       [Event.proposal 0 5 42, Event.acceptance 0 0 5, Event.acceptance 0 1 5,
        Event.choice 0 5])).chosen 0 5 :=
  ⟨merged_exec_leader Exec.nil hls,
    exec_reachable (merged_exec_leader Exec.nil hls),
    Or.inr ⟨rfl, rfl⟩⟩

/-- The agreement corollary applies to the merged execution. -/
example :
    (execFold proto
      (([] ++ placementsEvents placements) ++
       [Event.proposal 0 5 42, Event.acceptance 0 0 5, Event.acceptance 0 1 5,
        Event.choice 0 5])).value 0 5 =
      (execFold proto
      (([] ++ placementsEvents placements) ++
       [Event.proposal 0 5 42, Event.acceptance 0 0 5, Event.acceptance 0 1 5,
        Event.choice 0 5])).value 0 5 :=
  merged_agreement Exec.nil hls (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)

end MergeWitness
end Reachability

#print axioms Reachability.MergeWitness.stageA
#print axioms Reachability.MergeWitness.stageB
#print axioms Reachability.MergeWitness.stageC
