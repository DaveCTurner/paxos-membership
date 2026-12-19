import UPaxos.GlobalExecution
import UPaxos.AcceptorTrace

namespace Reachability

variable {A B V : Type}

/-!
# Trace merge: acceptor traces into global executions

The final milestone-8 composition. `AcceptorTrace.GuardedTrace` is a
proof-valued relation, so a schedule cannot be extracted from it; the merge
instead works with `TraceSegment`, a data-carrying mirror of the guarded
trace in which every local free promise records its global free-promise
event at the trace's instance. The protocol level is the single-epoch
protocol `AcceptorTrace.toProtocol T i v0 hI hII` (ballots are `Nat`, every
slot's epoch is the trace's `i`), which is exactly the level the local
alignment lemmas work at.

Per the existential-over-schedules semantics, interleavings are not
constructed: the placement premises are quantified. The only placement
obligation is that the acceptor has no acceptance at its instance at the
state where the schedule places the trace; the segment's free-promise events
never add acceptances, so the obligation frames through the whole segment,
and the per-promise era bounds are already carried by the trace.
-/

/-- The global event segment of one local trace: each local free promise is
one global free-promise event at instance `k` by acceptor `a`. The local
side mirrors `AcceptorTrace.GuardedTrace` exactly (see `segment_trace`). -/
inductive TraceSegment (i k : Nat) (a : A) :
    Acceptor V → History V → List (Event A Nat V) → Prop where
  | nil : TraceSegment i k a (initial V)
      ⟨fun _ => False, fun _ _ _ => False, fun _ _ => False⟩ []
  | cons {s : Acceptor V} {h : History V} {b : Nat} {s' : Acceptor V}
      {seg : List (Event A Nat V)}
      (prev : TraceSegment i k a s h seg)
      (step : promise s b = some s')
      (noLast : s.last = none)
      (era : b ≤ i) :
      TraceSegment i k a s' (AcceptorTrace.promiseHistory h b s.last)
        (Event.freePromise k a b :: seg)

/-- A segment projects to the guarded trace it mirrors. -/
theorem segment_trace {i k : Nat} {a : A} {s : Acceptor V} {h : History V}
    {seg : List (Event A Nat V)} (segm : TraceSegment i k a s h seg) :
    AcceptorTrace.GuardedTrace i s h := by
  induction segm with
  | nil => exact AcceptorTrace.GuardedTrace.init
  | cons prev step noLast era ih =>
    exact AcceptorTrace.GuardedTrace.freePromise ih step noLast era

/-- Executions append: a segment executing from the folded state continues
the schedule. -/
theorem exec_append {S : StaticProtocol A B V} {P : Paxos A B V}
    {es seg : List (Event A B V)}
    (h : Exec S P es) (hseg : Exec S (execFrom S P es) seg) :
    Exec S P (es ++ seg) := by
  revert hseg
  induction h with
  | nil => intro hseg; exact hseg
  | cons step _rest ih => intro hseg; exact Exec.cons step (ih hseg)

/-- A free-promise segment never adds acceptances, so the no-acceptance
guard of any acceptor at any instance frames through the fold. -/
theorem segment_frame {T : Topology A} {i k' : Nat} {a' : A} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {s : Acceptor V} {h : History V} {seg : List (Event A Nat V)}
    (segm : TraceSegment i k' a' s h seg) {k : Nat} {a : A} :
    ∀ Q : Paxos A Nat V, (∀ c, ¬ Q.accepted k a c) →
      (∀ c, ¬ (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) Q seg).accepted k a c) := by
  induction segm with
  | nil => intro Q hQ; exact hQ
  | cons prev step noLast era ih =>
    intro Q hQ
    exact ih (update (AcceptorTrace.toProtocol T i v0 hI hII) Q
      (Event.freePromise k' a' _)) hQ

/-- A trace segment executes from any state that has no acceptance by its
acceptor at its instance: each local free promise is one guarded global
free-promise step, with the era guard exactly the trace's `b ≤ i` (the
ballot era is the ballot and every slot's epoch is `i`). -/
theorem segment_exec {T : Topology A} {i k : Nat} {a : A} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {s : Acceptor V} {h : History V} {seg : List (Event A Nat V)}
    (segm : TraceSegment i k a s h seg) :
    ∀ Q : Paxos A Nat V, (∀ c, ¬ Q.accepted k a c) →
      Exec (AcceptorTrace.toProtocol T i v0 hI hII) Q seg := by
  induction segm with
  | nil => intro Q _; exact Exec.nil
  | cons prev step noLast era ih =>
    intro Q hQ
    exact Exec.cons (GStep.freePromise hQ era) (ih _ hQ)

/-- Promises survive any trace segment's fold, at any instance and for any
acceptor: the segment's events only add free promises. -/
theorem segment_promisedFree_frame {T : Topology A} {i k' : Nat} {a' : A} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {s : Acceptor V} {h : History V} {seg : List (Event A Nat V)}
    (segm : TraceSegment i k' a' s h seg) {k : Nat} {a : A} :
    ∀ Q : Paxos A Nat V, ∀ b : Nat, Q.promisedFree k a b →
      (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) Q seg).promisedFree k a b := by
  induction segm with
  | nil => intro Q b hp; exact hp
  | @cons s0 h0 b0 s'0 seg0 prev step noLast era ih =>
    intro Q b hp
    have hp' : (update (AcceptorTrace.toProtocol T i v0 hI hII) Q
        (Event.freePromise k' a' b0)).promisedFree k a b := Or.inl hp
    exact ih _ b hp'

/-- The merged history contains the trace's own promises at its instance. -/
theorem segment_promisedFree {T : Topology A} {i k : Nat} {a : A} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {s : Acceptor V} {h : History V} {seg : List (Event A Nat V)}
    (segm : TraceSegment i k a s h seg) :
    ∀ Q : Paxos A Nat V, ∀ b : Nat, h.free b →
      (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) Q seg).promisedFree k a b := by
  induction segm with
  | nil => intro Q b hb; exact False.elim hb
  | @cons s0 h0 b0 s'0 seg0 prev step noLast era ih =>
    intro Q b hb
    rcases hb with ⟨hbb, _⟩ | hb'
    · rw [hbb]
      have hnew : (update (AcceptorTrace.toProtocol T i v0 hI hII) Q
          (Event.freePromise k a b0)).promisedFree k a b0 := Or.inr ⟨rfl, rfl, rfl⟩
      exact segment_promisedFree_frame prev _ _ hnew
    · exact ih _ b hb'

/-- Stage A: one acceptor's trace interleaves into an execution. The trace's
free-promise events are appended after the schedule's prefix; the single
placement premise is that the acceptor has no acceptance at its instance at
the state where the schedule places the trace. No interleaving is
constructed; any schedule that ends with the trace's events and satisfies
the placement premise at its own prefix is an instance of this theorem with
a longer `es`. -/
theorem trace_exec {T : Topology A} {i k : Nat} {a : A} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {P : Paxos A Nat V} {es : List (Event A Nat V)}
    (h : Exec (AcceptorTrace.toProtocol T i v0 hI hII) P es)
    {s : Acceptor V} {hh : History V} {seg : List (Event A Nat V)}
    (segm : TraceSegment i k a s hh seg)
    (noAccept : ∀ c, ¬ (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) P es).accepted k a c) :
    Exec (AcceptorTrace.toProtocol T i v0 hI hII) P (es ++ seg) :=
  exec_append h (segment_exec segm _ noAccept)

/-- Folding splits over concatenation. -/
theorem execFrom_append {S : StaticProtocol A B V} {l1 : List (Event A B V)} :
    ∀ (Q : Paxos A B V), ∀ l2 : List (Event A B V), execFrom S Q (l1 ++ l2) =
      execFrom S (execFrom S Q l1) l2 := by
  induction l1 with
  | nil => intro Q l2; rfl
  | cons e l1' ih =>
      intro Q l2
      show execFrom S (update S Q e) (l1' ++ l2) =
        execFrom S (execFrom S (update S Q e) l1') l2
      exact ih (update S Q e) l2

/-- A single guarded event appends to an execution: this is how leader
proposal and choice events enter an interleaving. The guard is stated at the
folded state where the schedule places the event, which carries the
progressive 2a provenance (an acceptance event is admissible only after an
earlier proposal event in the schedule). -/
theorem exec_append_event {S : StaticProtocol A B V} {P : Paxos A B V}
    {es : List (Event A B V)} (h : Exec S P es) {e : Event A B V}
    (step : GStep S (execFrom S P es) (update S (execFrom S P es) e)) :
    Exec S P (es ++ [e]) :=
  exec_append h (Exec.cons step Exec.nil)

/-- Stage B: two acceptors' traces merge into one execution. Both placement
premises are stated at the prefix-folded state; the first segment's
accepted-framing converts the second placement's premise to the state after
the first segment. Leader events between the segments enter through
`exec_append_event` with guards at their own folded states. -/
theorem two_trace_exec {T : Topology A} {i k1 k2 : Nat} {a1 a2 : A} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {P : Paxos A Nat V} {es : List (Event A Nat V)}
    (h : Exec (AcceptorTrace.toProtocol T i v0 hI hII) P es)
    {s1 : Acceptor V} {h1 : History V} {seg1 : List (Event A Nat V)}
    (segm1 : TraceSegment i k1 a1 s1 h1 seg1)
    {s2 : Acceptor V} {h2 : History V} {seg2 : List (Event A Nat V)}
    (segm2 : TraceSegment i k2 a2 s2 h2 seg2)
    (noAccept1 : ∀ c, ¬ (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) P es).accepted k1 a1 c)
    (noAccept2 : ∀ c, ¬ (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) P es).accepted k2 a2 c) :
    Exec (AcceptorTrace.toProtocol T i v0 hI hII) P (es ++ seg1 ++ seg2) := by
  have noAccept2' : ∀ c, ¬ (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) P
      (es ++ seg1)).accepted k2 a2 c := by
    rw [execFrom_append]
    exact segment_frame segm1 _ noAccept2
  have hex1 : Exec (AcceptorTrace.toProtocol T i v0 hI hII) P (es ++ seg1) :=
    trace_exec h segm1 noAccept1
  have hex2 : Exec (AcceptorTrace.toProtocol T i v0 hI hII)
      (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) P (es ++ seg1)) seg2 :=
    segment_exec segm2 _ noAccept2'
  have hassoc : es ++ seg1 ++ seg2 = (es ++ seg1) ++ seg2 := by simp
  rw [hassoc]
  exact exec_append hex1 hex2

/-- The merged history contains both traces' promises at their own
instances — the per-instance instantiation of the static overlay's promise
facts. -/
theorem two_trace_promisedFree {T : Topology A} {i k1 k2 : Nat} {a1 a2 : A} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {P : Paxos A Nat V} {es : List (Event A Nat V)}
    {s1 : Acceptor V} {h1 : History V} {seg1 : List (Event A Nat V)}
    (segm1 : TraceSegment i k1 a1 s1 h1 seg1)
    {s2 : Acceptor V} {h2 : History V} {seg2 : List (Event A Nat V)}
    (segm2 : TraceSegment i k2 a2 s2 h2 seg2) :
    (∀ b, h1.free b →
      (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) P (es ++ seg1 ++ seg2)).promisedFree k1 a1 b) ∧
    (∀ b, h2.free b →
      (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) P (es ++ seg1 ++ seg2)).promisedFree k2 a2 b) := by
  constructor
  · intro b hb
    rw [execFrom_append, execFrom_append]
    exact segment_promisedFree_frame segm2 _ b
      (segment_promisedFree segm1 _ b hb)
  · intro b hb
    rw [execFrom_append, execFrom_append]
    exact segment_promisedFree segm2 _ b hb

-- ## Stage C: the general fold over placed traces

/-- One acceptor's placement in a merged execution: its trace segment at
instance `inst`, together with the placement premise — no acceptance by that
acceptor at that instance at the prefix-folded state `Q`. -/
structure Placement (Q : Paxos A Nat V) (i : Nat) where
  acc : A
  inst : Nat
  state : Acceptor V
  hist : History V
  seg : List (Event A Nat V)
  segment : TraceSegment i inst acc state hist seg
  noAccept : ∀ c, ¬ Q.accepted inst acc c

/-- The merged schedule of a list of placements. -/
def placementsEvents {Q : Paxos A Nat V} {i : Nat} : List (Placement Q i) →
    List (Event A Nat V)
  | [] => []
  | p :: ps => p.seg ++ placementsEvents ps

/-- A list of placements executes from any state in which every placed
acceptor has no acceptance at its instance. -/
theorem placements_exec {T : Topology A} {i : Nat} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {Q0 : Paxos A Nat V} {ps : List (Placement Q0 i)} :
    ∀ Q : Paxos A Nat V, (∀ p ∈ ps, ∀ c, ¬ Q.accepted p.inst p.acc c) →
      Exec (AcceptorTrace.toProtocol T i v0 hI hII) Q (placementsEvents ps) := by
  induction ps with
  | nil => intro Q _; exact Exec.nil
  | cons p ps' ih =>
      intro Q hQ
      show Exec (AcceptorTrace.toProtocol T i v0 hI hII) Q
        (p.seg ++ placementsEvents ps')
      have hseg : Exec (AcceptorTrace.toProtocol T i v0 hI hII) Q p.seg :=
        segment_exec p.segment Q (hQ p (List.mem_cons_self ..))
      have hQ' : ∀ p' ∈ ps', ∀ c,
          ¬ (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) Q p.seg).accepted p'.inst p'.acc c :=
        fun p' memp' => segment_frame p.segment Q (hQ p' (List.mem_cons_of_mem _ memp'))
      exact exec_append hseg (ih (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) Q p.seg) hQ')

/-- Stage C: the general merge — the prefix execution followed by every
placed acceptor's trace segment is one execution. -/
theorem merged_exec {T : Topology A} {i : Nat} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {P : Paxos A Nat V} {es : List (Event A Nat V)}
    (h : Exec (AcceptorTrace.toProtocol T i v0 hI hII) P es)
    {ps : List (Placement (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) P es) i)} :
    Exec (AcceptorTrace.toProtocol T i v0 hI hII) P (es ++ placementsEvents ps) :=
  exec_append h (placements_exec _ (fun p _ => p.noAccept))

/-- The leader tail: proposal, acceptance, and choice events are guarded
global events appended after the merged segments — a proposal's quorum guard
needs the merged promises, so leader events follow the segments. -/
theorem merged_exec_leader {T : Topology A} {i : Nat} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {P : Paxos A Nat V} {es : List (Event A Nat V)}
    (h : Exec (AcceptorTrace.toProtocol T i v0 hI hII) P es)
    {ps : List (Placement (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) P es) i)}
    {ls : List (Event A Nat V)}
    (hls : Exec (AcceptorTrace.toProtocol T i v0 hI hII)
      (execFrom (AcceptorTrace.toProtocol T i v0 hI hII) P (es ++ placementsEvents ps)) ls) :
    Exec (AcceptorTrace.toProtocol T i v0 hI hII) P ((es ++ placementsEvents ps) ++ ls) :=
  exec_append (merged_exec h) hls

/-- End-to-end value agreement for every merged execution from the empty
history: prefix, placed trace segments, and leader tail, with no history
premises at the top level. -/
theorem merged_agreement {T : Topology A} {i : Nat} {v0 : V}
    {hI : ∀ e q, T.QI e q → ∃ x, q x} {hII : ∀ e q, T.QII e q → ∃ x, q x}
    {es : List (Event A Nat V)}
    (h : Exec (AcceptorTrace.toProtocol T i v0 hI hII)
      (emptyHistory (AcceptorTrace.toProtocol T i v0 hI hII)) es)
    {ps : List (Placement (execFrom (AcceptorTrace.toProtocol T i v0 hI hII)
      (emptyHistory (AcceptorTrace.toProtocol T i v0 hI hII)) es) i)}
    {ls : List (Event A Nat V)}
    (hls : Exec (AcceptorTrace.toProtocol T i v0 hI hII)
      (execFrom (AcceptorTrace.toProtocol T i v0 hI hII)
        (emptyHistory (AcceptorTrace.toProtocol T i v0 hI hII))
        (es ++ placementsEvents ps)) ls)
    {j : Nat} {b c : Nat}
    (hb : (execFold (AcceptorTrace.toProtocol T i v0 hI hII)
        ((es ++ placementsEvents ps) ++ ls)).chosen j b)
    (hc : (execFold (AcceptorTrace.toProtocol T i v0 hI hII)
        ((es ++ placementsEvents ps) ++ ls)).chosen j c) :
    (execFold (AcceptorTrace.toProtocol T i v0 hI hII)
        ((es ++ placementsEvents ps) ++ ls)).value j b =
      (execFold (AcceptorTrace.toProtocol T i v0 hI hII)
        ((es ++ placementsEvents ps) ++ ls)).value j c :=
  exec_agreement (merged_exec_leader h hls) hb hc

end Reachability
