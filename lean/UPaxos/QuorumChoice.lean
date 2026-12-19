import UPaxos.Synod

/-- A fixed-topology history whose votes carry their values, as in Lamport’s
TLA+ specification. `proposalValue` is the Isabelle value function. -/
structure Votes (A B V : Type) where
  lt : B → B → Prop
  QI : B → QSys A
  QII : B → QSys A
  promised : A → B → Prop
  promisedV : A → B → B → Prop
  proposed : B → Prop
  voted : A → B → V → Prop
  proposalValue : B → V

namespace Votes
variable {A B V : Type} (S : Votes A B V)

/-- Some value was accepted in this ballot. -/
def accepted (a : A) (b : B) : Prop := ∃ v, S.voted a b v

/-- A phase-II quorum voted in this ballot. -/
def chosen (b : B) : Prop :=
  ∃ q, S.QII b q ∧ ∀ a, q a → S.accepted a b

/-- The same history in the Isabelle ballot-value formulation. -/
def synod : Synod A B V where
  lt := S.lt
  QI := S.QI
  QII := S.QII
  promised := S.promised
  promisedV := S.promisedV
  proposed := S.proposed
  accepted := S.accepted
  chosen := S.chosen
  v := S.proposalValue

/-- A quorum voted for this particular value in this ballot. -/
def chosenByVotes (v : V) (b : B) : Prop :=
  ∃ q, S.QII b q ∧ ∀ a, q a → S.voted a b v

/-- The Isabelle promise/proposal invariants, vote provenance, and the rule that
one proposal ballot has one value. -/
structure Inv : Prop where
  quorum : ∀ b c, S.proposed b → S.chosen c → S.lt c b → Frown (S.QI b) (S.QII c)
  free : ∀ a b c v, S.promised a b → S.lt c b → ¬ S.voted a c v
  bound : ∀ a b c, S.promisedV a b c →
    S.lt c b ∧ S.accepted a c ∧
      ∀ d, S.lt c d → S.lt d b → ¬ S.accepted a d
  proposal : ∀ b, S.proposed b → ∃ q, S.QI b q ∧
    (∀ a, q a → S.promised a b ∨ ∃ c, S.promisedV a b c) ∧
    ((∃ a c, q a ∧ S.promisedV a b c) →
      ∃ m, (∃ a, q a ∧ S.promisedV a b m) ∧
        (∀ a c, q a → S.promisedV a b c → ¬ S.lt m c) ∧
        S.proposalValue b = S.proposalValue m)
  proposed : ∀ a b v, S.voted a b v → S.proposed b
  voteValue : ∀ a b v, S.voted a b v → v = S.proposalValue b

/-- The vote-carrying invariants imply the six Synod invariants. -/
theorem synod_inv (h : S.Inv) : S.synod.Inv where
  s1 := h.quorum
  s2 := by
    intro a b c promise later vote
    obtain ⟨v, vote⟩ := vote
    exact h.free a b c v promise later vote
  s3 := by
    intro a b c report
    obtain ⟨later, ⟨v, vote⟩, gap⟩ := h.bound a b c report
    refine ⟨later, ⟨v, vote⟩, ?_⟩
    intro d after before other
    obtain ⟨w, other⟩ := other
    exact gap d after before ⟨w, other⟩
  s4 := h.proposal
  s5 := by
    intro a b vote
    obtain ⟨v, vote⟩ := vote
    exact h.proposed a b v vote
  s6 := fun _ choice => choice

/-- The Synod induction proves agreement of the proposal values, and the
one-value-per-ballot rule identifies them with the values in the votes. -/
theorem agreement (order : S.synod.Order) (h : S.Inv)
    (nonempty : ∀ b q, S.QII b q → ∃ a, q a)
    {v w : V} {b c : B} (hb : S.chosenByVotes v b) (hc : S.chosenByVotes w c) :
    v = w := by
  have chosenB : S.synod.chosen b := by
    obtain ⟨q, quorum, votes⟩ := hb
    exact ⟨q, quorum, fun a member => ⟨v, votes a member⟩⟩
  have chosenC : S.synod.chosen c := by
    obtain ⟨q, quorum, votes⟩ := hc
    exact ⟨q, quorum, fun a member => ⟨w, votes a member⟩⟩
  have values : S.proposalValue b = S.proposalValue c :=
    Synod.theorem8 order (synod_inv S h) nonempty chosenB chosenC
  obtain ⟨q, quorum, votes⟩ := hb
  obtain ⟨a, member⟩ := nonempty b q quorum
  have atB := h.voteValue a b v (votes a member)
  obtain ⟨q, quorum, votes⟩ := hc
  obtain ⟨a, member⟩ := nonempty c q quorum
  have atC := h.voteValue a c w (votes a member)
  exact atB.trans (values.trans atC.symm)

end Votes
