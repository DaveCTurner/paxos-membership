import UPaxos.Paxos
import UPaxos.QuorumChoice

namespace Reconfiguration
variable {A B V : Type} (P : Paxos A B V)

/-- Turner’s per-instance history viewed as Lamport’s vote-carrying history. -/
def votes (i : Nat) : Votes A B V where
  lt := P.lt
  QI b := P.topology.QI (P.epochs.ballot b)
  QII _ := P.topology.QII (P.epochs.slot i)
  promised := P.promisedFree i
  promisedV := P.promisedPrev i
  proposed := P.proposed i
  voted a b v := P.accepted i a b ∧ v = P.value i b
  proposalValue := P.value i

/-- Turner’s `chosen_topology` for a quorum of votes. The quorum is already
Lamport’s mathematical choice; this is the condition for treating it as a
recognised phase-II success in the reconfigured history. -/
def ChoiceTopology : Prop := ∀ i b, (votes P i).chosen b →
  P.epochs.slot i ≤ P.epochs.ballot b + 1

/-- Per-instance agreement for quorum-defined choice across reconfiguration. -/
theorem agreement (h : P.Inv) (topology : ChoiceTopology P) {i : Nat}
    {v w : V} {b c : B}
    (hb : (votes P i).chosenByVotes v b) (hc : (votes P i).chosenByVotes w c) :
    v = w := by
  apply Votes.agreement (votes P i) (by
    have order := h.core.order
    exact ⟨order.1, order.2.1, order.2.2.1, order.2.2.2⟩) (by
      refine {
        quorum := ?_
        free := ?_
        bound := ?_
        proposal := ?_
        proposed := ?_
        voteValue := ?_ }
      · intro proposal choice proposed choiceChosen later
        obtain ⟨q, quorum, votes⟩ := choiceChosen
        have certificates : ∀ a, q a → P.accepted i a choice := by
          intro a member
          obtain ⟨value, accepted, _⟩ := votes a member
          exact accepted
        have epoch := topology i choice ⟨q, quorum, votes⟩
        exact P.topology.overlap h.core.ballotEraMono
          (by
            obtain ⟨read, readQuorum, promises, _⟩ := h.core.proposal i proposal proposed
            obtain ⟨a, member⟩ := h.core.nonemptyI _ _ readQuorum
            exact h.promisedTopology i a proposal (promises a member))
          epoch later
      · intro a b d value promise later vote
        exact h.core.free i a b d promise later vote.1
      · intro a b d report
        obtain ⟨later, accepted, gap⟩ := h.core.previous i a b d report
        refine ⟨later, ⟨P.value i d, accepted, rfl⟩, ?_⟩
        intro other after before vote
        obtain ⟨value, accepted, _⟩ := vote
        exact gap other after before accepted
      · exact h.core.proposal i
      · intro a b value vote
        exact h.core.acceptance i a b vote.1
      · intro a b value vote
        exact vote.2)
    (fun b q quorum => h.core.nonemptyII _ _ quorum) hb hc

end Reconfiguration
