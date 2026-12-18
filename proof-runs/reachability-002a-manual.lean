import UPaxos.Paxos

namespace Reachability

variable {A B V : Type}

/-- The strict ballot-order laws required by `Paxos.CoreInv.order`. -/
structure BallotOrder (B : Type) where
  lt : B → B → Prop
  wf : WellFounded lt
  trans : ∀ a b c, lt a b → lt b c → lt a c
  irrefl : ∀ a, ¬ lt a a
  total : ∀ a b, lt a b ∨ a = b ∨ lt b a

/-- Static protocol parameters. The order and quorum clauses are parameters,
not consequences of an empty message history. -/
structure StaticProtocol (A B V : Type) where
  order : BallotOrder B
  topology : Topology A
  epochs : Topology.Epochs B
  ballotEraMono : ∀ b c, order.lt c b → epochs.ballot c ≤ epochs.ballot b
  nonemptyI : ∀ e q, topology.QI e q → ∃ a, q a
  nonemptyII : ∀ e q, topology.QII e q → ∃ a, q a
  default : V

/-- The empty global history, with a total default-valued proposal function. -/
def emptyHistory (S : StaticProtocol A B V) : Paxos A B V where
  lt := S.order.lt
  topology := S.topology
  epochs := S.epochs
  promisedFree := fun _ _ _ => False
  promisedPrev := fun _ _ _ _ => False
  proposed := fun _ _ => False
  accepted := fun _ _ _ => False
  chosen := fun _ _ => False
  value := fun _ _ => S.default

/-- The empty global history satisfies the existing Paxos invariant. -/
theorem emptyHistory_inv (S : StaticProtocol A B V) :
    (emptyHistory (A := A) (B := B) (V := V) S).Inv := by
  refine ⟨?_, ?_⟩
  · refine {
      order := ⟨S.order.wf, S.order.trans, S.order.irrefl, S.order.total⟩
      ballotEraMono := S.ballotEraMono
      free := by
        intro i a b c h
        exact False.elim h
      previous := by
        intro i a b c h
        exact False.elim h
      proposal := by
        intro i b h
        exact False.elim h
      acceptance := by
        intro i a b h
        exact False.elim h
      choiceEpoch := by
        intro i b h
        exact False.elim h
      choice := by
        intro i b h
        exact False.elim h
      nonemptyI := S.nonemptyI
      nonemptyII := S.nonemptyII
    }
  · intro i a b h
    rcases h with h | ⟨c, h⟩
    · exact False.elim h
    · exact False.elim h

#print axioms emptyHistory_inv

end Reachability
