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

/-- Global event payloads. Guards and preservation are later obligations. -/
inductive Event (A B V : Type) where
  | multiPromise (i : Nat) (a : A) (b : B)
  | freePromise (i : Nat) (a : A) (b : B)
  | boundPromise (i : Nat) (a : A) (b c : B)
  | proposal (i : Nat) (b : B) (v : V)
  | acceptance (i : Nat) (a : A) (b : B)
  | choice (i : Nat) (b : B)

/-- The raw global history update for one event payload. -/
noncomputable def update (S : StaticProtocol A B V) (P : Paxos A B V)
    (e : Event A B V) : Paxos A B V where
  lt := S.order.lt
  topology := S.topology
  epochs := S.epochs
  promisedFree := match e with
    | .freePromise i a b => fun j x c =>
        P.promisedFree j x c ∨ (j = i ∧ x = a ∧ c = b)
    | _ => P.promisedFree
  promisedPrev := match e with
    | .boundPromise i a b c => fun j x d k =>
        P.promisedPrev j x d k ∨ (j = i ∧ x = a ∧ d = b ∧ k = c)
    | _ => P.promisedPrev
  proposed := match e with
    | .proposal i b _ => fun j c => P.proposed j c ∨ (j = i ∧ c = b)
    | _ => P.proposed
  accepted := match e with
    | .acceptance i a b => fun j x c =>
        P.accepted j x c ∨ (j = i ∧ x = a ∧ c = b)
    | _ => P.accepted
  chosen := match e with
    | .choice i b => fun j c => P.chosen j c ∨ (j = i ∧ c = b)
    | _ => P.chosen
  value := match e with
    | .proposal i b v => fun j c =>
        @ite V (j = i ∧ c = b) (Classical.propDecidable _) v (P.value j c)
    | _ => P.value

/-- The raw one-step global relation. The source history must already use the
fixed protocol's static fields; message-level guards remain later obligations. -/
def Step (S : StaticProtocol A B V) (P Q : Paxos A B V) : Prop :=
  P.lt = S.order.lt ∧ P.topology = S.topology ∧ P.epochs = S.epochs ∧
    ∃ e, Q = update S P e

/-- The static order, topology, and epoch functions are framed. -/
def StaticFrame (P Q : Paxos A B V) : Prop :=
  P.lt = Q.lt ∧ P.topology = Q.topology ∧ P.epochs = Q.epochs

/-- Exactly the message fields not written by the event are framed. -/
def MessageFrame (e : Event A B V) (P Q : Paxos A B V) : Prop :=
  match e with
  | .multiPromise _ _ _ =>
      Q.promisedFree = P.promisedFree ∧ Q.promisedPrev = P.promisedPrev ∧
      Q.proposed = P.proposed ∧ Q.accepted = P.accepted ∧
      Q.chosen = P.chosen ∧ Q.value = P.value
  | .freePromise _ _ _ =>
      Q.promisedPrev = P.promisedPrev ∧ Q.proposed = P.proposed ∧
      Q.accepted = P.accepted ∧ Q.chosen = P.chosen ∧ Q.value = P.value
  | .boundPromise _ _ _ _ =>
      Q.promisedFree = P.promisedFree ∧ Q.proposed = P.proposed ∧
      Q.accepted = P.accepted ∧ Q.chosen = P.chosen ∧ Q.value = P.value
  | .proposal _ _ _ =>
      Q.promisedFree = P.promisedFree ∧ Q.promisedPrev = P.promisedPrev ∧
      Q.accepted = P.accepted ∧ Q.chosen = P.chosen
  | .acceptance _ _ _ =>
      Q.promisedFree = P.promisedFree ∧ Q.promisedPrev = P.promisedPrev ∧
      Q.proposed = P.proposed ∧ Q.chosen = P.chosen ∧ Q.value = P.value
  | .choice _ _ =>
      Q.promisedFree = P.promisedFree ∧ Q.promisedPrev = P.promisedPrev ∧
      Q.proposed = P.proposed ∧ Q.accepted = P.accepted ∧ Q.value = P.value

/-- Every raw step preserves the static frame and all untouched message fields. -/
theorem step_frames {S : StaticProtocol A B V} {P Q : Paxos A B V}
    (h : Step S P Q) : ∃ e, Q = update S P e ∧ StaticFrame P Q ∧ MessageFrame e P Q := by
  rcases h with ⟨hlt, htopology, hepochs, e, rfl⟩
  refine ⟨e, rfl, ?_, ?_⟩
  · exact ⟨hlt.trans rfl, htopology.trans rfl, hepochs.trans rfl⟩
  · cases e <;> simp [MessageFrame, update]

end Reachability
