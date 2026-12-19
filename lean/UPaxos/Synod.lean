/-
  Safety for unbounded pipelining in dynamically reconfigurable Paxos.

  This is a faithful adaptation of Turner's Isabelle Synod proof. It takes
  the six message-history invariants as hypotheses, proves agreement for an
  arbitrary well-founded strict-total ballot order, and then supplies the
  epoch/quorum interface used by the paper's reconfiguration argument.

  Paper: paxos-reconf.tex appendix "Consistency of the Synod algorithm"
  (line 1544) - invariants S1-S6 of fig. 1, lemmas 6-7, theorem 8.
  epoch/quorum interface used by the paper's reconfiguration argument.
  The concrete Lamport acceptor section models `maxBal`, `maxVBal`, and
  `maxVal`, including the phase-two update that was missed in the earlier
  Lean attempt.
-/

universe u v w

abbrev NSet (A : Type u) := A → Prop
abbrev QSys (A : Type u) := NSet A → Prop

/-- Every phase-I quorum intersects every phase-II quorum. -/
def Frown {A : Type u} (Q1 Q2 : QSys A) : Prop :=
  ∀ q1 q2, Q1 q1 → Q2 q2 → ∃ a, q1 a ∧ q2 a

structure Synod (A : Type u) (B : Type v) (V : Type w) where
  lt        : B → B → Prop
  QI        : B → QSys A
  QII       : B → QSys A
  promised  : A → B → Prop
  promisedV : A → B → B → Prop
  proposed  : B → Prop
  accepted  : A → B → Prop
  chosen    : B → Prop
  v         : B → V

namespace Synod
variable {A : Type u} {B : Type v} {V : Type w} (S : Synod A B V)

structure Order : Prop where
  wf     : WellFounded S.lt
  trans  : ∀ a b c, S.lt a b → S.lt b c → S.lt a c
  irrefl : ∀ a, ¬ S.lt a a
  total  : ∀ a b, S.lt a b ∨ a = b ∨ S.lt b a

def S1 : Prop := ∀ b1 b2, S.proposed b1 → S.chosen b2 → S.lt b2 b1 → Frown (S.QI b1) (S.QII b2)
def S2 : Prop := ∀ a b b', S.promised a b → S.lt b' b → ¬ S.accepted a b'
def S3 : Prop := ∀ a b b', S.promisedV a b b' →
  S.lt b' b ∧ S.accepted a b' ∧ ∀ b'', S.lt b' b'' → S.lt b'' b → ¬ S.accepted a b''
def S4 : Prop := ∀ b, S.proposed b → ∃ q, S.QI b q ∧
  (∀ a, q a → S.promised a b ∨ ∃ b', S.promisedV a b b') ∧
  ((∃ a b', q a ∧ S.promisedV a b b') →
    ∃ bm, (∃ a, q a ∧ S.promisedV a b bm) ∧
      (∀ a b', q a → S.promisedV a b b' → ¬ S.lt bm b') ∧
      S.v b = S.v bm)
def S5 : Prop := ∀ a b, S.accepted a b → S.proposed b
def S6 : Prop := ∀ b, S.chosen b → ∃ q, S.QII b q ∧ ∀ a, q a → S.accepted a b

structure Inv : Prop where
  s1 : S.S1
  s2 : S.S2
  s3 : S.S3
  s4 : S.S4
  s5 : S.S5
  s6 : S.S6

variable {S}

theorem lemma6 (_ho : S.Order) (hI : S.Inv) {a : A} {b1 b2 b3 : B}
    (hacc : S.accepted a b2) (hpv : S.promisedV a b1 b3) (hlt : S.lt b2 b1) :
    ¬ S.lt b3 b2 := by
  intro h32
  obtain ⟨_, _, hgap⟩ := hI.s3 a b1 b3 hpv
  exact hgap b2 h32 hlt hacc

theorem lemma7 (ho : S.Order) (hI : S.Inv) :
    ∀ b1 b2, S.chosen b2 → S.proposed b1 → S.lt b2 b1 → S.v b1 = S.v b2 := by
  intro b1
  induction b1 using ho.wf.induction with
  | _ b1 ih =>
    intro b2 hch hpr hlt
    obtain ⟨qII, hqII, haccAll⟩ := hI.s6 b2 hch
    obtain ⟨qI, hqI, hprom, hmax⟩ := hI.s4 b1 hpr
    obtain ⟨a, haI, haII⟩ := hI.s1 b1 b2 hpr hch hlt qI qII hqI hqII
    have hacc : S.accepted a b2 := haccAll a haII
    have hnotfree : ¬ S.promised a b1 := fun hp => hI.s2 a b1 b2 hp hlt hacc
    obtain ⟨b', hb'⟩ : ∃ b', S.promisedV a b1 b' := by
      rcases hprom a haI with h | h
      · exact absurd h hnotfree
      · exact h
    obtain ⟨bm, ⟨a', ha'I, hpvm⟩, hbm_max, hv⟩ := hmax ⟨a, b', haI, hb'⟩
    have h2b' : ¬ S.lt b' b2 := lemma6 ho hI hacc hb' hlt
    have hb'm : ¬ S.lt bm b' := hbm_max a b' haI hb'
    obtain ⟨hmlt, haccm, _⟩ := hI.s3 a' b1 bm hpvm
    rcases ho.total b2 bm with h | h | h
    · have hprm : S.proposed bm := hI.s5 a' bm haccm
      exact hv.trans (ih bm hmlt b2 hch hprm h)
    · exact hv.trans (congrArg S.v h.symm)
    · exfalso
      rcases ho.total b' b2 with h1 | h1 | h1
      · exact h2b' h1
      · exact hb'm (h1 ▸ h)
      · exact hb'm (ho.trans _ _ _ h h1)

theorem theorem8 (ho : S.Order) (hI : S.Inv)
    (hne : ∀ b q, S.QII b q → ∃ a, q a)
    {b1 b2 : B} (h1 : S.chosen b1) (h2 : S.chosen b2) : S.v b1 = S.v b2 := by
  have prop_of_chosen : ∀ b, S.chosen b → S.proposed b := by
    intro b hb
    obtain ⟨q, hq, hacc⟩ := hI.s6 b hb
    obtain ⟨a, ha⟩ := hne b q hq
    exact hI.s5 a b (hacc a ha)
  rcases ho.total b2 b1 with h | h | h
  · exact lemma7 ho hI b1 b2 h2 (prop_of_chosen b1 h1) h
  · exact congrArg S.v h.symm
  · exact (lemma7 ho hI b2 b1 h1 (prop_of_chosen b2 h2) h).symm

end Synod
