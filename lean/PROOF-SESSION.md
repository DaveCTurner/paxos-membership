# Proof-session comparison

The session used Leanstral 1.5 on a single H200, with local Lean 4.33.1 checking
every retained declaration. Every retained statement is kernel-checked. The
comparison below records the outcomes that shaped the retained development.

## Outcomes

| Obligation | Outcome |
| --- | --- |
| Synod rewrite | The retained proof keeps the well-founded induction without importing a transitivity premise it does not supply. |
| Quorum-defined choice | Named distinctly; the retained `Votes.agreement` carries values in votes, proves equality of those values, and uses the Synod induction plus the one-value-per-ballot rule. |
| Acceptor compaction | Rejected; the kernel-checked preservation argument stands. |
| Three-frown reduction | `chosen_topology` is an explicit protocol invariant; the retained proof uses only the same/adjacent read/write overlaps. |
| Finite maximum reports | The retained S4 uses the greatest-report witness supplied by finite quorum replies directly. |

A source review found a real circularity in the first suffix-promise wrapper:
its `core` premise already contained the epoch bound it claimed to derive. The
final split into `CoreInv` and `Inv` removes that back-edge, and the kernel
confirms the dependency graph. A local greatest-report witness is what removes
Isabelle's global `proposed_finite` premise.

## Overfitting and semantic collapse

The layered development is not an encoding of the concrete `100/1/101` example.
The ballot order, quorum systems, values, and message histories are generic. The
acceptor theorem covers every reachable trace, and the numeric example is only
a regression theorem. The concrete era/round ballot instance is an additional
usability check, not the domain of the main agreement proof.

The retained organisation follows the source argument. It keeps ballot
induction, topology reduction, suffix promises, quorum-defined choice, and
acceptor transitions as separate obligations. The identity `history` wrapper
was removed. The `CoreInv`/`Inv` split remains because it proves something: the
suffix-promise layer supplies a field the core does not contain. The append-only
module retains one common-prefix theorem rather than porting the whole Isabelle
locale hierarchy.

## Final semantic audit

A build is evidence for the exact theorem stated, so the final audit compared
that statement with Lamport's TLA+ rather than relying on the module name. It
found that the earlier `QuorumChoice.agreement` proved equality of values
attached to ballots, not equality of the values named by `ChosenIn(v,b)`. The
current vote-carrying model fixes that. `Votes.agreement` takes two quorums
whose votes carry `v` and `w`, and concludes `v = w`. Its axiom audit is empty.

The same audit removed an equivalence premise between the Isabelle success-message
predicate and Lamport's quorum choice. The reconfiguration theorem now uses the
quorum certificate directly and takes `ChoiceTopology`, the Isabelle epoch side
condition for recognising a phase-II choice. This is an explicit premise, not a
claim that the three overlaps imply the numeric epoch bound.

## Scope and evidence

`lake build` succeeds and `lake env lean Audit.lean` reports no `sorryAx`. The
main agreement theorems use no axioms. Arithmetic proofs use only the standard
`propext` and `Quot.sound`. These checks establish the stated Lean theorems,
not an implementation refinement or a temporal liveness result.
