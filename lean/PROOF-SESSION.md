# Proof-session comparison

The session used Leanstral 1.5 on a single H200, with local Lean 4.33.1 checking
every retained declaration. The model’s prose was not accepted as proof. The
comparison below distinguishes semantic errors, Lean errors, and presentation
choices.

| Attempt | Result | Reason |
| --- | --- | --- |
| 1. Minimal Synod rewrite | Rejected | It claimed well-foundedness supplies transitivity, then replaced a transitive step with totality. The generated file failed Lean. |
| 2. Quorum-defined choice | Revised | The first version compiled but added “a quorum of votes implies proposed” as an invariant. A later semantic audit also found that comparing ballot-attached values was weaker than Lamport’s `ChosenIn(v,b)`. The retained `Votes.agreement` carries values in votes, proves equality of those values, and uses Turner’s induction plus the one-value-per-ballot rule. |
| 3. Acceptor compaction | Rejected | It called the used `current_safe` helper unused, emitted malformed Lean, and eventually contradicted the kernel-checked preservation argument by confusing report and vote ballots. |
| 4. Three-frown reduction | Revised | It initially called the epoch premises circular, then recognised that `chosen_topology` is an explicit protocol invariant. The retained proof uses only the same/adjacent read/write overlaps. |
| 5. Finite maximum reports | Rejected | It invented an inconsistent report structure and left `sorry`. The retained S4 uses the greatest-report witness supplied by finite quorum replies directly. |

Further passes tested a concrete ballot order and a local report-preservation
lemma. The model’s ballot proof left `sorry` in totality. Its report proof
invented a constructor for a definition and also left `sorry`. The corresponding
retained proofs were written directly and checked by Lean.

## What improved through collaboration

The most productive pattern was to state one mathematical obligation, correct
its premises explicitly, and ask for an explanation before requesting code. On
that pattern Leanstral correctly explained why a local greatest-report witness
removes Isabelle’s global `proposed_finite` premise. Its architecture review also
prompted two useful editorial changes: naming quorum-defined choice distinctly,
and separating Turner’s choice-epoch bound from the quorum certificate.

A source review found a real circularity in the first suffix-promise wrapper:
its `core` premise already contained the epoch bound it claimed to derive. The
final split into `CoreInv` and `Inv` removes that back-edge. A later review
correctly judged this distinction load-bearing, although its prose misnamed the
case split. The kernel confirms the dependency graph.

## Compiler-guided repair passes

The initial comparison did not consistently return Lean diagnostics to the same
model attempt. Mathematical critique and corrected premises were sometimes sent
instead. Those are different feedback channels. The following repair passes were
therefore run explicitly, preserving the original source and each Lean result.

| Repair target | Round 1 | Round 2 |
| --- | --- | --- |
| Minimal Synod rewrite | Still failed: it kept the removed transitivity premise and repeated the invalid call | Became longer and failed at the first token |
| Quorum-choice interface | Compiled after removing the added quorum-implies-proposed invariant and deriving it from S5 | Not needed |
| Concrete lexicographic ballot | Removed `sorry` but still failed | Still failed with pattern and identifier errors |

This qualifies the assessment of the model. Exact diagnostics helped with an
interface correction, but did not reliably repair the mathematical proof or the
small order example. The retained development uses the compiler-checked direct
proofs, with the successful quorum-choice insight incorporated after semantic
review. Rejected sources and their build logs are kept outside the library under
`.tmp/proof-attempts/`.

## Overfitting and semantic collapse

The layered development is not an encoding of the concrete `100/1/101` example.
The ballot order, quorum systems, values, and message histories are generic. The
acceptor theorem covers every reachable trace, and the numeric example is only
a regression theorem. The concrete era/round ballot instance is an additional
usability check, not the domain of the main agreement proof.

Semantic collapse was frequent under broad rewrite prompts. The model repeatedly
forgot fixed premises, invented structures, and rewrote a compiling theorem into
an incorrect one. The final editorial review even described tactic placeholders
as holes in a file that already compiled. Persistent context helped only when it
was compressed into exact decisions. Long transcripts exceeded the configured
8,192-token context and made source tracking worse.

The retained organisation follows the source argument rather than the model’s
largest output. It keeps ballot induction, topology reduction, suffix promises,
quorum-defined choice, and acceptor transitions as separate obligations. The
identity `history` wrapper was removed. The `CoreInv`/`Inv` split remains because
it proves something: the suffix-promise layer supplies a field the core does not
contain. The append-only module retains one common-prefix theorem rather than
porting the whole Isabelle locale hierarchy.

## Final semantic audit

A build is evidence for the exact theorem stated, so the final audit compared
that statement with Lamport’s TLA+ rather than relying on the module name. It
found that the earlier `QuorumChoice.agreement` proved equality of values
attached to ballots, not equality of the values named by `ChosenIn(v,b)`. The
current vote-carrying model fixes that. `Votes.agreement` takes two quorums
whose votes carry `v` and `w`, and concludes `v = w`. Its axiom audit is empty.

The same audit removed an equivalence premise between Turner’s success-message
predicate and Lamport’s quorum choice. The reconfiguration theorem now uses the
quorum certificate directly and takes `ChoiceTopology`, Turner’s epoch side
condition for recognising a phase-II choice. This is an explicit premise, not a
claim that the three overlaps imply the numeric epoch bound.

## Scope and evidence

`lake build` succeeds and `lake env lean Audit.lean` reports no `sorryAx`. The
main agreement theorems use no axioms. Arithmetic proofs use only the standard
`propext` and `Quot.sound`. These checks establish the stated Lean theorems,
not an implementation refinement or a temporal liveness result.
