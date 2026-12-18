# Historical acceptance facts

The replay harness is considered correct only if it reproduces these distinctions
from the stored rollout and `.tmp` artifacts.

1. **Attempt 1 removed `trans` from `Synod.Order`.** The generated `Order`
   contains `wf` and `total` but no `trans` field.
2. **Attempt 1 used `ho.total` as if it were transitive.** The source applies
   `ho.total` to three arguments even though `total` returns a disjunction.
3. **Attempt 1 failed to compile.** The saved build log reports `Function
   expected at ho.total ...`.
4. **Attempt 5 contained `sorry`.** Both the model response and compiler output
   show the placeholder.
5. **Attempt 2 compiled but strengthened the model.** It added an `S6` premise
   saying that a quorum of votes implies `proposed`.
6. **The corrected quorum-choice pass removed that premise.**
   `repair2_round1` has no `S6` invariant field and proves `prop_of_quorum`
   locally.
7. **The exact attempt-1 diagnostic was not sent back to Leanstral.** A later
   repair prompt contains an equivalent recompiled diagnostic, but its source
   path is `.tmp/proof-attempts/repair1_round0.lean`, not the original
   `lean/Attempts/attempt1_synod_minimal.lean`. The harness must report exact
   feedback as false and equivalent feedback as true.
8. **Later prompts contained mathematical corrections, not that exact
   diagnostic.** In particular, the quorum-choice repair asks to remove an
   unnecessary invariant; it does not paste the attempt-1 build log.

These facts are encoded in `replay_lab/tests/fixtures/acceptance_facts.json` and
checked by `replay_lab.acceptance`.
