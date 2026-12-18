# Ticket 1170: Leanstral RunPod proof-assistant harness with decisions

This document is the committed development contract for ticket `1170`.

## Coding brief

Build a local Python harness that runs a sustained Codex–Leanstral proof-engineering loop on RunPod, routes compiler failures to appropriate repairs, and supports offline replay of past Codex rollouts. The harness must start the pod once, retain its identity and credentials, and replay experiments without starting or stopping infrastructure.

Work in `/Users/Shared/UnboundedViewstampedReplication/paxos-membership`. Preserve existing work. Do not change the Isabelle sources, paper, or production Lean proofs merely to test the harness. Candidate proofs and replay outputs belong in ignored runtime scratch directories. Implementation uses bounded one-ticket delegatee lanes; the orchestrator reviews, tests, and commits each green lane. Do not create branches or worktrees.

### Existing infrastructure

Use the existing `Justfile` and `RUNPOD.md`:

```bash
just runpod-up
just runpod-status
just runpod-wait
just runpod-stop
```

`runpod-up` resumes the tracked pod; `runpod-create` creates one only when no tracked state exists. Never create a second pod because the first is still loading.

Durable local files live under `.runpod/`:

```text
.runpod/bin/runpodctl
.runpod/state/leanstral-pod-state.json
.runpod/state/leanstral-vllm-key
```

Known-working configuration:

- `runpodctl 3.2.0-73f2d2f`
- one Secure Cloud NVIDIA H200
- `vllm/vllm-openai:v0.32.0`
- model `mistralai/Leanstral-1.5-119B-A6B`
- CUDA floor 13.0
- 160 GB container disk
- HTTP port 8000
- OpenAI-compatible `/v1/chat/completions`
- expected readiness delay: roughly four to five minutes

The pod state supplies the proxy URL. The bearer key comes from the key file. Never print or commit either secret. `.runpod/` and `.tmp/` are ignored.

### Core workflow

Implement this state machine:

```text
load task and intended theorem
  → call Leanstral
  → extract candidate Lean
  → perform cheap structural checks
  → compile locally with Lake/Lean
  → classify the exact result
  → accept, reject, mechanically repair, or request a targeted retry
  → record the complete attempt
```

Leanstral proposes formal arguments. The local Lean compiler adjudicates compilation. A successful compilation does not establish that the proposition matches the requested mathematics; retain a separate semantic-review state.

Persist every attempt as JSON plus readable Markdown, including:

```text
attempt id and parent id
task id and intended theorem statement
prompt messages actually sent
raw model response
extracted Lean blocks
model and usage statistics
candidate file path
compiler command, exit code, stdout, stderr, and duration
router classification and selected action
retry number and repeated-diagnostic count
semantic-review outcome, if performed
final disposition
```

Never describe a diagnostic as “sent to Leanstral” unless it appears in a subsequent recorded request.

### Response extraction

Leanstral may return prose, one Lean block, several Lean blocks, or an incomplete response. Implement extraction that:

- recognises `lean`, `lean4`, and unlabelled fenced blocks;
- preserves source order and exact text;
- handles responses with no fenced block by treating the whole response as a candidate only when explicitly requested;
- records truncated or malformed responses without inventing missing code;
- compiles one explicit candidate at a time;
- never concatenates unrelated proof fragments into a purported solution.

Reject candidates containing `sorry`, `admit`, `native_decide`, or newly introduced `axiom` declarations. Also inspect the final axiom audit for `sorryAx`.

### Compiler-error routing

Run candidates from the Lean project with `lake env lean`, using temporary candidate files. Parse diagnostics into structured records containing severity, file, line, column, message, and source excerpt.

Start with deterministic routing:

| Condition | Action |
|---|---|
| Forbidden placeholder or new axiom | Reject; request a complete replacement only if retries remain |
| HTTP/proxy not ready | Wait or report infrastructure state; do not create another pod |
| Model response truncated or malformed | Request only the missing candidate, with a smaller output target |
| Unknown identifier or constant | Targeted namespace/import retry |
| Application type mismatch | Targeted type/projection retry with the full diagnostic |
| Syntax or parser error | Targeted syntax retry |
| Unsolved arithmetic goal | Offer a local `omega` experiment |
| Tactic made no progress | Retry with the goal state and failing tactic |
| Same diagnostic fingerprint twice | Stop the local retry loop and request proof-design review |
| Compilation succeeds | Run placeholder/axiom checks and semantic comparison |
| Statement or premises changed | Reject as semantic drift; do not call it proved |

A diagnostic fingerprint should normalise paths, line numbers, and cosmetic whitespace while retaining the error category and relevant identifiers.

Deterministic rules take precedence. Use a decision model only for ambiguous cases, such as choosing between a local repair and a fresh proof design. Reuse the typed-question approach in `examples/openai/decide.py`, `examples/google/decide.py`, and `examples/typesafe/decide.py`; decision models return probabilities, choices, and scores rather than replacement Lean.

The router must output a decision record before executing the action:

```json
{
  "classification": "application_type_mismatch",
  "action": "targeted_leanstral_retry",
  "confidence": 0.91,
  "reason": "projection supplied where a function argument was expected",
  "retry_budget_remaining": 1,
  "evidence": ["compiler", "deterministic_rule"]
}
```

A low-confidence decision model result must fall back to a conservative deterministic action. Decision models must never mark a proof correct.

### Targeted retries

A retry should contain the intended theorem, the failing candidate, exact compiler diagnostics, and one narrow instruction. Do not resend an expansive architectural brief for a local type error.

For example:

```text
The intended proposition and all premises are fixed. Do not add axioms,
premises, or placeholders. Here is the previous candidate and the complete
Lean diagnostic. Return one complete replacement Lean block that changes only
what is required to eliminate this diagnostic.
```

Maintain the conversation transcript, but bound retries per task. Stop when:

- the candidate compiles and passes structural checks;
- the same diagnostic repeats;
- the retry budget is exhausted;
- the model changes the theorem statement or adds premises;
- the response budget is exhausted;
- the endpoint becomes unavailable.

Escalation means returning the problem to the human or requesting a fresh proof-design attempt, not silently broadening the model.

### Live and replay modes

Provide explicit modes:

```bash
python -m leanstral_harness live --task task.json
python -m leanstral_harness replay --rollout rollout.jsonl
python -m leanstral_harness tune --attempts attempts.jsonl
```

Replay mode must make no network calls and no RunPod mutations. It must reuse stored model responses and stored compiler artifacts, optionally recompiling candidates locally when requested. Replaying ten router configurations must not restart the pod or invoke Leanstral.

Integrate with the existing `src/replay_lab/` extraction work where useful. Read raw Codex rollouts directly from JSONL and support Total Recall with:

```bash
total-recall --harness codex --session SESSION_ID extract-by-type --type all --full
```

Preserve user messages, assistant text, tool calls, tool outputs, model changes, and compaction boundaries. Keep private reasoning out of published reports. Assistant prose is historical evidence, not proof that an action occurred.

For each historical attempt, compare:

```text
historical prompt and response
actual compiler artifact
historical next action, if evidenced
proposed router action
whether the proposed action would have helped
tokens and latency that could have been avoided
```

Do not infer missing historical outcomes; use `unknown`.

### Tuning and reporting

Support versioned router configurations so thresholds and rules can be changed without editing history. Report per-attempt and aggregate results:

- compile success rate;
- semantic-drift rejections;
- forbidden placeholders;
- diagnostic classes;
- targeted retries that resolved the failure;
- repeated-failure loops avoided;
- router agreement with evidenced historical actions;
- Leanstral calls, tokens, and estimated GPU time avoided;
- cases requiring human mathematical judgement.

Tune against held-out attempts as well as the examples used to write the rules. A rule that merely memorises one rollout is not evidence of general improvement.

### Acceptance criteria

The implementation is acceptable when:

1. One `just runpod-up` followed by the harness reuses the tracked pod across multiple attempts.
2. The harness waits for `/v1/models`; it never treats RunPod `running` as model readiness.
3. A malformed multi-section response produces explicit extraction records rather than fabricated Lean.
4. A stored `application type mismatch` produces a targeted retry containing that exact diagnostic.
5. Repeating the same diagnostic twice stops the local retry loop.
6. A compiling response containing `sorry` is rejected.
7. A compiling theorem with an added premise is marked for semantic rejection.
8. Replay of the five historical attempts performs zero remote model calls and zero RunPod mutations.
9. Changing router configuration and replaying again does not restart the pod.
10. Reports clearly distinguish compilation, semantic correctness, router predictions, and historical facts.

Use Python 3.12+ for the harness, with standard-library JSON/CSV and subprocess support where practical. The existing standalone decision examples may retain their `uv` Python 3.13 and pinned `httpx==0.28.1` setup. Keep experiment code and generated candidates out of the production proof modules until a human selects a result for integration.

## Real problem to solve

The harness is infrastructure and scaffolding for the following concrete proof-engineering problem.

### Review request

> Review the final Lean proof against Turner’s Isabelle and Lamport’s TLA+ and tell me exactly what it proves, what it assumes, and what is still missing.

### Review result

The central safety proofs are sound, but this is a **conditional proof about message histories**, not a verified implementation or a complete refinement of Turner’s Isabelle or Lamport’s TLA+.

#### What it proves

| Module | Exact result |
|---|---|
| `Synod.lean` | Turner’s P2b argument: if ballot `b₂` is chosen, `b₁` is proposed, and `b₂ < b₁`, then their values agree. Theorem 8 concludes that any two chosen ballots carry the same value. |
| `Topology.lean` | A later proposal’s phase-I quorum intersects the phase-II quorum for the instance, using same-era or adjacent-era overlap. |
| `Paxos.lean` | Per-instance agreement for Turner’s explicit success-message history, using `QI(e(b))` for proposals and `QII(e(i))` for choices. |
| `Pipeline.lean` | Derives the proposal-epoch bound from free, bound, or suffix promises. `suffix_unbounded` proves that a suffix promise at `j` remains usable at `j + distance` for any distance. |
| `QuorumChoice.lean` | If a quorum votes for `v` in ballot `b` and another quorum votes for `w` in ballot `c`, then `v = w`. This matches Lamport’s `ChosenIn(v,b)` value-level statement. |
| `Acceptor.lean` | Every guarded acceptor trace preserves the greatest-vote report, the ballot floor, and all previous promise reports. `higher_accept_rejects_lower` proves that a higher phase-two acceptance rejects a later lower ballot. |
| `Ballot.lean` | Era/round lexicographic ballots are well-founded and totally ordered, later ballots cannot have older eras, and a larger ballot exists in a chosen later era. |
| `AppendOnly.lean` | Two extensions of a known prefix agree on everything known in that prefix. |

The acceptor regression checks the exact sequence: accept `100:b` without a phase-one promise, reject delayed `1:a`, then prepare `101` and report `100:b`.

The Synod interface supplies a greatest bound-report witness for each proposal directly, so it does not need Isabelle’s global `proposed_finite` premise and `max_of` construction. Finite quorum replies justify that witness operationally.

#### What it assumes

The main results are conditional on structures describing valid message histories. They do not begin with a distributed execution and derive those histories.

- Synod assumes a well-founded strict total ballot order, the free/bound promise rules, the proposal value rule, `accepted ⇒ proposed`, choice backed by a quorum of acceptances, and nonempty phase-II quorums where a witness is needed.
- Topology assumes exactly `QI(e) ⌢ QII(e)` and `QI(e) ⌢ QII(e+1)`. The third overlap follows by applying the same-era rule at `e+1`. There is no prepare–prepare overlap premise.
- The epoch reduction assumes `e(b) ≤ e(i)`, `e(i) ≤ e(c)+1`, and ballot-era monotonicity. These are protocol premises. The three quorum overlaps do not prove the numeric epoch bounds.
- `Pipeline.Inv` assumes monotonic instance epochs, promise-era bounds relative to `min(j, known)`, and the suffix-promise no-lower-acceptance rule. It derives the full `promisedTopology` field from those obligations. That derivation is not circular in the final code.
- The vote model assumes every vote in ballot `b` carries `proposalValue b`. Lamport proves the corresponding `VotedOnce` fact from the 2a uniqueness rule and `MsgInv`. Here, that value discipline is a premise.
- The acceptor model assumes every request goes through its guarded functions. It does not model a caller bypassing those guards.
- `Reconfiguration.ChoiceTopology` explicitly states the epoch condition for recognising a quorum-defined choice as a phase-II success. That correctly separates Lamport’s mathematical choice from Turner’s success-message emission rule.

#### What is still missing

The largest gap is **reachability**. Turner’s `Invariants.thy` proves that adding multi-promises, free promises, bound promises, proposals, acceptances, and choices preserves the message-history invariants. Those preservation proofs are not ported here. The current development assumes valid histories and proves agreement over them.

The epoch/configuration sequence model is also incomplete. Turner’s `chosen_to`, `max_chosen_to`, `i_max`, `e_max`, and append-only epoch/quorum sequences are not connected to the abstract epoch functions. The standalone append-only theorem proves the useful list fact, but not that the protocol’s sequences actually satisfy it.

There is no proof connecting local acceptor traces to a global distributed history. The acceptor theorem establishes the right local promise behaviour, but no map currently constructs a valid `Synod`, `Pipeline`, or `Reconfiguration` history from a collection of acceptor executions.

Against Lamport’s TLA+, the development does not model the complete `msgs` state or `Phase1a`/`Phase2a`. It does not prove the 2a-uniqueness rule, `SafeAt`, `WontVoteIn`, `TypeOK`, the complete inductive `Inv`, or the refinement of the abstract `Consensus` module. The vote-carrying agreement theorem is a proof of Lamport’s safety conclusion under a compatible history model, not a refinement proof of his TLA+ specification.

Turner’s weighted-majority intersection results, topology validity machinery, and the administrative message-update lemmas are also absent.

There is no temporal liveness proof. The model contains no eventual leader, fairness, retries, delivery, value availability, or eventual-choice statement. The ballot helper omits Turner’s owner condition and the quantification over every earlier era. Learning, committed-slot deduplication, NACKs, catch-up, and timeouts are outside the model.

The build succeeds and the axiom audit is clean. `Synod.theorem8`, `Votes.agreement`, `Pipeline.suffix_unbounded`, and the ballot-order results use no axioms. The remaining proofs use only `propext` and `Quot.sound` from arithmetic tactics.

Overall: the development is a sound **safety proof over explicitly constrained histories**, with a faithful Synod induction and a correct local acceptor trace. The next proof that would materially strengthen it is a reachable-transition model whose message steps establish the history invariants now supplied as premises.

### Concrete development goal

> Close the reachability gap. Model the actual message transitions, prove the history invariants are preserved, and connect the acceptor traces to the global history. Keep the current safety proofs and delayed-ballot regression. Use the new `examples/DECISION_MODELS.md` decision-model approach.
