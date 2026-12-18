# Unbounded Pipelining in Dynamically Reconfigurable Paxos Clusters

**Abstract.** Consensus is an essential ingredient of a fault-tolerant distributed system systems. When equipped with a consensus algorithm a distributed system can act as a replicated state machine (RSM), duplicating its state across a cluster of redundant components to avoid the failure of any single component leading to a system-wide failure. Paxos and Raft are examples of algorithms for achieving distributed consensus. Practical implementations of this kind of system must support dynamic reconfiguration in order to be able to replace failed components and perform other administrative tasks without downtime. Paxos can achieve high performance by pipelining (starting work on new requests before existing requests have completed) but typically bounds the length of the pipeline to ensure consistency during reconfiguration. Raft also supports pipelining and imposes no such bound on concurrent requests, preserving consistency instead by restricting which reconfigurations may be performed.  This article shows how to extend Paxos to support a more general form of reconfiguration which subsumes the original bounded-pipeline approach as well as Raft-like fully-concurrent reconfigurations and more besides.

[Full paper (PDF)](http://tessanddave.com/paxos-reconf-latest.pdf)

## Prior art for the Leanstral RunPod harness

The existing harness has two deliberately separate layers:

- [`src/replay_lab/`](src/replay_lab/README.md) is the offline prior art for replaying past Codex + Leanstral rollouts. It normalizes session evidence, reconstructs model attempts and compiler artifacts, extracts Lean blocks, checks them in temporary files, routes diagnostics deterministically, and reports what actually happened versus what the router would have done. Replay makes no remote model calls and performs no RunPod operations.
- [`examples/`](examples/DECISION_MODELS.md) contains executable OpenCode decision-model examples. These are candidate routing helpers: they return typed probabilities, choices, and scores. They do not generate Lean and do not establish proof correctness. They can be used only to classify ambiguous diagnostics or choose among router actions.
- [`RUNPOD.md`](RUNPOD.md) documents the RunPod pod lifecycle, known-working bill of materials, and ignored local state used to resume the tracked Leanstral pod without creating duplicates.

Together these form the prior art for a live proof-assistant harness: Leanstral proposes candidates, the local Lean compiler judges them, deterministic rules handle routine diagnostics, decision models may help select ambiguous routes, and the offline replay lab tunes the routing without restarting or billing the GPU pod.

## Offline proof-session replay lab

`src/replay_lab/` contains a read-only, local-first harness for replaying Codex +
Leanstral proof-engineering sessions, reconstructing compiler feedback, routing
failures, and producing wargame reports. See
[`src/replay_lab/README.md`](src/replay_lab/README.md) for usage and
[`src/replay_lab/ACCEPTANCE.md`](src/replay_lab/ACCEPTANCE.md) for the historical
facts it verifies.
