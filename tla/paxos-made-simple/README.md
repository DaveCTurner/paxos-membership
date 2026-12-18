# Paxos Made Simple: TLA+ specification and proof

These unmodified modules are from the [TLA+ Proof Manager examples](https://github.com/tlaplus/tlapm/tree/9ddcfb94912347e6115aa51830fdbf8ad67e398b/examples/paxos). `Paxos.tla` specifies the algorithm from *Paxos Made Simple* and contains its TLAPS-checked proof; `Consensus.tla` supplies the abstract specification used by its refinement theorem.

With [TLAPS](https://proofs.tlapl.us/) installed, run `tlapm Paxos.tla` in this directory. TLAPS supplies the `TLAPS` module; `Integers` and `TLC` are standard TLA+ modules.
