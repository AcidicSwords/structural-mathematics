# Current SAT research continuation

The source-acquired SAT compiler is maintained in
[applications/sat_compiler](applications/sat_compiler/README.md), continuing
the SI.27 work on this research branch.

Start with [the current mathematical report](applications/sat_compiler/CURRENT_RESEARCH.md).
It establishes exact source guards, checked resource remapping/reservations,
materialized binary implication acquisition, and an actual-machine total-cost
equivalence to P=NP. It retains existence/counting distinctions, source
hypotheses, reconstruction and counterexamples to weaker representations.

The continuation adds 214 checked theorem endpoints, for 3,424 in the full
Lean 4.36 source. The earlier raw obstruction collapses; a new shared-suffix
obstruction is solved by the binary source receiver. Arbitrary-CNF total
acquisition still lacks a proved input-only polynomial bound.

The [contract index](docs/SAT_COMPILER.md), exact axiom audit, executable
compiler, independent readers, semantic controls and portable replay are
included. The original release and its pinned Lean project remain historical
entry points with their own evidence.
