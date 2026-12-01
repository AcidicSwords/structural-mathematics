# Agent instructions

1. Read `math/THEORY.md`, `math/registry.json`, and `formal/README.md`. Preserve theorem scope, notation, and the distinction between proof, acquisition and replay.
2. First run release integrity and Python tests, then `cd formal && lake update && lake exe cache get && lake build`. Record actual output. Fix candidate Lean syntax/API issues while preserving statements. No proof bypasses or hidden axioms. Mark remaining obligations explicitly.
3. Prioritize the SC.03 soundness checker (independent of discovery), then SC.01 DVR horizon, SC.02 spectral characterization, SC.07–09 observable and transfer consequences. Do not treat local theorem proofs as coverage of global claims.
4. Keep exact arithmetic and actual-source word provenance. For small characteristic, replace the capped invariant-subspace search with a checked finite-field module decomposition backend before asserting production complexity. Benchmark against strong structured alternatives and include acquisition/replay costs, negative cases, and lifecycle edits.
5. Record theorem corrections, tests, and dependencies. No publication novelty claim until reviewed against relevant literature. Do not refactor unrelated historical research into this package unless a proved dependency requires it.
