# Handoff for the competition and formalization agents

## Start here

Use the current public artifacts identified by the two user-supplied notebooks,
not the older 44-qubit inverse from the preceding research package.

| Item | Location | Meaning |
| --- | --- | --- |
| Source notebooks and all component pins | `notebooks/`, `portfolio/component_ledger.json` | Read-only source and saved-output audit |
| Current inverse source | `reference_inputs/invsqrt.kmb` | 36Q, SHA `4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09` |
| Current chemistry sources | `reference_inputs/chemistry_source.zip` | All 15 loaders and exact `33cf4f88...` NPZ, full hashes in `SOURCE_MANIFEST.json` |
| Optimized chemistry | `outputs/chemistry_candidate.zip` | 117,341 fewer CNOTs; same nonlinear operations and parameters |
| Cleaned inverse | `outputs/invsqrt_dead_guard_cleanup.kmb` | 707 provably unreachable instructions removed; same expected priced resources |
| Chemistry compiler | `build_chemistry.py`, `chemistry/` | Rebuild, exact rewrite checks, independent audits and actual-workload benchmark |
| Phase search | `math/`, `phase/` | Temporal sign/Z4 languages, correlated record tracer, exact candidate admission and retained failures |
| Official local check | `run_official.py` | Uses the organizer files already downloaded in the other workspace |

The source files came from the public `ozertuu/quantum-sim-linalg-cache`,
version 79, via ordinary unauthenticated dataset downloads. Acquisition
receipts, upstream notices and complete hashes are retained. Notebook metadata
contains stale descriptions; prefer the bytes and direct verification.

## What is already checked

- The current inverse source passes every specified input and every padded
  raw measurement record, with exact integer phase-accuracy inequalities.
- The accepted inverse cleanup passes the same complete obligations. Its
  smaller static gate count is not a lower expected Toffoli cost.
- Every chemistry cancellation has a replayed commutation transcript. Every
  affine replacement has the same full affine transformation as its source.
  Independent operator/Kraus audits check the implementations.
- The actual-source benchmark checks all 1,219 addresses in both promised
  directions, plus arbitrary-target source/candidate equivalence, totaling
  4,680,960 shot-passes. Its observed `Simulator.do` speedup is 1.2133x.
- The frozen earlier `contextual_compilation` sources and original 166-file
  mathematical release are preserved. No new Lean theorem is claimed.

## First unresolved integration step

This checkout does not have the organizer's `data/verifiers/` files. The other
agent does. On its compatible Linux host, from this directory run:

```sh
python build_chemistry.py
python run_official.py --host-data ../data --component both
```

The second command evaluates source and candidate with the organizer entry
points. Record that result before assembling a new full submission. Keep the
existing DQI artifact; this work has not generated a replacement for the
current 900-qubit `3fb3bafb...` decoder. Combine only the `dfthcsos/` component
directory and the chosen inverse binary with that DQI file. The candidate ZIP
also carries licenses; it is a component distribution, not a complete entry.
The public notebook's leaderboard number is not our submission score.

The goal remains matching the actual leader and then improving. Obtain a fresh
leaderboard snapshot from the established competition workspace. A participant
snapshot reported 35.08412 on 2 December; that is retained as a reported target,
not certified here as the current live ranking. Relative to 33.40544 it would
require 13.6783% lower product cost, or 4.7847% lower cost in each task if equal.

## Do not repeat these failed assumptions

1. Treating a chemistry loader as an arbitrary-target XOR oracle is wrong for
   these assets. Incoming angle-word bits are cached features. Test the true
   previous/current-word contexts and compare arbitrary inputs directly with
   the source circuit when claiming universal rewrite equivalence.
2. A zero-error DQI run and a one-error run are not identical evaluations.
   Preserve salt, shots, circuit hash and confidence penalty. The supplied
   Konrad output reports one error; Apex's zero-error DQI number is prose.
3. A sampled phase match is not an identity. Five current-source CZ candidates
   fail at input 2. The complete candidate checker rejected them.
4. Local degree or affine-rank obstructions constrain their specified
   representation, not every circuit. Conversely, adding many temporal
   columns can interpolate a small sample while failing real inputs.
5. In `Z/4`, carries operate on Boolean functions. Componentwise borrowing on
   record-ANF coefficients loses correlations and is unsound.
6. Static Toffoli deletion is not automatically a resource saving. All 48
   removed paid-gate instructions in the accepted inverse cleanup had false
   guards and zero expected execution count.

## Next algorithm experiment

The supplied public portfolio already exploits narrow inverse arithmetic,
measurement-based uncomputation, field/tower structure, classical DQI mask
selection, and specialized shared-feature chemistry loaders. Local gate
deletion, fixed-angle refits and weight-only chemistry changes have extensive
negative or tiny-gain evidence.

Use the phase-observation engine to evaluate a **changed nonlinear DAG or
boundary**, with its complete cost. A specific finite target is the fixed
GF(2^12) inverse character, with all 4,096 inputs available for exact synthesis:
the source-available 34-Toffoli circuit cannot be shortened by the tested sign
observations along its existing prefixes. A different nonlinear schedule,
caller-specific reachable promise, or Clifford-ring synthesis remains open.
The phase-normalization identity is known and costs only CNOTs; it is not by
itself a new gate saving. The source component and exact obstruction are in
`portfolio/` and are explicitly distinguished from the current compiled DQI.

For the current inverse, the temporal Z4 module is an implemented evaluator
for future boundary changes. The completed search found no accepted repair
removal in its listed windows, including one full-suffix test. Do not report
its `removed_toffoli_like` proposal field as an achieved gain.

## Formalization boundary

The written finite-module carry lemma, time-dependent potential identity and
support-based Clifford identities are ready for statement review. Keep these
separate from the other agent's DQI syndrome-uniqueness proof. Any Lean work
should explicitly bind the carrier, actual chronological observations,
measurement-variable freshness, integer lifts and physical emission rules.
These Python experiments do not prove a quantum advantage, a new matrix
multiplication exponent, or a universal complexity collapse.
