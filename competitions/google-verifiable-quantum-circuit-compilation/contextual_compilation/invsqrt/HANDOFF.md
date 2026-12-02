# Actionable inverse-square-root handoff

## Start from the strong artifact

The strongest participant-authored inverse-square-root artifact actually tested
in this workspace is
`reference_sources/nasir26/public_frontier_invsqrt.kmb`, SHA-256
`d0227f3c548ae7f1a409159a143cf4a401de56a2414a5230a3efc4b38e0a8160`.
It has 44 qubits, 1,549 static Toffoli-like gates, and 33 non-Clifford rotations.
One independently sampled measurement trajectory for each of the 3,133,452
legal inputs gives 1,451.43549 mean executed Toffoli-like gates. This is a real
public circuit, not a construction tailored to a new benchmark. It passes the
complete local input, scratch, and exact phase contract. No official score is
claimed. It is a reference for integration and comparison, not proof that the
current top leaderboard has been matched.

The source is the public Apache-2.0 release
<https://github.com/nasir26/vqcc-kaggle/releases/tag/submissions-2026-11-19>,
checked against repository commit
`2d3f1d617fbdfceca11bf119984bc66e502c0a10` and its full member manifest.
Attribution, release provenance and downloaded-member hashes are retained.

The 151-qubit quadratic candidate is useful historical evidence of a 12.54%
paper-formula cost improvement over our older baseline. It is **not competitive
with the 44-qubit reference**. Do not use it as the starting point for a claim
about matching the leading entrants.

## What the bounded rewrite searches establish

The actual first four-AND guarded macro restores all boundary data and applies
a sign phase. Its reachable local domain is the whole eleven-variable Boolean
cube. Checking all 2,048 boundary assignments and all 16 joint HMR outcomes
gives a unique phase ANF with 485 terms and degree six. A sum of products of
three affine parities has degree at most three. Therefore any replacement
using only CCZ gates on affine parities and quadratic phase corrections cannot
implement this local phase. This is an exact obstruction for that family,
not a lower bound for arbitrary circuits.

Using all 44 currently live wires enlarges the observation language. Two
source-bound experiments show that even this language cannot express the
first one-AND or first four-AND phase using only quadratic coordinate features.
Each report retains an explicit contradictory XOR of actual input rows. For
the four-AND block, an additional exact search on 2,048 actual input rows rules
out quadratic features plus at most two coordinate cubic monomials. That last
test does not cover newly synthesized affine parities, nonlinear temporary
features, changes to earlier computation, or other circuit cuts. No cheaper
rewrite was found and no modified frontier circuit is being offered.

These failures indicate where the representation needs to change: before the
restricted local phase boundary, or by supplying a useful nonlinear feature
that the present wires do not already expose. Repeating the same quadratic
fit on these same domains cannot produce a different answer.

## Next algorithm-level work, in order

1. **Integrate with the existing competition workspace first.** Locate the
   other agent's actual latest submission, generator, official verifier and
   score receipts; hash its circuit and run the independent local checks.
   Compare it against the 44-qubit public reference using the official metric.
   Preserve whichever actual circuit is better. The public snapshots here do
   not include every generator dependency for the strongest architecture:
   `syed_model.py` expects external model JSON files, and the published proof
   driver imports an external symbolic checker. A source snapshot is not a
   self-contained rebuild of the frontier.
2. **Change division or its uncomputation, with the phase contract as the
   objective.** The pinned anatomy uses normalization, an integer square root,
   a narrow residual, non-restoring division and a cyclic phase word. Its
   historical 46-qubit stage profile places substantial work in divider
   forward/inverse passes. Those historical stage counts must not be relabeled
   as a measured profile of this 44-qubit artifact. Reprofile the available
   current generator, then test whether one less quotient row, a narrower late
   divisor, or a changed residual representation can meet the phase intervals
   after a joint refit. Any change must pay for restoration and conditional
   corrections, not only the forward arithmetic.
3. **Search joint reachable boundaries where nonlinear relations are useful.**
   The real four-AND cut has no missing local free-bit states to exploit. A
   different cut may expose a carry, root residual or quotient bit that makes
   the target phase simpler. Export its full reachable image from the exact
   checker before fitting; include the cost of creating or retaining every
   extra feature. This is a concrete version of changing the receiver's
   representation, rather than assuming unconstrained independent wires.
4. **Treat angle fitting as a coupled recovery step.** The public authors
   already fit the 33 rotations to the actual arithmetic. Their historical
   notes report an almost saturated angle LP for an earlier fork. Merely
   retuning those old angles is not evidence of a substantial opportunity.
   Refitting becomes useful after changing the arithmetic features or widths,
   and should optimize the score's joint qubit, arithmetic and rotation cost.

No result above establishes that any of these next candidates will beat the
public reference. They specify actual code-level hypotheses to test, with the
independent complete-domain and all-record certificates available to reject
incorrect attempts quickly.

## Reproduction and audit boundaries

`README.md` contains the commands to rebuild the quadratic, run the unchanged
Kickmix-based complete-domain checker, rerun six macro regression groups, and
reproduce the exact feature-fit obstructions. `scripts/check_circuit.py` and
`requirements.txt` were copied unchanged from the existing project; their
hashes are included in `evidence/final_source_manifest.json`.

The root agent's subsequent `check_exact_phase.py` and composite verifier and
the sibling `../math_bridge/` all-record checker are separately owned work.
Use their final audited receipts for current timings and end-to-end claims.
The public `prove_vs_model.py` already documents all-transcript verification;
the independent implementation here must not be presented as invention of
that principle. Exclude `tmp_downloads/`, environments and caches when
packaging this directory.
