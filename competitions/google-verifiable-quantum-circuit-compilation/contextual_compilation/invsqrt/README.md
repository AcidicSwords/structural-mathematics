# Inverse-square-root research: real circuit and representation tests

This directory contains two separate outcomes: a measured improvement to our
earlier public Taylor baseline, and a much stronger public 44-qubit reference
that changes what counts as a competitive result. It also contains exact local
proofs and bounded searches on the stronger circuit. No official verifier or
competition input archive was downloaded here, and no score was submitted.

## Measured candidate

`phase_candidates.py` replaces the pinned public generator's left-endpoint
cubic with a Chebyshev-interpolated quadratic. A compile-time adjustment to each
constant coefficient centers the error of the actual truncated integer
arithmetic. Floating-point interpolation proposes coefficients; it does not
decide acceptance. `scripts/check_circuit.py` uses exact integer phase tests.

| Measurement | Previous precision28 | New quadratic |
|---|---:|---:|
| Qubits | 160 | 151 |
| Static Toffoli-like gates | 2,947 | 2,721 |
| Non-Clifford rotations | 35 | 35 |
| Q times Toffoli proxy | 471,520 | 410,871 |
| Paper-formula cost estimate | 511,391.19 | 447,288.03 |
| Maximum error / tolerance | 0.88558 | 0.73530 |

The proxy drops 12.86%; the cost estimate drops 12.54%. The new actual circuit
passed all 3,133,452 specified inputs with one sampled measurement trajectory
per input in 27.57 seconds. The separate checker under `../math_bridge/` also
established all-record bit restoration and phase-record cancellation. See that
checker's current receipts and stated semantics; it does not run the official
competition metric.

The new circuit hash is
`8557e20926e79a4940827e4294663cff50f3b0d57e2173f134d2e23bc86c6245`.
The complete coefficient table, build metadata, and failed model-screen settings
are retained. Chebyshev approximation is classical numerical analysis, not a
new quantum-computing theorem. The pinned source retains its Apache-2.0 license
and attribution under `vendor/`.

## The competitive reference is substantially stronger

The public release at
<https://github.com/nasir26/vqcc-kaggle/releases/tag/submissions-2026-11-19>
explicitly describes its members as public Apache-2.0 notebook outputs.
Only the participant-authored inverse-square-root circuit was extracted.
The archive digest was checked against the GitHub release metadata; the member
digest matches the repository's pinned `manifests/portfolio_v16.sha256`.

* Repository commit: `2d3f1d617fbdfceca11bf119984bc66e502c0a10`.
* Public circuit digest:
  `d0227f3c548ae7f1a409159a143cf4a401de56a2414a5230a3efc4b38e0a8160`.
* Actual resources: 44 qubits, 1,549 static Toffoli-like gates, 33 non-Clifford
  rotations. Averaging one independently sampled trajectory for every legal
  input gives 1,451.43549 executed Toffoli-like gates, 3.99921 T gates, and 33
  rotations per input. This estimates conditional gate cost, not an official
  score.
* Independent simulator check: every legal input passed, one sampled trajectory
  each; maximum error / tolerance 0.999455603 at x=231; 22.63 seconds.

The author's README uses different short identifiers in its portfolio labels;
this research binds the downloaded bytes to the full member hash above. The
claimed roughly 27.91-fold official-reference improvement belongs to the public
authors and was not independently scored here. Our quadratic is **not** a
competitive improvement over this 44-qubit circuit.

The primary-source anatomy describes a representation based on an integer square
root, a small residual around that root, narrow non-restoring division, and a
cyclic phase word with fitted rotations. This is a different arithmetic design
from the old Taylor baseline. The pinned anatomy and attribution are retained
under `reference_sources/nasir26/`.

## Exact contextual macro certificates

The 44-qubit circuit has 67 top-level guarded blocks containing quantum data
mutations. Their local boundaries contain at most 16 qubits and five fresh
measurement operations. No conditional quantum data mutation occurs outside
such a block.

`macro_certificates.py` independently enumerates every admitted local bitstring
and every internal measurement outcome with bit-packed exact arithmetic. A
successful certificate requires:

1. The stated zero/one boundary hypotheses.
2. Exact restoration of all boundary qubits.
3. A sign phase independent of every internal outcome.
4. Safe classical-bit liveness: discarded outputs are never read before a
   dominating overwrite, including nested conditional scopes.

The first actual block uses six wires, one of which must be zero. The proof
therefore checks 32 legal boundary bitstrings and two measurement outcomes:
64 assignments. Its action is a sign phase and otherwise identity.

Writing its five free bits as a=q15, b=q16, c=q17, d=q40, e=q43, define

    t = a XOR ((a XOR b) AND (a XOR d XOR 1)).
    F = c*(e XOR 1) XOR (c XOR e XOR 1)*t.

The block applies (-1)^F when its outer classical guard is true. The internal
HMR outcome cancels exactly against its matching CZ correction. These identities
hold under the clean q19 boundary hypothesis. Removing the cleanup phase, the
last restoration, or the clean-input hypothesis produces concrete refusals in
`test_macro_certificates.py`.

The standalone conservative scan proves 48 local blocks under explicit boundary
hypotheses and refuses 19 broader contracts. These are **conditional local
certificates**, not a whole-circuit claim. The independent global checker reaches
26 sequential blocks and exports their exact joint boundary images over all
3,133,452 inputs. Later full-circuit analysis is owned by `../math_bridge/` and
must be read from its corresponding receipts.

## Bounded optimization tests, including losses

`fit_macro_phases.py` tests the actual 26 certified cut images. It asks whether
the required sign phase is a linear combination of constant, single-bit and
pair-product observations, or whether one/two coordinate cubic monomials give a
cheaper replacement. No cheaper representative was found. Most of these local
images fill their free-bit cube, leaving no omitted local states to exploit.

`fit_extended_phase.py` widens the language to **all 44 currently live qubits**.
It proposes a fit on actual input rows, checks it against the entire certified
domain, and feeds any separating input back into exact GF(2) elimination. At
the first one-AND block, the 991 quadratic features are inconsistent with the
required phase: a small XOR combination of actual rows has zero feature vector
and phase one. That contradiction is retained in the report and rechecked
directly, independently of the elimination history.

The second bounded experiment targets the first four-AND block. Its exact
quadratic and one/two coordinate-CCZ outcomes are in the `_08375` evidence files.
This is a limited function-representation search. It does not rule out gates on
new affine parity forms, extra workspace, a different cut, or a different
algorithm. Negative results are not presented as global optimality.

## Reproduction

With Python 3.12 on Linux, create a virtual environment and install
`requirements.txt` with `pip install --require-hashes -r requirements.txt`.
The previously prepared circuit environment also runs these commands unchanged.

```bash
python phase_candidates.py --k 9 --fp 28 --degree 2 --save
python scripts/check_circuit.py outputs/cheb_d2_k9_fp28_center1.kmb --exhaustive --batch-size 16384 --seed 20261202 --output evidence/chebyshev_full_domain.json
python scripts/check_circuit.py reference_sources/nasir26/public_frontier_invsqrt.kmb --exhaustive --batch-size 16384 --seed 20261202 --output evidence/public_frontier_full_domain.json
python test_macro_certificates.py
python macro_certificates.py reference_sources/nasir26/public_frontier_invsqrt.kmx --output evidence/public_frontier_macro_certificates.json
python fit_macro_phases.py
python fit_extended_phase.py ../math_bridge/macro_domains_extended/manifest.json --output evidence/extended_live_probe_fit.json
python fit_extended_phase.py ../math_bridge/macro_domains_extended_08375/manifest.json --output evidence/extended_live_probe_fit_08375.json
python fit_sparse_extended_phase.py ../math_bridge/macro_domains_extended_08375/manifest.json --output evidence/sparse_extended_probe_fit_08375.json
```

Regenerate the exact prefix-domain exports using the independent checker before
fitting if those source-bound intermediate masks are not included in a bundle.

## Prior-art boundary

The public repository already contains `prove_vs_model.py`, which invokes Syed
Asad Ali's symbolic checker for every input and every HMR transcript. Therefore
all-transcript verification is established prior art in this competition.
Our independent implementation and its measured behavior must not be described
as the invention of that principle.

Primary background sources:

* Khattar et al., the supplied paper, <https://arxiv.org/abs/2610.23832v2>.
* Haener, Roetteler and Svore, *Optimizing Quantum Circuits for Arithmetic*,
  <https://arxiv.org/abs/1805.12445>.
* Gidney, *Halving the Cost of Quantum Addition*,
  <https://arxiv.org/abs/1709.06648>.
* Pinned public frontier code and proofs:
  <https://github.com/nasir26/vqcc-kaggle/tree/2d3f1d617fbdfceca11bf119984bc66e502c0a10/tasks/invsqrt>.

Do not include `tmp_downloads/`, Python caches, or environments in a deliverable.
The optional downloaded release ZIP is only a provenance-check intermediate.
