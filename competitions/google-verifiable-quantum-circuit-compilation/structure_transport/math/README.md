# Temporal phase transport: reproducible search and limits

This directory contains an actual-source optimizer experiment, its mathematical
contract, and its negative evidence. **No verified Toffoli reduction was found
by these searches.** An enlarged description language is useful only when it
represents an actual repair cheaply; the retained circuit did not yield such a
replacement in the tested spaces.

The source is the current downloaded inverse-square-root binary:

```
4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09
```

It has 36 quantum wires and 1,609 HMR instruction occurrences. Its canonical
text hash is
`5ae90dc65f61cf03064e18e594771956cd75c97503f8cddcbcdf1c0ad67ac9d2`.
The acquired artifact is `../reference_inputs/invsqrt.kmb`; its complete
verification receipt is `../evidence/invsqrt_full_certificate.json`. The 264 proposed balanced repair
intervals are bound by `../phase/current_balanced_regions.json`.

## What the translation changes

The object being optimized is a phase function on a complete circuit history:
actual input, fresh correlated measurement records, quantum wire values, and
classical storage. A wire at one time and that same wire later are different
available observations of that history.

`TEMPORAL_PHASE_TRANSPORT.md` proves the transport and Boolean-gradient
identities, states the classical-liveness and coherent-phase obligations, and
connects them to the repository's contextual-observation rules.
`DYADIC_RELATION_LIFT.md` proves why permitting Clifford S phases enlarges the
language from a binary sign span to a module over `Z/4`. The latter includes
carry functions from relations among observations at different times. It is
not a new general theorem about finite modules, and neither written note has
been added to the central Lean proof ledger.

The key concrete identity around an already required Toffoli is

```
q_t(before) q_j XOR q_t(after) q_j = q_a q_b q_j.
```

Two cheap CZ observations can therefore express a cubic phase across an
existing nonlinear update. The search keeps the existing gate and asks whether
such temporal observations can replace an expensive repair elsewhere. It does
not construct a benchmark to make that identity look beneficial.

## Retained results

| Search | Actual input restriction | Tested family | Result |
|---|---:|---|---|
| Current 36Q, eight largest repair intervals | 4,224 | Initial Z/CZ signs plus gradients within 600 later instructions | All eight targets outside the evaluated binary span |
| Current 36Q, four-Toffoli-like interval 23721–23760 | 16,512 | Same family through the remaining suffix; 13,405 gradient observations | Target outside a rank-10,799 span; retained 4,826-input separating witness |
| Current 36Q, eight largest intervals, S phases admitted | 8,192, including every input 1–4096 | `Z/4` module with causal single-wire S columns, initial signs, and 600-instruction gradients | All eight targets outside the evaluated module |
| Current 36Q, interval 23721–23760, S phases admitted | 20,480, including every input 1–4096 | Same module through the remaining suffix; 409,765 examined columns, 16,021 distinct columns | Target outside; odd rank 457 and even rank 11,218 |
| Older 44Q, unrestricted temporal sign interpolation | Initial 521 inputs, then nine full-check counterexamples | Large sampled Z/CZ span | Nine proposed circuits rejected; witness inputs retained |

Indices in this directory are zero-based canonical instruction indices. The
`removed_toffoli_like` field in a failed search receipt describes the target
region's possible removal cost; it is **not an achieved reduction**. The Z4
field `independent_carry_generators` counts new even pivots at their insertion
time. It does not measure the final rank difference from all sign columns.

The current binary-space receipts contain explicit separating input subsets.
Each subset has parity zero on every evaluated feature and parity one on the
target. This is a finite obstruction to the specified family: a putative
identity on every input would restrict to an identity on those inputs. The
Z4 receipts record exact module nonmembership on their stated restriction and
bind the solver, tracer, source, and deterministic input order. They are not
lower bounds on unrestricted quantum circuits, on all temporal Clifford
programs, or on the minimum number of Toffolis.

All measurement-record variables are kept symbolically during these traces;
only the ordinary input domain is restricted for proposal search. The
admitted quantum columns are record-independent on that restriction. Sample
success would still require the complete emitted circuit to pass both frozen
acceptance engines on the same bytes.

## Code and independent checks

- `record_trace.py` acquires read-only instruction-boundary states from the
  frozen polynomial interpreter. It replaces the input truth columns only in
  a cloned function's globals and checks source fingerprints. It does not edit
  the complete checker or turn a sample into a complete certificate.
- `fit_temporal_gradients.py` constructs the sign family, emits guarded
  rewrites, and records exact separating witnesses for nonmembership.
- `temporal_z4.py` implements pointwise finite-module elimination and returns
  physical-feature coefficient witnesses. Its bit planes represent Boolean
  function values, not independent ANF coefficient slots.
- `fit_temporal_z4.py` adds causal single-wire S and inverse-S opportunities.
  It copies a repair's guard to fresh classical storage before delaying it.
- `test_transport.py` checks the gradient identities on the actual current
  circuit: 1,207 unconditional CCX updates and 42,245 quadratic-potential
  equalities, over 2,304 actual inputs and every formal record.
- `z4_module_audit.json` records a separate exhaustive finite solver oracle:
  80 generator matrices, all 5,120 target cases, and replay of every returned
  coefficient witness. This is a correctness test of the solver, not evidence
  of a competitive gain.
- `fit_temporal_phase.py` is the older search and shared binary-span utility.
  `old44_rejected_proposals.json` retains its rejected artifact hashes and
  full-domain counterexamples; the failed binary artifacts are omitted.

The accepted-candidate interface requires `check_record_polynomials.py` at
SHA-256 `5a1a9e19ba55cbd50726d7226696f720f6bbf18288202e3da5d3d218507b9567`
and its helper `check_all_branches.py` at
`4131658c2b35fca309769012ebd9ea11e7deb9bfbdb70f75287b61d6e856350d`.
Deterministic phase accuracy is checked separately by
`contextual_compilation/invsqrt/check_exact_phase.py`. This separation is
necessary: all-record independence alone does not prove inverse-square-root
phase accuracy.

## Reproduction

Run from the competition directory with the established Kickmix Python
environment. The scripts automatically resolve the adjacent immutable
`contextual_compilation` package. No absolute workspace path is required.

```bash
python structure_transport/math/test_transport.py
python structure_transport/math/fit_temporal_gradients.py --targets 8 --window 600 --samples 4096
python structure_transport/math/fit_temporal_gradients.py --targets 1 --window 12000 --samples 16384 --output-dir structure_transport/math/current_temporal_gradients_full_suffix
python structure_transport/math/fit_temporal_z4.py --targets 8 --window 600 --samples 4096 --prefix 4096
python structure_transport/math/fit_temporal_z4.py --targets 1 --window 12000 --samples 16384 --prefix 4096 --output-dir structure_transport/math/current_temporal_z4_full_suffix
python -c 'import sys; sys.path.insert(0,"structure_transport/math"); from temporal_z4 import brute_audit; print(brute_audit())'
```

For a different checkout, the fitters accept `--circuit`, `--regions`,
`--checker-directory`, and `--phase-checker-directory`. `record_trace.py` also
accepts an explicit checker directory through its Python API. If another
driver uses `VQCC_RESEARCH_ROOT`, pass its `math_bridge/` and `invsqrt/`
subdirectories explicitly; the mathematical scripts do not read that
environment variable themselves. Output timings can change between machines;
source hashes, candidate decisions, input digests, ranks, and witness parities
are the reproducible semantic evidence.

The four search receipts retain the source hashes actually executed before
relocation. `provenance/portability_transfer.json` records the exact source
snapshots and the sole change to each portable CLI: its default input path.
The algorithms and explicit-argument behavior are unchanged. The source
snapshots are named by their SHA-256, so past evidence remains auditable; no
old receipt has been relabeled as a run of changed source. The actual-source
regression and the finite-module audit were rerun from the integrated package.

## Obligations for a formalization or further optimizer

1. Bind the exact source, canonical instruction indices, fresh HMR-variable
   order, and legal input domain. Reusing a classical storage slot must not
   reuse its previous measurement variable.
2. Prove the removed region's complete instrument interface, including phase,
   record amplitudes, quantum outputs, and surviving classical values, or
   discharge those obligations by checking the entire emitted circuit.
3. Preserve joint input/record relations and causal access to every proposed
   guard. A record-dependent global sign is observable under the protected
   trajectory convention and cannot simply be dropped.
4. Prove the transport identity in the appropriate function ring. Pointwise
   multiplication in the Z4 borrow rule cannot be replaced with componentwise
   multiplication of Boolean ANF coefficients.
5. Replay the returned coefficient witness into actual legal gates, preserve
   dead-record/dominating-overwrite conditions, and bind the emitted artifact
   to both complete acceptance receipts before claiming any resource gain.
6. Keep these results separate from central proof-status declarations. The
   present solver is trusted executable Python with finite regression audits;
   its circuit tests and written mathematical arguments are not Lean proofs.

The source-specific search is compatible with established phase folding,
nonlinear relational analysis, and measurement-based uncomputation. The
primary-source comparison is in `TEMPORAL_PHASE_TRANSPORT.md`; these general
ideas must not be presented as newly discovered here.
