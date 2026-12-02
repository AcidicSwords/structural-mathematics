# A contextual inverse-phase circuit: 34 → 32 Toffolis

This package delivers a real component improvement on the accessible public DQI source. It changes the intermediate function to one that the actual consumer cannot distinguish, then repays measurement phases for that changed function. The result is exact over the complete field, including zero.

| Same input/output contract | Public source | New component | Total quantum wires | Raw HMR outcomes |
|---|---:|---:|---:|---:|
| Classical coefficient `L`, phase `L · inv0(x)` | 34 T | **32 T** | 33 in both | 21 |
| Quantum coefficient `L`, phase `L · inv0(x)` | 64 T | **62 T** | 45 in both | 21 |
| Classical `L`, optional classical `[x=0]` phase | — | **32 T** | 33 | 21 |

Here T means the competition's Toffoli-like count, not a Clifford+T T-gate count. The reductions are 5.882% and 3.125% respectively. Each variant uses 21 private qubits. Canonical instruction counts increase from 1710 to 1797 and from 1685 to 1772 respectively; this is a Toffoli improvement, not a claim of reduced total instructions or measured simulator runtime.

The baseline is the source-available `pro_q2_897` component. No current 900-qubit decoder has been rebuilt here, and no leaderboard improvement is claimed. The old 34T and 64T baselines are regenerated with the same input, output, workspace, and zero conventions in `evidence/*_public.kmx` and `evidence/verification.json`.

## Applied to the complete source-available 897Q decoder

The integration driver rebuilt both versions from the pinned public source. The baseline binary matches the previously published hash **byte for byte**. The adapted binary changes all 38 calls to the older 34T phase interface, 36 of which use its optional zero phase; it leaves the existing held-zero-flag 17T kernels alone.

| Complete decoder | Public baseline reproduced | Adapted build |
|---|---:|---:|
| Quantum wires | 897 | 897 |
| Classical wires | 103164 | 103164 |
| Static Toffoli-like count | 454477 | **454401** |
| Canonical instruction count | 55778145 | 55787463 |
| Replaced component calls | — | 38 |

This saves **76 static Toffolis**, or approximately **0.01672%** of the complete decoder's static count. It adds 9,318 canonical instructions. The component improvement is real and composes into actual source, but it is a small whole-decoder reduction because most cost lies elsewhere.

Baseline binary SHA256:
`b3354f60e459dcebe67910363e96498f8bb0aa7f699bc016ef962015c3732fd6`

Adapted binary SHA256:
`67c2b2caffee1fea233c47453c7661fa9d92c03cffd574fbd6e459d4465ca979`

`evidence/decoder897_baseline.build.json` and `evidence/decoder897_phase32.build.json` contain the actual call-site inventory, source/runtime hashes and resource counts. A separate small integration check ran **both complete binaries** on four valid Reed–Solomon syndrome/error workloads of weights 0, 1, 2, 31 with arbitrary classical masks. Both produced the independently expected phases, restored every syndrome and input mask, and cleaned every workspace qubit. Its receipt is `evidence/decoder_integration_check.json`; it is explicitly sampled integration evidence, not an official score or replacement for exhaustive component verification.

The large KMB files are local regenerable artifacts. The source, build recipes, hashes and receipts are retained. No upstream source file was modified.

## The lawful representation change

Let `x=a+b*t` in GF(4096), represented as a quadratic extension of GF(64), where

\[
t^2+t+K=0,\qquad K=63,\qquad D=N(x)=a^2+ab+Kb^2.
\]

GF(64) uses polynomial modulus `0x43`; the external GF(4096) field uses `0x1053`. The basis matrices, as little-endian column masks, are retained in `evidence/verification32.json`. This is the actual field basis used by the reviewed public source, not Gemini's distinct tower coordinates.

For every field element, with `inv0(0)=0`,

\[
\operatorname{inv0}(x)
=((a+b)+bt)\operatorname{inv0}(D).
\]

The public source already has an 18-AND GF64 inversion DAG, `W14_JOINT18` in `exp/jet24/pro_jet.py`. Its first nine ANDs form a retained nonlinear prefix. Its remaining nine ANDs produce the inverse and the zero indicator. Write the first of these final nine gates as `g0`, and its affine prefix form as `ell`. Exactly,

\[
[D=0]=g_0+\ell.
\]

In the source's affine-mask convention, `ell=1555` and the gate coordinate is bit 16. The seventh output expression is `67091 = 65536 XOR 1555`. The first final gate's controls are affine masks `[63688,65242]`.

Replace `g0` by `ell` in the six inverse outputs. This drops one AND and changes the inverse function by

\[
\widetilde{\operatorname{inv}}(D)
=\operatorname{inv0}(D)+53[D=0].
\]

The error vector is 11 in the internal tower6 output basis and 53 in the GF64 polynomial basis. Here 53 is the bitmask field element `1+u^2+u^4+u^5`, with `u^6+u+1=0`, not an integer scalar in characteristic two. The basis columns are

```
TO6   = [1,17,37,54,49,30]
FROM6 = [1,14,23,58,3,18]
```

That is a real change of the intermediate function: its value at zero becomes 53. It is safe in this consumer because a field norm is zero exactly at zero. Thus

\[
((a+b)+bt)\,53[D=0]=0
\]

for every `x`, including `x=0`. Consequently replacing the intermediate inverse leaves the entire inverse12 value seen by every coefficient `L` unchanged. This works for quantum `L` as well as classical `L`; no statistical or promised-input approximation is used.

The remaining required zero-indicator phase, when requested by the caller, is evaluated directly from the original seventh output expression with a **classical** coefficient. That does not require reinstating the quantum AND. The optional zero coefficient is not a quantum input.

## Why measurement cleanup remains exact

The six modified inverse outputs are measured after the final readout. Their phase debt is the measurement mask dotted with their **modified** expressions. `phase32.py` supplies the modified expressions to the same cleanup generator; retaining the old expressions would be wrong. The six raw ANDs and three inverse3 prefix predicates stay live until this debt has been discharged. Their own HMR phases are then repaid before freeing the prefix, and the outer norm is erased from the unchanged input.

The count is therefore

\[
15\text{ (outer norm)}+6\text{ (raw prefix)}+3\text{ (inverse3)}
+8\text{ (modified final DAG)}=32.
\]

Quantum `L` adds two 15-CCZ field-product phases, giving 62. Classical `L` turns those readout operations into classical-controlled Clifford phases, adding zero Toffolis.

The intermediate 33/63T adapters remain in the package. They merely replace the older public 19-AND inverse6 DAG by the already published 18-AND DAG. The further 33→32 step is the contextual change: the consumer annihilates the zero-norm error. Neither construction claims authorship of the original 18-AND DAG or the original arithmetic helpers.

## Exact verification, not sampled simulation

`verify_phase32.py` checks the final serialized artifacts in two independent semantic layers:

1. A Boolean bit-parallel interpreter evaluates the deterministic phase and all data wires with raw records fixed to zero. It compares the phase with an independent exponentiation implementation of the external field inverse, not the generator's tower formulas.
2. The existing source-hash-bound record-polynomial interpreter checks every raw HMR record symbolically, verifies zero remaining record-dependent phase, restores every input, and checks every private wire is clean.

Coverage in `evidence/verification32.json`:

- All 4096 inputs for `phase32.kmx` and `phase32_zero.kmx`.
- All **16,777,216** pairs `(x,L)` for `phase62_quantum.kmx`.
- Every one of the **2^21 padded raw outcome assignments**, symbolically, for each artifact.
- Classical coefficient zero and all 12 coefficient basis vectors, with and without the optional zero phase.
- All 64 scalar inputs verify the claimed modified inverse and its exact error vector.
- All 4096 outer inputs verify that the actual norm's zero preimage is `{0}`.
- A deliberate appended `Z q0` fault is rejected by the deterministic-phase check.

The original 34/64T circuits and the intermediate 33/63T circuits are independently checked under the same contracts. The source hashes and truth-table hashes are in the receipts. These are exact component certificates; they are not an official full-decoder acceptance receipt or a Lean proof of the generated code.

For an independent audit, the parent package's `../independent/check_phase_adapter.py` uses its own standard-library Boolean-polynomial interpreter and Euclidean polynomial field inverse. It checks the unclamped classical coefficient artifacts, including the optional zero coefficient as a thirteenth symbolic classical input, and verifies restoration of all 13 inputs. Its source-bound receipt is `../independent/phase_adapter_audit.json`. The general exceptional-fiber receiver identity is also handled in the parent's `LatentCompilation.lean`; that semantic lemma is distinct from checking the serialized gate program.

## Reproduce and integrate

With the reviewed public source checked out and `kickmix` available:

```bash
python phase33.py --upstream-root /path/to/acceleratorer/src/dqi/pro_q2_897
python verify_phase33.py --upstream-root /path/to/acceleratorer/src/dqi/pro_q2_897
python phase32.py --upstream-root /path/to/acceleratorer/src/dqi/pro_q2_897
python verify_phase32.py --upstream-root /path/to/acceleratorer/src/dqi/pro_q2_897
```

Each program defaults to the reviewed workspace checkout when `--upstream-root` is omitted. The serialized KMX components can be inspected and independently replayed without regenerating the source DAG.

Before importing the public arithmetic, the loader validates all 67 retained `.py`/`.json` source files against `upstream_binding.json` and rejects mismatches or incompatible cached modules. The upstream commit label is not accepted as a substitute for checking file content.

The integration entry point is:

```python
from phase32 import phase_inverse12
phase_inverse12(builder, x12, coefficient12, zero_mask=optional_classical_bit)
```

`x12` is quantum and preserved; the coefficient is either 12 classical bits or 12 quantum wires and is preserved. Private quantum state is clean on return. The optional zero bit is classical and preserved. Input field and bit order must match the public source basis; do not insert the component into a different representation without the documented basis transport. Regenerate a same-interface full decoder and run its official verifier before claiming a submission improvement.

The compiled current 900Q artifact may use different kernels. This package does not infer how many occurrences in that artifact are replaceable. It gives the parallel agent an explicit drop-in mathematical contract and exact serialized evidence.

To reproduce the complete 897Q integration, with an output path that does not already exist:

```bash
python integrate_897.py --mode baseline --output evidence/decoder897_baseline.kmb --upstream-root /path/to/pro_q2_897
python integrate_897.py --mode adapted --output evidence/decoder897_phase32.kmb --upstream-root /path/to/pro_q2_897
python check_decoder_integration.py
```

`emit_classical_interface.py` emits the two unclamped classical-input artifacts used by the independent audit. No `BIT_STORE` initialization is applied to the 12 coefficient inputs or optional thirteenth zero coefficient in those interfaces.

## Repository mathematics used, and its limits

`READING_LEDGER.md` records the inspected theorem families and hypotheses. The contribution uses the repository's observable-equivalence discipline: identify the actual consumer and the reachable input relations, then quotient out a direction annihilated by that consumer. Here the exact relation is `x*[N(x)=0]=0`. Every future measurement obligation is included by replacing the corresponding cleanup expression as well.

The FI/OC field-interpolation theorems do **not** by themselves prove this optimization. They preserve attainable shared-probe images of operator families, with a single whole-operator witness for the simultaneous rows. They do not replace a fixed nonlinear inverse map by a freely chosen operator or imply a quantum gate bound. Likewise, RR.01/Hankel minimality concerns linear additive realizations, not unrestricted reversible arithmetic gate count. The finite-field identity and exact circuit checks above close the actual transfer for this component.

## Additional search and discarded route

We extracted the actual quantum-coefficient readout as a joint 30-variable cubic phase tensor, rather than treating the two GF64 products separately. It has 102 distinct cubic monomials and a 30-CCZ decomposition. The external Polytof implementation at commit `0dcac107d15adc34dc646242d222f21ae7d32699` ran SGE beam 16 and 102 FGS attempts of up to 100000 flips, with plus transitions; it retained rank 30. A longer run was stopped at its 90-second wall limit and produced no lower-rank artifact. This is a bounded search, not a lower bound.

This search follows Khoruzhii, Gelß and Pokutta, *Tensor Decomposition for Non-Clifford Gate Minimization*, arXiv:2602.15285v2, https://arxiv.org/html/2602.15285v2, and their code https://github.com/ZIB-IOL/polytof. Its cubic-tensor representation is useful, but the measured gain here came from a reachable-state relation outside that fixed readout tensor.

The actual 102-monomial tensor and 30-term decomposition can be regenerated by `extract_readout_tensor.py`; exact polynomial expansion verifies them. `evidence/readout_tensor.json` and `evidence/polytof_trial.json` retain the extracted source-bound object and the bounded search receipt.

Source inspection also found projective/homogeneous decoder chains and normalization already present in `final_decoder/decode.py` (`step`, `normal_form`, `external_normalize_paired`). Recommending inversionless/projective decoding alone would therefore repeat existing source work. A further decoder-level gain must preserve the full numerator/denominator/jet and measurement contract, not just the mathematical rational function.

## Attribution and provenance

Public source repository: https://github.com/Acceleratorer/quantum-circuit-compilation-clean, pinned commit `884620713e9a074503f90b4435500b4d941f7817`.

Its retained receipt `evals/2026-11-27-exp087-pro-q2-897.json` identifies the source as `somejoint/quantum-circuits-22-77-local-gm-889-qubit-dqi`, version14, Apache-2.0. That receipt also explicitly states that the earlier design lineage passes through a repository with no license. The caveat is preserved here; this package does not certify rights to the entire historical design lineage. We retain the original source attribution, identify the newly written adapters, and make no blanket ownership claim.

Source files are imported from the reviewed checkout, not silently vendored or modified. The new adapters, circuits, receipts and documentation are isolated in this directory. No previous certificate, manifest, core Lean file, or public source file is changed.

`UPSTREAM_LICENSE.txt` and `UPSTREAM_NOTICE.txt` preserve the pinned source's actual license and complete notice verbatim; `evidence/attribution.json` binds their hashes. The new `NOTICE` identifies our modifications and the precise scope of the copied license material.
