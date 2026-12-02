# Independent audit of the quantum verification bridge

This audit found no semantic false acceptance in the reviewed verification engines. It does not constitute a proof-assistant verification, an official competition evaluation, or a claim that the submitted circuits are new. The two complete-circuit receipts produced elsewhere in this project are needed for the complete-circuit conclusion; the independent tests here check the engines against separate, scalar semantics and adversarial fixtures.

## Reviewed versions

| Component | SHA-256 |
|---|---|
| Strict all-record engine, `math_bridge/check_all_branches.py` | `4131658c2b35fca309769012ebd9ea11e7deb9bfbdb70f75287b61d6e856350d` |
| General record-polynomial engine, `math_bridge/check_record_polynomials.py` | `5a1a9e19ba55cbd50726d7226696f720f6bbf18288202e3da5d3d218507b9567` |
| Fixed-zero-record phase engine, `invsqrt/check_exact_phase.py` | `8df2846fe7c2e8a44e3744d14cc622d792497e47c9c48a8653aa993b1d68cbaf` |
| Actual public 44-qubit circuit, `invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb` | `d0227f3c548ae7f1a409159a143cf4a401de56a2414a5230a3efc4b38e0a8160` |

The JSON reports additionally bind each audit script, its scalar oracle, and the installed Kickmix module. Each audit checks that the reviewed source bytes remain unchanged during the run. A source change requires a new audit receipt or an explicit assessment of the change.

## Independent method and results

The reference interpreter in `audit_branch_checker.py` stores each quantum and classical bit as a separate Python scalar. It receives an explicit measurement-outcome sequence, evaluates guards and their stack snapshots, and accumulates phase as a `fractions.Fraction`. It does not call the production quantum/record polynomial operations or use their packed truth-table representation. Raw HMR outcomes contribute the exact sign phase and reset the measured qubit. Inactive HMR instructions leave their classical destination intact.

| Audit | Independent checks | Result |
|---|---|---|
| Strict engine | 91 accepted programs; 8 refused programs; 2,472 explicitly enumerated input/record pairs; 2,912 actual Kickmix sampled comparisons | Pass |
| General record-polynomial engine | 102,400 Boolean-operation point checks; 128,000 modulo-eight phase/carry point checks; 71 accepted and 8 refused programs; four binary-interface refusals; 1,176 enumerated input/record pairs; 2,272 actual Kickmix comparisons | Pass |
| Exact fixed-record phase engine | 339,660 modular-arithmetic lane checks; 72 accepted and 11 refused programs; 216 scalar trajectory comparisons; 10 exact tolerance-boundary cases; four binary-interface refusals; 81 selected inputs of the actual 44-qubit circuit | Pass |

Generated fixtures are tests of verifier semantics, not external performance benchmarks or evidence of a new quantum algorithm. The 81 selected real-circuit checks are additional differential checks, not an exhaustive run. Root's separate full-domain receipt covers the complete requested integer domain.

### A defect found and fixed

An earlier file interface extracted the numeric suffix of input-register wire names without first checking that the wires were quantum wires. A named classical register could consequently be mistaken for the quantum input register. The reviewed versions require every named input wire to match `q[0-9]+`; the audits include actual parsed binary circuits with classical, mixed, duplicate, and additional named registers as negative controls. This was an interface-validation defect, not an error in the phase-polynomial algebra.

### Conditional measurement and record reuse

The general engine uses a fresh formal variable for every syntactic HMR site. Under a Boolean activation condition \(C\), an HMR applied to a qubit value \(q\), writing classical bit \(b\), updates

\[
q'=(1-C)q,\qquad b'=(1-C)b+Cm,\qquad
\Delta\theta=\pi Cqm,
\]

where the Boolean update expressions are evaluated over \(\mathbb F_2\). An inactive site is padded with a fresh, unused fair bit. This padding represents the identity instrument as two copies of \(I/\sqrt 2\); it makes the amplitude normalization uniform across syntactic records without changing the physical channel. Reusing a classical storage location does not reuse a measurement variable. Conditional stack entries are snapshots of the guard at the time of the push.

These distinctions were directly exercised by conditional measurement, old-destination preservation, self-conditioned assignment, nested-condition mutation, and reused-cbit fixtures. Nonlinear record controls and record-dependent quantum feedback were included in the generalized audit.

### Exact phase arithmetic

For Boolean terms \(t_i\), the integer lift of their XOR satisfies

\[
\bigoplus_i t_i
\equiv \sum_i t_i-2\sum_{i<j}t_it_j
+4\sum_{i<j<k}t_it_jt_k\pmod 8.
\]

Terms involving four or more factors have coefficients divisible by eight. The generalized engine therefore keeps exact modulo-eight phase coefficients, while accepting finer dyadic rotations only when their activation is independent of the record. The audit checks this lift and its carries pointwise, including overlapping record monomials. In the proof, modulo-eight coefficients are in units of \(\pi/4\); the deterministic half-turn phase is the constant coefficient divided by four plus the fine-angle contribution.

The fixed-record engine uses packed bit planes for numerators modulo a common power-of-two denominator. The audit compares every lane with ordinary Python integer arithmetic for widths 1, 2, 3, 31, 63, 64, 65, 127, 128, 129, 255 and 256. It exercises negative increments, wraparound, long carries, partial bytes, and uint64 limb boundaries. Both positive and negative exact tolerance endpoints and the neighboring rejected values are tested through real binary circuit parsing at \(x=1\) and \(x=4\). The \(x=1\) cases cross the zero/one-turn boundary.

For positive input \(x\), dyadic phase \(p/D\), and \(S=2^{24}\), the required relative-accuracy interval is checked without floating point by

\[
[D(S-1)]^2\le p^2xS^2\le[D(S+1)]^2.
\]

All quantities are nonnegative; hence squaring preserves the inequalities. At \(x=1\), a phase near zero is lifted by one full turn before the comparison. Floating point is used only for an informational error diagnostic. There is one harmless reporting detail: when every checked error is exactly zero, the current diagnostic can leave `worst_x` equal to its initial sentinel 0; it does not affect acceptance.

## What the combined result means

An all-record receipt proves that every padded measurement branch induces the same restored basis-state mapping and input-dependent phase, within its supported instruction language and stated input domain. Clean final scratch and restored input imply that the surviving map preserves the coherent input information, rather than merely reproducing basis-state samples. The branch-independence conclusion applies to superpositions and to inputs entangled with a reference.

The fixed-record receipt separately proves the phase tolerance on its entire stated integer interval. When both receipts bind the same circuit bytes and the all-record domain contains the phase-check domain, their conclusions compose: the required ideal phase and clean output hold for every raw measurement record on that domain.

The two components have deliberately separate scopes. A fixed-zero-record pass alone does not establish coherence or measurement independence. An all-record pass alone does not establish that the deterministic phase approximates the inverse square root. The small-program audit suite alone establishes neither complete-circuit property.

## Accepted boundary and limitations

The verifiers support the explicitly implemented classical-control, reversible Boolean, diagonal-phase, HMR, and clean-reset instructions. Unsupported quantum operations, dirty resets, malformed interfaces, excessive polynomial growth, and record-dependent fine-angle activation are refused rather than replaced by sampled evidence. The exact phase engine also refuses non-dyadic canonical angles and denominators exceeding its 256-bit budget.

The generalized result is exact for the supported ideal circuit semantics. It does not account for physical noise, approximate hardware rotation synthesis, a different parser or runtime version, adversarial modification of the running Python process, or a changed circuit. The trusted code and runtime hashes identify what was checked; hashing is provenance, not a proof of software correctness. No official score, leaderboard position, novel decoder, or speedup of circuit execution follows from these audits. The practical contribution is a representation that makes a large, otherwise intractable measurement-branch verification problem executable on an existing public circuit.
