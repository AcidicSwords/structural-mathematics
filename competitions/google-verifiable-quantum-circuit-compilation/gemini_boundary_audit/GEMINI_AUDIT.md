# Audit of the December 2 Gemini report

The useful parts of the supplied report are algebraic representation changes.
Several numerical claims instead compare with a historical construction,
measure an irreversible scalar program, or infer a universal boundary from a
single representation. This audit preserves the working identities and names
the exact additional premise each proposed resource reduction needs.

## Source binding

The two user-supplied attachments were read from the uploaded originals:

| Source | SHA-256 |
| --- | --- |
| `Pasted text (2)(4).txt` — code, commentary and claimed outputs | `0186b37c084aeaa8c85e764b80440e4f754dad1fbe8c0b0940238cea34edaf90` |
| `Pasted text(20261202-230432).txt` — report | `3d2cbab1a7fc766704221eba400ab523aa49e8aaa4639908182469d325bd2f36` |

The working repository was inspected at `ff83cf0` on
`research/quantum-trajectory-compilation`. The current work is on the topic
branch `research/quantum-boundary-representations`. Earlier source audits are
retained in `../gemini_translation/`, `../dqi_research/` and
`../trajectory_compilation/`; their results are not newly claimed here.

**Correction after the scoring audit:** the initial overview of this work
overstated the novelty of eight-bit-root quadratic feasibility. The earlier
[`inverse_research` centered-root construction](../inverse_research/README.md#in-place-normalized-root-and-signed-remainder)
already certifies that general possibility. The new floor-root coefficients,
uniform bound and complete integer phase maps are different constructions.
The [scoring audit](../scoring_audit/README.md#correction-to-the-novelty-framing)
also traces the earlier complete circuit and its measured cost. This does not
rescue Gemini's general ten-bit threshold, but it changes what is new here.

Primary sources actually inspected include the
[organizer paper](https://arxiv.org/html/2610.23832v2), and the following files
at public commit `884620713e9a074503f90b4435500b4d941f7817`:

- [Arithmetic `field.py`](https://github.com/Acceleratorer/quantum-circuit-compilation-clean/blob/884620713e9a074503f90b4435500b4d941f7817/src/dqi/pro_q2_897/exp/arithmetic/field.py),
  blob `47be1eb1af21530094726dcbc46f5363a294ea7a`.
- [No-scratch schedules](https://github.com/Acceleratorer/quantum-circuit-compilation-clean/blob/884620713e9a074503f90b4435500b4d941f7817/src/dqi/pro_q2_897/exp/noscratch/schedules.py),
  blob `b65fe75f46728dde8add61dd976e5328d2f5329d`.

These are source inspections, not an independent execution of every external
circuit. The report's references to a Lean proof of `mu_4(6)=14`, other public
notebooks and leaderboard positions are not an independent formal build or
a current leaderboard verification in this audit.

## Claim ledger

| Report claim | What survives | What changes / executable consequence |
| --- | --- | --- |
| A degree-two inverse-square-root pipeline needs at least a 10-bit short-root divisor | The supplied Taylor-at-zero polynomial fails at 9 bits | The boundary is false for general quadratics. A Chebyshev-folded quadratic has a proved uniform error below tolerance at **8 bits**. See [approximation](inverse/approximation.md) and the exact rational certificate. Fixed-point schedules are checked separately. |
| Higher-degree terms require materializing a cubic stage | A particular truncation may leave too much error | The effects of the cubic and quartic terms can be folded into three fixed quadratic coefficients. The discarded Chebyshev modes are bounded before any runtime evaluation. |
| The 66-Toffoli hybrid inverse is new | The tower identities and availability-dependent quadratic cleanup are sound | The exact 66-count initialized inverse already appears in the inspected public source. Its contract is a clean initialized output, not a free arbitrary-target inverse oracle or free final erasure. |
| A rank-42 multiplier needs three scratch qubits | The proposed serialized implementation can use three | `field.py::mul_xor0` already implements the arbitrary-accumulator map with **zero** private qubits for three disjoint banks, by conjugating each output vector into a target pivot. This removes a representation overhead, not another 42-gate layer. |
| The Forney inverse can be extracted at half polynomial degree | Correct for a squarefree locator in characteristic two | The Bézout interleaving identity is exact; see [the independent check](dqi/HALF_DEGREE_FORNEY.md). Reported XGCD field-operation counts do not include the full reversible schedule and cannot directly be subtracted from the native decoder. |
| Dual polynomial remainder removes all root scanning | The scalar character can indeed be pulled back to a residue pairing | The polynomial remainder depends on the quantum locator; its evaluation, storage and cleanup still need a cheaper circuit than the actual native scan. A correct alternative representation is not yet a cost comparison. |
| Modular Frobenius is free because squaring in a finite field is linear | Squaring a field word in a fixed basis is binary linear | Reduction modulo a **quantum-dependent** polynomial is a different map. The coefficients controlling the reduction must be represented and acted on; linearity after fixing them does not give a fixed CNOT circuit. |
| Zeroing 70 classical mask positions saves 770 native Toffolis | A 70-dimensional MDS interpolation gauge can zero any fixed 70 positions and move their character to the syndromes | The pinned native scan already visits 4,026 rather than 4,095 positions, omitting 69. A fresh 770 saving is not established against that source. Any further position needs an incremental native comparison. |
| A sphere-covering calculation proves no mask can have more than 144 zeroed positions | A volume calculation constrains how often large zero sets are possible for uniform masks | It is not a per-mask ceiling. A mask in the gauge code can be made zero everywhere. The precise ensemble inequality is given below. |
| Truncating weight 35 necessarily gives phase failure at least 2.77% | A weight-truncating algorithm can lose a substantial fraction of valid cases | Decode failure and protected phase failure are different events. A clean, restoring vector approximation independent of the uniform mask has half the vector-error rate. Dirty restoration may cost the full tail. No cheap clean truncation circuit is supplied. |
| Nineteen fine rotations is an unconditional usable target | A cardinality lower bound follows for a fixed record and a circuit with `m` fixed-angle binary phase opportunities | The count needs that gate model and proves necessity only. A size-19 accurate subset-sum code with a cheap reversible encoder does not follow. The gap to 32 or 33 is not proved removable overhead. |
| Chemistry angle sign gauges preserve the Hamiltonian | A true transformation preserving each decoded projector `u u^T` is exact | Zero MSB claims must be checked on quantized words and the actual tree/loader chain. The accompanying synthetic program contains nonzero MSBs; changing the tree before rounding changes the approximation. |
| Sign gauges provide `2^N` independent choices for `N-1` angles | The inverse rotation procedure admits binary sign choices | The report double-counts the final global sign in its generic count: the `N-1` elimination signs already include the final root sign. For `N=2`, one angle modulo `2pi` has two representatives of one nondegenerate projector, not four. Degenerate zero branches need separate treatment. |
| A 3.83-fold synthetic QROM reduction predicts the FeMoCo reduction | Synthetic locality can expose a useful tree/order search | It is not a measurement on the actual current angle tables. The existing source already uses seven-bit angle registers; the reported eight-to-seven cliff is not a new gain for that source. |
| Only 0.27% remains in chemistry normalization | The report compares one value with a cited empirical floor | An empirical floor is not a global theorem over all allowed factorizations. Exact two-column bounds in the existing repository have a narrower, clearly stated quantifier. |
| Projected 36–42 geometric-mean scores are established outcomes | They indicate which conditional improvements would matter | They depend on unsupplied complete circuits, official FeMoCo data and score replay. They are not achieved results. |

## Two observer-sensitive repairs

### A failed decoded vector need not be a failed phase on every mask

Let the correct binary error vector be `e(s)` and a candidate reconstructed
vector be `ehat(s)`. Suppose the circuit restores the input and clears its
workspace and the candidate vector is independent of a uniform classical
mask `c`. Then

\[
\Pr_c\big[c\cdot\widehat e(s)\ne c\cdot e(s)\big]
=\begin{cases}0,&\widehat e(s)=e(s),\\[2pt]1/2,&\widehat e(s)\ne e(s).
\end{cases}
\]

The proof is that a nonzero linear functional on the binary mask space has
equally large zero and one fibers. Averaging over the syndrome distribution
gives

\[
\epsilon_{\rm phase}=\tfrac12\Pr_s[\widehat e(s)\ne e(s)].
\]

This is an exact consequence of the protected observer, not permission to
ignore uncomputation. A failed restoration remains a failed shot. An
algorithm whose approximation depends on `c` requires a separate analysis.
The equation also does not provide a cheap test for the weight stratum.

### The mask counting inequality has an ensemble quantifier

Let `C` be the 70-dimensional MDS gauge code in `F_q^4095`, `q=4096`, and
let `d` be uniform. For any fixed codeword `c` and set of `k` positions,
the probability that `d-c` vanishes there is `q^-k`. A union bound gives

\[
\Pr_d\big[\exists c\in C:\#\{j:(d-c)_j=0\}\ge k\big]
\le\min\left(1,{4095\choose k}4096^{70-k}\right).
\]

The base-two logarithms of the untruncated right-hand side are about
`-0.5858`, `-7.8280` and `-36.8982` at `k=145,146,150`. The calculation
constrains the fraction of masks on which such a large zero set can be
obtained. It does not exclude exceptional masks, and certainly not the
`d in C` case with 4,095 zeros. Thus neither a universal 144 ceiling nor
a large generic scan saving follows from that counting argument alone.

## What the recurring integers denote

The original report mostly discusses 35 as a decoding radius, 12 as a
field degree, and 11 as one fewer than the number of binary field
coordinates. These are typed roles, not interchangeable scalar occurrences.
For example, `35=2*17+1` is directly productive in the characteristic-two
even/odd split; `12=2*6=2*2*3` permits alternative field towers and cheap
basis changes; `4095=2^12-1` makes the nonzero field elements a cyclic
evaluation domain. A 36-qubit resource count is instead a maximum number
of simultaneous live wires in a particular schedule. To relate it to a
six-by-six space requires an actual map between those carriers.

The new inverse-root construction follows the same discipline. Eight is
the width of an integer root divisor, while its fixed leading bit leaves
seven independent bits. `P` and `Q` in the integer implementation are
precision exponents; they are not automatically the number of live
qubits. Removing an evaluated cubic does not automatically remove the
cost of its folded coefficients. Each proposed factor removal therefore
states the representation that disappears and the work retained to
reconstruct its protected consequence.

## Status of this audit

The universal approximation certificate, legal-input breakers, finite-field
identities and exact integer phase replay are mathematical or executable
evidence at their named interfaces. They do not by themselves establish a
new leaderboard score. The next useful engineering step is a complete
reversible lowering whose added coefficient arithmetic, phase synthesis,
temporary storage and return path are all charged against the current
source. The attachments' claimed runs and their outputs remain source
claims unless independently replayed in this package.
