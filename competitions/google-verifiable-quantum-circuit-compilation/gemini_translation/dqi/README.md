# DQI: retain the trace identity, replace the performance claim

The supplied proposal contains valid finite-field algebra. It does not establish
a competitive clean reversible decoder or the quoted 8.28× decoder gain. The
code here independently proves its algebra over the whole finite domain and
uses the actual retained public DQI kernel for a stronger circuit search.
There is **no new accepted priced-resource or leaderboard gain** in this folder.

## Executed results

Run from this directory using the competition environment with NumPy:

```sh
python audit_tower.py
python scan_nonlinear_deletion.py
```

| Check | Exact scope | Result |
| --- | --- | --- |
| Claimed GF(8) inverse formulas | All 8 inputs, including zero | Pass |
| Claimed GF(64) inversion | All 64 inputs, including zero | Pass |
| Claimed GF(4096) inversion | All 4,096 inputs, including zero | Pass |
| Tower isomorphism sending the polynomial generator to 1069 | Every one of 16,777,216 products; independent polynomial arithmetic | Pass |
| Twice-collapsed trace of a quotient | Every one of 16,777,216 numerator/denominator pairs | Pass, with inv0(0)=0 explicitly included |
| Delete one nonlinear gate from the actual 34-Toffoli inverse-character kernel, then resynthesize its phase from all forward-time Z/CZ observations | All 34 choices; all 4,096 actual field inputs | No fit; exact separating witness for each choice |

`tower_audit.json` binds the algebra checks to the implementation and the
user-supplied proposal hash. `nonlinear_deletion_screen.json` binds the kernel,
arithmetic implementation, and search implementation. The original kernel
remains immutable in `../../structure_transport/portfolio/`; its Apache-2.0
attribution and license remain there as well.

These are independent finite computations, not new Lean declarations. The
proposal did not provide its purported simulation code or receipts; none of
its quoted runtime or decoder resource figures is used as evidence here.

## What the correct representation change says

Use the tower

\[
K=\mathbb F_8=\mathbb F_2[\alpha]/(\alpha^3+\alpha+1),\quad
L=K[v]/(v^2+v+1),\quad
E=L[z]/(z^2+z+v).
\]

Both quadratic extensions are fields: the corresponding quadratic polynomials
have no roots in their base fields. The script exhausts those base fields. The
map from the flat field with modulus `0x1053` sending its generator to tower
element 1069 is an invertible linear map, and preserves every product. Its
explicit 12 columns are in the receipt.

For \(a=a_0+a_1z\), \(b=b_0+b_1z\), define

\[
d=b_0(b_0+b_1)+v b_1^2,\qquad u=a_0b_1+a_1b_0.
\]

Conjugation is \(\bar b=(b_0+b_1)+b_1z\). Consequently
\(N_{E/L}(b)=d\) and \(\operatorname{Tr}_{E/L}(a\bar b)=u\).
When \(b\ne0\), trace transitivity gives

\[
\operatorname{Tr}_{E/\mathbb F_2}(a/b)
=\operatorname{Tr}_{L/\mathbb F_2}(u/d).
\]

Writing \(u=u_0+u_1v\), \(d=d_0+d_1v\), repeat the same identity:

\[
n=d_0(d_0+d_1)+d_1^2,\qquad w=u_0d_1+u_1d_0,
\qquad
\operatorname{Tr}_{E/\mathbb F_2}(a/b)
=\operatorname{Tr}_{K/\mathbb F_2}(w n^{-1}).
\]

This is a legitimate consumer-specific optimization: the decoder needs one
linear functional of the quotient, so there is no semantic obligation to
materialize all 12 quotient bits. This observation does **not** make the
numerator classical. The fixed mask gives a classical coefficient \(c\), but
\(a=c\Omega(\alpha^{-j})\) still depends on the quantum syndrome.

The final trace pairing has Gram matrix

\[
G=\begin{pmatrix}1&0&0\\0&0&1\\0&1&0\end{pmatrix},\qquad
(-1)^{\operatorname{Tr}(wq)}=(-1)^{w^T Gq}.
\]

While \(w\) and \(q\) are live, this sign is exactly three CZ gates. It costs
**zero Toffolis**, not the proposal's three, because the required output is a
phase rather than a materialized classical bit. This repairs the readout
accounting. It does not by itself give a lower-cost complete circuit.

## What does not survive comparison with existing implementations

| Proposal claim | Correct interpretation / existing comparison |
| --- | --- |
| “Optimal” quadratic-over-quadratic-over-cubic tower | A valid tower; no optimality proof was supplied. Choosing an inversion tower does not force the same tensor decomposition for multiplication. |
| GF(64) multiplication needs 18 Toffolis | A construction upper bound. The already inspected public arithmetic uses rank 15, also documented in the 2026 tensor-decomposition paper. |
| GF(4096) multiplication needs 54 Toffolis | A construction upper bound. The inspected source uses rank 42 via a different evaluation/interpolation decomposition. |
| GF(64) inversion costs 21 | A valid forward AND estimate. The inspected source has a 19-AND initialized inverse with explicit cleanup conditions. |
| GF(4096) inversion costs 75 | A forward estimate; the inspected source contains 66-Toffoli initialized inverse schedules and distinguishes them from arbitrary-target XOR inverse oracles. |
| Generic quotient trace “78 Toffolis” | Final phase readout removes the claimed three ANDs, but a complete schedule still has to retain or reconstruct the inputs needed for measurement cleanup. The existing public quantum-coefficient inverse-phase implementation advertises 64 Toffolis; that figure was source-inspected, not independently regenerated here. |
| Compare generic quotient trace to the existing 34-Toffoli kernel | Different interfaces. The retained, independently certified 34-Toffoli component takes a classical character and one quantum field input. A variable quantum numerator is a stronger task. |
| Three GF(8) inversion ANDs have “depth 1” | Boolean multiplicative depth one. The corresponding physical Toffolis share controls, so the statement alone is not a disjoint-gate depth-one schedule. |
| A syndrome↔locator/evaluator bijection supplies an 840-qubit in-place decoder | A canonical injection on decodable inputs does not supply a low-cost reversible algorithm or its scratch bound. Normalization, lower-weight cases, invalid syndromes, and measurement transcripts still need an implementation. |
| 30 symbol-level decoder examples validate the quantum decoder | They do not check phases, restoration, arbitrary superpositions, all measurement records, or the resource cost of the reversible schedule. |

The source comparisons above refer to commit
`884620713e9a074503f90b4435500b4d941f7817` of
[the public source repository](https://github.com/Acceleratorer/quantum-circuit-compilation-clean).
Relevant files are `src/dqi/pro_q2_897/exp/arithmetic/field.py` (`tensor`),
`exp/inverse19_joint/kernel.py`, `exp/noscratch/schedules.py`, and
`exp/jet24/kernel.py`. Their previous source bindings are preserved in
`../../structure_transport/portfolio/dqi_inverse_phase_reference.json`.
Those older source-available components are not an attribution of internals to
the separately compiled current 900-qubit DQI submission.

### Measurement cleanup is conditional on what remains available

Measuring a temporary value \(f(x)\) in the X basis produces record \(m\) and a
phase \((-1)^{m f(x)}\). For a retained AND \(f=ab\), the repair is a
classically controlled CZ. If the only retained values are \(a,b,c\) and
\(f=abc\), its sign cannot be expressed as a sum of quadratic Boolean phases:
the XOR of a degree-at-most-two function over all eight inputs is zero, while
the XOR of \(abc\) is one. Retaining the intermediate \(ab\) changes the
available language and makes the repair quadratic again. That is the
structural opportunity and the storage tradeoff; measurement alone does not
remove it. Gidney's temporary-AND construction is the relevant prior result.

### A bijection is not a low-space synthesis recipe

On the promised decodable domain, a normalized, reduced locator/evaluator pair
can determine the syndrome sequence, and a representation change may extend
to a permutation. But an unnormalized pair is not unique: \((1,0)\) and
\((1+z,0)\) encode the same zero rational function. The representation must
fix the gcd and normalization and handle the changing locator degree. Even
after doing so, existence of a permutation supplies no Toffoli or peak-width
bound. The claimed 889–890-qubit decoder is therefore a target, not a resource
certificate.

## The actual-component experiment

The immutable kernel computes the least-significant polynomial-basis bit of
\(\operatorname{inv}_0(x)\) as a phase on all 4,096 inputs. The previous
experiment ruled out cutting off its nonlinear prefix early. The new search
instead deletes **each** of its 34 forward CCX gates in turn and lets every
later data expression change accordingly.

For each changed program we collect all \(1,q_i(t),q_i(t)q_j(t)\) at every
nonlinear cut before the first measurement. Collecting at those cuts is
complete for this language: intervening X/CNOT/SWAP operations preserve the
span of affine and quadratic observations. Any sequence of free sign gates
using the same changed computation lies in the resulting GF(2) span. In all
34 cases the target is outside it.

Each receipt contains a 4,096-bit witness \(h\) such that

\[
\langle h,c\rangle=0\quad\text{for every offered observation }c,
\qquad\langle h,f_{\rm target}\rangle=1.
\]

The script independently replays this test against every observation, not
only the elimination pivots. These witnesses reject this particular way of
reusing the old DAG. They do not prove 34 globally optimal, rule out a changed
field arithmetic circuit, or close a caller-specific promise.

## Prior art and the useful next implication

- Craig Gidney, [Halving the cost of quantum addition](https://doi.org/10.22331/q-2018-06-18-74), 2018: temporary logical AND and measurement cleanup with retained controls.
- Qing-bin Luo et al., [Quantum reversible circuits for GF(2^8) multiplicative inverse](https://doi.org/10.1140/epjqt/s40507-022-00144-z), 2022: composite-field inversion and explicit reversible resource accounting. This establishes that tower-field representation itself is prior art.
- Kirill Khoruzhii, Patrick Gelß, Sebastian Pokutta, [Tensor Decomposition for Non-Clifford Gate Minimization](https://arxiv.org/abs/2602.15285v2), revised 26 October 2026: decomposition of cubic phase tensors over GF(2), including finite-field multiplication and CNOT optimization.

The next useful search is a **joint nonlinear DAG and phase synthesis** problem,
with exact caller inputs and cleanup explicitly included. The multiplication
tensor and the final trace character should be optimized together instead of
assigning the entire quotient as an obligatory intermediate. A successful
proposal must outperform the existing interface-matched component and survive
an exact record/phase check before it is used to forecast a decoder score.
