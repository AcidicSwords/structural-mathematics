# Change the representation at the boundary

This continuation establishes three concrete representation changes and
audits the two Gemini attachments against the current source. It is based on
`research/quantum-trajectory-compilation` at
`ff83cf0a3be56ad19e4509af54c11e220070e7b2` and lives on
`research/quantum-boundary-representations`.

The reported ten-bit minimum for a quadratic inverse-square-root correction
is false. The repository's earlier centered-root work already established
eight-bit quadratic feasibility. This continuation supplies an alternative
floor-root approximation with three global coefficients, a uniform proof,
and three explicit integer maps that pass the exact required phase inequalities
on every legal input; it is not the first eight-bit feasibility result here.
See the [prior-work correction](../scoring_audit/README.md#correction-to-the-novelty-framing).
The work also
constructs the 35-point finite-field Fourier frame suggested by the repeated
dimensions, and independently certifies the half-degree Forney identity.

**The new constructions are unpriced as complete circuits.** No new complete
inverse or DQI submission has been emitted by this continuation. The number
33.62268064917154 is the historical local score of the unchanged v6 portfolio;
it is not a score measured on these new constructions. The scalar phase maps,
fixed CNOT circuit, algebraic identities and actual whole-circuit costs have
distinct contracts. The [scoring audit](../scoring_audit/README.md) traces the
old number and exercises the native verifier with controlled cost changes.

## Results and the factor each removes

| Result | Exact conditions | Removed representation or operation | Retained construction cost |
| --- | --- | --- | --- |
| Eight-bit root with a quadratic correction | Normalized legal integer input; the stated residual interval and coefficient precision | The claimed need for a ten-bit root or a cubic runtime correction | Two divisions to form the residual coordinate, a final division for phase, coefficient arithmetic and reversible cleanup |
| Degree-35 derivative inverse from two degree-17 polynomials | Characteristic two; `gcd(sigma,sigma')=1` | Full-degree derivative inversion; the highest nominal inverse coefficient is also identically zero | A reversible half-degree Bézout computation and its records; no complete gate saving inferred |
| Exact `5 x 7` spectral frame for 35 field words | Organizer field `GF(4096)`; fixed basis and roots | Need for a second output bank or nonlinear gates for this coordinate change | 25,487 CNOTs; the locator-dependent shared feedback remains |
| Corrected Gemini comparison | Same protected observation, same source and same resource model | Double-counted old improvements and overgeneralized impossibility claims | Concrete next implementation obligations retained in the audit |

### 1. A quadratic carries the consequences of higher terms

For normalized `n=4^s*x`, choose a `k`-bit floor root `r` and write

\[
n=2^{22-2k}r^2+R,\qquad
u=\frac{R}{2^{23-2k}r^2}.
\]

The correction is `f(u)=(1+2u)^(-1/2)`. The earlier failure used the
Taylor polynomial `1-u+3u^2/2` at zero. We fold the cubic and quartic terms
into three fixed quadratic coefficients using shifted Chebyshev identities,
then bound the discarded modes over the **whole** permitted interval. The
runtime still evaluates only a quadratic.

The exact universal rational bound at eight bits uses at most
`0.6259373635` of the relative tolerance. This does not include finite-precision
arithmetic; the following separate integer constructions do:

| Integer map | Root width | Phase denominator | Fine binary phase positions, if coherently available | Worst fraction of integer host tolerance | Exact full-domain outcome |
| --- | ---: | ---: | ---: | ---: | --- |
| `root9_phase35` | 9 | `2^35` | 32 | 0.5692080704 | 0 failures / 3,133,452 |
| `root8_phase36` | 8 | `2^36` | 33 | 0.8400159736 | 0 failures / 3,133,452 |
| `root8_phase35_weighted` | 8 | `2^35` | 32 | 0.9939356798 | 0 failures / 3,133,452 |

The producer and checker are independently written. The checker uses only
integer arithmetic for acceptance, separately reconstructs every output,
checks the real squared tolerance and the host's integer phase rule, and
compares complete output hashes. Their acceptance covers the stated scalar
maps, not quantum restoration. The tighter eight-bit map has a higher
conditional rotation-synthesis charge than the nine-bit map because it leaves
much less error margin. The smaller divisor alone is not a total-cost result.

[Uniform proof](inverse/approximation.md) ·
[Integer specification and exact margins](inverse/INTEGER_PHASE.md) ·
[Independent all-input receipt](inverse/integer_phase_audit.json)

### 2. Halve the problem before inversion

Write

\[
\sigma(z)=E(z^2)+zO(z^2),\qquad uE+vO=1.
\]

In characteristic two, `sigma'=O(z^2)` and

\[
D(z)=zu(z^2)+v(z^2)
\quad\Longrightarrow\quad
D\sigma'+u(z^2)\sigma=1.
\]

The two input halves have degree at most 17 for a degree-35 locator. The
reconstruction needs only interleaving. Moreover `deg(D)<=33` for every
admissible degree-35 locator, so the nominal 35-word derivative inverse has
one identically zero word. This is an actual dimension reduction at the
specified intermediate. Whether that word determines a physical width peak
depends on the complete schedule.

Independent carryless arithmetic checks all 4,095 nonzero field inverses,
three RS cases at every weight from 1 through 35, all 1,890 recovered error
symbols, a separate zero-weight case, and all 510 monic binary polynomials
of degrees 1 through 8. Singular cases are rejected. The finite tests support
the implementation; the displayed polynomial identity proves the universal
implication. Classical branch-dependent operation counts remain explicitly
classical, even when they improve.

[Proof, orientation and boundaries](dqi/HALF_DEGREE_FORNEY.md) ·
[Reference and certificate](dqi/half_degree_forney.py) ·
[Executed receipt](dqi/half_degree_forney_receipt.json)

### 3. What the repeated 35, 36, 12 and 11 mean

| Occurrence | Relation it represents | Consequence licensed by that relation |
| --- | --- | --- |
| `35=5*7` and field degree `12` | `ord_5(2)=4`, `ord_7(2)=3`, hence `ord_35(2)=12`; 35 divides 4095 | An exact 35-point DFT in the organizer field, factored into length-five and length-seven transforms |
| 35 locator parameters and 36 coefficients | A monic degree-35 polynomial has one fixed leading coefficient | 35 variable field words, not 36 independently variable words |
| 35 and 17 | `35=2*17+1`, combined with characteristic two | The even/odd Bézout reduction above |
| Degree bounds 12 and 11 in the prior receiver | Twelve Frobenius factors; using all nonconstant factors first reaches index 4095, outside the mask ending at 4094 | At most eleven locator factors contribute; adjoining the numerator adds at most one degree |
| 36 inverse-square-root qubits | A maximum simultaneous live-wire count in the retained schedule | A local variable reduction changes this number only if all relevant peaks are lowered |
| 36 coefficient slots in the prior rational transfer | Its four numerator degree bounds give `9+8+10+9` slots; their nonconstant functions have rank 32 | A source-specific feature-bank dimension, not a six-by-six matrix-multiplication lower bound |

For an arbitrary monic locator `D`, the Fourier coordinates of multiplication
modulo `D` satisfy

\[
z'_k=\lambda_kz_k+D(\lambda_k)\tau,
\qquad \tau=\sum_j\lambda_jz_j.
\]

The nonlinear dependence is one shared feedback term. It cannot be erased by
identifying the locator with the cyclic polynomial. A counterexample whose
35 roots all lie in the physical nonzero field is retained. The fixed frame
itself is implemented in place on 420 bits and verified by independent binary
basis replay and native Kickmix. It costs zero Toffolis and zero helper qubits;
the feedback and the full mask application are not compiled away.

[Finite-field derivation and emitted transform](spectral/README.md) ·
[Independent review and native replay](spectral/field35_review.json)

## What changes in the Gemini conclusions

The [complete audit](GEMINI_AUDIT.md) preserves the valid dual-polynomial and
half-degree identities. It also records that the 66-Toffoli initialized
inverse and zero-scratch rank-42 multiply-add already exist in the inspected
public source. An extra 770-Toffoli scan saving cannot be subtracted from a
native scan that already skips 69 positions. A counting bound over random
masks is not a per-mask ceiling, and an incorrect decoded vector is not a
phase error for every mask when restoration is clean.

The chemistry and complete-score forecasts remain unexecuted projections.
The new work does not import them as measurements. The attachments' original
bytes are not republished; the audit records their hashes and exact claims.

## Branch intersection and verification

The ancestry is:

`quantum-contextual-compilation` → `quantum-observer-reduction` →
`quantum-trajectory-compilation` → `quantum-boundary-representations`.

This continuation reuses the prior locator/numerator and mask bindings and
the captured native inputs. It changes no retained competition circuit,
historical manifest payload or Lean declaration. The 166-payload release
check and core preflight passed before implementation; their proof inputs
remain unchanged. No new Lean build or official Kaggle score is claimed.

The first remaining implementation question is whether the nine-bit scalar
map can be lowered with sufficient sharing of its quotient, residual and
phase computations to reduce the **complete** price. For DQI, the half-degree
inverse and the fixed spectral feedback frame provide two explicit
representations to schedule against the same actual native interface.
The target is to remove the work that constructs an unnecessary intermediate,
while retaining the records needed to restore the inputs and their phases.

## Reproduce the new checks

The algebraic tests use Python's standard library; the phase producer and
optional native-source binding use NumPy. Native transform replay uses the
retained organizer Kickmix extension with Python 3.13. Each component page
gives its exact command and source requirements. In particular:

```sh
python competitions/google-verifiable-quantum-circuit-compilation/gemini_boundary_audit/dqi/half_degree_forney.py --output /tmp/forney-replay.json
python competitions/google-verifiable-quantum-circuit-compilation/gemini_boundary_audit/inverse/check_fixed_point.py
```

The exact all-input checker is the expensive gate. Re-running discovery or
the unchanged mathematical core is not required to inspect these receipts.
