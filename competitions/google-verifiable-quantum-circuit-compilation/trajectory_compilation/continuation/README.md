# Continue the compiler through correlated representations

This continuation recovers the interrupted trajectory work and applies the
repository's observation and shared-operator mathematics to the actual circuit
sources. It supplies two exact inverse-circuit constructions, including one
frame shared across four carries, a common rational description of eight DQI
layers, and a source-bound six-plus-six phase identity.
**No cheaper complete submission or new official competition score is established.**

The recovered predecessor is preserved in commit `b60941b`. It contained 24
inverse contractions, a DQI convolution certificate, the complete lifetime
analysis, and the chemistry interface compiler. Those results were already
present when this continuation started; they are not counted as new discoveries.

## What changes the research direction

The earlier degree-six crossing result separates a circuit with shared work from
a rank decomposition across one fixed cut. The practical transfer is to change
the representation across an entire computation and preserve its demanded
observation. The numerical exponent does not transfer merely because another
expression also has degree six.

Three concrete results now make that distinction executable:

| Actual source | New representation or construction | Verified consequence | Remaining cost question |
| --- | --- | --- | --- |
| Inverse carry at cut 6138 | Cubic transvection on the reached quotient, preserving the live measurement record | Complete candidate with 25 replacement regions passes every legal input and all symbolic records | One fewer peak entry, but still 36 qubits and two extra expected Toffolis |
| Inverse interval 6128 through 6171 | One reversible carry frame across four transitions, with relocated fair records and matching phases | Complete composed candidate passes the full checker; peak entries 285 to 281 | Four extra expected Toffolis, still 36 global qubits |
| Four successive inverse carries | One affine carry recurrence; only the operators constant zero, identity, constant one occur | Degree 3/4/5/6 observers with 6/18/54/162 expanded terms agree on the full legal domain | The source already uses the compact recurrence; savings require cheaper frame/history maintenance |
| Eight native DQI shears | One ordered rational transfer over a 26-dimensional GF(4096) algebra | Exact formal identity with numerator degree bounds 8/7/9/8 and fixed degree-eight denominator | Apply the transfer without first materializing its entire coefficient bank |
| Actual DQI phase receiver | Reuse the same degree-six object twice: `a/b = a c c^64`, `c=b^63` | Universal truncated-ring identity plus exact source regressions | Contract through the correlated image without constructing 2,206 coefficients |

## 1. The inverse construction crosses a real local obstruction

At the first remaining source carry, let

\[
r=q_{24}+q_{23},\quad a=q_8,\quad b=q_9,\quad c=q_{29},\quad s=q_{25}.
\]

On the complete reached chart the required update has the representative

\[
g=s\bigl[r+a+b+c+(a+c)(b+c)\bigr].
\]

It is invariant under the quotient direction that flips `q23` and `q24`.
The full reached chart and its quotient each have 3,133,452 distinct states, so
this quotient loses no legal input distinction. A 170-input dual certificate
rules out every degree-at-most-two representative in these specified
coordinates. The displayed cubic proves the matching upper bound. This is an
exact contextual degree-three result for this quotient, not a general
quantum-circuit lower bound.

The compiler realizes the cubic with three Toffolis and no new clean helper.
It preserves the old live record `b260` using the separately prepared fair
record `b2142` and the original branch phase. Composing it with the previous
24 replacements gives the following measured result:

| Resource | Previous composition | New composition |
| --- | ---: | ---: |
| Replacement regions | 24 | 25 |
| Physical qubits | 36 | 36 |
| Entries at the peak | 285 | 284 |
| Exact expected Toffoli-like gates | 1433.25 | 1435.25 |
| Fine rotations | 33 | 33 |

The unchanged composite checker covers every legal input and every padded
measurement assignment, including phase, input restoration, and final scratch.
The candidate remains a research construction because its complete price is
worse. See [compiler](inverse_cubic.py) and
[complete receipt](inverse_cubic_receipt.json).

The later degree-six structure is a genuine instance in this source. The carry
recurrence is

\[
C' = a(1+s)+(1+a+s)C = (a+C)(a+s)+C.
\]

Writing `p=1+a+s` and `g=a(1+s)` gives `pg=0`, so only three operators occur:
`C -> 0`, `C -> C`, and `C -> 1`. Their chronological composition is

\[
(p_2,g_2)\circ(p_1,g_1)=(p_2p_1,\;g_2+p_2g_1).
\]

Retaining this shared recurrence avoids expanding its growing polynomial.
The current source already does that arithmetic efficiently. The unresolved
construction concerns its reversible encoding and measurement history.
See [the inverse derivation](INVERSE_CONTINUATION.md),
[full-domain recurrence evidence](inverse_carry_recurrence_v2.json), and
[exact correlated-guard accounting](inverse_peak_guards.json).

### A physical frame shared across four carries

The follow-on construction expands the boundary to include the initial carry
construction, then retains a majority/unmajority carry frame through all four
transitions. It obtains the four fair records on a known zero wire and applies
each original carry-dependent branch sign when that carry is available in the
shared frame. The final step combines majority, carry copy, and unmajority
before restoring the entry encoding.

This replaces the five-CCX source interval `[6128,6172)` by nine CCXs and never
accesses `q35`. Its active interface uses at most 12 slots instead of 13; with
the 23 untouched spectators, the whole interval fits in 35 live slots. Thus the
four-step overhead is four CCXs, compared with eight for four hypothetical
independent two-extra-gate repairs. This is a source-specific application of
established majority/unmajority addition, with explicit measurement-history
transport; no new general adder theorem is claimed.

The producer checks every one of 2,048 independent local data assignments
times 16 measurement outcomes. A separate scalar-data interpreter checks the
four symbolic phase coefficients, final classical records, and injectivity
after each erasure. It also checks the actual full-input entry chart. Changing
one phase correction to the wrong record is rejected despite unchanged
quantum values and classical outputs.

The complete shared-frame candidate composes with the original 24 regions
and passes all 3,133,452 legal inputs and all `2^1533` padded record assignments
symbolically. It is an alternative to the overlapping cubic candidate:

| Complete candidate | Peak entries | Qubits | Exact expected Toffoli-like count |
| --- | ---: | ---: | ---: |
| Prior 24 regions | 285 | 36 | 1433.25 |
| Prior regions plus cubic repair | 284 | 36 | 1435.25 |
| Prior regions plus shared four-carry frame | 281 | 36 | 1437.25 |

All retain 4.5 expected T-like gates and 33 fine rotations. The first comparison
binary reproduces the predecessor byte for byte. The shared construction
reduces restoration overhead across the selected trajectory but remains more
expensive as a complete circuit because later width peaks persist. See
[the physical construction](PERSISTENT_CARRY.md), [producer](persistent_carry.py),
[complete receipt](persistent_carry.json), and
[independent phase-sensitive review](persistent_carry_review_v2.json).

## 2. The DQI trajectory has fixed poles and a reciprocal structure

The retained native window has 9,072 CCX gates and 813,059 CX gates. In its common
coordinate frame, the two 312-bit data banks are elements of

\[
R=\mathbb F_2[T]/p(T)\cong F[T]/p_F(T),
\qquad F=\mathrm{GF}(4096),\quad \deg p_F=26.
\]

The eight scalar layer multipliers have the source-bound form

\[
\ell_i(T)=\frac{\alpha_i+\beta_iT}{q_i(T)},
\]

where the even denominators are one and the odd denominators are four fixed,
pairwise-coprime reciprocal quadratics `T^2 + rho_i T + 1`. Every denominator
is a unit. The two field coordinates at each layer are an invertible change
of its 24 actual coefficient bits.

Keeping the order of the alternating lower and upper shears yields

\[
\binom{X'}{Y'}=D(T)^{-1}N(T)\binom X Y,
\quad \deg D=8,
\quad \deg N_{ij}\le
\begin{pmatrix}8&7\\9&8\end{pmatrix}_{ij},
\quad \det N=D^2.
\]

The coefficient algebra is commutative; the two-by-two shear operators are not.
The checker compares the cleared numerator with a separate direct ring
composition at every prefix, including 1,970 final formal monomials. It also
recovers the involution `T -> T^-1`, with `T^4096=T^-1`. Setting `S=T+T^-1`
gives

\[
R\cong\prod_{j=1}^{13}\mathrm{GF}(4096^2),\qquad
v=A(S)+TB(S),\quad\deg A,\deg B<13.
\]

Both conjugate coordinates must be retained for arbitrary value outputs. The
degree-13 base alone is insufficient. This decomposition is not a width-halving
claim. The endpoint CNOT frame also remains part of any physical realization.

The isolated full-interface layer has field bilinear rank exactly 27: a
nonzero coefficient pair always gives an invertible 26-dimensional map, ruling
out rank 26; 27-point interpolation attains the bound. The earlier
`dqi_research/NATIVE_PENCILS.md` already supplied the rank-26 obstruction.
This continuation supplies the common-coordinate attaining construction.
The theorem does not lower-bound binary CCX count and cannot be added across
layers.

The full numerator has 36 coefficient slots and 32 linearly independent
nonconstant coefficient functions. Explicitly storing a field-linear feature
bank for all of them uses 384 qubits, versus 60 clean workspace qubits in the
native window. This is a limitation of that feature-bank representation,
not an information or universal width lower bound: the original parameters
occupy only 16 field words. A useful implementation must stream, recompute,
use a nonlinear encoding, or pull back a specific receiver.

The often tempting comparison of 136 field products to apply an already
available numerator versus the native 216 products excludes numerator
construction, separate outputs, reversible scheduling, and cleanup. It is
not a circuit saving. See the full
[rational-transfer proof](RATIONAL_TRANSFER.md),
[constructor](rational_transfer.py), [corrected certificate](rational_transfer_v2.json),
and [independent mathematical review](RATIONAL_REVIEW.md). The prior receipt
and its matching producer remain in `prior/` with the corrected scope recorded.

## 3. A correlated six-plus-six receiver, with a precise rank boundary

For the actual reciprocal numerator `a` and monic locator `b`, use
`F[t]/(t^4096)` with `b(0)=1`. In characteristic two, `b^4096=1`, hence

\[
\frac ab=a\,c\,c^{64},\qquad c=b^{63}
=b\,b^2\,b^4\,b^8\,b^{16}\,b^{32}.
\]

The two appearances of `c` remain correlated. Each has Boolean degree at most
six, and the Frobenius operation on coefficients is binary-linear. Only the
first 64 coefficients of the second occurrence can contribute. Since the
native mask has no coefficient at index 4095, the demanded phase has degree
at most twelve, not thirteen.

This is an exact alternate representation of the native observation. It was
compared with independent rational-series recurrence on 19 cases, checking
all 77,824 field coefficients and the eight available native phase signs.
These are implementation regressions; universality comes from the ring proof.

All 462 unordered balanced partitions of the mask's twelve exponent-index
bits give a full-rank 64-by-64 matrix. An independent checker reproduces every
rank using different arithmetic, checks both sides of an inverse certificate,
and rejects a corrupted inverse and a repeated-row breaker.

This excludes a family of separated linear factorizations of the raw mask.
It does not exclude sharing across cuts, changing the nonlinear input
representation, using the reached locator image, or a different allowed gauge.
That is exactly the representation distinction illustrated by the earlier
degree-six crossing proof.

The [mathematical transfer audit](MATH_TRANSFER.md) states the older theorem's
carrier and resource model, distinguishes contextual degree from word degree
and Boolean degree, and checks the shared-probe quantifiers before any quantum
transfer. The [six-plus-six receipt](mask_half_split.json) and
[independent rank replay](mask_partitions_independent.json) retain the exact
finite results.

### The final receiver pairing needs no paid nonlinear gates

Pulling the numerator through the finite sums gives a more useful target:

\[
\phi_M=\operatorname{Tr}\sum_{k=0}^{34}a_k W_k(c),\qquad
W_k(c)=\sum_{j=0}^{63}c_j^{64}
\sum_{\ell:\,k+\ell+64j\le4094}M_{k+\ell+64j}c_\ell.
\]

The 35 receiver words depend only on the locator and the fixed mask. Their
Boolean degree is at most eleven, and `c mod t^64 = b^-1 mod t^64`. There is
no need to materialize an `ac` register in this description.

If the numerator and receiver words already coexist in disjoint coherent
registers, the final phase can be implemented by **805 CZ gates and no CNOTs**,
or a checked trace-dual basis construction with **420 CZ and 2,030 CNOTs**.
Both use zero CCX, CCZ, T, extra helpers, or measurements. This follows from
the fixed binary trace pairing, not a new field-multiplication algorithm.
The paid problem is producing, encoding, retaining, and restoring `W` within
the complete circuit's width budget. In particular, no reversible permission
to overwrite the locator by `W(locator)` has been established.

The [receiver-pullback proof](RECEIVER_PULLBACK.md) and
[executed receipt](receiver_pullback.json) record 665 exact receiver-word
comparisons, 1,216 low-inverse coefficient checks, all eight native scan signs,
and complete basis/frame checks for the terminal phase. This also makes the
rank boundary explicit: the raw mask's full-rank cuts are not lower bounds on
paid quantum phase gates. The existing Cartier compiler already implements
the underlying adjoint and quadratic-readout principle; this refinement
identifies the corresponding full-mask receiver in the shared-six-factor
coordinates.

## 4. The cost threshold remains a whole-circuit obligation

The retained local portfolio is 33.62268064917154. The dated leaderboard
snapshot at 2026-12-02 18:18 UTC is 35.16799. These are respectively a local
reconstruction and a past public snapshot, not a new official score or a live
ranking assertion. Matching that snapshot requires a component-cost product
ratio of approximately 0.87388516, a reduction of 12.6115%.

With the other legs fixed, DQI needs approximately 39,866 fewer expected
Toffoli-like gates at unchanged width and repetition factor. Even deleting
this one 9,072-gate window for free is insufficient. Alternatively, reducing
DQI from 900 to 841 qubits at unchanged gates and error overhead is sufficient
for the dated threshold; the 840 input-register floor leaves almost no scratch.
These are conditional resource budgets, not achieved circuits.
The [budget receipt](cost_budget.json) binds the input reports and records
the formulas and unrounded arithmetic.

For the inverse leg, moving from 36 to 35 qubits permits fewer than 47.721
additional expected Toffoli-equivalents at the retained phase-synthesis margin.
The 285 width-peak guards have total execution expectation 547/2. Adding two
Toffolis independently at every peak would therefore add 547 expected gates.
A competitive carry construction must share the encoding/restoration over
many steps; the demonstrated local repair is too expensive to repeat.

The best portfolio remains unchanged. The earlier DQI sparse-input
counterexamples remain part of its scope; the complete organizer-distribution
replay is not a universal decoder proof. The [portfolio reconstruction](../../observer_compilation/portfolio/reconstruction.json)
and [dated frontier](../../leaderboard_run/evidence/frontier_v6.json) provide
the underlying numbers and source attribution.

## Verification status and first open implication

The original 166 manifest-covered payloads and retained evidence are unchanged.
The core preflight passed before this continuation and is reused because no
core proof, input, or environment pin changed. No new Lean kernel verification
is claimed. Written universal identities, exact finite-domain checks, sampled
native replays, and resource estimates have separate scopes throughout.
The [integration replay](integration_replay.json) records a fresh execution
of the copied cubic compiler, persistent carry compiler, recurrence checker,
and guard accountant.
All semantic result fields matched their retained receipts; only elapsed
times and the additional self-import source binding differ.

The first open implication is constructive: turn a shared carry encoding or
the DQI ordered rational transfer into a complete physical circuit whose
endpoint map, branch phases, coefficient correlations, and cleanup are
preserved, then cross a whole-circuit resource threshold. The new certificates
identify the source relations to exploit and the restricted representations
already ruled out. None supplies the missing inexpensive implementation by
itself.
