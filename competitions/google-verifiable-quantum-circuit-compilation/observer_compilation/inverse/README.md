# Inverse phase observations: exact limits and a division representation

This directory extends the repository's existing inverse-phase separation
result. The full-phase 22-bit classical-label bound, its exact squared margin,
and the first overlapping adjacent pair were already established in
[`phase_contract/THEORY.md`](../../contextual_compilation/phase_contract/THEORY.md)
and its [receipt](../../contextual_compilation/phase_contract/phase_separation.json).
They are inherited premises, not new results here.

The extension is that the obstruction survives **arbitrary input-dependent
eighth-turn corrections**, and survives four explicitly declared additive error
envelopes. A separate exact [division representation](WINDING.md) identifies an
alternative to the first extended-dividend computation. Neither result supplies
a new circuit cost or changes the selected portfolio.

The recovered organizer verifier and native runtime have now also replayed the
selected Flouro circuit on the complete **200,540,928-shot** schedule. Every raw
result field matches the retained v6 receipt, including its cost of
**60,127.75587098981**. This is a fresh local baseline replay, not a new Kaggle
score. [Replay receipt](baseline_replay.json)

## Exact statement and scope

Let

\[
N=3,133,452,\qquad E=2^{24},\qquad \epsilon=E^{-1},
\]

and, for a stated nonnegative radius \(\rho\), put

\[
I_x^{\rho}=\left[
\frac{1-\epsilon}{\sqrt{x}}-\rho,
\frac{1+\epsilon}{\sqrt{x}}+\rho
\right].
\]

Consider deterministic functions \(s:\{1,\ldots,N\}\to S\),
\(a:S\to\mathbb R\), and \(k:\{1,\ldots,N\}\to\mathbb Z\). Suppose that for
every legal input,

\[
a(s(x))+\frac{k(x)}8\pmod1\ \in I_x^{\rho}\pmod1.
\]

For each of the four radii below, **\(s\) is injective on
\(\{65,\ldots,N\}\)**. In particular

\[
|S|\ge N-64=3,133,388>2^{21},
\]

so a fixed-length binary encoding of this classical statistic needs at least
22 bits. The eighth-turn correction may be any function of the entire input;
its computation is granted for free in this statement.

The premise requires that the *non-eighth-turn part* of the phase factors through
\(s\) alone. An implementation that keeps the original input available and uses
it for additional fine phases does not satisfy that premise. The conclusion is
not a quantum register, ancilla, Toffoli, rotation-count, or optimal-circuit lower
bound. It does not obstruct computing a diagonal phase without a separate value
register. As in the inherited result, the protected phase is the prescribed
input-dependent phase convention; no arbitrary unknown global offset is added
to the acceptance contract.

## Proof with a rational margin

Set \(a=1-\epsilon\), \(b=1+\epsilon\). For adjacent inputs, positivity permits
squaring the interval endpoints:

\[
\frac a{\sqrt x}-\frac b{\sqrt{x+1}}>0
\quad\Longleftrightarrow\quad
a^2(x+1)-b^2x=(1-\epsilon)^2-4\epsilon x>0.
\]

The numerator decreases with \(x\). At the final adjacent pair its exact value is

\[
M=(1-\epsilon)^2-4\epsilon(N-1)
=\frac{71,192,606,146,561}{281,474,976,710,656}>0.
\]

Rationalizing the endpoint difference gives

\[
\Delta_x=
\frac{(1-\epsilon)^2-4\epsilon x}
{\sqrt{x(x+1)}\bigl((1-\epsilon)\sqrt{x+1}+(1+\epsilon)\sqrt x\bigr)}.
\]

For \(1\le x<N\), both square roots are at most
\(U=\lceil\sqrt N\rceil=1771\), and \(\sqrt{x(x+1)}\le N\).
The denominator is therefore at most \(2NU\), since the two coefficients sum to
two. Consequently every adjacent ideal gap is at least

\[
G=\frac{M}{2NU}
=\frac{71,192,606,146,561}
{3,124,002,660,340,260,881,301,504}
>2.2788\times10^{-11}\quad\text{turns}.
\]

Enlarging both intervals by \(\rho\) leaves a gap of at least \(G-2\rho\).
The certificate checks that this is positive for every declared model. Ordered
adjacent disjointness implies pairwise disjointness.

For \(x\ge65\), use the rational enclosure
\((257/32)^2<65\). Every enlarged interval lies strictly inside \((0,1/8)\),
because

\[
0<\frac{1-\epsilon}{1771}-\rho,
\qquad
\frac{1+\epsilon}{257/32}+\rho<\frac18.
\]

Two distinct points of this open interval cannot differ by a nonzero multiple of
\(1/8\). Thus the distinct intervals remain disjoint after projection to
\(\mathbb R/(\tfrac18\mathbb Z)\). If \(s(x)=s(y)\), the common value
\(a(s(x))\) would lie in both projected intervals; hence \(x=y\).

For completeness, the full-phase extension also handles \(x=1\). Its wrapped
arc is within \(\epsilon+\rho\) of an integer. For every \(x\ge2\), the
certificate checks

\[
\frac{1-\epsilon}{1771}-\rho>\epsilon+\rho,
\qquad
\frac{1+\epsilon}{7/5}+\rho<1-\epsilon-\rho,
\]

using \((7/5)^2<2\). Therefore the wrapped \(x=1\) arc meets no other interval.

## Integer turns and the host boundary

| Model | Added radius in turns | Proven applicability |
| --- | ---: | --- |
| Exact real contract | \(0\) | The exact relative phase predicate implemented by the retained integer checker |
| Actual host rounding | \(2^{-64}\) | Target and tracked-phase rounding each contribute at most half a unit; the actual host floors its tolerance |
| Two-unit envelope | \(2\cdot2^{-64}\) | A conservative superset of the bound host interval |
| Larger declared envelope | \(2^{-40}\) | A conservative robustness envelope, also containing every host-accepted tracked phase |

The gap is more than 420 million uint64 turn units. The strongest envelope in the
table is larger than the two-quantization allowance, yet still leaves a strictly
positive rational gap.

The actual exact predicate is retained in
[`check_exact_phase.py`](../../contextual_compilation/invsqrt/check_exact_phase.py):
for a positive dyadic phase \(p/D\), it checks

\[
[D(E-1)]^2\le p^2xE^2\le[D(E+1)]^2,
\]

with the explicit lift across zero at \(x=1\). Its constants and source bytes are
bound in the certificate.

[`phase_spectrum.py`](../../leaderboard_run/phase_spectrum.py) and its
[receipt](../../leaderboard_run/evidence/phase_spectrum.json) use \(2^{64}\)
integer units per turn and add one unit per input for pre-readout phase
rounding. The organizer inverse verifier has now been recovered with exactly the
digest in the [v6 host receipt](../../leaderboard_run/evidence/priced_portfolio_v6.json):
`ddef520dec6b68d1cf0a6f328ddd36d79eb84570b9192cf3f7acaf073f06733a`.
The initial conditional bridge has been replaced by a direct source binding.

Write \(U=2^{64}\) and \(f_x=1/\sqrt x\). The actual host computes

\[
r_x=\lfloor2Uf_x\rfloor,\qquad
t_x=\left\lfloor\frac{r_x+1}{2}\right\rfloor\pmod U,\qquad
\tau_x=\left\lfloor\frac{r_x}{2E}\right\rfloor
=\lfloor Uf_x/E\rfloor.
\]

The tolerance's half-turn cap is inactive throughout this instance. Thus the
target error is at most half an integer unit and \(\tau_x/U\le\epsilon f_x\).
For a returned tracked half-turn rational \(h=n/d\), the source readout is

\[
\left(\left\lfloor\frac{\lfloor nU/d\rfloor+1}{2}\right\rfloor\right)\bmod U
=\left\lfloor U\frac h2+\frac12\right\rfloor\pmod U.
\]

The equality follows from integer quotient and remainder, and holds for negative
\(n\) as well because Python integer division rounds toward negative infinity.
This is nearest rounding with upward ties, so the tracked turn phase also moves
by at most half a unit. The host tests circular integer distance at most
\(\tau_x\). The triangle inequality on \(\mathbb R/\mathbb Z\) therefore gives

\[
d_{\mathbb R/\mathbb Z}(\theta,f_x)
\le \frac{\tau_x+1}{U}
\le\epsilon f_x+\frac1U.
\]

This is a **necessary consequence of host phase acceptance**. It is not an
equivalence to the additional register, restoration, scratch, and synthesis-margin
checks. The statement concerns the tracked phase returned by the simulator;
physical rotation-synthesis error is not simulated.

[`bind_host_rounding.py`](bind_host_rounding.py) checks the actual readout and
acceptance expressions by AST, calls the unmodified host target generator, and
verifies its nearest-target and floored-tolerance claims by exact squared integer
inequalities for all 3,133,452 inputs. The
[direct binding receipt](host_rounding_audit.json) also checks every host interval
directly: its smallest adjacent integer gap is **420,581,691 units**, at the last
pair. Before phase readout, allowing half a unit at each endpoint leaves
**420,581,690 units**. The modulo-eighth tail and the \(x=1\) wrap also pass the
direct host checks.

## Boundaries, independent replay, and failures

At fixed \(\epsilon=2^{-24}\), the first overlapping adjacent pair is
\((4,194,304,4,194,305)\), as already recorded in the inherited result. At twice
the relative tolerance, \(\epsilon=2^{-23}\), the final pair in the actual
domain also overlaps. The new certificate supplies an exact rational phase in
each intersection; the independent checker validates both squared acceptance
inequalities. The injectivity conclusion therefore cannot be reused after
changing these hypotheses without a new argument.

Run from the repository root:

```sh
python competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/inverse/derive_separation.py
python competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/inverse/check_separation.py
```

The [generator](derive_separation.py) emits an untrusted exact-rational
[certificate](separation_certificate.json). The [independent checker](check_separation.py)
does not import the generator. It checks every one of the 3,133,451 adjacent
squared inequalities, the rational enclosures, period boundaries, cardinalities,
source hashes, and the two overlap witnesses. It also rejects altered source
bytes, an invalid square-root enclosure, an inflated gap, a false 21-bit bound,
a false common-phase witness, and erasure of the required host-rounding allowance.
The [audit receipt](separation_audit.json) records these results. All acceptance
arithmetic is integer or rational; decimal values above are explanatory only.

This is an exact finite arithmetic check plus the written implication above.
It is not labelled as a Lean theorem: no Lean toolchain was available in this
session. The useful consequence is precise exclusion of a particular input
quotient. The constructive question remains how to implement the phase more
cheaply while preserving its distinctions.

## Fresh replay of the selected inverse

[`replay_baseline.py`](replay_baseline.py) pins the host source, Kickmix native
binary, and Flouro KMB against the retained v6 hashes before loading them, then
runs the unmodified organizer verifier at its complete default budget. It does
not import `nr_reference_circuit.py`; that optional reference generator is not
needed to verify a supplied circuit.

The [replay](baseline_replay.json) completed in 202.28 seconds on six workers,
using Python 3.13.5 and NumPy 2.2.4. It checked every legal input 64 times,
with the same salt as v6. Every raw result field was identical:

| Quantity | Fresh host result |
| --- | ---: |
| Inputs | 3,133,452 |
| Verified shots | 200,540,928 |
| Qubits | 36 |
| Mean native Toffoli-like gates | 1,433.249755481335 |
| Fine rotations | 33 |
| Component cost | 60,127.75587098981 |
| Worst error / tolerance | 0.9988234118645649 at \(x=484\) |

This is a full organizer-schedule replay with seeded measurement outcomes. It is
not exhaustive over every possible measurement history, and it is not an official
Kaggle submission. The existing H1-fold audit binds the same circuit but stops
its exact record interpreter at the local block entrance; that audit alone is not
a whole-circuit all-record certificate.

To reproduce the direct host binding and complete replay from the repository
root, provide the recovered external paths explicitly:

```sh
python3.13 competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/inverse/bind_host_rounding.py \
  --host "$HOST_INVERSE_VERIFIER" --runtime "$KICKMIX_DIRECTORY"
python3.13 competitions/google-verifiable-quantum-circuit-compilation/observer_compilation/inverse/replay_baseline.py \
  --host "$HOST_INVERSE_VERIFIER" --runtime "$KICKMIX_DIRECTORY" \
  --circuit "$FLOURO_INVERSE_KMB" --max-workers 6
```

Then regenerate the separation certificate and audit with the earlier two
commands if the host-binding receipt changes. The next performance gate remains
a cheaper native replacement: the cyclic-remainder formula has passed exact
scalar continuation checks, but no such replacement has been built or priced.
