# A quadratic crosses the reported 10-bit root boundary

The attached Gemini report says that a 10-bit short-square-root divisor is
the sharp threshold for a degree-two correction, and that a 9-bit divisor
requires a cubic stage. The evidence supplied tests the Taylor polynomial
`1 - u + 3u²/2` centered at zero. Its failure does not establish a lower bound
for degree-two polynomials. In fact, a single quadratic with three fixed
rational coefficients suffices for an **8-bit** floor-root divisor in ideal
arithmetic. This note proves that stronger statement and identifies the
remaining implementation obligation.

**Prior work in this repository:** the earlier
[centered-root construction](../../inverse_research/README.md#in-place-normalized-root-and-signed-remainder)
already establishes eight-bit-root quadratic feasibility, with coefficients
depending on the root bin. The result below is an alternative floor-root
construction with three global coefficients and a uniform rational bound.
It does not establish eight-bit quadratic feasibility for the first time.
The initial overview overstated that novelty; the
[scoring audit](../../scoring_audit/README.md#correction-to-the-novelty-framing)
records the correction and the earlier complete circuit's measured loss.

The construction is classical Chebyshev approximation applied to this
representation. No new general approximation theorem or compiled circuit
improvement is claimed. [The host contract](https://arxiv.org/html/2610.23832v2#S3.SS1)
requires relative error at most `2^-24`, input restoration, clean workspace,
and correct phase for all specified measurement records. The proof here
covers the scalar approximation component. The sibling fixed-point
experiments cover explicitly specified integer realizations separately.

## Carrier and protected consequence

For a legal integer `1 <= x <= 3,133,452`, choose `s` so that

\[
n=4^s x\in[2^{20},2^{22}).
\]

For `1 <= k <= 11`, let

\[
L=2^{22-2k},\quad
r=\left\lfloor\sqrt{n/L}\right\rfloor,\quad
R=n-Lr^2,\quad
u=\frac{R}{2Lr^2}.
\]

The integer root satisfies `2^(k-1) <= r < 2^k`. The representation is exact:

\[
\frac1{\sqrt{x}}
=\frac{2^{s-(11-k)}}r\,f(u),
\qquad f(u)=(1+2u)^{-1/2}.
\]

Consequently a polynomial `q` preserves the required scalar consequence
whenever

\[
\left|\frac{q(u)}{f(u)}-1\right|\le 2^{-24}.
\]

The range of `u` needs a small correction to the report. From
`0 <= R < L(2r+1)` one obtains

\[
0\le u<\frac1r+\frac1{2r^2}\le
h_k:=2^{-(k-1)}+2^{-(2k-1)}.
\]

The simpler bound `u <= 2^(-(k-1))` is not generally valid when `L > 1`.
For `k=8`, `h=257/32768`; for `k=9`, `h=513/131072`.

## Fold the higher terms into a quadratic

The first five Taylor terms are

\[
f(u)=1-u+\frac32u^2-\frac52u^3+\frac{35}8u^4+\rho_5(u).
\]

On `0 <= u <= h < 1/2`, the binomial series alternates with decreasing
term magnitudes, so

\[
|\rho_5(u)|\le\frac{63}8h^5.
\]

Put `t=2u/h-1`. The Chebyshev identities give

\[
u^3=\frac{3h}{2}u^2-\frac{9h^2}{16}u+\frac{h^3}{32}
       +\frac{h^3}{32}T_3(t),
\]

\[
u^4=\frac{7h^2}{4}u^2-\frac{7h^3}{8}u+\frac{7h^4}{128}
       +\frac{h^4}{16}T_3(t)+\frac{h^4}{128}T_4(t).
\]

Retain only the parts of degree at most two. The resulting polynomial is

\[
q_h(u)=A_h+B_hu+C_hu^2,
\]

\[
\begin{aligned}
A_h&=1-\frac{5h^3}{64}+\frac{245h^4}{1024},\\
B_h&=-1+\frac{45h^2}{32}-\frac{245h^3}{64},\\
C_h&=\frac32-\frac{15h}{4}+\frac{245h^2}{32}.
\end{aligned}
\]

The degree-three and degree-four behavior has changed the three fixed
coefficients. Neither `u³` nor `u⁴` is evaluated at runtime. This is the
precise sense in which the high-degree representation is removed: the
retained polynomial carries its consequential effect up to an explicit
remainder, and the complete remainder is below the protected tolerance.

Because `|T_j(t)| <= 1` on `[-1,1]`,

\[
|f(u)-q_h(u)|\le E_h,
\]

\[
E_h=
\left|-\frac{5h^3}{64}+\frac{35h^4}{128}\right|
+\frac{35h^4}{1024}+\frac{63h^5}{8}.
\]

Therefore

\[
\left|\frac{q_h(u)}{f(u)}-1\right|
\le E_h\sqrt{1+2h}.
\]

All coefficients and `E_h` are rational. The certificate evaluates the
squared admission inequality

\[
E_h^2(1+2h)\le 2^{-48}
\]

with exact integers. It never asks a floating-point comparison to establish
the theorem.

| Root width `k` | Uniform relative-error bound, in units of `2^-24` | Certified by this bound |
| --- | ---: | --- |
| 7 | 5.077324485144401 | No conclusion of feasibility |
| 8 | 0.6259373634804148 | Yes |
| 9 | 0.07806683754228717 | Yes |
| 10 | 0.009758417838772787 | Yes |
| 11 | 0.0012201422335271412 | Yes |

The decimals display rational bounds involving one square root. Admission
uses only the squared rational inequality. The first row is not an
impossibility theorem: another approximation, another residual coordinate,
or a source-specific finite-domain construction may do better.

## Concrete discrimination from the earlier claim

At `k=9`, choose the actual legal input

\[
x=16\cdot257^2-1=1,056,783.
\]

Here `s=0`, `r=256`, and `R=8207`. The original Taylor polynomial
`1-u+3u²/2` fails the specified relative tolerance, while `q_h` passes.
At `k=8`, the analogous legal input is
`x=64*129²-1=1,065,023`, and the same failure/pass distinction holds.
The executable checks both claims without evaluating a square root:

\[
(1-2^{-24})^2\le x\,\widehat f(x)^2\le(1+2^{-24})^2,
\qquad\widehat f(x)\ge0.
\]

This preserves the old failure rather than relabeling it. What changed is
the approximation's retained coordinates, from matching derivatives at
one endpoint to minimizing the effect of the discarded modes over the
whole admissible residual interval.

## A second representation: center the root interval itself

There is another route that leaves the simple Taylor coefficients intact.
Take `t=r+1/2` and `R'=n-Lt²`. For `k <= 10`, `L` is divisible by four, so
`R'` remains an integer. The exact scalar identity now uses

\[
u'=\frac{R'}{2Lt^2},\qquad
|u'|<g_k:=\frac{4r_{\min}+3}{2(2r_{\min}+1)^2}.
\]

Taylor's theorem on `[-g,g]` yields

\[
\left|\frac{1-u'+3u'^2/2}{f(u')}-1\right|^2
\le\frac{25g^6(1+2g)}{4(1-2g)^7}.
\]

At `k=9` this is at most `0.316495²` times the squared tolerance. The
integer divisor is `2r+1`, which has `k+1` bit positions but fixed top and
bottom bits. This illustrates why storage bits, divisor arithmetic width,
and the number of independent distinctions must be counted separately.
No saving in a compiled divider follows without its actual schedule.

## What remains to turn the result into a circuit improvement

The ideal polynomial is positive and accurate across the entire real
residual interval, so no lookup table or input-specific exceptions are
needed for this statement. A circuit still has to obtain `u`, multiply by
the fixed coefficients, round the intermediate values, phase by the final
dyadic value, and clean every temporary register. Replacing `3/2` by a
general dyadic coefficient can cost additional arithmetic; three fewer
root bits are not automatically three fewer peak circuit qubits.

The exact finite-domain checker in this directory is a separate bridge
for specified integer schedules. Its results must identify the schedule,
rounding precision, output phase grid, and full-domain check. A `.kmb`
emission and phase/restoration simulation is the next bridge, followed by
the official score. This note establishes the algebraic crossing and
removes the asserted need for a cubic evaluation. It does not claim that
this crossing alone beats the current 36-qubit source.

## Reproduce

```sh
python minimax_quadratic.py --output approximation_certificate.json
```

The script independently derives the coefficients from the binomial-to-
Chebyshev conversion, compares them with the closed formulas, evaluates
the universal rational bounds, and checks both legal-input breakers.
`approximation_certificate.json` retains exact numerators and denominators.
This is a written proof with an exact executable certificate, not a Lean
formalization or a proof of minimax optimality.
