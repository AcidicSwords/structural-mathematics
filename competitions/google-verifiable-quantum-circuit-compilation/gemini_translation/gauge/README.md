# Exact screen of every current two-column chemistry gauge

The actual source coefficient array has nine groups, each with 46 columns.
The row stack `A=[W;H2_I]` contains 128 coefficients per column. Its two-body
normalization is

\[
 \Lambda_2(A)=\frac14\sum_{r,c}\|A_{r,:,c}\|_1^2.
\]

The source value is approximately `270.0451642107316`. Right orthogonal
rotations preserve `A A^T`, and hence the associated two-body tensor, one-body
correction and SOS gap. The one-body part of Lambda stays fixed. This gauge
freedom and Jacobi-style search are established public competition methods;
the new result here is an exact source-specific continuum bound.

## Executed result

`optimize_copy_gauge.py` checked every sign interval and stationary point for
each pair and found no improving rotation at its declared numerical tolerance.
It emits no candidate when no improvement is found.

`certify_pair_gauge.py` then checked all **9,315 pairs** using exact integers,
covering **781,240 sign intervals**. For every real rotation of any single pair
at the pinned source,

\[
 \Lambda(A')\ge\Lambda(A)-2^{-40}.
\]

The allowance is less than `9.1e-13` in Lambda. This excludes a useful gain
from a single pair rotation at this source. It does not certify a global
orthogonal minimum or a sequence of rotations through different points.
No candidate, official verifier result or leaderboard improvement is claimed.

## Why the finite certificate covers every angle

For a column pair `x,y`, a signed swap gives period `pi/2`. Taking
`t=tan(theta)>=0`, the squared one-norm pair objective is

\[
 F(t)=\frac{(\sum_i|x_i+t y_i|)^2+
                (\sum_i|y_i-t x_i|)^2}{1+t^2}.
\]

Its signs change only at rational breakpoints `-x_i/y_i` or `y_i/x_i` that are
positive. Every serialized binary64 coefficient is a dyadic rational, so a
common power-of-two scale makes all coefficients integers. On each sign
interval, `F(t)>=F(0)-2^-38` is a quadratic polynomial nonnegativity question.
Check the two endpoints and any interior minimum; on the final half-infinite
interval also check the leading sign. Tied events and zero coordinates are
handled explicitly. Dividing the pair allowance by four gives `2^-40`.

This proof uses neither a numerical rank threshold nor a grid of angles. Its
finite integer comparisons establish the full continuous inequality for the
fixed serialized coefficients.

## Independent implementation review

`audit_pair_certificate.py` was written and run by a separate reviewer. It
binds the two implementations and retained continuum certificate, and checks:

- 18 explicit exact acceptance and refusal cases;
- 1,875 small-integer pair/allowance cases against 182 rational angles each;
- 128 independent optimizer comparisons against 8,193 floating angles each;
- independent reevaluation of every returned optimizer value.

The finite grids are implementation audits, not the continuum proof. The
audit includes an interior negative quadratic with nonnegative endpoints and
a quadratic that passes a finite interval but fails on a half-infinite one.
The exact source certificate and independent audit both pass.

## Reproduce

```sh
python optimize_copy_gauge.py --out /tmp/gauge_search
python certify_pair_gauge.py --output /tmp/pair_certificate.json
python audit_pair_certificate.py --output /tmp/pair_audit.json
```

For a genuinely changed candidate, use the sibling exact coefficient-covariance
checker and the organizer verifier. Floating output rounding must be checked
on the serialized coefficient arrays; an ideal orthogonality argument alone
does not certify the saved NPZ.
