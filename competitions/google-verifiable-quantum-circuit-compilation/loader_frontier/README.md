# Fixed-atom loader frontier: corrected scope and exact certificate

The original experiment at aa22e0ab9ecfdd3f03ea7831bb7f9946088c0d7c is retained in
the history and its [raw receipt](frontier_receipt.json) is unchanged.
The current competition baseline is the December 4 full-merit portfolio, not
the older v6 forecast used by this experiment. See the
[active quantum guide](../README.md) and [score replay](../leaderboard_run/evidence/full_merit_replay.json).

## Correction: a coordinatewise optimum is not a global optimum

In the weighted orbital-pair coordinates (off-diagonal entries weighted by
sqrt(2)), the two-body fit is K = sum_r P_r^T G_r P_r, where G_r is
positive semidefinite and has rank at most C_r. With the other groups fixed,
the local QR coordinate problem is a PSD rank-truncation problem if the
dictionary has full row rank. Solving those blocks exactly does NOT solve
the coupled rank-constrained minimization.

The old receipt calls the following numbers minimum_error. They are the
errors achieved by the numerical local optimizer, not global lower bounds:

| Squares per group | Achieved two-body error (Hartree) |
| ---: | ---: |
| 46 | 0.019838 |
| 45 | 0.020354 |
| 44 | 0.021251 |
| 42 | 0.024285 |
| 38 | 0.033047 |
| 34 | 0.046395 |

In particular the experiment does not exclude a fit with 45 squares, does
not prove that at most two groups can lose one square each, and does not
establish saturation. The current frontier.py emits achieved_error,
two_body_trial_within_0.020, and globally_certified_lower_bound=false.
It recomputes the achieved error from the final blocks rather than the
incrementally updated residual.

**Strict counterexample.** Two identical two-dimensional dictionaries,
rank cap one in each, target diag(3,1). Start each group at diag(3/2,0).
Each other-group residual is diag(3/2,1), so the unique best local rank-one
PSD update is unchanged. The attained Frobenius error is one. The global
choice diag(3,0) plus diag(0,1) attains zero. Thus even an exact, strict
coordinatewise minimum cannot certify impossibility.

The numerical fit is an upper-bound trial for the relaxed minimization.
Relaxing one-body/normalization restrictions changes the optimal value,
not the logical direction of a computed feasible trial.

## A checkable group-local lower bound

For fixed exact rational dictionaries P_r, stack receiver matrices L_r
into L, requiring L_r P_s^T = 0 for every s != r. Consequently L K L^T is
block diagonal and its r-th diagonal block has rank at most C_r.
Let H = L T L^T and let d_r be the number of rows in L_r. Supply beta > 0
such that beta I - L L^T is PSD. For any block with d_r > C_r, a
positive threshold delta_r is valid if H_rr - delta_r I is PSD.
A zero threshold omits the diagonal contribution.

Then, for EVERY admissible K,

    ||T-K||_F^2 >=
      (sum_{r != s} ||H_rs||_F^2
       + sum_r max(0,d_r-C_r) delta_r^2) / beta^2.

Proof: the off-diagonal blocks of L(T-K)L^T equal those of H. The
kernel of its fitted r-th diagonal block has dimension at least
d_r-C_r. For an orthonormal basis vector v in that kernel,
||(H_rr-K'_rr)v|| = ||H_rr v|| >= delta_r. Extend those vectors to
an orthonormal basis to bound the squared Frobenius norm by the
sum of their squared errors. Sum disjoint blocks. Finally,
||L(T-K)L^T||_F <= ||L||_op^2 ||T-K||_F <= beta ||T-K||_F.
This proves the stated bound. The norm/PSD bounds and exact
annihilation are part of the certificate, not assumptions about
the output of a numerical fitting routine.

[group_rank_certificate.py](group_rank_certificate.py) checks these
premises using exact fractions and PSD Schur complements (a zero
diagonal pivot must have a zero row/column). It rejects nonexclusive
receivers and invalid spectral thresholds. A receiver can be acquired
by the existing boundary/annihilator or dual-frame methods; if the
stacked dictionary has full row rank, its dual gives exclusive blocks.
The test includes a strict separation from an aggregate rank cap:
a target diag(3,2,0,0), two disjoint two-dimensional groups each of
rank one, and L=I give error squared >=4, whereas unrestricted total
rank two fits exactly. A nonzero cross-block adds two more squared
units. The supplied tests also check rescaling and invalid witnesses.

This is a theorem for the supplied rational matrices. It is NOT a
new certified numerical FeMoCo bound. Applying it to the physical
target requires exact source binding (or rigorous rounding/leakage
bounds for the actual decoded projectors). Compare the existing
[global PSD rank bound](../chemistry_research/rank_bounds.py) and
[fixed-ray omission frame bound](../chemistry_research/atom_capacity.py).

## Loader census and historical batch forecast

The archived census has 3,304 charged gates and 3,175 newly independent
functions on 1,219 addresses, with all word inputs initially zero. It
does not check the full XOR oracle or measurement phases. The updated
census rejects conditional value operations. For universal oracle
equivalence use [check_total_xor.py](../chemistry_research/check_total_xor.py).
The original census belongs to submission.npz SHA-256
5dcc040397c2f2645232591147081eb4732fd75692a41d23455da20f71a9df43,
not the 3,225-product full-merit loader.

The old batch_map is a historical v6 sensitivity model, not a measured
price for a new batch size. Its circuit-count inequality is a generic
counting diagnostic and gives no individual-table lower bound. The
current comparison, exact normalization floor, and shape-conditional
updated budgets are in [the active guide](../README.md).

## Reproduce

    python test_group_rank_certificate.py
    python ../chemistry_research/materialize.py /tmp/dfthcsos
    python frontier.py /tmp/dfthcsos --output /tmp/frontier_trial.json

The first command is standalone. The latter commands require the
pinned host data and source; do not overwrite the historical receipt.
