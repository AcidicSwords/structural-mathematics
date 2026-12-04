"""Bound fixed angle subset sums covering the organizer's inverse-square-root phase intervals."""

import argparse
from array import array
from bisect import bisect_left, bisect_right
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

END = 3133452
START = 256
PERIOD = 1 << 61  # all Clifford and T angles vanish modulo one eighth of a turn
STEP = 1 << 42  # mesh of centers, measured in 2^-64 turns


def allowed(x):
    scaled = isqrt((1 << 130) // x)
    target = (scaled + 1) >> 1
    tol = scaled >> 25
    # The organizer rounds the final tracked phase. Enlarge the interval outward.
    return target - tol - 1, target + tol + 1


def possible_pairs(lower, upper, period, step):
    n = len(lower)
    lo, hi = lower[0], upper[-1]
    assert 2 * (hi - lo) < period and all(upper[i] < lower[i + 1] for i in range(n - 1))
    best = bins = 0
    maximizing = None
    for left in range(2 * lo, 2 * hi + 1, step):
        right = min(2 * hi, left + step)
        # Each used complementary pair must have a distinct upper member
        # in [center/2, center-lo]. A center bin costs one outward enlargement.
        begin = bisect_left(upper, (left + 1) // 2)
        end = bisect_right(lower, right - lo)
        bound = max(0, end - begin)
        if bound > best:
            best, maximizing = bound, [left, right, begin, end]
        bins += 1
    return best, bins, maximizing


def analytic_pairs(lower, upper):
    """Bound disjoint complement pairs by maximizing a real interval length.

    In turns, enlarge each native target interval into [(1-e)/sqrt(x),
    (1+e)/sqrt(x)] and let l=(1-e)/sqrt(END). A complement center t has
    one common lift because the sum of two target intervals spans less than a
    period. Each jointly used complement pair has a distinct upper member
    in [t/2,t-l], giving x in [(1-e)^2/(t-l)^2,4(1+e)^2/t^2].

    For positive A>B and t>l, the maximum of A/t^2-B/(t-l)^2 is
    (A^(1/3)-B^(1/3))^3/l^2: its derivative vanishes only when
    (t-l)/t=(B/A)^(1/3), switching from positive to negative there.
    The cube-root upper bound below uses rational arithmetic. Any real
    interval of length W contains at most floor(W)+1 integers.
    """
    den = 1 << 23
    low_square = ((den - 1) << 64) ** 2
    high_square = ((den + 1) << 64) ** 2
    for i, (a, b) in enumerate(zip(lower, upper, strict=True)):
        x = END - i
        assert 0 < a <= b
        assert low_square <= x * (den * a) ** 2 and x * (den * b) ** 2 <= high_square
    radicand = 4 * Fraction(den + 1, den - 1) ** 2
    root_upper = Fraction(1_587_402, 1_000_000)
    assert radicand < root_upper**3
    length_upper = END * (root_upper - 1) ** 3
    cap = length_upper.numerator // length_upper.denominator + 1
    return dict(
        relative_envelope_denominator=den,
        intervals_checked=len(lower),
        cuberoot_upper=[root_upper.numerator, root_upper.denominator],
        length_upper=[length_upper.numerator, length_upper.denominator],
        largest_pair_count_upper=cap,
    )


def verify_small():
    from itertools import combinations

    checked = 0
    for size in (3, 4, 5):
        for angles in combinations(range(1, 13), size):
            points = {0}
            for a in angles:
                points |= {(x + a) % 64 for x in points}
            target = sorted(x for x in points if 7 <= x <= 23)
            if len(target) < 3:
                continue
            best, _, _ = possible_pairs(target, target, 64, 3)
            assert 2 * len(target) - 2 * best <= 1 << size
            checked += 1
    return checked


def host_check(lower, upper):
    import numpy as np
    from invsqrt import verify_submission_invsqrt as host

    spec = host.ProblemSpecInvSqrt.for_n_p(10)
    assert spec.max_x == END
    for begin in range(0, len(lower), 65536):
        stop = min(len(lower), begin + 65536)
        inputs = END - np.arange(begin, stop, dtype=np.uint64)
        values, radii = host.reference_values(spec, inputs)
        assert np.array_equal(values - radii - 1, lower[begin:stop])
        assert np.array_equal(values + radii + 1, upper[begin:stop])
    return dict(
        inputs=len(lower),
        verifier_sha256=sha256(Path(host.__file__).read_bytes()).hexdigest(),
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--host-check", action="store_true")
    args = p.parse_args()
    lower, upper = array("Q"), array("Q")
    for x in range(END, START - 1, -1):
        low, high = allowed(x)
        lower.append(low)
        upper.append(high)
    mesh, bins, cert = possible_pairs(lower, upper, PERIOD, STEP)
    analytic = analytic_pairs(lower, upper)
    pairs = min(mesh, analytic["largest_pair_count_upper"])
    count = len(lower)
    minimum_patterns = 2 * count - 2 * pairs
    result = dict(
        first_x=START,
        last_x=END,
        inputs=count,
        phase_units="2^-64 turns",
        period=PERIOD,
        bin_width=STEP,
        center_bins=bins,
        largest_pair_count_upper=pairs,
        mesh_pair_count_upper=mesh,
        analytic=analytic,
        maximizing_bin_and_range=cert,
        patterns_lower=minimum_patterns,
        fine_rotations_lower=(minimum_patterns - 1).bit_length(),
        failed_uniform_inputs_with_at_most_22_rotations_lower=count - (1 << 21) - pairs,
        restricted_interval_endpoints_sha256=sha256(
            lower.tobytes() + upper.tobytes()
        ).hexdigest(),
        small_subset_sum_examples=verify_small(),
    )
    if args.host_check:
        result["host"] = host_check(lower, upper)
    with args.output.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(result, out, indent=2)
        out.write("\n")
    print(result)


if __name__ == "__main__":
    main()
