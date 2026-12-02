"""Exact corrections to the inverse-square-root claims in the supplied theory.

This is a mathematical audit, not a circuit/resource estimate. The collision
check uses the actual competition input domain; the minimax counterexample
uses two legal inputs in the same proposed normalization/approximation cell.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAX_X = 3_133_452
SCALE = 1 << 24


def integer_intercept_interval(rows, *, output_bits, relative_numerator=1,
                               relative_denominator=SCALE):
    """Exact feasible integer intercept for a fixed arithmetic approximation.

Each row is (x, k, t). The represented phase is (c+t)/2**(output_bits+k)
turns; t is the exact integer output of the retained arithmetic. Require
relative error <= relative_numerator/relative_denominator. Returns the
closed integer interval and the inputs attaining its endpoints, or None.
"""
    p, q = relative_numerator, relative_denominator
    if not (type(p) is type(q) is int and 0 <= p < q and q > 0):
        raise ValueError("relative tolerance must lie in [0,1)")
    lower = upper = lower_x = upper_x = None
    for x, k, t in rows:
        if (type(x) is not int or not 1 <= x <= MAX_X
                or type(k) is not int or output_bits+k < 0 or type(t) is not int):
            raise ValueError("invalid exact arithmetic row")
        scale = 1 << (output_bits + k)
        denominator = q*q*x
        a, b = scale*(q-p), scale*(q+p)
        # ceil(sqrt(a^2 / denominator)), including exact-boundary equality.
        nlo = math.isqrt((a*a-1) // denominator) + 1
        nhi = math.isqrt((b*b) // denominator)
        lo, hi = nlo-t, nhi-t
        if lower is None or lo > lower:
            lower, lower_x = lo, x
        if upper is None or hi < upper:
            upper, upper_x = hi, x
    if lower is None:
        raise ValueError("empty cell")
    return {"feasible": lower <= upper, "lower": lower, "upper": upper,
            "lower_witness_x": lower_x, "upper_witness_x": upper_x}


def loss_of_last_mantissa_bit():
    # At e=21 all neighboring pairs below share p,k and a truncated20-bit
    # mantissa. Prove their acceptance intervals are disjoint exactly.
    count = 0
    first = last = None
    minimum_gap = None
    for x in range(1 << 21, MAX_X, 2):
        if x + 1 > MAX_X:
            break
        gap = (x+1)*(SCALE-1)**2 - x*(SCALE+1)**2
        if gap <= 0:
            raise AssertionError("claimed collision interval is not disjoint")
        count += 1
        first = first or [x, x+1]
        last = [x, x+1]
        minimum_gap = gap if minimum_gap is None else min(minimum_gap, gap)
    return {"status": "PASS_EXACT_COLLISION_OBSTRUCTION",
            "actual_domain": [1, MAX_X], "incompatible_pairs": count,
            "first_pair": first, "last_pair": last,
            "minimum_positive_integer_separation": minimum_gap,
            "condition": "The entire retained representation identifies each pair; truncating just one operand does not establish this hypothesis.",
            "correction": "For x=2^21 and x+1, the optimal common relative error is (sqrt(x+1)-sqrt(x))/(sqrt(x+1)+sqrt(x)), approximately2^-23, not2^-22. Its being greater than2^-24 follows by the displayed integer interval separation."}


def bias_absorption():
    results = []
    for depth in (6, 7):
        for precision in (16, 17):
            # All local coordinates at this depth on the exact21-bit grid.
            stride = 1 << (21-precision)
            mu = stride-1                 # units2^-22
            center = 1 << (20-depth)
            maximum_corrected = maximum_claimed = 0
            for local in range(1 << (21-depth)):
                s = 2*(local-center)
                z = 2*((local//stride)*stride-center)
                eta = s-z-mu
                good = -mu*mu + 2*mu*s + z*z - s*s
                bad = mu*mu + 2*mu*s + z*z - s*s
                assert good == -2*z*eta-eta*eta
                assert bad-good == 2*mu*mu
                maximum_corrected = max(maximum_corrected, abs(good))
                maximum_claimed = max(maximum_claimed, abs(bad))
            h = 1 << (21-depth)
            delta = 1 << (22-precision)
            bound = h*delta + delta*delta//4
            assert maximum_corrected <= bound
            results.append({"depth": depth, "quadratic_precision": precision,
                            "local_grid_points": 1 << (21-depth),
                            "corrected_error_numerator_max": maximum_corrected,
                            "supplied_error_numerator_max": maximum_claimed,
                            "extra_bias_numerator": 2*mu*mu,
                            "error_numerator_denominator": 1 << 44})
    return {"status": "PASS_CORRECTED_IDENTITY",
            "correct_coefficients": "c0_tilde=c0-c2*mu^2; c1_tilde=c1+2*c2*mu; c2_tilde=c2",
            "correct_error": "q_tilde-q=-c2*(2*z*eta+eta^2), where s=z+mu+eta",
            "supplied_sign_error": "The supplied positive intercept contributes an additional2*c2*mu^2.",
            "checks": results}


def sqrt_enclosure(x, bits=192):
    r = math.isqrt(x << (2*bits))
    assert r*r <= x << (2*bits) < (r+1)*(r+1)
    return Fraction(r, 1 << bits), Fraction(r+1, 1 << bits)


def midpoint_counterexample():
    # Legal x in the same e=21,p=1,k=10,depth6 interval [1,1+2^-6).
    rows = [(2_097_153, 10, 47_453_121), (2_099_075, 10, 47_431_391)]
    P = 26
    residual_bounds = []
    error_bounds = {}
    for x, k, t in rows:
        root = math.isqrt((1 << (2*(192+P+k))) // x)
        lo, hi = Fraction(root, 1 << 192), Fraction(root+1, 1 << 192)
        residual_bounds.append((lo-t, hi-t))
    # The claimed unweighted midpoint rounding chooses0.
    midpoint_low = sum(lo for lo, _ in residual_bounds) / 2
    midpoint_high = sum(hi for _, hi in residual_bounds) / 2
    assert Fraction(-1,2) < midpoint_low <= midpoint_high < Fraction(1,2)
    for c in (0, 1):
        bounds = []
        for x, k, t in rows:
            lo, hi = sqrt_enclosure(x)
            a, b = (c+t)*lo/(1 << (P+k))-1, (c+t)*hi/(1 << (P+k))-1
            low = 0 if a <= 0 <= b else min(abs(a), abs(b))
            bounds.append((low, max(abs(a), abs(b))))
        error_bounds[c] = (max(lo for lo, _ in bounds), max(hi for _, hi in bounds))
    assert error_bounds[1][1] < error_bounds[0][0]
    # Both residuals are in (0,1), so integers outside {0,1} are worse.
    assert all(0 < lo <= hi < 1 for lo, hi in residual_bounds)
    return {"status": "PASS_EXACT_RELATIVE_MINIMAX_COUNTEREXAMPLE",
            "rows": [{"x": x, "k": k, "fixed_integer_term": t} for x,k,t in rows],
            "output_bits": P, "unweighted_midpoint_rounded": 0,
            "relative_minimax_integer_intercept": 1,
            "relative_error_diagnostics": {str(c): float((lo+hi)/2) for c,(lo,hi) in error_bounds.items()},
            "strict_error_gap_lower_bound": str(error_bounds[0][0]-error_bounds[1][1]),
            "competition_tolerance_feasible_interval": integer_intercept_interval(rows, output_bits=P),
            "scope": "Counterexample to the asserted optimization formula using legal inputs within one proposed cell; these selected integer terms are a mathematical witness, not a new circuit or measured performance claim."}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=HERE / "claim_corrections.json")
    args = ap.parse_args()
    report = {"status": "PASS_EXACT_MATHEMATICAL_AUDIT",
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "collision_obstruction": loss_of_last_mantissa_bit(),
              "bias_correction": bias_absorption(),
              "relative_minimax": midpoint_counterexample(),
              "resource_claims": "No coefficients, complete circuit, gate schedule, or output receipts accompanied the claimed660-Toffoli/41–44-qubit architecture. They are not verified by this audit. Current pinned source uses36qubits."}
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
