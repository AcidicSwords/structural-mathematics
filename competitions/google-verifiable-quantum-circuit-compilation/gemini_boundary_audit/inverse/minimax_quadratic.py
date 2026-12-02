"""Exact certificate for a Chebyshev-folded quadratic inverse square root.

Despite the filename, no minimax optimality is asserted. The construction
projects the degree-four Taylor polynomial onto the first three shifted
Chebyshev coordinates and bounds everything discarded. All admission tests
use Fraction arithmetic; floating-point numbers are display aids only.

This proves an ideal real-arithmetic approximation and disproves a claimed
universal 10-bit degree-two divisor threshold. It does not emit a reversible
circuit, price a coefficient multiplier, or bound simultaneous live wires.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from math import comb, sqrt
from pathlib import Path


F = Fraction
EPSILON = F(1, 1 << 24)


def interval_bound(k: int) -> Fraction:
    """Safe bound for u=R/(2*scale*r^2), r >= 2^(k-1)."""
    if not 1 <= k <= 11:
        raise ValueError("The 22-bit floor-root representation needs 1 <= k <= 11")
    rmin = 1 << (k - 1)
    return F(1, rmin) + F(1, 2 * rmin * rmin)


def coefficients(k: int) -> tuple[Fraction, Fraction, Fraction]:
    h = interval_bound(k)
    return (
        1 - F(5, 64) * h**3 + F(245, 1024) * h**4,
        -1 + F(45, 32) * h**2 - F(245, 64) * h**3,
        F(3, 2) - F(15, 4) * h + F(245, 32) * h**2,
    )


def projected_coefficients(k: int) -> tuple[Fraction, Fraction, Fraction]:
    """Independent combinatorial derivation of the same coefficients.

    For t=2u/h-1, u^n = h^n/4^n * [C(2n,n) +
    2 sum_{j=1}^n C(2n,n-j) T_j(t)]. Retain j=0,1,2.
    """
    h = interval_bound(k)
    cheb = [F(0), F(0), F(0)]
    for n in range(5):
        taylor = F((-1)**n * comb(2*n, n), 1 << n)
        for j in range(min(n, 2) + 1):
            cheb[j] += taylor * h**n * F((1 if j == 0 else 2) * comb(2*n, n-j), 4**n)
    c0, c1, c2 = cheb
    return c0 - c1 + c2, (2*c1 - 8*c2)/h, 8*c2/h**2


def absolute_error_bound(k: int) -> Fraction:
    h = interval_bound(k)
    degree_three = -F(5, 64)*h**3 + F(35, 128)*h**4
    degree_four = F(35, 1024)*h**4
    taylor_tail = F(63, 8)*h**5
    return abs(degree_three) + abs(degree_four) + taylor_tail


def evaluate(u: Fraction, coeffs: tuple[Fraction, Fraction, Fraction]) -> Fraction:
    a, b, c = coeffs
    return a + u*(b + c*u)


def exact_acceptance(x: int, phase: Fraction) -> bool:
    """No square root: |phase*sqrt(x)-1| <= 2^-24 for phase >= 0."""
    return phase >= 0 and (1-EPSILON)**2 <= x*phase**2 <= (1+EPSILON)**2


def ideal_phase(x: int, k: int, coeffs: tuple[Fraction, Fraction, Fraction]) -> Fraction:
    from math import isqrt
    if not 1 <= x <= 3_133_452:
        raise ValueError("Outside the competition's specified input domain")
    n, shift = x, 0
    while n < 1 << 20:
        n <<= 2
        shift += 1
    scale = 1 << (22 - 2*k)
    r = isqrt(n // scale)
    remainder = n - scale*r*r
    u = F(remainder, 2*scale*r*r)
    return F(1 << shift, 1 << (11-k)) * evaluate(u, coeffs) / r


def as_exact(x: Fraction) -> dict[str, int]:
    return {"numerator": x.numerator, "denominator": x.denominator}


def certify() -> dict:
    rows = []
    for k in (7, 8, 9, 10, 11):
        h = interval_bound(k)
        coeffs = coefficients(k)
        assert coeffs == projected_coefficients(k)
        assert 0 < 2*h < 1
        error = absolute_error_bound(k)
        relative_squared_bound = error**2 * (1+2*h)
        rows.append({
            "k": k,
            "h": as_exact(h),
            "coefficients_A_B_C": [as_exact(c) for c in coeffs],
            "absolute_error_bound": as_exact(error),
            "squared_relative_error_bound": as_exact(relative_squared_bound),
            "uniform_ideal_approximation_certified": relative_squared_bound <= EPSILON**2,
            "display_upper_bound_in_tolerance_units": float(error)*sqrt(1+2*float(h))/float(EPSILON),
        })
    # These are actual allowed normalized integers, not unattained endpoints.
    breakers = []
    for k in (8, 9):
        r = 1 << (k-1)
        x = (r+1)**2 * (1 << (22-2*k)) - 1
        original = ideal_phase(x, k, (F(1), F(-1), F(3, 2)))
        repaired = ideal_phase(x, k, coefficients(k))
        original_ok, repaired_ok = exact_acceptance(x, original), exact_acceptance(x, repaired)
        assert not original_ok and repaired_ok
        breakers.append({"k": k, "x": x,
                         "original_taylor_accepts": original_ok,
                         "folded_quadratic_accepts": repaired_ok,
                         "original_squared_relative_value": as_exact(x*original**2),
                         "folded_squared_relative_value": as_exact(x*repaired**2)})
    assert all(row["uniform_ideal_approximation_certified"] for row in rows if row["k"] >= 8)
    centered = []
    for k in (8, 9, 10):
        rmin = 1 << (k-1)
        g = F(4*rmin+3, 2*(2*rmin+1)**2)
        bound_squared = F(25, 4)*g**6*(1+2*g)/(1-2*g)**7
        accepted = bound_squared <= EPSILON**2
        assert accepted == (k >= 9)
        centered.append({"k": k, "signed_residual_bound": as_exact(g),
                         "squared_relative_error_bound": as_exact(bound_squared),
                         "uniform_ideal_approximation_certified": accepted,
                         "display_upper_bound_in_tolerance_units": sqrt(float(bound_squared))/float(EPSILON)})
    return {
        "claim": "A degree-two polynomial suffices for the 8-bit floor-root divisor in ideal arithmetic",
        "status": "exact rational bound for all real u in the specified intervals; not a compiled circuit",
        "method": "degree-four Taylor polynomial projected to Chebyshev degrees zero through two",
        "novelty": "classical approximation construction, applied here to repair the report's threshold claim",
        "threshold_scope": "k=7 failure of this bound is not an impossibility proof",
        "epsilon": as_exact(EPSILON), "uniform_certificates": rows,
        "legal_input_breakers_to_unshifted_taylor": breakers,
        "centered_root_original_taylor_certificates": centered,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = certify()
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"],
                      "bounds": [{"k": r["k"],
                                  "pass": r["uniform_ideal_approximation_certified"],
                                  "relative_error_tolerance_units": r["display_upper_bound_in_tolerance_units"]}
                                 for r in report["uniform_certificates"]],
                      "breakers": [{"k": b["k"], "x": b["x"]}
                                   for b in report["legal_input_breakers_to_unshifted_taylor"]]}, indent=2))


if __name__ == "__main__":
    main()
