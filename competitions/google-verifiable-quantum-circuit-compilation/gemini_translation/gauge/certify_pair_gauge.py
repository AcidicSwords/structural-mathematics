#!/usr/bin/env python3
"""Exact dyadic certificate for every two-column gauge of the actual source.

For a fixed pair x,y let t=tan(theta)>=0. The objective is
 ((sum|x+t*y|)^2 + (sum|y-t*x|)^2)/(1+t^2).
On every sign interval its numerator is quadratic with integer coefficients
after common dyadic scaling. Endpoint and vertex inequalities certify the
whole continuum, without an angle grid, floating eigenvalues or a solver.

The result bounds a SINGLE pair rotation from the pinned input. It is not a
global optimality certificate for all orthogonal matrices or a sequence of
rotations through intermediate factorizations.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

from optimize_copy_gauge import HERE, TRANSPORT, load_source


def sign(x: int) -> int:
    return (x > 0) - (x < 0)


def interval_nonnegative(a: int, b: int, c: int,
                         left: Fraction, right: Fraction | None) -> bool:
    """Exact nonnegativity of a*t^2+b*t+c on a closed finite/half-infinite interval."""
    def at(t: Fraction) -> int:
        p, q = t.numerator, t.denominator
        return a * p * p + b * p * q + c * q * q

    if at(left) < 0:
        return False
    if right is not None:
        if at(right) < 0:
            return False
    elif a < 0 or (a == 0 and b < 0):
        return False
    if a > 0:
        # A convex quadratic's only possible interior minimum is -b/(2a).
        numerator, denominator = -b, 2 * a
        after_left = numerator * left.denominator > left.numerator * denominator
        before_right = right is None or numerator * right.denominator < right.numerator * denominator
        if after_left and before_right and 4 * a * c < b * b:
            return False
    return True


def exact_pair(x: list[int], y: list[int], allowance: int) -> tuple[bool, int]:
    """Check F(theta)>=F(0)-allowance in the common integer scale."""
    sx = [sign(a) if a else sign(b) for a, b in zip(x, y)]
    sy = [sign(b) if b else -sign(a) for a, b in zip(x, y)]
    aa = sum(s * a for s, a in zip(sx, x))
    bb = sum(s * b for s, b in zip(sx, y))
    cc = sum(s * b for s, b in zip(sy, y))
    dd = -sum(s * a for s, a in zip(sy, x))
    baseline = sum(map(abs, x)) ** 2 + sum(map(abs, y)) ** 2
    events: dict[Fraction, list[tuple[int, bool]]] = {}
    for k, (a, b) in enumerate(zip(x, y)):
        if a * b < 0:
            events.setdefault(Fraction(-a, b), []).append((k, True))
        elif a * b > 0:
            events.setdefault(Fraction(b, a), []).append((k, False))
    left = Fraction(0)
    checked = 0
    for right in [*sorted(events), None]:
        qa = bb * bb + dd * dd - baseline + allowance
        qb = 2 * (aa * bb + cc * dd)
        qc = aa * aa + cc * cc - baseline + allowance
        checked += 1
        if not interval_nonnegative(qa, qb, qc, left, right):
            return False, checked
        if right is None:
            break
        for k, first in events[right]:
            if first:
                aa -= 2 * sx[k] * x[k]
                bb -= 2 * sx[k] * y[k]
                sx[k] = -sx[k]
            else:
                cc -= 2 * sy[k] * y[k]
                dd += 2 * sy[k] * x[k]
                sy[k] = -sy[k]
        left = right
    return True, checked


def as_dyadic_integers(a: np.ndarray, min_exponent: int = 0) -> tuple[list[list[int]], int]:
    ratios = [[float(v).as_integer_ratio() for v in row] for row in a]
    exponent = max(min_exponent, max(d.bit_length() - 1 for row in ratios for _, d in row))
    return [[n << (exponent - d.bit_length() + 1) for n, d in row] for row in ratios], exponent


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=TRANSPORT / "reference_inputs/chemistry_source.zip")
    parser.add_argument("--bound-bits", type=int, default=38,
                        help="Certify pair objective gain <=2^-bits; Lambda gain <=2^-(bits+2).")
    parser.add_argument("--output", type=Path, default=HERE / "evidence/exact_pair_certificate.json")
    args = parser.parse_args()
    if args.bound_bits < 0:
        parser.error("bound-bits must be nonnegative")
    arrays, raw = load_source(args.source)
    coefficients = np.concatenate([arrays["W"], arrays["H2_I"][:, None, :]], axis=1)
    start = time.perf_counter()
    total = intervals = 0
    failures = []
    groups = []
    for r, a in enumerate(coefficients):
        integers, exponent = as_dyadic_integers(a.T, (args.bound_bits + 1) // 2)
        allowance = 1 << (2 * exponent - args.bound_bits)
        count = 0
        for i in range(len(integers)):
            for j in range(i + 1, len(integers)):
                ok, tested = exact_pair(integers[i], integers[j], allowance)
                total += 1
                intervals += tested
                count += int(ok)
                if not ok:
                    failures.append([r, i, j])
        groups.append({"group": r, "dyadic_exponent": exponent, "certified_pairs": count})
        print(json.dumps(groups[-1]), flush=True)
    result = {
        "status": "PASS" if not failures else "BOUND_NOT_CERTIFIED",
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_loader_sha256": hashlib.sha256((HERE / "optimize_copy_gauge.py").read_bytes()).hexdigest(),
        "pairs": total, "sign_intervals": intervals, "groups": groups, "failures": failures,
        "maximum_single_rotation_lambda_gain": {"numerator": 1, "denominator": 1 << (args.bound_bits + 2)},
        "arithmetic": "exact Python integers and rational breakpoints of the serialized binary64 coefficients",
        "continuum_scope": "Every real two-column rotation, independently for each of 9 groups at the pinned source.",
        "excluded_scope": "Global or sequential orthogonal gauge optimum; refits; angle edits; leaderboard score.",
        "elapsed_seconds": time.perf_counter() - start,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
