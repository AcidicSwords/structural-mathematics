#!/usr/bin/env python3
"""Independent boundary and finite-oracle review of the pair-gauge checker.

This reproduces the review already performed during development. Exact small
cases and rational-point checks audit acceptance; a separate dense-angle check
audits the floating optimizer. Neither is the continuum proof. That proof is
the exact endpoint/vertex certificate, whose source is pinned below.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import time

import numpy as np

import certify_pair_gauge as certificate
import optimize_copy_gauge as optimizer


HERE = Path(__file__).resolve().parent
REVIEWED_SOURCES = {
    "certify_pair_gauge.py": "2764166092be2b6fc984101c41bfe03bf6b10e1693c18d0123c8a0b8b61c5f08",
    "optimize_copy_gauge.py": "ec853abf83cbeb1bb8a33443a3bfd50327158f2f81d8e3ca6b07068e01dc09ee",
}


def run(output: Path) -> dict:
    start = time.perf_counter()
    original_sources = {name: (HERE / name).read_bytes() for name in REVIEWED_SOURCES}
    source_hashes = {name: hashlib.sha256(raw).hexdigest()
                     for name, raw in original_sources.items()}
    if source_hashes != REVIEWED_SOURCES:
        raise ValueError("Reviewed source changed: repeat the mathematical review before updating this audit")
    certificate_path = HERE / "evidence/exact_pair_certificate.json"
    certificate_raw = certificate_path.read_bytes()
    saved_certificate = json.loads(certificate_raw)
    if saved_certificate["status"] != "PASS":
        raise ValueError("The retained continuum certificate did not pass")
    if saved_certificate["script_sha256"] != source_hashes["certify_pair_gauge.py"]:
        raise ValueError("Retained continuum certificate uses a different checker")
    if saved_certificate["source_loader_sha256"] != source_hashes["optimize_copy_gauge.py"]:
        raise ValueError("Retained continuum certificate uses a different source loader")

    # Exact cases include empty/zero rows, coincident sign events, both event
    # kinds, a strict descent, and exact equality at a nontrivial angle.
    pair_cases = [
        ([0, 0], [0, 0], 0, True),
        ([1, 0], [0, 1], 0, True),
        ([1, 1], [1, -1], 0, False),
        ([1, 1], [1, -1], 4, True),
        ([1, 1], [1, -1], 3, False),
        ([0, 2], [0, -3], 0, True),
        ([1, 0, 1], [1, 0, -1], 4, True),
    ]
    for x, y, allowance, expected in pair_cases:
        actual, _ = certificate.exact_pair(x, y, allowance)
        if actual != expected:
            raise AssertionError((x, y, allowance, actual, expected))
    interval_cases = [
        (1, -2, 0, Fraction(0), Fraction(2), False),
        (1, -2, 1, Fraction(0), Fraction(2), True),
        (-1, 0, 1, Fraction(0), Fraction(1), True),
        (-1, 0, 1, Fraction(0), None, False),
        (0, -1, 1, Fraction(0), None, False),
        (0, 1, 0, Fraction(0), None, True),
        (1, 2, 0, Fraction(0), None, True),
        (1, -3, 2, Fraction(0), Fraction(1), True),
        (1, -3, 2, Fraction(1), Fraction(2), False),
        (4, -4, 1, Fraction(0), None, True),
        (4, -4, 0, Fraction(0), None, False),
    ]
    for a, b, c, left, right, expected in interval_cases:
        actual = certificate.interval_nonnegative(a, b, c, left, right)
        if actual != expected:
            raise AssertionError((a, b, c, left, right, actual, expected))

    # An independent exact rational-point sweep checks that no accepted small
    # certificate has a violated point. Rejection may occur between sampled
    # points, so lack of a sampled violation is not treated as acceptance.
    t_values = sorted({Fraction(i, j) for i in range(25) for j in range(1, 13)})
    pairs = accepted = refused = 0
    for data in itertools.product(range(-2, 3), repeat=4):
        x, y = list(data[:2]), list(data[2:])
        baseline = sum(map(abs, x)) ** 2 + sum(map(abs, y)) ** 2
        values = [
            (sum(abs(Fraction(xx) + t * yy) for xx, yy in zip(x, y)) ** 2
             + sum(abs(Fraction(yy) - t * xx) for xx, yy in zip(x, y)) ** 2) / (1 + t * t)
            for t in t_values
        ]
        sampled_gain = Fraction(baseline) - min(values)
        for allowance in (0, 1, 4):
            ok, _ = certificate.exact_pair(x, y, allowance)
            if ok:
                accepted += 1
                if sampled_gain > allowance:
                    raise AssertionError((x, y, allowance, sampled_gain))
            else:
                refused += 1
            pairs += 1

    rng = np.random.default_rng(950235)
    grid = np.linspace(0, math.pi / 2, 8193)
    cosine, sine = np.cos(grid), np.sin(grid)
    max_difference = 0.0
    for i in range(128):
        n = 1 + i % 11
        x = rng.integers(-5, 6, n).astype(float)
        y = rng.integers(-5, 6, n).astype(float)
        if i % 3 == 0:
            x *= 0.25
            y *= 0.125
        angle, cost = optimizer.pair_minimum(x, y)
        if not 0 <= angle <= math.pi / 2:
            raise AssertionError((angle, cost))
        direct = float(
            np.sum(np.abs(math.cos(angle) * x + math.sin(angle) * y)) ** 2
            + np.sum(np.abs(-math.sin(angle) * x + math.cos(angle) * y)) ** 2
        )
        if abs(cost - direct) > 1e-10 * max(1, cost):
            raise AssertionError(("incorrect returned objective", angle, cost, direct))
        sampled = (
            np.sum(np.abs(x[:, None] * cosine + y[:, None] * sine), axis=0) ** 2
            + np.sum(np.abs(-x[:, None] * sine + y[:, None] * cosine), axis=0) ** 2
        )
        sampled_minimum = float(min(sampled))
        if cost > sampled_minimum + 1e-10 * max(1, cost):
            raise AssertionError(("optimizer worse than independent grid", cost, sampled_minimum))
        max_difference = max(max_difference, sampled_minimum - cost)

    if any((HERE / name).read_bytes() != raw for name, raw in original_sources.items()):
        raise RuntimeError("Reviewed sources changed during the audit")
    if certificate_path.read_bytes() != certificate_raw:
        raise RuntimeError("Retained certificate changed during the audit")
    protected = {Path(__file__).resolve(), certificate_path.resolve()}
    protected.update((HERE / name).resolve() for name in original_sources)
    if output.resolve() in protected:
        raise ValueError("Audit output aliases a protected source")
    report = {
        "status": "PASS_INDEPENDENT_GAUGE_REVIEW",
        "audit_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_sha256": source_hashes,
        "retained_certificate_sha256": hashlib.sha256(certificate_raw).hexdigest(),
        "retained_coefficient_source_sha256": saved_certificate["source_sha256"],
        "explicit_exact_accept_reject_cases": len(pair_cases) + len(interval_cases),
        "exact_small_pair_allowance_cases": pairs,
        "exact_small_cases_accepted": accepted,
        "exact_small_cases_refused": refused,
        "rational_angles_per_case": len(t_values),
        "independent_dense_angle_cases": 128,
        "grid_angles": len(grid),
        "maximum_grid_cost_minus_optimizer_cost": max_difference,
        "representative_refusals": [
            "Pair x=(1,1), y=(1,-1) has gain4 at pi/4: allowance0 and allowance3 refuse; allowance4 passes.",
            "Quadratic t^2-2t on [0,2] has nonnegative endpoints but negative interior: refuse.",
            "Quadratic1-t^2 passes on [0,1] but refuses on [0,infinity).",
        ],
        "mathematical_review": [
            "Signed column swap makes the objective pi/2-periodic; t>=0 covers a full period including infinity.",
            "Exact sign intervals include zero entries and all coincident sign events.",
            "Finite endpoints and any interior convex vertex exhaust quadratic minima; the half-infinite case includes asymptotic sign checks.",
            "The dyadic allowance bounds the pair objective; division by4 gives the stated Lambda bound.",
        ],
        "conclusion": "No implementation or scope error found. This review supports the single-pair dyadic certificate only, not a global optimum or a leaderboard result.",
        "scope": "The retained exact continuum certificate is not re-executed here. Finite audit cases and floating grids independently check its implementation; grids are not used as a continuum proof.",
        "numpy_version": np.__version__,
        "elapsed_seconds": time.perf_counter() - start,
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=HERE / "evidence/independent_audit.json")
    args = parser.parse_args()
    result = run(args.output)
    print(json.dumps(result, indent=2))
