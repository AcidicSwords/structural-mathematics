#!/usr/bin/env python3
"""Exact global normalization floor for the actual DFTHC coefficient source.

For any real rectangular A, not just a fixed number of columns,

    sum_c ||A[:,c]||_1**2 >= sum_ij |(A A^T)[i,j]|.

This is the finite triangle inequality. Equality holds exactly when each row
pair's columnwise products have no sign cancellation. The code evaluates the
source and this bound with integers, interpreting binary64 entries as their
exact serialized dyadic values. It does not fit a new chemistry model or run
the host's verifier. The source's one-body part is outside this objective.

Copyright 2026 Structural Mathematics contributors. Apache-2.0.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import time

import numpy as np

HERE = Path(__file__).resolve().parent
COMPETITION = HERE.parents[1]
SOURCE = COMPETITION / "structure_transport/reference_inputs/chemistry_source.zip"
SOURCE_LOADER = COMPETITION / "gemini_translation/gauge/optimize_copy_gauge.py"
SOURCE_NPZ_SHA256 = "33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec"


def ratio(q: Fraction) -> dict:
    return {"numerator": str(q.numerator), "denominator": str(q.denominator),
            "approximate": float(q)}


def dyadic_matrix(a: np.ndarray) -> tuple[list[list[int]], int]:
    if a.dtype != np.dtype("float64") or a.ndim != 2 or not np.isfinite(a).all():
        raise ValueError("Expected a finite real binary64 matrix")
    fracs = [[float(x).as_integer_ratio() for x in row] for row in a]
    denominator = max((d for row in fracs for _, d in row), default=1)
    return [[n * (denominator // d) for n, d in row] for row in fracs], denominator


def integer_bound(a: list[list[int]], denominator: int = 1) -> dict:
    """Exact proof quantities; the caller supplies an integer matrix / scale."""
    if denominator <= 0 or not a or not a[0] or any(len(row) != len(a[0]) for row in a):
        raise ValueError("Require a nonempty rectangular matrix and positive scale")
    if any(type(x) is not int for row in a for x in row):
        raise ValueError("Require exact Python integer coordinates")
    n, cols = len(a), len(a[0])
    column_cost = sum(sum(abs(a[i][c]) for i in range(n)) ** 2 for c in range(cols))
    gram_l1 = 0
    cancellation = 0
    conflicts = 0
    largest = []
    for i in range(n):
        for j in range(i, n):
            products = [a[i][c] * a[j][c] for c in range(cols)]
            positive = sum(x for x in products if x > 0)
            negative = -sum(x for x in products if x < 0)
            gram_l1 += (1 if i == j else 2) * abs(positive - negative)
            if i != j:
                lost = min(positive, negative)
                cancellation += lost
                if lost:
                    conflicts += 1
                    largest.append((lost, i, j))
    # Independent expansions of the objective and its exact cancellation gap.
    if column_cost - gram_l1 != 4 * cancellation:
        raise AssertionError("Column expansion disagrees with row-pair identity")
    scale = denominator ** 2
    return {
        "rows": n, "columns": cols,
        "normalization": Fraction(column_cost, 4 * scale),
        "global_floor": Fraction(gram_l1, 4 * scale),
        "maximum_possible_reduction": Fraction(cancellation, scale),
        "row_pairs_with_cancellation": conflicts,
        "attains_global_floor_exactly": cancellation == 0,
        "largest_cancellation_pairs": [
            {"row_i": i, "row_j": j, "mass": ratio(Fraction(lost, scale))}
            for lost, i, j in sorted(largest, reverse=True)[:8]],
    }


def independent_fraction_check(a: np.ndarray, exact: dict) -> dict:
    """Independent full Fraction route on the real data, without integer_bound."""
    f = [[Fraction(float(x)) for x in row] for row in a]
    n, c = a.shape
    # A subset of columns and rows still uses actual coefficients. This audits
    # the arithmetic implementation; the whole-matrix integer result is exact.
    rsel = list(range(0, n, 7)) + [n - 1]
    csel = list(range(0, c, 3)) + [c - 1]
    small = [[f[i][j] for j in csel] for i in rsel]
    cost = sum(sum(abs(row[j]) for row in small) ** 2 for j in range(len(csel))) / 4
    floor = sum(abs(sum(x * y for x, y in zip(row, other)))
                for row in small for other in small) / 4
    ints, denominator = dyadic_matrix(a[np.ix_(rsel, csel)])
    checked = integer_bound(ints, denominator)
    if checked["normalization"] != cost or checked["global_floor"] != floor:
        raise AssertionError("Fraction and scaled integer routes differ")
    if exact["maximum_possible_reduction"] < 0:
        raise AssertionError("Negative gap")
    return {"rows": len(rsel), "columns": len(csel), "status": "PASS"}


def adversarial_checks(a: np.ndarray) -> list[str]:
    results = []
    # Signed/permuted columns are the same real factorization covariance.
    raw, den = dyadic_matrix(a)
    original = integer_bound(raw, den)
    swapped = [[(-x if j % 2 else x) for j, x in enumerate(reversed(row))] for row in raw]
    shifted = integer_bound(swapped, den)
    for field in ("normalization", "global_floor", "maximum_possible_reduction"):
        if original[field] != shifted[field]:
            raise AssertionError("Signed permutation changed an invariant")
    results.append("actual_source_signed_column_permutation")
    # Exact rational orthogonal rotation, not a floating approximate identity.
    rotated = []
    for row in raw:
        rotated.append([3 * row[0] + 4 * row[1], -4 * row[0] + 3 * row[1]]
                       + [5 * x for x in row[2:]])
    rebased = integer_bound(rotated, 5 * den)
    if original["global_floor"] != rebased["global_floor"]:
        raise AssertionError("Exact orthogonal rotation changed the floor")
    results.append("actual_source_exact_rational_orthogonal_rotation")
    # Splitting each column into two equal halves scaled by sqrt(2) is not
    # dyadic; instead a rational 3/5,4/5 isometry changes the column count.
    expanded = [[v for x in row for v in (3 * x, 4 * x)] for row in raw]
    wider = integer_bound(expanded, 5 * den)
    for field in ("normalization", "global_floor", "maximum_possible_reduction"):
        if original[field] != wider[field]:
            raise AssertionError("Column expansion changed an invariant")
    results.append("actual_source_exact_isometric_column_expansion")
    for bad in (a.astype("float32"), a.astype("complex128"), a.astype("int64"),
                np.array([[float("nan")]], dtype="float64")):
        try:
            dyadic_matrix(bad)
        except ValueError:
            results.append("refused_" + str(bad.dtype) + ("_nonfinite" if not np.isfinite(bad).all() else ""))
        else:
            raise AssertionError("Invalid coefficient carrier admitted")
    return results


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--output", type=Path, default=HERE / "covariance_floor.json")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("pinned_coefficient_loader", SOURCE_LOADER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    arrays, raw = module.load_source(args.source)
    if hashlib.sha256(raw).hexdigest() != SOURCE_NPZ_SHA256:
        raise ValueError("Wrong chemistry source")
    if arrays["W"].shape != (9, 127, 46) or arrays["H2_I"].shape != (9, 46):
        raise ValueError("Unexpected pinned coefficient interface")
    # Check each serialized dtype before concatenation can cast it.
    for key in ("W", "H2_I"):
        if arrays[key].dtype != np.dtype("float64"):
            raise ValueError("Coefficient source must be real binary64")
    a = np.concatenate([arrays["W"], arrays["H2_I"][:, None, :]], axis=1)
    started = time.perf_counter()
    blocks, audits = [], []
    total_cost = total_floor = Fraction(0)
    for r, block in enumerate(a):
        ints, scale = dyadic_matrix(block)
        exact = integer_bound(ints, scale)
        audits.append(independent_fraction_check(block, exact))
        total_cost += exact["normalization"]
        total_floor += exact["global_floor"]
        blocks.append({"group": r, **{k: ratio(v) if isinstance(v, Fraction) else v
                                       for k, v in exact.items()}})
    gap = total_cost - total_floor
    report = {
        "status": "PASS_EXACT_GLOBAL_COVARIANCE_FLOOR",
        "source_npz_sha256": SOURCE_NPZ_SHA256,
        "source_archive_sha256": hashlib.sha256(args.source.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_loader_sha256": hashlib.sha256(SOURCE_LOADER.read_bytes()).hexdigest(),
        "numpy_version": np.__version__,
        "normalization": ratio(total_cost), "global_floor": ratio(total_floor),
        "maximum_possible_reduction": ratio(gap),
        "maximum_fractional_reduction": ratio(gap / total_cost),
        "groups_attaining_global_floor_exactly": [b["group"] for b in blocks if b["attains_global_floor_exactly"]],
        "blocks": blocks, "independent_fraction_audits": audits,
        "adversarial_checks": adversarial_checks(a[0]),
        "elapsed_seconds": time.perf_counter() - started,
        "scope": "Every real factorization with the same per-group covariance, with any finite number of columns. A refit changing that covariance is outside this bound. One-body normalization, priced gates, host acceptance and leaderboard score are not measured here.",
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: report[k] for k in ("status", "normalization", "global_floor", "maximum_possible_reduction", "maximum_fractional_reduction", "groups_attaining_global_floor_exactly", "elapsed_seconds")}, indent=2))


if __name__ == "__main__":
    main()
