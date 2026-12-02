"""Recover the fixed modulus of the final native 900-qubit bilinear conversion from its joint D,V ANF."""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np

from native_evaluator import OrganizerField
from native_numerator import P30
from trace_native_locator import pack_words


def polynomial_remainder(field, left, right):
    left = np.trim_zeros(left, "b").copy()
    right = np.trim_zeros(right, "b")
    while len(left) >= len(right):
        left[-len(right):] ^= field.mul(field.div(left[-1], right[-1]), right)
        left = np.trim_zeros(left, "b")
    return left


def gcd(field, left, right):
    while len(right):
        left, right = right, polynomial_remainder(field, left, right)
    return field.div(left, left[-1])


def field_basis(field, rows):
    basis = {}
    for row in rows:
        value = row.copy()
        for j in sorted(basis):
            if value[j]:
                value ^= field.mul(value[j], basis[j])
        nonzero = np.flatnonzero(value)
        if len(nonzero):
            j = int(nonzero[0])
            basis[j] = field.div(value, value[j])
    return list(basis.values())


def audit(data):
    field = OrganizerField()
    linear, quadratic, pairs = (data[k] for k in ("linear", "quadratic", "pairs"))
    if linear.shape != (900, 70) or np.any(quadratic[:, :35]):
        raise ValueError("Expected an affine D and a quadratic V in organizer-field coordinates")
    degrees = Counter(pairs.ravel().tolist())
    left = sorted(k for k in degrees if degrees[k] == 411)
    right = sorted(k for k in degrees if degrees[k] == 427)
    if len(left) != 427 or len(right) != 411 or len(pairs) != len(left) * len(right):
        raise ValueError("Unexpected native bilinear support")
    li, ri = {q: i for i, q in enumerate(left)}, {q: i for i, q in enumerate(right)}
    values = np.zeros((len(left), len(right), 35), dtype=np.uint16)
    for pair, coefficient in zip(pairs, quadratic[:, 35:]):
        a, b = map(int, pair)
        i, j = (li[a], ri[b]) if a in li else (li[b], ri[a])
        values[i, j] = coefficient
    d = [pack_words(row) for row in linear[left, :35]]
    for j in range(420):
        pivot = next(i for i in range(j, len(d)) if (d[i] >> j) & 1)
        d[j], d[pivot] = d[pivot], d[j]
        values[[j, pivot]] = values[[pivot, j]]
        for i in range(len(d)):
            if i != j and (d[i] >> j) & 1:
                d[i] ^= d[j]
                values[i] ^= values[j]
    if any(d[420:]) or np.any(values[420:]):
        raise ValueError("The bilinear map does not factor through the native locator")
    calibrated = values[:420].reshape(35, 12, len(right), 35)
    operators = calibrated[:, 0]
    for bit in range(1, 12):
        if not np.array_equal(calibrated[:, bit], field.mul(operators, 1 << bit)):
            raise ValueError("The operator is not linear over the organizer field in its locator argument")
    common = None
    for k in range(34):
        diff = np.pad(operators[k+1], ((0, 0), (0, 1))) ^ np.pad(operators[k], ((0, 0), (1, 0)))
        basis = field_basis(field, diff)
        if len(basis) != 2 * (k & 1):
            raise ValueError(f"Unexpected adjacent shift defect at coefficient {k}")
        if basis:
            divisor = gcd(field, np.trim_zeros(basis[0], "b"), np.trim_zeros(basis[1], "b"))
            if common is None:
                common = divisor
            elif not np.array_equal(common, divisor):
                raise ValueError("The odd shift defects do not share a common modulus")
    if not np.array_equal(common, P30):
        raise ValueError("Recovered modulus differs from the native Bézout witness")
    return dict(left_wires=len(left), right_wires=len(right), bilinear_pairs=len(pairs),
                redundant_locator_directions=7, calibrated_scalar_entries=11*operators.size,
                zero_adjacent_defects=17, rank_two_adjacent_defects=17, P30=common.tolist())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("joint_quadratic_map", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    with np.load(args.joint_quadratic_map, allow_pickle=False) as source:
        result = json.dumps(audit(source), indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(result, encoding="utf-8", newline="\n")
    print(result, end="")
