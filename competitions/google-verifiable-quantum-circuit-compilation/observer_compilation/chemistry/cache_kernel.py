"""Solve the actual stationary-cache gauge / native-feature compatibility kernel.

There are 1285 parameters: each of five stationary readout changes may be any
of the 257-dimensional original boot feature space.  This includes all affine
recodings of address and existing cache predicates.  First-window constraints
reduce this to 33 parameters.  The whole-tree, all-window constraints are then
solved, allowing arbitrary values at every inactive angle word.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time

import numpy as np

from feature_boundary import XorSpace, global_space, packed, trace
from gray_gauge import GrayGauge, lower_gray, sha256


def kernel(columns):
    basis, dependencies = {}, []
    for j, value in enumerate(columns):
        label = 1 << j
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value, label
                break
            row, coefficient = basis[pivot]
            value ^= row
            label ^= coefficient
        if not value:
            dependencies.append(label)
    return basis, dependencies


def combination(label, columns):
    value = 0
    while label:
        bit = label & -label
        value ^= columns[bit.bit_length() - 1]
        label ^= bit
    return value


def unpack(value, n):
    return np.unpackbits(np.frombuffer(value.to_bytes((n + 7) // 8, "little"), dtype=np.uint8),
                         bitorder="little")[:n]


def columns_hash(columns, bits):
    digest = hashlib.sha256()
    width = (bits + 7) // 8
    for column in columns:
        digest.update(column.to_bytes(width, "little"))
    return digest.hexdigest()


def independent_row_rank(rows, columns):
    """Left-to-right row elimination, independent of discovery's column labels."""
    rows = list(rows)
    rank = 0
    for column in range(columns):
        match = next((row for row in range(rank, len(rows)) if (rows[row] >> column) & 1), None)
        if match is None:
            continue
        rows[rank], rows[match] = rows[match], rows[rank]
        for row in range(rank + 1, len(rows)):
            if (rows[row] >> column) & 1:
                rows[row] ^= rows[rank]
        rank += 1
    return rank


def audit(source: Path, actual_words: Path) -> dict:
    start = time.perf_counter()
    model = GrayGauge.from_npz(actual_words)
    n, m = model.words.shape
    if (n, m) != (1219, 75):
        raise ValueError("This audit is bound to the actual Flouro chemistry dimensions")
    inactive, _ = model.inactive()
    loaders = [trace(source / f"angle_k_{k}.kmb", model.words, k) for k in range(15)]
    boot = loaders[0]["features"]
    if len(boot) != len(XorSpace(boot).rows):
        raise ValueError("The boot feature parameterization must be independent")
    d = len(boot)
    # The 5 x 17 affine cache family is included, but the larger boot span is
    # necessary to test replacing a cached paid predicate by another such one.
    addresses = np.arange(n)
    affine = [packed(np.ones(n, dtype=np.uint8))]
    affine += [packed((addresses >> bit) & 1) for bit in range(11)]
    affine += [packed(model.readout[:, j]) for j in range(5)]
    affine_in_boot = []
    for feature in affine:
        residual, label = loaders[0]["space"].reduce(feature)
        if residual:
            raise ArithmeticError("An existing cache predicate is not boot-computable")
        affine_in_boot.append(label)
    active = [packed(~inactive[:, j]) for j in range(5)]
    projected = [XorSpace([value & active[j] for value in boot]) for j in range(5)]
    first_columns = []
    # Cross-check these five local response tensors against the separate signed
    # modular-word implementation. Pointwise GF2 linearity was checked in full
    # by check_gray_gauge.py; arbitrary address functions multiply these masks.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "leaderboard_run"))
    import projective_words
    grid = np.arange(128)
    read_bit = ((grid >> 6) ^ (grid >> 5)) & 1
    for j in range(5):
        delta = np.zeros_like(model.words)
        delta[:, j::5] = 1
        changed, negative, _ = model.apply(delta)
        reference, ref_negative = projective_words.plant(model.words, model.edges, model.readout ^ delta, read_bit)
        if not np.array_equal(changed, reference) or not np.array_equal(negative, ref_negative):
            raise ArithmeticError("The stationary response disagrees with the independent integer gauge")
        difference = lower_gray(changed[:, :5], 7) ^ model.base_gray[:, :5]
        response = [[packed((difference[:, q] >> bit) & 1) & active[q] for bit in range(6)]
                    for q in range(5)]
        for feature in boot:
            column = 0
            for q in range(5):
                for bit in range(6):
                    residual, _ = projected[q].reduce(feature & response[q][bit])
                    column |= residual << (n * (6 * q + bit))
            first_columns.append(column)
    first_basis, first_kernel = kernel(first_columns)
    if any(combination(label, first_columns) for label in first_kernel):
        raise ArithmeticError("A reported first-window kernel vector fails exact replay")
    first_pivots = sorted(first_basis)
    first_minor = [sum(((column >> pivot) & 1) << j for j, column in enumerate(first_columns))
                   for pivot in first_pivots]
    first_minor_rank = independent_row_rank(first_minor, len(first_columns))
    first_kernel_rank = independent_row_rank(first_kernel, len(first_columns))
    if first_minor_rank + first_kernel_rank != len(first_columns):
        raise ArithmeticError("The independent first-window rank/nullity witnesses are incomplete")
    affine_columns = []
    for j in range(5):
        affine_columns += [combination(label << (j * d), first_columns) for label in affine_in_boot]
    affine_basis, affine_kernel = kernel(affine_columns)
    # All 15 transition libraries jointly. Keep all active source words, but
    # relax every inactive output bit. The existing cache features remain free
    # even when a recoding might make recovering them cost paid gates: this is
    # a relaxation in the candidate's favour, not an executable circuit claim.
    masks = [[packed(~inactive[:, 5 * k + j]) for k in range(15)] for j in range(5)]
    spaces = [global_space(loaders, masks[j], n)[0] for j in range(5)]
    global_columns = []
    for label in first_kernel:
        delta = np.zeros_like(model.words)
        for j in range(5):
            truth = combination((label >> (j * d)) & ((1 << d) - 1), boot)
            delta[:, j::5] = unpack(truth, n)[:, None]
        changed, _, _ = model.apply(delta)
        difference = lower_gray(changed, 7) ^ model.base_gray
        column = 0
        for j in range(5):
            for bit in range(6):
                target = 0
                for k in range(15):
                    target |= (packed((difference[:, 5 * k + j] >> bit) & 1) & masks[j][k]) << (n * k)
                residual, _ = spaces[j].reduce(target)
                column |= residual << (n * 15 * (6 * j + bit))
        global_columns.append(column)
    global_basis, remaining = kernel(global_columns)
    remaining_parameters = [combination(label, first_kernel) for label in remaining]
    if any(combination(label, global_columns) for label in remaining):
        raise ArithmeticError("A final kernel vector fails exact replay")
    # Small independent row-rank calculation on a nonsingular minor. No use of
    # the discovery routine's transformation labels in this replay.
    pivots = sorted(global_basis)
    minor_rows = [sum(((column >> pivot) & 1) << j for j, column in enumerate(global_columns)) for pivot in pivots]
    independent_rank = independent_row_rank(minor_rows, len(global_columns))
    if independent_rank != len(global_basis):
        raise ArithmeticError("The independent witness-minor rank check failed")
    return {
        "status": "EXACT_STATIONARY_CACHE_GAUGE_COMPATIBILITY_KERNEL",
        "source_npz_sha256": sha256(source / "submission.npz"),
        "actual_recovered_npz_sha256": sha256(actual_words),
        "actual_recovered_words_sha256": hashlib.sha256(model.words.astype("<i8").tobytes()).hexdigest(),
        "source_circuit_sha256": [loader["source_sha256"] for loader in loaders],
        "parameter_family": "delta[:,5*k+j] is the same arbitrary function from the original boot feature span, independently for each j=0..4",
        "boot_feature_dimension": d, "parameters": 5 * d,
        "affine_cache_subfamily_parameters": len(affine_columns),
        "affine_cache_subfamily_first_window_rank": len(affine_basis),
        "affine_cache_subfamily_kernel_dimension": len(affine_kernel),
        "first_window_constraint_rank": len(first_basis),
        "first_window_kernel_dimension": len(first_kernel),
        "first_window_independent_minor_rank": first_minor_rank,
        "first_window_independent_kernel_rank": first_kernel_rank,
        "first_window_independent_minor_coordinate_rows": first_pivots,
        "first_window_operator_sha256": columns_hash(first_columns, n * 30),
        "first_window_kernel_hex": [hex(label) for label in first_kernel],
        "all_window_constraint_rank_on_remaining_kernel": len(global_basis),
        "remaining_kernel_dimension": len(remaining),
        "remaining_parameter_vectors_hex": [hex(label) for label in remaining_parameters],
        "all_window_operator_on_kernel_sha256": columns_hash(global_columns, n * 15 * 30),
        "independent_minor_rank": independent_rank,
        "independent_minor_coordinate_rows": pivots,
        "inactive_words_allowed_to_change_arbitrarily": int(inactive.sum()),
        "source_paid_toffoli_reduction_demonstrated": False,
        "conclusion_scope": "Node-sign gauge with a stationary five-function cache, unchanged native paid-predicate truth tables, arbitrary coordinated XOR output readouts across all15 windows, and arbitrary inactive angle outputs. Original cache predicates are supplied free as an additional relaxation. This is not an obstruction to new nonlinear predicates, nonstationary cache schedules, alternate trees or angle word widths.",
        "source_files": {name: sha256(Path(__file__).with_name(name)) for name in ("cache_kernel.py", "feature_boundary.py", "gray_gauge.py")},
        "seconds": time.perf_counter() - start,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--actual-words", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = audit(args.source, args.actual_words)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: value for key, value in result.items() if not key.endswith("_hex")}, indent=2))
