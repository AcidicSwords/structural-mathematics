"""Bound the attainable DFTHC Frobenius error as a function of total factor rank."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import eigh, solve_triangular


def inputs(data, submission):
    sys.path[:0] = [str(data / "kickmix"), str(data / "verifiers")]
    from dfthcsos.verify import load_inputs
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors

    model = load_inputs(submission)
    with np.load(submission, allow_pickle=False) as values:
        words = values["angle_words"]
        if not np.array_equal(np.unique(words), np.arange(128)):
            raise ValueError("Expected the published seven-bit angle table")
        vectors = reconstruct_u_vectors(words / 64, values["tree_edges"])
    orbitals = model.num_orbitals
    row, col = np.tril_indices(orbitals)
    weight = np.where(row == col, 1.0, np.sqrt(2.0))
    vectors /= np.linalg.norm(vectors, axis=1, keepdims=True)
    factors = vectors[orbitals:]
    projectors = (factors[:, row] * factors[:, col]) * weight
    target = model.ref["tei"][row[:, None], col[:, None], row, col] * np.outer(weight, weight)
    shift = model.S[row, col] * weight
    identity = (row == col).astype(float)
    target += (np.outer(shift, identity) + np.outer(identity, shift)) / 2
    return model, target, projectors


def threshold(spectrum, outside_squared=0.0):
    # The minimizer keeps the largest positive eigenvalues; the remaining
    # positive eigenvalues and every negative eigenvalue enter the error.
    positive = np.maximum(spectrum[::-1], 0.0)
    negative_squared = np.sum(np.minimum(spectrum, 0.0) ** 2)
    tail_squared = np.r_[np.cumsum(positive[::-1] ** 2)[::-1], 0.0]
    errors = np.sqrt(negative_squared + outside_squared + tail_squared)
    feasible = np.flatnonzero(errors <= 0.020)
    rank = int(feasible[0]) if len(feasible) else None
    return {"first_rank_at_or_below_20_mHa": rank,
            "previous_rank_error": float(errors[rank - 1]) if rank else None,
            "first_rank_error": float(errors[rank]) if rank is not None else None,
            "rank_288_error": float(errors[288])}


def aligned_bank_bounds(model, projected, triangles, outside_squared):
    """Distance to the full surviving projector span after deleting an address bank."""
    groups, atoms, _ = model.w.shape
    width = 16
    # For Pᵀ = QR, the columns of Q R⁻ᵀ are dual to the original projector rows.
    # The duals of deleted rows span the orthogonal complement of the retained rows in Q.
    duals = solve_triangular(triangles.T, np.eye(len(triangles)), lower=True)
    per_group = []
    for group in range(groups):
        start = model.num_orbitals + group * atoms
        end = start + atoms
        errors = {}
        for bank in range((start + width - 1) // width, end // width):
            first = bank * width - model.num_orbitals
            deleted, _ = np.linalg.qr(duals[:, first:first + width], mode="reduced")
            moved = projected @ deleted
            # ||H||² - ||(I - DDᵀ) H (I - DDᵀ)||² for orthonormal D.
            lost = 2 * np.linalg.norm(moved) ** 2 - np.linalg.norm(deleted.T @ moved) ** 2
            errors[bank] = float(np.sqrt(outside_squared + lost))
        if errors:
            best = min(errors, key=errors.get)
            per_group.append({"group": group, "banks_checked": len(errors), "best_bank": best,
                              "minimum_span_error_after_one_removal": errors[best]})
    return {"bank_width": width, "groups": per_group,
            "total_banks_checked": sum(group["banks_checked"] for group in per_group),
            "minimum_over_checked_removals": min(group["minimum_span_error_after_one_removal"]
                                                 for group in per_group)}


def rank_report(data, submission, check_banks=False):
    model, target, projectors = inputs(data, submission)
    values, basis = eigh(target, driver="evd", check_finite=False)
    span, triangles = np.linalg.qr(projectors.T, mode="reduced")
    restricted = span.T @ target @ span
    # Measure the discarded part directly to avoid subtracting two large squared norms.
    outside = target - span @ restricted @ span.T
    outside_squared = np.linalg.norm(outside) ** 2
    report = {
        "input_sha256": hashlib.sha256(submission.read_bytes()).hexdigest(),
        "pair_space_dimension": len(target),
        "unrestricted_psd": threshold(values),
        "current_projector_span": threshold(eigh(restricted, eigvals_only=True), outside_squared),
        "eigensystem_orthogonality_residual": float(np.linalg.norm(basis.T @ basis - np.eye(len(basis)))),
        "eigensystem_reconstruction_residual": float(np.linalg.norm(target - (basis * values) @ basis.T)),
    }
    if check_banks:
        report["aligned_bank_removals"] = aligned_bank_bounds(model, restricted, triangles, outside_squared)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("submission", type=Path, help="Published dfthcsos/submission.npz")
    parser.add_argument("--check-aligned-banks", action="store_true",
                        help="Compute the exact best-span error after removing every in-group 16-address bank")
    args = parser.parse_args()
    print(json.dumps(rank_report(args.data.resolve(), args.submission.resolve(), args.check_aligned_banks), indent=2))
