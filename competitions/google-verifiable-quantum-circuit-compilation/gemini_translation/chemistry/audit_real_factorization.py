"""Audit the proposed NNLS translation against the current FeMoCo artifact.

This script does not refit against missing raw integrals and does not report an
official score. It uses all of the current artifact's decoded Majorana vectors
and all 414 square factors, not a constructed SO(6) instance.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import time

import numpy as np

from covariance_certificate import SOURCE, SOURCE_SHA, certify, encode_dyadics, read_arrays


def decode_vectors(words: np.ndarray, edges: np.ndarray, bits: int, n: int) -> np.ndarray:
    if words.shape[1] != n - 1 or edges.shape != (n - 1, 2):
        raise ValueError("Unexpected angle/tree dimensions")
    if words.min() < 0 or words.max() >= 1 << bits:
        raise ValueError("Words exceed declared precision")
    seen = {0}
    vectors = np.zeros((len(words), n))
    vectors[:, 0] = 1
    for k, (parent, child) in enumerate(edges):
        parent, child = int(parent), int(child)
        if parent not in seen or child in seen or not (0 <= child < n):
            raise ValueError("Tree is not parent-before-child")
        seen.add(child)
        theta = words[:, k] * (np.pi / (1 << (bits - 1)))
        amplitude = vectors[:, parent].copy()
        vectors[:, child] = amplitude * np.sin(theta)
        vectors[:, parent] = amplitude * np.cos(theta)
    if seen != set(range(n)):
        raise ValueError("Tree does not span all orbitals")
    return vectors


def gram_from_squares(u: np.ndarray, w: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    squares = np.einsum("rbp,rbq,rbc->rcpq", u, u, w, optimize=True)
    x = squares.reshape((-1, u.shape[-1] ** 2))
    return (x @ x.T) ** 2, x


def gram_from_shared_features(u: np.ndarray, w: np.ndarray) -> np.ndarray:
    r, b, n = u.shape
    c = w.shape[-1]
    feature_gram = (u.reshape(r * b, n) @ u.reshape(r * b, n).T) ** 2
    weights = np.zeros((r * b, r * c))
    for group in range(r):
        weights[group * b:(group + 1) * b, group * c:(group + 1) * c] = w[group]
    return (weights.T @ feature_gram @ weights) ** 2


def mathematical_breakers() -> dict:
    # W=[[1,1],[1,0]] and the Rayleigh diagonal projection diag(1,0).
    v = np.asarray([1, 1, 1, 0], dtype=np.int64)
    projected = np.asarray([1, 0, 0, 0], dtype=np.int64)
    error = np.outer(v, v) - np.outer(projected, projected)
    negative = np.asarray([2, -1, -1, 0], dtype=np.int64)
    positive = np.asarray([0, 1, 0, 0], dtype=np.int64)
    assert int(np.trace(error)) == 2
    assert int(negative @ error @ negative) == -4
    assert int(positive @ error @ positive) == 1
    return {
        "rayleigh": {"W": [[1, 1], [1, 0]], "projected_W": [[1, 0], [0, 0]],
                     "tensor_trace_deficit": 2, "negative_witness": negative.tolist(),
                     "negative_quadratic_form": -4, "positive_witness": positive.tolist(),
                     "positive_quadratic_form": 1,
                     "conclusion": "A positive trace deficit does not imply positive-semidefinite tensor deficit."},
        "nnls": {"A": [[1, 0], [0, 1]], "target": [1, 1], "weights": [1, 1],
                 "mu": 1, "unique_optimum": ["1/3", "1/3"],
                 "conclusion": "The positive weight-squared penalty need not delete any nonzero coefficient."},
    }


def run() -> dict:
    arrays, source_hash = read_arrays(SOURCE)
    if source_hash != SOURCE_SHA:
        raise ValueError("Pinned source NPZ changed")
    u_stored, w = arrays["U"], arrays["W"]
    r, b, n = u_stored.shape
    c = w.shape[-1]
    vector_count, square_count = n + r * b, r * c
    if arrays["angle_words"].shape != (vector_count, n - 1):
        raise ValueError("Wrong address schema")
    start = time.perf_counter()
    decoded = decode_vectors(arrays["angle_words"], arrays["tree_edges"], 7, n)
    u = decoded[n:].reshape(r, b, n)
    gram, x = gram_from_squares(u, w)
    second = gram_from_shared_features(u, w)
    max_difference = float(np.max(np.abs(gram - second)))
    if not np.allclose(gram, second, rtol=2e-12, atol=1e-12):
        raise AssertionError("Independent Gram contractions disagree")
    eigs = np.linalg.eigvalsh(gram)
    elapsed = time.perf_counter() - start
    d = n * (n + 1) // 2
    d2 = d * (d + 1) // 2
    # Exact dyadic source-bound checker tests: source, signed permutation, and
    # a non-gauge coefficient edit. The permutation holds even at zero weights.
    source_certificate = certify(arrays, arrays)
    permuted = {key: value.copy() for key, value in arrays.items()}
    order = np.arange(c)
    order[[0, 1]] = order[[1, 0]]
    permuted["W"][0] = permuted["W"][0][:, order]
    permuted["H2_I"][0] = permuted["H2_I"][0][order]
    permuted["W"][0, :, 0] *= -1
    permuted["H2_I"][0, 0] *= -1
    permutation_certificate = certify(arrays, permuted)
    changed = {key: value.copy() for key, value in arrays.items()}
    changed["W"][0, 0, 0] += 1e-4
    edit_certificate = certify(arrays, changed)
    # Independent Fraction oracle for every entry of this rank-two covariance
    # update, on actual source coefficients (not a synthetic matrix).
    a0 = np.concatenate((arrays["W"][0], arrays["H2_I"][0][None, :]), axis=0)
    a1 = np.concatenate((changed["W"][0], changed["H2_I"][0][None, :]), axis=0)
    ints0, ints1, exponent = encode_dyadics(a0, a1)
    cov_error = ints1 @ ints1.T - ints0 @ ints0.T
    change = Fraction(float(a1[0, 0])) - Fraction(float(a0[0, 0]))
    fractions = [Fraction(float(value)) for value in a0[:, 0]]
    fraction_checks = 0
    for i in range(b + 1):
        for j in range(b + 1):
            expected = (change * fractions[j] if i == 0 else 0)
            expected += change * fractions[i] if j == 0 else 0
            expected += change * change if i == j == 0 else 0
            assert Fraction(int(cov_error[i, j]), 1 << (2 * exponent)) == expected
            fraction_checks += 1
    protected = {key: value.copy() for key, value in arrays.items()}
    protected["angle_words"][0, 0] ^= 1
    try:
        certify(arrays, protected)
        raise AssertionError("Protected angle mutation was accepted")
    except ValueError as error:
        refusal = str(error)
    type_shape_refusals = []
    for kind in ("float32", "longdouble", "complex128", "int64", "wrong_rank", "protected_dtype"):
        malformed = {key: value.copy() for key, value in arrays.items()}
        if kind == "wrong_rank":
            malformed["W"] = malformed["W"].reshape(-1, c)
        elif kind == "protected_dtype":
            malformed["tree_edges"] = malformed["tree_edges"].astype(np.int32)
        else:
            if kind == "longdouble" and np.dtype(np.longdouble).itemsize == 8:
                continue
            malformed["W"] = malformed["W"].astype(kind)
        try:
            certify(arrays, malformed)
            raise AssertionError(f"Invalid {kind} coefficient representation accepted")
        except ValueError as error:
            type_shape_refusals.append({"case": kind, "reason": str(error)})
    assert source_certificate["status"] == "EXACT_COVARIANCE_EQUAL"
    assert permutation_certificate["status"] == "EXACT_COVARIANCE_EQUAL"
    assert edit_certificate["status"] == "EXACT_DYADIC_PERTURBATION_BOUND"
    return {
        "status": "PASS_ACTUAL_FACTOR_ARTIFACT_AUDIT",
        "source_npz_sha256": source_hash,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "covariance_certificate_sha256": hashlib.sha256(Path(__file__).with_name("covariance_certificate.py").read_bytes()).hexdigest(),
        "numpy_version": np.__version__,
        "schema": {"R": r, "B": b, "C": c, "N": n, "distinct_vector_addresses": vector_count,
                   "two_body_square_count": square_count, "angle_bits": 7,
                   "U_shape": list(u_stored.shape), "W_shape": list(w.shape)},
        "decoded_vectors": {"max_unit_norm_error": float(np.max(np.abs((decoded * decoded).sum(1) - 1))),
                            "stored_vs_decoded_max_difference": float(np.max(np.abs(u_stored - u))),
                            "stored_U_is_not_verifier_U": True},
        "gram": {"shape": list(gram.shape), "independent_contraction_max_difference": max_difference,
                 "smallest_eigenvalue_diagnostic": float(eigs[0]),
                 "largest_eigenvalue_diagnostic": float(eigs[-1]),
                 "eigenvalues_are_not_exact_rank_certificate": True,
                 "wall_seconds_diagnostic": elapsed,
                 "all_current_square_factors_used": True,
                 "materialized_square_vectors_bytes": x.nbytes,
                 "gram_bytes": gram.nbytes,
                 "hypothetical_explicit_symmetric_design_bytes": d2 * square_count * 8},
        "caratheodory": {"Sym_N_dimension": d, "Sym_Sym_N_dimension": d2,
                         "conical_support_upper_bound": min(square_count, d2),
                         "guaranteed_deleted_squares": 0,
                         "address_warning": "Deleting a square copy changes RC, not the N+RB angle-address count by itself."},
        "covariance_audit": {"source_status": source_certificate["status"],
                             "signed_permutation_status": permutation_certificate["status"],
                             "non_gauge_edit_detected": edit_certificate["status"],
                             "non_gauge_two_body_bound": edit_certificate["two_body_tensor_frobenius_bound"],
                             "independent_fraction_entry_checks": fraction_checks,
                             "type_shape_refusals": type_shape_refusals,
                             "protected_angle_edit_refusal": refusal},
        "breakers": mathematical_breakers(),
        "official_verifier_ran": False,
        "scored_candidate_emitted": False,
        "raw_integrals_available": False,
        "scope": "Independent schema, exact coefficient covariance, and actual tensor contraction audit; no NNLS improvement or leaderboard claim.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("real_factorization_audit.json"))
    args = parser.parse_args()
    result = run()
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in ("status", "schema", "gram", "caratheodory", "covariance_audit")}, indent=2))
