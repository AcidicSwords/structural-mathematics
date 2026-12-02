"""Fit FeMoCo weights after simplifying low-amplitude, two-body Givens rotations."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import cho_factor, cho_solve, cholesky, eigh, solve_triangular
from scipy.optimize import linear_sum_assignment

from rank_bounds import inputs


def simplify(words, edges, orbitals, threshold, mode):
    values = np.zeros((len(words), orbitals))
    values[:, 0] = 1
    result = words.copy()
    touched_live = 0
    for i, (parent, child) in enumerate(edges):
        before = values[:, parent].copy()
        other = values[:, child].copy()
        eligible = np.abs(before) < threshold
        eligible[:orbitals] = False
        original = words[:, i]
        if mode == "zero":
            replacement = np.zeros_like(original)
        elif mode == "even-down":
            replacement = original & ~1
        else:
            replacement = (original + 1) // 2 * 2 % 128
        result[eligible, i] = replacement[eligible]
        touched_live += np.count_nonzero(eligible & (np.abs(before) > 1e-9) & (replacement != original))
        angle = original * (np.pi / 64)
        values[:, parent] = np.cos(angle) * before - np.sin(angle) * other
        values[:, child] = np.sin(angle) * before + np.cos(angle) * other
    return result, int(touched_live)


def fix_one_body(model, reference, proposed, one_body):
    rank, bases, _ = model.w.shape
    orbitals = model.num_orbitals
    row, col = np.tril_indices(orbitals)
    scale = np.where(row == col, 1.0, np.sqrt(2.0))
    base = model.ref["h1_thc"] - model.ref["electrons"] * model.S / 2 + model.beta_1 * np.eye(orbitals)
    source_contraction = (model.w @ model.W[:, :, None]).reshape(-1)
    normal = cho_factor(proposed @ proposed.T)
    coeff = cho_solve(normal, proposed @ (reference.T @ source_contraction))
    for iteration in range(12):
        h1 = base.copy()
        h1[row, col] -= coeff @ proposed / scale
        h1[col, row] = h1[row, col]
        spectrum, vectors = np.linalg.eigh(h1)
        _, assignment = linear_sum_assignment(-np.abs(one_body @ vectors))
        ordered = one_body[np.argsort(assignment)]
        residual = (ordered.T * spectrum) @ ordered - h1
        error = np.linalg.norm(residual)
        if error < .0199995:
            break
        eigen_derivative = np.sum((ordered @ residual) * ordered, axis=1)
        matrix_derivative = (vectors * eigen_derivative) @ vectors.T - residual
        gradient = -(proposed @ (scale * matrix_derivative[row, col]))
        descent = cho_solve(normal, gradient)
        coeff -= (error ** 2 - .019995 ** 2) / (2 * (gradient @ descent)) * descent
    else:
        raise ValueError(f"One-body fit stayed above its interior target after {iteration + 1} iterations")
    constant = model.energy_upper - model.ref["ecore"] + model.ref["electrons"] * model.beta_1
    offset_norm_squared = 2 * (3.9148981 - constant - (np.abs(spectrum) - spectrum).sum())
    if offset_norm_squared <= 0:
        raise ValueError("Requested gap has no real offset solution")
    offsets = model.W * np.sqrt(offset_norm_squared / (model.W ** 2).sum())
    return coeff.reshape(rank, bases), offsets


def fit_two_body(projectors, target, contraction, weights, offsets, sweeps):
    rank, bases, copies = weights.shape
    packed = projectors.reshape(rank, bases, -1)
    lower = [cholesky(block @ block.T, lower=True) for block in packed]
    orthonormal = np.array([solve_triangular(L, block, lower=True)
                            for L, block in zip(lower, packed, strict=True)])
    overlap = orthonormal.reshape(rank * bases, -1) @ orthonormal.reshape(rank * bases, -1).T
    overlap = overlap.reshape(rank, bases, rank, bases).transpose(0, 2, 1, 3)
    factors = np.array([L.T @ w for L, w in zip(lower, weights, strict=True)])
    offset_norm = np.linalg.norm(offsets, axis=1)
    fixed = np.array([L.T @ vector / norm for L, vector, norm in zip(lower, contraction, offset_norm, strict=True)])
    gram = factors @ factors.swapaxes(1, 2)
    physical = (factors.swapaxes(1, 2) @ orthonormal).reshape(rank * copies, -1)
    residual = orthonormal @ (physical.T @ physical - target) @ orthonormal.swapaxes(1, 2)
    offset_basis = [np.linalg.svd((o / n)[None, :], full_matrices=True)[2][1:]
                    for o, n in zip(offsets, offset_norm, strict=True)]
    for _ in range(sweeps):
        for i in range(rank):
            fixed_gram = np.outer(fixed[i], fixed[i])
            block = gram[i] - residual[i] - fixed_gram
            eig, vec = eigh(block, subset_by_index=[bases - copies + 1, bases - 1], check_finite=False)
            free = vec * np.sqrt(np.maximum(eig, 0.0))
            updated = fixed_gram + free @ free.T
            change = updated - gram[i]
            gram[i] = updated
            residual += overlap[:, i] @ change @ overlap[:, i].swapaxes(1, 2)
            perpendicular = offset_basis[i]
            U, _, Vt = np.linalg.svd(free.T @ (factors[i] @ perpendicular.T))
            factors[i] = (np.outer(fixed[i], offsets[i] / offset_norm[i])
                          + free @ (U @ Vt) @ perpendicular)
    return np.array([solve_triangular(L.T, factor, lower=False)
                     for L, factor in zip(lower, factors, strict=True)])


def run(data, submission, threshold, mode, sweeps, output):
    model, target, old_projectors = inputs(data, submission)
    from dfthcsos.verify import evaluate_words, load_inputs, passes_accuracy
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors

    with np.load(submission, allow_pickle=False) as arrays:
        params = dict(arrays)
    words, changed = simplify(params["angle_words"], params["tree_edges"], model.num_orbitals, threshold, mode)
    vectors = reconstruct_u_vectors(words / 64, params["tree_edges"])
    vectors /= np.linalg.norm(vectors, axis=1, keepdims=True)
    one_body, two_body = np.split(vectors, [model.num_orbitals])
    row, col = np.tril_indices(model.num_orbitals)
    proposed = (two_body[:, row] * two_body[:, col]) * np.where(row == col, 1, np.sqrt(2.0))
    contraction, offsets = fix_one_body(model, old_projectors, proposed, one_body)
    fitted = fit_two_body(proposed, target, contraction, model.w, offsets, sweeps)
    params.update(W=fitted, H2_I=offsets + fitted.sum(axis=1), angle_words=words)
    metrics = evaluate_words(load_inputs(params), words, params["tree_edges"], 7)
    accepted = bool(passes_accuracy(metrics))
    if accepted and output:
        with output.open("xb") as stream:
            np.savez_compressed(stream, **params)
    return {"mode": mode, "threshold": threshold, "sweeps": sweeps,
            "changed_originally_live_two_body_words": changed,
            "host_word_metrics": metrics, "passes_host_word_accuracy": accepted,
            "compiled_angle_family": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("submission", type=Path)
    parser.add_argument("--threshold", default=.003, type=float)
    parser.add_argument("--mode", choices=("even", "even-down", "zero"), default="even")
    parser.add_argument("--sweeps", type=int, default=100)
    parser.add_argument("--output", type=Path, help="New NPZ for a physically accepted table")
    args = parser.parse_args()
    if args.threshold <= 0 or args.sweeps < 1:
        parser.error("A positive amplitude threshold and at least one sweep are required")
    print(json.dumps(run(args.data.resolve(), args.submission.resolve(), args.threshold,
                         args.mode, args.sweeps, args.output), indent=2))
