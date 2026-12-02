"""Nearest integer Givens orbitals and a data-dependent global tree for the FeMoCo verifier."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import cholesky, eigh, solve_triangular

from rank_bounds import inputs


def merge(left, right, bits):
    """Maximize a*cos(theta)+b*sin(theta) over the full angle grid."""
    increment = 2 * np.pi / (1 << bits)
    word = np.rint(np.arctan2(right, left) / increment).astype(np.int64)
    angle = word * increment
    return word % (1 << bits), left * np.cos(angle) + right * np.sin(angle)


def nearest_words(vectors, edges, bits):
    projections = vectors.T.copy()
    words = np.zeros((len(vectors), len(edges)), dtype=np.int64)
    for at in reversed(range(len(edges))):
        parent, child = edges[at]
        words[:, at], projections[parent] = merge(projections[parent], projections[child], bits)
    return words, projections[0]


def choose_tree(vectors, weights, bits, balanced):
    states = {i: vectors[:, i] for i in range(vectors.shape[1])}
    cache = {}
    merges = []
    while len(states) > 1:
        names = sorted(states)
        for i, left in enumerate(names):
            for right in names[i + 1:]:
                if (left, right) not in cache:
                    a, b = states[left], states[right]
                    _, value = merge(a, b, bits)
                    cache[left, right] = float(weights @ (a*a + b*b - value*value))
        available = set(names)
        for (left, right), _ in sorted(cache.items(), key=lambda item: item[1]):
            if left not in available or right not in available:
                continue
            _, combined = merge(states[left], states.pop(right), bits)
            states[left] = combined
            merges.append((left, right))
            available.difference_update((left, right))
            if not balanced:
                break
        cache = {key: value for key, value in cache.items()
                 if key[0] in available and key[1] in available}
    return np.array(merges[::-1], dtype=np.int64)


def refit_error(blocks, target, weights, sweeps):
    groups, bases, copies = weights.shape
    chol = [cholesky(p @ p.T, lower=True) for p in blocks]
    frames = np.array([solve_triangular(lower, p, lower=True)
                       for lower, p in zip(chol, blocks, strict=True)])
    flat = frames.reshape(groups * bases, -1)
    gram = flat @ flat.T
    span = solve_triangular(cholesky(gram, lower=True), flat, lower=True)
    restricted = span @ target @ span.T
    floor = np.linalg.norm(target - span.T @ restricted @ span)
    overlap = gram.reshape(groups, bases, groups, bases).transpose(0, 2, 1, 3)
    transformed = np.array(chol).swapaxes(1, 2) @ weights
    current = transformed @ transformed.swapaxes(1, 2)
    projected = frames @ target @ frames.swapaxes(1, 2)
    gradient = (overlap @ current[None] @ overlap.swapaxes(-1, -2)).sum(axis=1) - projected
    for _ in range(sweeps):
        for g in range(groups):
            eigenvalues, eigenvectors = eigh(current[g] - gradient[g],
                                              subset_by_index=[bases - copies, bases - 1],
                                              check_finite=False)
            new = (eigenvectors * np.maximum(0, eigenvalues)) @ eigenvectors.T
            change = new - current[g]
            current[g] = new
            gradient += overlap[:, g] @ change @ overlap[:, g].swapaxes(1, 2)
    squared = np.linalg.norm(target)**2 + np.sum(current * (gradient - projected))
    return float(floor), float(np.sqrt(squared))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("--tree", choices=("source", "balanced", "adaptive"), default="balanced")
    parser.add_argument("--h1-share", type=float, default=0.2)
    parser.add_argument("--bits", type=int, choices=range(3, 11), default=6)
    parser.add_argument("--sweeps", type=int, default=80)
    parser.add_argument("--save", type=Path, help="Write selected words and edges to a new NPZ")
    args = parser.parse_args()
    if not 0 <= args.h1_share <= 1:
        parser.error("--h1-share must be in [0,1]")
    model, target, projectors = inputs(args.data.resolve(), args.source)
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors
    from dfthcsos.verify import evaluate_words

    with np.load(args.source, allow_pickle=False) as source:
        original_edges = source["tree_edges"]
        original = reconstruct_u_vectors(source["angle_words"] / 64, original_edges)
    groups, bases, copies = model.w.shape
    n = model.num_orbitals
    p = projectors.reshape(groups, bases, -1)
    squares = model.w.swapaxes(1, 2) @ p
    two_body_importance = np.sum((model.w @ squares)**2, axis=2).ravel()
    row, col = np.tril_indices(n)
    scale = np.where(row == col, 1.0, np.sqrt(2))
    h1 = model.ref["h1_thc"] - model.ref["electrons"] * model.S / 2 + model.beta_1 * np.eye(n)
    h1[row, col] -= model.W.ravel() @ squares.reshape(groups * copies, -1) / scale
    h1[col, row] = h1[row, col]
    values, vectors = np.linalg.eigh(h1)
    original[:n] = vectors.T
    one_body_importance = values**2
    weights = np.r_[args.h1_share * one_body_importance / one_body_importance.sum(),
                    (1-args.h1_share) * two_body_importance / two_body_importance.sum()]
    edges = original_edges if args.tree == "source" else choose_tree(
        original, weights, args.bits, balanced=args.tree == "balanced")
    words, fidelity = nearest_words(original, edges, args.bits)
    decoded = reconstruct_u_vectors(words / 2**(args.bits-1), edges)
    if np.max(np.abs(np.sum(decoded*original, axis=1) - fidelity)) > 1e-12:
        raise ArithmeticError("Decoded projective overlap disagrees with the dynamic program.")
    coarse = decoded[n:]
    blocks = (coarse[:, row] * coarse[:, col] * scale).reshape(groups, bases, -1)
    floor, fitted = refit_error(blocks, target, model.w, args.sweeps)
    metrics = evaluate_words(model, words, edges, args.bits)
    if args.save:
        with args.save.open("xb") as handle:
            np.savez_compressed(handle, angle_words=words, tree_edges=edges)
    print(json.dumps({"tree": args.tree, "h1_share": args.h1_share, "bits": args.bits,
                      "refit_sweeps": args.sweeps,
                      "weighted_orbital_loss": float(weights @ (1 - fidelity**2)),
                      "fixed_weight_metrics": metrics, "two_body_projector_span_floor": floor,
                      "two_body_rank_limited_refit_error": fitted}, indent=2))


if __name__ == "__main__":
    main()
