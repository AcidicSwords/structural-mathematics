"""Certify the exact orbital count of each five-slice restriction of the public FeMoCo factors."""
import argparse
import hashlib
from itertools import combinations
import json
from pathlib import Path

import numpy as np


PRIME = 65537
ROOT = pow(3, (PRIME - 1) // 128, PRIME)


def exact_orbitals(words, edges, orbitals):
    if pow(ROOT, 64, PRIME) != PRIME - 1:
        raise ValueError("The finite-field root must have order 128.")
    half = pow(2, -1, PRIME)
    half_i = pow(2 * pow(ROOT, 32, PRIME), -1, PRIME)
    positive = np.array([pow(ROOT, i, PRIME) for i in range(128)], dtype=np.int64)
    negative = positive[(-np.arange(128)) % 128]
    cosine = (positive + negative) * half % PRIME
    sine = (positive - negative) * half_i % PRIME
    result = np.zeros((len(words), orbitals), dtype=np.int64)
    result[:, 0] = 1
    for t, (parent, child) in enumerate(edges):
        c, s = cosine[words[:, t]], sine[words[:, t]]
        a, b = result[:, parent].copy(), result[:, child].copy()
        result[:, parent] = (c * a - s * b) % PRIME
        result[:, child] = (s * a + c * b) % PRIME
    if not np.all(np.sum(result * result, axis=1) % PRIME == 1):
        raise ArithmeticError("A finite-field Givens row lost its unit norm.")
    return result


def reduce_weights(weights):
    def cast(v):
        numerator, denominator = float(v).as_integer_ratio()
        return (numerator % PRIME) * pow(denominator, -1, PRIME) % PRIME
    return np.array([cast(value) for value in weights.ravel()], dtype=np.int64).reshape(weights.shape)


def flatten(slices):
    pairs = list(combinations(range(5), 2))
    triples = list(combinations(range(5), 3))
    n = slices.shape[1]
    result = np.zeros((len(triples) * n, len(pairs) * n), dtype=slices.dtype)
    for j, pair in enumerate(pairs):
        for i, matrix in enumerate(slices):
            if i in pair:
                continue
            k = triples.index(tuple(sorted((*pair, i))))
            sign = (-1) ** sum(q < i for q in pair)
            result[k*n:(k+1)*n, j*n:(j+1)*n] = sign * matrix
    return result


def modular_elimination(matrix):
    reduced = matrix % PRIME
    rank, determinant = 0, 1
    for j in range(reduced.shape[1]):
        choices = np.flatnonzero(reduced[rank:, j])
        if not len(choices):
            continue
        k = rank + int(choices[0])
        if k != rank:
            reduced[[k, rank]] = reduced[[rank, k]]
            determinant = -determinant
        pivot = int(reduced[rank, j])
        determinant = determinant * pivot % PRIME
        factors = reduced[rank+1:, j] * pow(pivot, -1, PRIME) % PRIME
        reduced[rank+1:, j+1:] = (reduced[rank+1:, j+1:]
                                  - factors[:, None] * reduced[rank, j+1:]) % PRIME
        rank += 1
        if rank == reduced.shape[0]:
            break
    return rank, determinant % PRIME if rank == matrix.shape[0] else 0


def real_orbitals(words, edges, n):
    result = np.zeros((len(words), n))
    result[:, 0] = 1
    for i, (parent, child) in enumerate(edges):
        theta = np.pi * words[:, i] / 64
        a, b = result[:, parent].copy(), result[:, child].copy()
        result[:, parent] = np.cos(theta) * a - np.sin(theta) * b
        result[:, child] = np.sin(theta) * a + np.cos(theta) * b
    return result


def fixed_atom_partition(exact, wmod):
    """Recover exact group constraints when the global atom set is fixed."""
    groups, atoms, n = exact.shape
    orbitals = exact.reshape(groups * atoms, n)
    overlaps = orbitals @ orbitals.T % PRIME
    projector_rank, determinant = modular_elimination(overlaps**2 % PRIME)
    components, edges = [], []
    for weights in wmod:
        coupled = weights @ weights.T % PRIME != 0
        np.fill_diagonal(coupled, False)
        edges.append(int(np.count_nonzero(np.tril(coupled, k=-1))))
        remaining = set(range(atoms))
        sizes = []
        while remaining:
            frontier = {remaining.pop()}
            size = 0
            while frontier:
                size += len(frontier)
                reachable = set(np.flatnonzero(np.any(coupled[list(frontier)], axis=0)))
                frontier = reachable & remaining
                remaining -= frontier
            sizes.append(size)
        components.append(sizes)
    bound = next(b for b in range(1, atoms + 1)
                 if groups * b * (b - 1) // 2 >= sum(edges))
    return {"projectors": len(orbitals), "modular_projector_gram_rank": projector_rank,
            "modular_projector_gram_determinant": determinant,
            "certified_within_group_pairs": edges, "connected_component_sizes": components,
            "all_certified_pairs": sum(edges), "groups": groups,
            "minimum_group_width_from_pair_coverage": bound if projector_rank == len(orbitals) else None}


def report(source, seed=8431, physical=True):
    with np.load(source, allow_pickle=False) as archive:
        W, words, edges = archive["W"], archive["angle_words"], archive["tree_edges"]
    groups, atoms, copies = W.shape
    n = edges.shape[0] + 1
    if words.shape != (n + groups * atoms, n - 1) or np.any((words < 0) | (words > 127)):
        raise ValueError("Expected a seven-bit shared-tree DFTHC word table.")
    words = words[n:]
    coefficients = np.random.default_rng(seed).integers(-17, 18, size=(copies, 5))
    exact = exact_orbitals(words, edges, n).reshape(groups, atoms, n)
    wmod = reduce_weights(W)
    if physical:
        floating = real_orbitals(words, edges, n).reshape(groups, atoms, n)
        orthogonal, _ = np.linalg.qr(coefficients.astype(float))
    rows = []
    for group, (orbitals, weight) in enumerate(zip(exact, wmod, strict=True)):
        modes = weight @ coefficients % PRIME
        slices = np.array([orbitals.T @ ((column[:, None] * orbitals) % PRIME) % PRIME for column in modes.T])
        f = flatten(slices)
        rank, det = modular_elimination(f)
        row = {"group": group, "modular_rank": rank, "modular_determinant": det,
               "certified_atoms": (rank + 5) // 6}
        if group == 0:
            shortened = np.array([orbitals[:-1].T @ ((column[:-1, None] * orbitals[:-1]) % PRIME) % PRIME
                                  for column in modes.T])
            control_rank, _ = modular_elimination(flatten(shortened))
            if control_rank > 6 * (atoms - 1):
                raise ArithmeticError("The atom-deletion control violated the exterior rank inequality.")
            row["modular_rank_after_deleting_last_atom"] = control_rank
        if physical:
            u = floating[group]
            projected = W[group] @ orthogonal
            slices = np.array([u.T @ (column[:, None] * u) for column in projected.T])
            sigma = np.linalg.svd(flatten(slices), compute_uv=False)
            row["factor_frobenius_floor_at_orbital_count"] = {
                str(b): float(np.linalg.norm(sigma[6*b:]) / np.sqrt(6))
                for b in (76, 96, 112, 120, 124, 125, 126)}
        rows.append(row)
    return {"source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "dimensions": [groups, atoms, copies], "orbitals": n, "prime": PRIME,
            "primitive_128th_root": ROOT, "seed": seed, "slice_coefficients": coefficients.tolist(),
            "flattening_shape": list(f.shape), "rank_per_atom": 6, "groups": rows,
            "fixed_global_atom_partition": fixed_atom_partition(exact, wmod)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("--seed", type=int, default=8431)
    p.add_argument("--exact-only", action="store_true", help="Omit floating factor-space perturbation bounds")
    a = p.parse_args()
    print(json.dumps(report(a.source, a.seed, not a.exact_only), indent=2))
