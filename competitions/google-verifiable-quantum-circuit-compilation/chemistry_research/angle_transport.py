"""Translate seven-bit orbital projectors into linear combinations of six-bit projectors."""
import argparse
import json
from pathlib import Path

import numpy as np

from rank_bounds import inputs
from simplify_angles import fit_two_body


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("--sweeps", type=int, default=200,
                        help="Block iterations for the fixed-one-body interior weights; use zero to skip")
    parser.add_argument("--seed", type=int, help="Randomize the signed lattice direction for each odd word")
    args = parser.parse_args()
    model, target, source_projectors = inputs(args.data.resolve(), args.source)
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors

    groups, bases, copies = model.w.shape
    n = model.num_orbitals
    with np.load(args.source, allow_pickle=False) as original:
        words = original["angle_words"][n:]
        edges = original["tree_edges"]
    depth = np.zeros(n, dtype=int)
    for parent, child in edges:
        depth[parent] += 1
        depth[child] = depth[parent]
    degree = 2 * int(depth.max())
    if 2 * degree >= 64:
        raise ValueError("The 64-point odd grid has insufficient bandwidth for this tree.")
    signs = words % 2
    if args.seed is not None:
        signs *= np.random.default_rng(args.seed).choice((-1, 1), size=words.shape)
    row, col = np.tril_indices(n)
    scale = np.where(row == col, 1.0, np.sqrt(2))
    def packed(step):
        moved = (words + step * signs) % 128
        if np.any(moved % 2):
            raise ArithmeticError("The interpolation point left the six-bit lattice.")
        u = reconstruct_u_vectors((moved // 2) / 32, edges)
        return u[:, row] * u[:, col] * scale

    # Odd samples occur in pairs n and 128-n, which have the same real kernel.
    exact = np.zeros_like(source_projectors)
    near = {}
    for step in range(1, 64, 2):
        pair = (packed(step) + packed(-step)) / 2
        frequencies = np.arange(1, degree + 1)
        coefficient = (1 + 2 * np.cos(step * frequencies * np.pi / 64).sum()) / 64
        exact += 2 * coefficient * pair
        if step < 8:
            near[step] = pair
    error = exact - source_projectors
    max_error = float(np.max(np.abs(error)))
    if max_error > 1e-12:
        raise ArithmeticError(f"Interpolation failed with maximum entry error {max_error}.")
    weights = {"public": model.w}
    if args.sweeps:
        contraction = (model.w @ model.W[:, :, None])[:, :, 0]
        weights["interior"] = fit_two_body(source_projectors, target, contraction, model.w,
                                            model.W, args.sweeps)
    results = []
    for count in range(1, 5):
        locations = list(range(1, 2 * count, 2))
        alpha = [np.prod([(-b*b) / (a*a-b*b) for b in locations if b != a])
                 for a in locations]
        approx = sum(coef * near[loc] for loc, coef in zip(locations, alpha, strict=True))
        difference = approx - source_projectors
        for name, w in weights.items():
            factors = (w.swapaxes(1, 2) @ approx.reshape(groups, bases, -1)).reshape(groups * copies, -1)
            h1_change = (w @ model.W[:, :, None]).ravel() @ difference
            results.append({"weights": name, "rows_per_atom": 2 * count, "pair_weights": alpha,
                            "relative_projector_error": float(np.linalg.norm(difference) /
                                                              np.linalg.norm(source_projectors)),
                            "two_body_error": float(np.linalg.norm(factors.T @ factors - target)),
                            "one_body_matrix_change": float(np.linalg.norm(h1_change))})
    print(json.dumps({"source_atoms": len(words), "tree_depth": int(depth.max()), "degree": degree,
                      "exact_rows_per_atom": 64, "maximum_exact_entry_error": max_error,
                      "relative_exact_projector_error": float(np.linalg.norm(error) /
                                                              np.linalg.norm(source_projectors)),
                      "seed": args.seed, "interior_sweeps": args.sweeps, "approximations": results},
                     indent=2))


if __name__ == "__main__":
    main()
