"""Accuracy and resource tests for dictionaries whose orbital angles split by two address fields."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize
from scipy.sparse import coo_matrix

from rank_bounds import inputs


def pure_pair_bounds(target, n, row, col, threshold=0.020):
    """Necessary coverage and normalization for atoms supported on at most two original sites."""
    off = row != col
    pair = target[off][:, off]
    pair_energy = 2 * pair[np.tril_indices(len(pair), -1)]**2
    def needed(energy):
        sorted_values = np.sort(energy.ravel())
        return int(len(sorted_values) - np.searchsorted(np.cumsum(sorted_values), threshold**2, side="right"))

    distinct = needed(np.sum(target[off]**2, axis=1))
    count = needed(pair_energy)
    at = np.arange(len(row))
    diagonal = at[~off]
    co_rows = np.r_[at, diagonal[row[off]], diagonal[col[off]]]
    co_cols = np.r_[at, at[off], at[off]]
    co_values = np.r_[np.where(off, np.sqrt(2), 1.0), np.full(2*np.count_nonzero(off), -1/np.sqrt(2))]
    change = coo_matrix((co_values, (co_rows, co_cols)), shape=target.shape).tocsr()
    gram = (change @ (change @ target).T).T
    witness = np.clip(gram / 1e-5, -1, 1)
    residual_operator = (change.T @ (change.T @ witness).T).T
    lower = (np.sum(witness*gram) - threshold*np.linalg.norm(residual_operator)) / 4
    return {"minimum_distinct_offdiagonal_coordinates": distinct,
            "minimum_distinct_cooccurring_coordinate_pairs": count,
            "minimum_B_by_group_count": {
                r: int(np.ceil((1 + np.sqrt(1 + 8*count/r))/2)) for r in (9, 16, 24, 32, 64, 128, 256, 320)},
            "canonical_positive_pair_basis_lambda2_lower": float(lower)}


def rank_witness(target, diagonal, pair_index, sites, rank):
    """For a positive combination of orbital squares of rank <= rank, trace(Z)^2 <= rank*||Z||²."""
    same = diagonal[sites]
    pairs = pair_index[np.ix_(sites, sites)]
    diagonal_entries = np.diag(target)
    repeated = np.full((len(sites), len(sites)), 2.0)
    np.fill_diagonal(repeated, 1.0)
    quadratic = target[np.ix_(same, same)] - rank * diagonal_entries[pairs] / repeated
    norm_base = 1 + rank**2 / 2
    norm_fourth = rank**2 / 2 - 2 * rank
    def loss(d):
        squared = d @ d
        norm = np.sqrt(norm_base * squared**2 + norm_fourth * np.sum(d**4))
        if norm < 1e-20:
            return 0.0, np.zeros_like(d)
        v = quadratic @ d
        value = d @ v
        norm_gradient = 2 * (norm_base * squared * d + norm_fourth * d**3) / norm
        return -value / norm, -2 * v / norm + (value / norm**2) * norm_gradient

    _, vectors = eigh(quadratic, subset_by_index=[len(sites)-1, len(sites)-1])
    candidates = [np.ones(len(sites)), np.abs(vectors[:, 0])]
    results = [minimize(loss, start, method="L-BFGS-B", jac=True, bounds=[(0, None)]*len(sites),
                        options={"ftol": 1e-14, "gtol": 1e-10}) for start in candidates]
    return float(max(0, max(-item.fun for item in results)))


def full_rank_witness(target, pair_index, sites, rank):
    """Allow any positive semidefinite congruence on the chosen orbital subspace."""
    n = len(sites)
    i, j = np.tril_indices(n)
    scales = np.where(i == j, 1.0, np.sqrt(2))
    pairs = pair_index[np.ix_(sites, sites)]
    scale_matrix = np.where(np.eye(n, dtype=bool), 1.0, np.sqrt(2))
    tensor = target[pairs[:, :, None, None], pairs[None, None, :, :]]
    tensor = tensor / (scale_matrix[:, :, None, None] * scale_matrix[None, None, :, :])
    x, y, a, b = i[:, None], j[:, None], i[None, :], j[None, :]
    cross = (tensor[y, a, b, x] + tensor[x, a, b, y] + tensor[y, b, a, x] + tensor[x, b, a, y]) / 4
    quadratic = (tensor[x, y, a, b] - rank * cross) * np.outer(scales, scales)
    alpha = 1 + rank**2 / 2
    beta = rank**2 / 2 - 2*rank

    def to_matrix(v):
        result = np.zeros((n, n))
        result[i, j] = result[j, i] = v / scales
        return result

    def value_and_gradient(matrix):
        packed = matrix[i, j] * scales
        frob_squared = packed @ packed
        squared = matrix @ matrix
        denominator = np.sqrt(alpha * frob_squared**2 + beta * np.sum(squared**2))
        transformed = quadratic @ packed
        numerator = packed @ transformed
        derivative_norm = 2 * (alpha * frob_squared * matrix + beta * squared @ matrix) / denominator
        derivative = 2*to_matrix(transformed)/denominator - (numerator/denominator**2)*derivative_norm
        return float(numerator/denominator), derivative

    _, vectors = eigh(quadratic, subset_by_index=[len(quadratic)-1, len(quadratic)-1], check_finite=False)
    initial = to_matrix(vectors[:, 0])
    starts = [np.eye(n)]
    for sign in (-1, 1):
        eigenvalues, eigenvectors = eigh(sign * initial)
        if eigenvalues[-1] > 1e-8:
            starts.append(eigenvectors * np.sqrt(np.maximum(eigenvalues, 0)))
    def loss(flat):
        root = flat.reshape(n, n)
        matrix = root @ root.T
        if np.linalg.norm(matrix) < 1e-12:
            return 0.0, np.zeros_like(flat)
        value, derivative = value_and_gradient(matrix)
        return -value, (-2 * derivative @ root).ravel()

    fits = [minimize(loss, start.ravel(), method="L-BFGS-B", jac=True,
                     options={"ftol": 1e-13, "gtol": 1e-9, "maxiter": 160})
            for start in starts]
    return float(max(0, max(-fit.fun for fit in fits)))


def inspect(target, n, row, col, sites, shapes, bits, budget, full):
    from dfthcsos.verify import heuristic_costs

    pair_index = np.zeros((n, n), dtype=int)
    pair_index[row, col] = pair_index[col, row] = np.arange(len(row))
    diagonal = np.diag(pair_index)
    other = np.setdiff1d(np.arange(n), sites)
    local = np.isin(row, sites) & np.isin(col, sites)
    remote = np.isin(row, other) & np.isin(col, other)
    spectra = []
    for subgroup in (local, remote, ~(local | remote)):
        cells = target[subgroup]
        values = eigh(cells @ cells.T, eigvals_only=True, check_finite=False)
        spectra.append(np.r_[np.cumsum(np.maximum(0, values))[::-1], 0])
    results = []
    measured = {}
    for groups, left, right, copies in shapes:
        limits = [groups * min(left, copies), groups * min(right, copies),
                  groups * min(left * right, copies)]
        floor = float(np.sqrt(sum(ss[min(k, len(ss)-1)] for k, ss in zip(limits, spectra, strict=True))))
        for side, count, indices in (("left", left, sites), ("right", right, other)):
            if (side, count) not in measured:
                bound = rank_witness(target, diagonal, pair_index, indices, count)
                if full:
                    bound = max(bound, full_rank_witness(target, pair_index, indices, count))
                measured[side, count] = bound
        left_witness = measured["left", left]
        right_witness = measured["right", right]
        witness = float(np.hypot(left_witness, right_witness))
        state = heuristic_costs(n, groups, left*right, copies, bits)
        qubits = state["qubits"] + 5 * bits
        cap = (budget / (46.78617959 * qubits) - state["toffoli"]) / 2
        results.append({"R": groups, "left": left, "right": right, "C": copies,
                        "row_spectral_bound": floor, "left_rank_witness": left_witness,
                        "right_rank_witness": right_witness, "joint_rank_witness": witness,
                        "nonloader_toffoli": state["toffoli"], "qubits_at_batch_5": qubits,
                        "forward_loader_budget_at_lambda_floor": float(cap)})
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("source", type=Path)
    parser.add_argument("--budget", type=float, default=213439000.0)
    parser.add_argument("--bits", type=int, default=6)
    parser.add_argument("--full", action="store_true", help="Optimize over full PSD congruences as well as diagonal ones")
    args = parser.parse_args()
    model, target, _ = inputs(args.data.resolve(), args.source)
    n = model.num_orbitals
    row, col = np.tril_indices(n)
    with np.load(args.source) as source:
        edges = source["tree_edges"]
    partition = np.zeros(n, dtype=bool)
    partition[edges[0, 1]] = True
    for parent, child in edges[1:]:
        partition[child] = partition[parent]
    shapes = [(16, 8, 8, 24), (24, 8, 8, 16), (32, 8, 8, 12), (32, 6, 10, 12),
              (24, 10, 12, 16), (32, 12, 12, 12), (32, 4, 16, 12)]
    cuts = {"contiguous": np.arange(n//2), "alternating": np.arange(0, n, 2),
            "public_tree_root": np.flatnonzero(partition)}
    results = {name: {"sites": sites.tolist(), "tests": inspect(target, n, row, col, sites, shapes,
                                                                 args.bits, args.budget, args.full)}
               for name, sites in cuts.items()}
    print(json.dumps({"target_cost": args.budget, "bits": args.bits,
                      "full_congruence": args.full, "cuts": results,
                      "pure_pair_dictionary": pure_pair_bounds(target, n, row, col)}, indent=2))


if __name__ == "__main__":
    main()
