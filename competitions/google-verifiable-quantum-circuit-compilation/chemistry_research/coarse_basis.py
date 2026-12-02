"""Build a coarse-angle FeMoCo component by solving for its physical square factors."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eigh, solve
from scipy.optimize import minimize

from rank_bounds import inputs


def diagonal_carrier(model, target, row, col, scale, negative_limit, error_budget):
    """Choose an exact diagonal one-body matrix and approximate H2 under its gap constraint."""
    dimension = model.num_orbitals
    is_diagonal = row == col
    reference = model.ref
    base = reference["h1_thc"] - reference["electrons"] * model.S / 2 + model.beta_1 * np.eye(dimension)
    h = base[row, col] * scale
    gamma = model.energy_upper - reference["ecore"] + reference["electrons"] * model.beta_1
    values, vectors = eigh(target, driver="evd", check_finite=False)
    if values[0] <= -negative_limit:
        raise ValueError("Increase the negative eigenvalue limit above that of the source target.")
    inverse = 1 / (values + negative_limit)
    diagonal = vectors[is_diagonal]
    hv = h @ vectors
    quadratic = (diagonal * inverse) @ diagonal.T
    linear = diagonal @ (hv * inverse)
    constant = (hv * inverse) @ hv

    def objective(parts):
        spectrum = parts[:dimension] - parts[dimension:]
        slope = quadratic @ spectrum - linear
        value = constant + spectrum @ (slope - linear) + 4 * parts[dimension:].sum()
        return value, np.r_[2 * slope, 4 - 2 * slope]

    fit = minimize(objective, np.zeros(2 * dimension), jac=True, method="L-BFGS-B",
                   bounds=[(0, None)] * (2 * dimension),
                   options={"ftol": 1e-15, "gtol": 1e-10, "maxiter": 4000, "maxls": 50})
    if not fit.success:
        raise RuntimeError(fit.message)
    spectrum = fit.x[:dimension] - fit.x[dimension:]
    gap = max(3.91492, gamma + fit.fun / 2 + 1e-7)
    offset_squared = 2 * (gap - gamma - (np.abs(spectrum) - spectrum).sum())
    if offset_squared <= 0:
        raise ValueError("Nonpositive identity-offset budget")
    d = h.copy()
    d[is_diagonal] -= spectrum
    carrier = d / np.sqrt(offset_squared)
    residual = target - np.outer(carrier, carrier)
    remaining, basis = eigh(residual, driver="evd", check_finite=False)
    descending = np.maximum(remaining[::-1], 0)
    discarded = np.r_[np.cumsum(descending[::-1] ** 2)[::-1], 0]
    errors = np.sqrt(np.minimum(remaining, 0) @ np.minimum(remaining, 0) + discarded)
    passing = np.flatnonzero(errors <= error_budget)
    if len(passing) == 0:
        raise ValueError(f"Minimum H2 error is {errors[-1]}, above target {error_budget}.")
    count = int(passing[0])
    tail = basis[:, ::-1][:, :count] * np.sqrt(descending[:count])
    factors = np.column_stack((carrier, tail))
    offsets = np.r_[np.sqrt(offset_squared), np.zeros(count)]
    diagnostics = {"gap_target": float(gap), "most_negative_eigenvalue": float(remaining[0]),
                   "negative_frobenius_error": float(errors[-1]), "additional_factors": count,
                   "previous_rank_error": float(errors[count - 1]) if count else None,
                   "chosen_rank_error": float(errors[count])}
    return factors, offsets, diagnostics


def pair_dictionary(factors, row, col, scale, bits):
    """The star tree encodes e_i and (e_i+e_j)/sqrt(2) using angles 0, pi/4 and pi/2."""
    dimension = int(row.max()) + 1
    diag = row == col
    matrices = np.zeros((factors.shape[1], dimension, dimension))
    matrices[:, row, col] = matrices[:, col, row] = factors.T / scale
    coefficients = 2 * matrices[:, row, col]
    coefficients[:, diag] = 2 * np.diagonal(matrices, axis1=1, axis2=2) - matrices.sum(axis=2)
    orbitals = np.zeros((len(row), dimension))
    addresses = np.arange(len(row))
    orbitals[addresses, row] = 1
    orbitals[addresses[~diag], row[~diag]] = 2**-0.5
    orbitals[addresses[~diag], col[~diag]] = 2**-0.5
    packed = orbitals[:, row] * orbitals[:, col] * scale
    if np.max(np.abs(coefficients @ packed - factors.T)) >= 1e-12:
        raise ArithmeticError("The pair dictionary did not reconstruct the requested factors.")
    words = np.zeros((dimension + len(row), dimension - 1), dtype=np.int64)
    quarter = 1 << (bits - 3)
    for address, (i, j) in enumerate(zip(row, col, strict=True), start=dimension):
        if i != j and j:
            words[address, j - 1] = quarter
        if i:
            words[address, i - 1] = quarter if j == 0 else 2 * quarter
        if i == j and i:
            words[i, i - 1] = 2 * quarter
    edges = np.column_stack((np.zeros(dimension - 1, dtype=int), np.arange(1, dimension)))
    return coefficients.T, orbitals, words, edges


def rotate_columns(weights, offsets, iterations):
    """Orthogonal copy mixing preserves both physical Hamiltonians and the native offset norm."""
    y = np.vstack((weights, weights.sum(axis=0) + offsets))
    def objective(table):
        masses = np.abs(table).sum(axis=0)
        return float(masses @ masses)

    value = objective(y)
    trace = [value / 4]
    step = 1.0
    identity = np.eye(y.shape[1])
    for _ in range(iterations):
        euclidean = (y.T @ np.sign(y)) * np.abs(y).sum(axis=0)
        derivative = euclidean - euclidean.T
        length = np.linalg.norm(derivative)
        if length == 0:
            break
        skew = derivative / length
        while step > 1e-5:
            # Cayley's transform stays orthogonal throughout the line search.
            transform = solve(identity + step * skew, identity - step * skew, assume_a="gen")
            candidate = y @ transform
            trial = objective(candidate)
            if trial < value:
                y, value = candidate, trial
                trace.append(value / 4)
                step = min(4.0, 1.2 * step)
                break
            step *= 0.5
        else:
            break
    return y[:-1], y[-1], trace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("source", type=Path, help="Published seven-bit dfthcsos/submission.npz")
    parser.add_argument("destination", type=Path, help="New component directory")
    parser.add_argument("--bits", type=int, choices=range(3, 11), default=6)
    parser.add_argument("--negative-limit", type=float, default=0.016)
    parser.add_argument("--error-budget", type=float, default=0.01995)
    parser.add_argument("--rotations", type=int, default=40)
    parser.add_argument("--batch", type=int, default=15)
    args = parser.parse_args()
    if args.destination.exists():
        raise FileExistsError(args.destination)
    model, target, _ = inputs(args.data.resolve(), args.source)
    from dfthcsos.verify import evaluate_words, load_inputs, passes_accuracy
    from dfthcsos.example_submission.angle_k_reference_circuit import build_angle_k_family, write_kmx_family

    row, col = np.tril_indices(model.num_orbitals)
    scale = np.where(row == col, 1.0, np.sqrt(2))
    factors, offsets, diagnostics = diagonal_carrier(model, target, row, col, scale,
                                                    args.negative_limit, args.error_budget)
    weights, orbitals, words, edges = pair_dictionary(factors, row, col, scale, args.bits)
    weights, identity, trace = rotate_columns(weights, offsets, args.rotations)
    with np.load(args.source, allow_pickle=False) as stored:
        result = dict(stored)
    result.update(U=orbitals[None], W=weights[None], H2_I=identity[None], angle_words=words, tree_edges=edges)
    metrics = evaluate_words(load_inputs(result), words, edges, args.bits)
    if not passes_accuracy(metrics):
        raise ValueError(metrics)
    circuits = build_angle_k_family(words, args.bits, args.batch)
    args.destination.mkdir(parents=True)
    np.savez_compressed(args.destination / "submission.npz", **result)
    write_kmx_family(circuits, args.destination, format="kmb", overwrite=False)
    print(json.dumps({"shape": list(result["W"].shape), "bits": args.bits, "diagnostics": diagnostics,
                      "initial_lambda2": trace[0], "final_lambda2": trace[-1],
                      "accepted_rotations": len(trace) - 1, "metrics": metrics}, indent=2))


if __name__ == "__main__":
    main()
