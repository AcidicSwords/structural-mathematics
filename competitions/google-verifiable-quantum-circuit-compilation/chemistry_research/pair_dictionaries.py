"""Share a nonorthogonal orbital dictionary between two FeMoCo square factors."""
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import linear_sum_assignment

from rank_bounds import inputs


def shared_dictionary(first, second):
    signs = np.sign([np.trace(first), np.trace(second)])
    matrix = signs[0] * first + signs[1] * second
    values, basis = np.linalg.eigh(matrix)
    if values[0] <= 0:
        raise ValueError("The signed pencil used by the construction is indefinite")
    root = (basis * np.sqrt(values)) @ basis.T
    inverse_root = (basis / np.sqrt(values)) @ basis.T
    spectrum, eigenvectors = np.linalg.eigh(inverse_root @ (signs[0] * first) @ inverse_root)
    columns = root @ eigenvectors
    norms = np.linalg.norm(columns, axis=0)
    columns /= norms
    weights = np.stack((signs[0] * spectrum, signs[1] * (1 - spectrum)), axis=1) * norms[:, None] ** 2
    error = max(np.linalg.norm((columns * weights[:, i]) @ columns.T - original)
                for i, original in enumerate((first, second)))
    return columns.T, weights, error


def measure(data, submission, output, check_rounded=False):
    model, _, projectors = inputs(data, submission)
    from dfthcsos.verify import heuristic_costs

    groups, atoms, copies = model.w.shape
    n = model.num_orbitals
    row, col = np.tril_indices(n)
    scale = np.where(row == col, 1.0, np.sqrt(2.0))
    packed = model.w.swapaxes(1, 2) @ projectors.reshape(groups, atoms, -1)
    matrices = np.zeros((groups, copies, n, n))
    matrices[:, :, row, col] = packed / scale
    matrices[:, :, col, row] = matrices[:, :, row, col]
    signed = np.sign(np.trace(matrices, axis1=2, axis2=3))[:, :, None, None] * matrices
    semidefinite = np.min(np.linalg.eigvalsh(signed), axis=-1) >= -1e-12
    if copies % 2:
        raise ValueError("The matching experiment requires an even number of copies per group")
    left, right = np.arange(copies).reshape(-1, 2).T
    orbitals, coefficients, identity, matching = [], [], [], []
    max_error = 0.0
    for group in range(groups):
        margins = np.zeros((len(left), len(right)))
        for a, i in enumerate(left):
            for b, j in enumerate(right):
                pencil = signed[group, i] + signed[group, j]
                lower = eigh(pencil, subset_by_index=[0, 0], eigvals_only=True)[0]
                margins[a, b] = lower / np.trace(pencil)
        le, ri = linear_sum_assignment(-np.log(np.maximum(margins, 1e-20)))
        for i, j in zip(left[le], right[ri], strict=True):
            dictionary, weights, error = shared_dictionary(matrices[group, i], matrices[group, j])
            orbitals.append(dictionary)
            coefficients.append(weights)
            identity.append(model.W[group, [i, j]])
            matching.append((group, int(i), int(j)))
            max_error = max(max_error, error)
    weights, offsets = np.asarray(coefficients), np.asarray(identity)
    resources = heuristic_costs(n, len(orbitals), n, 2, 7)
    lambda2 = 0.25 * np.sum((np.abs(weights).sum(1) + np.abs(offsets + weights.sum(1))) ** 2)
    if output:
        with output.open("xb") as stream:
            np.savez_compressed(stream, orbitals=orbitals, weights=weights, offsets=offsets, matches=matching)
    report = {"sign_semidefinite_source_matrices": int(semidefinite.sum()), "pairs": len(orbitals),
              "orbitals_per_shared_dictionary": n, "max_continuous_matrix_error": float(max_error),
              "lambda2": float(lambda2), "heuristic_toffolis_at_seven_bits": resources["toffoli"],
              "heuristic_qubits_at_seven_bits": resources["qubits"], "addressed_vectors": n + n * len(orbitals)}
    if check_rounded:
        from dfthcsos.verify import evaluate_words, load_inputs, passes_accuracy

        with np.load(submission, allow_pickle=False) as original:
            params = dict(original)
        edges = params["tree_edges"]
        values = np.asarray(orbitals).reshape(-1, n).copy()
        quantized = np.empty((len(values), n - 1), dtype=int)
        for index in reversed(range(len(edges))):
            parent, child = edges[index]
            a, b = values[:, parent].copy(), values[:, child].copy()
            quantized[:, index] = np.rint(np.arctan2(b, a) * (64 / np.pi)).astype(int) % 128
            values[:, parent] = np.hypot(a, b)
            values[:, child] = 0
        words = np.concatenate((params["angle_words"][:n], quantized))
        params.update(U=np.asarray(orbitals), W=weights, H2_I=offsets + weights.sum(1), angle_words=words)
        metrics = evaluate_words(load_inputs(params), words, edges, 7)
        report.update(seven_bit_metrics=metrics, passes_seven_bit_physical_accuracy=bool(passes_accuracy(metrics)))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("submission", type=Path)
    parser.add_argument("--output", type=Path, help="New archive containing the shared dictionaries and weights")
    parser.add_argument("--check-rounded", action="store_true", help="Evaluate seven-bit words with the organizer's Hamiltonian code")
    args = parser.parse_args()
    print(json.dumps(measure(args.data.resolve(), args.submission, args.output, args.check_rounded), indent=2))
