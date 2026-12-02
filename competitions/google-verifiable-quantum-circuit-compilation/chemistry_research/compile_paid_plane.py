"""Build the compact FeMoCo circuit with a rank-four paid ANGLE transition on every valid address."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import numpy as np

from compile_even_words import append_banked_correction, factor_table
from compile_parity_plane import sparse_patch


def banked(circuit, words):
    columns = (words[:, :, None] >> np.arange(7)) & 1
    used = np.argwhere(np.any(columns, axis=0))
    if not len(used):
        return circuit
    registers = circuit.register_data
    targets = [registers[f"word_{j}"][int(b)].id for j, b in used]
    matrix = np.array([columns[:, j, b] for j, b in used], dtype=np.uint8).T
    return append_banked_correction(circuit, matrix, targets)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("source", type=Path, help="Published seven-bit submission.npz")
    parser.add_argument("loaders", type=Path, help="Directory of the published optimized KMB family")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    if args.destination.exists():
        raise FileExistsError(args.destination)
    if hashlib.sha256(args.source.read_bytes()).hexdigest() != "33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec":
        raise ValueError("Expected the published seven-bit source factorization.")
    sys.path[:0] = [str(args.data / "kickmix"), str(args.data / "verifiers")]
    import kickmix as km
    from dfthcsos.example_submission.angle_k_reference_circuit import batch_deltas, write_kmx_family
    from dfthcsos.scoreinfra.circuits import read_circuit_family, recover_words_from_circuits
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors
    from dfthcsos.verify import evaluate_words, load_inputs, passes_accuracy

    with np.load(args.source, allow_pickle=False) as archive:
        result = dict(archive)
    source = result["angle_words"]
    words = source.copy()
    update = Path(__file__).with_name("paid_plane_update.npz")
    with np.load(update, allow_pickle=False) as patch:
        words[patch["row"], patch["column"]] ^= patch["xor"]
        result["W"] = result["W"] + patch["weight_delta"]
        result["H2_I"] = result["H2_I"] + patch["identity_delta"]
        high = patch["high_codes"]
        low = patch["low_codes"]
        hb = patch["high_bias"]
        lb = patch["low_bias"]
    dot = np.array([i.bit_count() % 2 for i in range(16)], dtype=np.uint8)
    truth = hb[:, None] ^ lb[None, :] ^ dot[high[:, None] & low[None, :]]
    final = batch_deltas(words, 5)[-1]
    if not np.array_equal((final[:, 2] >> 1) & 1, truth.ravel()[:len(words)]):
        raise ValueError("Rank-four interaction failed on a valid transition address.")
    if not np.array_equal(words[76:, :70], source[76:, :70]):
        raise ValueError("Expected the two-body changes to lie in the last five rotations.")
    read = ((np.arange(128) >> 5) ^ (np.arange(128) >> 6)) & 1
    if not np.array_equal(read[words[:76, :70]], read[source[:76, :70]]):
        raise ValueError("The earlier one-body batches violated a source cache predicate.")
    vectors = reconstruct_u_vectors(words / 64, result["tree_edges"])
    result["U"] = vectors[76:].reshape(*result["W"].shape[:2], 76)
    result["angle_words"] = words
    metrics = evaluate_words(load_inputs(result), words, result["tree_edges"], 7)
    if not passes_accuracy(metrics):
        raise ValueError(metrics)

    old = read_circuit_family(args.loaders)
    family = []
    changes = batch_deltas(words ^ source, 5)
    for original, correction in zip(old[:-1], changes[:-1], strict=True):
        if np.any(correction):
            alternatives = [sparse_patch(original, correction, 7), banked(original, correction)]
            original = min(alternatives, key=lambda c: c.operation_statistics().num_toffoli_like)
        family.append(original)
    # The last block is an address-only XOR. It acts as its own inverse on the complete word register.
    header = "\n".join(line for line in str(old[-1]).splitlines() if "REGISTER" in line)
    padded = np.zeros((truth.size, 5), dtype=np.int64)
    padded[:len(words)] = final
    remaining = len(words) % 16
    if remaining:
        for slot in range(5):
            for digit in range(7):
                table = (padded[:, slot].reshape(-1, 16) >> digit) & 1
                nearest = np.argmin(np.sum(table[:-1, :remaining] != table[-1, :remaining], axis=1))
                padded[len(words):, slot] |= table[nearest, remaining:] << digit
    padded[:, 2] = (padded[:, 2] & ~2) | (2 * truth.ravel().astype(np.int64))
    _, products = factor_table(truth)
    if len(products) != 2:
        raise ValueError(f"Expected two mixed products for the completed paid plane, found {len(products)}.")
    family.append(banked(km.Circuit(header), padded))
    recovered, _, price = recover_words_from_circuits(
        family, num_vectors=len(words), num_angles=75, shots_per_address=2, seed=72689)
    if not np.array_equal(recovered, words):
        raise ArithmeticError("The compiled circuit did not recover its requested physical table.")
    args.destination.mkdir(parents=True)
    np.savez_compressed(args.destination / "submission.npz", **result)
    write_kmx_family(family, args.destination, format="kmb", overwrite=False)
    print(json.dumps({"angle_index": 72, "previous_angle_index": 67, "word_bit": 1,
                      "verified_transition_addresses": len(words), "mixed_products": len(products),
                      "final_batch_toffoli": int(family[-1].operation_statistics().num_toffoli_like),
                      "forward_loader_toffoli": price / 2, "metrics": metrics}, indent=2))


if __name__ == "__main__":
    main()
