"""Certify a fitted native product deletion by projecting the physical target onto its orbital span."""
import argparse
import json
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import cholesky, solve_triangular

from compile_native_plane import native_final
from rank_bounds import inputs


def truth_features(data, size):
    addresses = np.arange(size)
    bank, column = addresses >> 4, addresses & 15
    low = [(column >> i) & 1 for i in range(4)]
    high = [(bank >> i) & 1 for i in range(7)]
    features = [np.ones(size, dtype=np.uint8), *low, *high]
    features.extend(low[a] & low[b] for a, b in ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3)))
    for row in data["ands"]:
        parts = [np.bitwise_xor.reduce([high[i] for i in indices if i != 255], axis=0)
                 for indices in (row[:3], row[3:])]
        high.append(parts[0] & parts[1])
        features.append(high[-1])
    for digits in ((2, 3), (0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (0, 1, 2, 3)):
        features.append(np.bitwise_and.reduce([low[i] for i in digits], axis=0))
    for i, table in enumerate(data["bank_bridges"]):
        boundary = len(data["bank_bridges"]) - 4
        features.append((column == data["bridge_columns"][int(i >= boundary)]) & table[bank])
    free = np.array(features, dtype=np.uint8)
    products = (data["left"] @ free) & (data["right"] @ free) & 1
    return np.vstack((free, products))


def word_table(source, direction, features):
    bits = (direction @ features) & 1
    words = source.copy()
    for channel, changes in enumerate(bits):
        slot, digit = divmod(channel, 6)
        # The public output cache couples the two upper bits of each exposed word.
        xor = 96 if digit == 5 else 1 << digit
        words[:, 70 + slot] ^= changes.astype(words.dtype) * xor
    if not np.array_equal(words[:76], source[:76]):
        raise ValueError("The fitted deletion changed a one-body word.")
    return words


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--data", required=True, type=Path)
    p.add_argument("source", type=Path, help="Pinned public factorization")
    p.add_argument("--product", type=int, default=98, choices=range(123))
    p.add_argument("--all", action="store_true", help="Evaluate the full set of 123 fitted deletions")
    p.add_argument("--loaders", type=Path, help="Also emit the selected circuit in memory and check every word")
    a = p.parse_args()
    model, target, _ = inputs(a.data.resolve(), a.source.resolve())
    sys.path[:0] = [str(a.data / "verifiers"), str(a.data / "kickmix")]
    from dfthcsos.scoreinfra.circuits import read_circuit_family, recover_words_from_circuits
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors

    with np.load(a.source, allow_pickle=False) as archive:
        source, edges = archive["angle_words"], archive["tree_edges"]
    with np.load(Path(__file__).with_name("native_plane_update.npz"), allow_pickle=False) as patch:
        names = ("ands", "bridge_columns", "bank_bridges", "left", "right", "mask", "linear")
        circuit = {key: patch[key] for key in names}
    with np.load(Path(__file__).with_name("native_deletion_masks.npz"), allow_pickle=False) as archive:
        coefficients = np.unpackbits(archive["packed"], axis=2, bitorder="little")
    features = truth_features(circuit, len(source))
    coefficients = coefficients[:, :, :len(features)]
    free = circuit["left"].shape[1]
    j, k = np.tril_indices(model.num_orbitals)
    scale = np.where(j == k, 1., np.sqrt(2.))
    records = []
    for product in range(len(coefficients)) if a.all else (a.product,):
        direction = coefficients[product]
        product_masks = circuit["mask"] ^ direction[:, free:].T
        if np.any(product_masks[product]):
            raise ValueError("The selected product still drives an output.")
        words = word_table(source, direction, features)
        orbitals = reconstruct_u_vectors(words[76:] / 64, edges)
        projectors = orbitals[:, j] * orbitals[:, k] * scale
        root = cholesky(projectors @ projectors.T, lower=True, check_finite=False)
        rows = solve_triangular(root, projectors, lower=True, check_finite=False)
        projected = rows @ target @ rows.T
        floor = float(np.linalg.norm(target - rows.T @ projected @ rows))
        record = {"product": product, "changed_words": int(np.count_nonzero(words ^ source)),
                  "fixed_dictionary_span_floor": floor}
        if a.loaders and product == a.product:
            family = list(read_circuit_family(a.loaders))
            updated = dict(circuit, mask=product_masks, linear=circuit["linear"] ^ direction[:, :free])
            family[-1], _ = native_final(family[-1], len(source), updated)
            recovered, _, cost = recover_words_from_circuits(
                family, num_vectors=len(source), num_angles=75, shots_per_address=2, seed=21983)
            if not np.array_equal(words, recovered):
                raise ValueError("The emitted circuit disagrees with its mathematical word table.")
            record["forward_toffolis"] = cost / 2
        records.append(record)
    print(json.dumps(sorted(records, key=lambda row: row["fixed_dictionary_span_floor"]), indent=2))


if __name__ == "__main__":
    main()
