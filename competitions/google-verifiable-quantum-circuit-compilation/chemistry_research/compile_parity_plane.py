"""Materialize and compile the compact FeMoCo experiment with a separated angle-word bit plane."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import numpy as np

from compile_even_words import append_banked_correction


def sparse_patch(original, delta, bits):
    """Share bank and column indicators, then fan each active case into its complete word mask."""
    import kickmix as km

    active = np.flatnonzero(np.any(delta, axis=1))
    if not len(active):
        return original
    registers = original.register_data
    selection = [q.id for q in registers["selection"]]
    occupied = {q.id for register in registers.values() for q in register}
    spare = iter(sorted(set(range(128)) - occupied))
    operations, undo = [], []

    def indicators(wires, values):
        flags = {}
        def visit(at, prefix, control, selected):
            if at < 0:
                flags[prefix] = control
                return
            wire = wires[at]
            branches = [[v for v in selected if (v >> at) & 1 == bit] for bit in (0, 1)]
            if control is None:
                if branches[1]:
                    visit(at-1, prefix | (1 << at), wire, branches[1])
                if branches[0]:
                    negative = next(spare)
                    sequence = [f"X q{negative}", f"CX q{wire} q{negative}"]
                    operations.extend(sequence)
                    undo.append(sequence[::-1])
                    visit(at-1, prefix, negative, branches[0])
                return
            if branches[1]:
                positive = next(spare)
                operations.append(f"CCX q{control} q{wire} q{positive}")
                undo.append([f"HMR q{positive} b0", f"CZ q{control} q{wire} if b0"])
                visit(at-1, prefix | (1 << at), positive, branches[1])
            if branches[0]:
                negative = next(spare)
                if branches[1]:
                    sequence = [f"CX q{control} q{negative}", f"CX q{positive} q{negative}"]
                    operations.extend(sequence)
                    undo.append(sequence[::-1])
                else:
                    operations.extend([f"X q{wire}", f"CCX q{control} q{wire} q{negative}", f"X q{wire}"])
                    undo.append([f"X q{wire}", f"HMR q{negative} b0",
                                 f"CZ q{control} q{wire} if b0", f"X q{wire}"])
                visit(at-1, prefix, negative, branches[0])
        visit(len(wires)-1, 0, None, sorted(values))
        return flags

    high = indicators(selection[4:], set(active >> 4))
    low = indicators(selection[:4], set(active & 15))
    temp = next(spare)
    for bank, control in high.items():
        by_value = {}
        for address in active[active >> 4 == bank]:
            by_value.setdefault(tuple(delta[address]), []).append(low[address & 15])
        for word_values, columns in by_value.items():
            target = columns[0]
            combine = [f"CX q{other} q{target}" for other in columns[1:]]
            operations.extend(combine)
            operations.append(f"CCX q{control} q{target} q{temp}")
            for slot, value in enumerate(word_values):
                for digit in range(bits):
                    if (int(value) >> digit) & 1:
                        destination = registers[f"word_{slot}"][digit].id
                        operations.append(f"CX q{temp} q{destination}")
            operations.extend([f"HMR q{temp} b0", f"CZ q{control} q{target} if b0"])
            operations.extend(combine[::-1])
    for commands in reversed(undo):
        operations.extend(commands)
    return km.Circuit(str(original) + "\n" + "\n".join(operations))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("source", type=Path, help="Published seven-bit submission.npz")
    parser.add_argument("loaders", type=Path, help="Directory of the published 15 optimized KMB loaders")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    if args.destination.exists():
        raise FileExistsError(args.destination)
    if hashlib.sha256(args.source.read_bytes()).hexdigest() != "33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec":
        raise ValueError("Expected the published seven-bit source factorization.")
    root = Path(__file__).resolve().parent
    sys.path[:0] = [str(args.data / "kickmix"), str(args.data / "verifiers"),
                    str(root.parent / "leaderboard_run")]
    from projective_words import plant
    from dfthcsos.example_submission.angle_k_reference_circuit import batch_deltas, write_kmx_family
    from dfthcsos.scoreinfra.circuits import read_circuit_family, recover_words_from_circuits
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors
    from dfthcsos.verify import evaluate_words, load_inputs, passes_accuracy

    with np.load(args.source, allow_pickle=False) as src:
        result = dict(src)
    original = result["angle_words"]
    physical = original.copy()
    with np.load(root / "parity_plane_update.npz", allow_pickle=False) as patch:
        result["W"] = result["W"] + patch["weight_delta"]
        result["H2_I"] = result["H2_I"] + patch["identity_delta"]
        physical[patch["row"], patch["column"]] ^= patch["xor"]
    bit = physical[76:, 17] % 2
    addresses = np.arange(76, len(original))
    by_bank = np.full((((len(original)-1) >> 4) + 1, 16), -1, dtype=np.int8)
    by_bank[addresses >> 4, addresses & 15] = bit
    complete = np.flatnonzero(np.all(by_bank >= 0, axis=1))
    low = by_bank[complete[0]]
    high = np.zeros(len(by_bank), dtype=np.int8)
    for index, bank in enumerate(by_bank):
        known = bank >= 0
        if np.any(known):
            residual = bank[known] ^ low[known]
            if np.any(residual != residual[0]):
                raise ValueError("Selected low plane does not separate on the live two-body addresses.")
            high[index] = residual[0]
    readout = ((np.arange(128) >> 5) ^ (np.arange(128) >> 6)) & 1
    words, _ = plant(physical, result["tree_edges"], readout[original], readout)
    if not np.array_equal(words[76:, 17] % 2, high[addresses >> 4] ^ low[addresses & 15]):
        raise ArithmeticError("The gauge transformation changed the separated bit plane.")
    result["angle_words"] = words
    vectors = reconstruct_u_vectors(words / 64, result["tree_edges"])
    result["U"] = vectors[76:].reshape(*result["W"].shape[:2], 76)
    metrics = evaluate_words(load_inputs(result), words, result["tree_edges"], 7)
    if not passes_accuracy(metrics):
        raise ValueError(metrics)
    originals = read_circuit_family(args.loaders)
    family, methods = [], []
    for old, delta in zip(originals, batch_deltas(words ^ original, 5), strict=True):
        registers = old.register_data
        columns = (delta[:, :, None] >> np.arange(7)) & 1
        populated = np.argwhere(np.any(columns, axis=0))
        if not len(populated):
            family.append(old)
            methods.append("unchanged")
            continue
        boolean = np.array([columns[:, j, b] for j, b in populated], dtype=np.uint8).T
        targets = [registers[f"word_{j}"][int(b)].id for j, b in populated]
        candidates = {"banked": append_banked_correction(old, boolean, targets)}
        if len(np.unique(np.flatnonzero(np.any(delta, axis=1)) >> 4)) <= 10:
            candidates["sparse"] = sparse_patch(old, delta, 7)
        choice = min(candidates, key=lambda key: candidates[key].operation_statistics().num_toffoli_like)
        family.append(candidates[choice])
        methods.append(choice)
    recovered, _, price = recover_words_from_circuits(
        family, num_vectors=len(words), num_angles=75, shots_per_address=2, seed=512790)
    if not np.array_equal(recovered, words):
        raise ArithmeticError("The corrected family did not realize the intended table.")
    args.destination.mkdir(parents=True)
    np.savez_compressed(args.destination / "submission.npz", **result)
    write_kmx_family(family, args.destination, format="kmb", overwrite=False)
    print(json.dumps({"angle_index": 17, "two_body_addresses": len(addresses),
                      "separated_plane": True, "forward_loader_toffoli": price/2,
                      "patch_method_per_batch": methods, "metrics": metrics}, indent=2))


if __name__ == "__main__":
    main()
