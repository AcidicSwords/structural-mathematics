"""Compile low-bit edits to a verified seven-bit ANGLE family on the organizer runtime."""
import argparse
import json
from pathlib import Path
import sys

import numpy as np


def mobius_support(truth, size):
    """Monomial indices in the address-bit algebra, restricted to an initial interval."""
    coefficients = [(truth >> i) & 1 for i in range(size)]
    for digit in range((size - 1).bit_length()):
        bit = 1 << digit
        for i in range(size):
            if i & bit:
                coefficients[i] ^= coefficients[i ^ bit]
    return [i for i, coefficient in enumerate(coefficients) if coefficient]


def packed(bits):
    return sum(int(bit) << i for i, bit in enumerate(bits))


def factor_table(matrix):
    """Express a binary table as separate bank/column functions and paired products."""
    high = packed(matrix[:, 0])
    low = packed(matrix[0]) ^ (65535 if matrix[0, 0] else 0)
    interaction = matrix ^ matrix[:, :1] ^ matrix[:1, :] ^ matrix[0, 0]
    high_factors, low_factors, pivots = [], [], {}
    for i in range(matrix.shape[1]):
        column = packed(interaction[:, i])
        while column:
            pivot = column.bit_length()
            if pivot not in pivots:
                pivots[pivot] = len(high_factors)
                high_factors.append(column)
                low_factors.append(0)
            j = pivots[pivot]
            low_factors[j] ^= 1 << i
            column ^= high_factors[j]
    products = []
    for i in range(0, len(high_factors) - 1, 2):
        h1, h2 = high_factors[i:i + 2]
        l1, l2 = low_factors[i:i + 2]
        products.append(((h1, l2), (h2, l1)))
        high ^= h1 & h2
        low ^= l1 & l2
    if len(high_factors) % 2:
        products.append(((high_factors[-1], 0), (0, low_factors[-1])))
    return (high, low), products


def append_banked_correction(original, delta, targets=None):
    import kickmix as km

    if not delta.any():
        return original
    banks = (len(delta) + 15) // 16
    registers = original.register_data
    select = [q.id for q in registers["selection"]]
    if targets is None:
        targets = [registers[f"word_{j}"][0].id for j in range(delta.shape[1])]
    if len(targets) != delta.shape[1]:
        raise ValueError("Each Boolean correction column requires one word-bit target.")
    occupied = {q.id for register in registers.values() for q in register}
    free = iter(sorted(set(range(128)) - occupied))
    operations, ancillas = [], []

    def monomial_wires(qubits, size):
        wires = {1 << i: q for i, q in enumerate(qubits)}
        for mask in range(1, size):
            if mask in wires:
                continue
            bit = mask & -mask
            left, right = wires[mask ^ bit], wires[bit]
            target = next(free, None)
            if target is None:
                raise ValueError("The two monomial bases exceed the 128-qubit ANGLE cap")
            wires[mask] = target
            operations.append(f"CCX q{left} q{right} q{target}")
            ancillas.append((target, left, right))
        return wires

    high_wires = monomial_wires(select[4:], banks)
    low_wires = monomial_wires(select[:4], 16)

    def parity(high, low):
        qubits, constant = set(), False
        for truth, size, wires in ((high, banks, high_wires), (low, 16, low_wires)):
            for i in mobius_support(truth, size):
                if i:
                    qubits.add(wires[i])
                else:
                    constant = not constant
        return qubits, constant

    def add_parity(form, target):
        qubits, constant = form
        operations.extend(f"CX q{q} q{target}" for q in sorted(qubits))
        if constant:
            operations.append(f"X q{target}")

    def add_product(left, right, target):
        a, ca = left
        b, cb = right
        if not a or not b:
            if not a and ca:
                add_parity(right, target)
            elif not b and cb:
                add_parity(left, target)
            return
        if a == b:
            if ca == cb:
                add_parity(left, target)
            return
        qa = min(a)
        updated_b = b ^ a if qa in b else b
        qb = min(updated_b - {qa})
        pre = [f"CX q{q} q{qa}" for q in sorted(a - {qa})]
        if ca:
            pre.append(f"X q{qa}")
        pre.extend(f"CX q{q} q{qb}" for q in sorted(updated_b - {qa, qb}))
        if qa in b:
            pre.append(f"CX q{qa} q{qb}")
        if cb ^ (ca and qa in b):
            pre.append(f"X q{qb}")
        operations.extend(pre + [f"CCX q{qa} q{qb} q{target}"] + pre[::-1])

    for j, target in enumerate(targets):
        matrix = np.zeros((banks, 16), dtype=np.uint8)
        matrix.ravel()[:len(delta)] = delta[:, j]
        if not matrix.any():
            continue
        live = len(delta) % 16
        if live and banks > 1:
            closest = np.argmin(np.count_nonzero(matrix[:-1, :live] != matrix[-1:, :live], axis=1))
            matrix[-1, live:] = matrix[closest, live:]
        affine, products = factor_table(matrix)
        add_parity(parity(*affine), target)
        for first, second in products:
            add_product(parity(*first), parity(*second), target)
    for target, left, right in reversed(ancillas):
        operations.extend((f"HMR q{target} b0", f"CZ q{left} q{right} if b0"))
    return km.Circuit(str(original) + "\n" + "\n".join(operations))


def compile_family(data, component, physics, destination):
    sys.path[:0] = [str(data / "kickmix"), str(data / "verifiers")]
    from dfthcsos.example_submission.angle_k_reference_circuit import batch_deltas
    from dfthcsos.scoreinfra.circuits import read_circuit_family, recover_words_from_circuits

    with np.load(component / "submission.npz", allow_pickle=False) as source:
        original_words = source["angle_words"]
    with np.load(physics, allow_pickle=False) as arrays:
        params = dict(arrays)
    words = params["angle_words"]
    if original_words.shape != words.shape or not np.array_equal(np.unique(words ^ original_words), [0, 1]):
        raise ValueError("Expected a table with at least one changed bit, all in the least-significant position")
    originals = read_circuit_family(component)
    batch_size = len(originals[0].register_data) - 1
    deltas = batch_deltas(words ^ original_words, batch_size)
    circuits = [append_banked_correction(circuit, delta)
                for circuit, delta in zip(originals, deltas, strict=True)]
    recovered, _, gates = recover_words_from_circuits(
        circuits, num_vectors=len(words), num_angles=words.shape[1], shots_per_address=2, seed=87322)
    if not np.array_equal(recovered, words):
        raise ValueError("The compiled circuit family did not recover the intended word table")
    destination.mkdir(parents=True, exist_ok=False)
    np.savez(destination / "submission.npz", **params)
    for i, circuit in enumerate(circuits):
        circuit.to_file(destination / f"angle_k_{i}.kmb", format="kmb")
    return {"checked_addresses": len(words), "shots_per_address_for_build_check": 2,
            "angle_toffolis_per_pass": gates / 2}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("component", type=Path, help="Directory with the verified source table and chemistry loaders")
    parser.add_argument("physics", type=Path, help="Full factorization from simplify_angles.py --mode even-down")
    parser.add_argument("destination", type=Path, help="New component directory")
    args = parser.parse_args()
    print(json.dumps(compile_family(args.data.resolve(), args.component, args.physics, args.destination), indent=2))
