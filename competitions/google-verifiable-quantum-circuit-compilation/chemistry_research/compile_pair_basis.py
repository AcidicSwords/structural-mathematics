"""Reorder a complete pair dictionary and load its two endpoint functions separately."""
import argparse
import json
from pathlib import Path
import sys

import numpy as np


def dyadic_parts(values):
    parts = []
    while len(values):
        length = 1 << (len(values).bit_length() - 1)
        parts.append(values[:length])
        values = values[length:]
    return parts


def pair_blocks(n):
    """Tile positive-index pairs by products of dyadic sets, keeping index-zero pairs separate."""
    def address(high, low):
        return n + high * (high + 1) // 2 + low

    blocks = [piece[None, :] for piece in dyadic_parts(address(np.arange(n), np.arange(n)))]
    blocks.extend(piece[None, :] for piece in dyadic_parts(address(np.arange(1, n), 0)))
    def internal(vertices):
        if len(vertices) < 2:
            return
        halves = np.split(vertices, 2)
        blocks.append(address(halves[1][:, None], halves[0][None, :]))
        for half in halves:
            internal(half)

    parts = dyadic_parts(np.arange(1, n))
    for i, high in enumerate(parts):
        internal(high)
        for low in parts[:i]:
            blocks.append(address(high[:, None], low[None, :]))
    # Existing one-body eigenvectors keep their original address order.
    ordered = [p[None, :] for p in dyadic_parts(np.arange(n))]
    start = n
    while blocks:
        fitting = [i for i, b in enumerate(blocks) if start % b.size == 0]
        if not fitting:
            i = min(range(len(blocks)), key=lambda index: blocks[index].size)
            part = blocks.pop(i)
            axis = int(part.shape[1] >= part.shape[0])
            blocks.extend(np.split(part, 2, axis=axis))
            continue
        i = max(fitting, key=lambda index: blocks[index].size)
        part = blocks.pop(i)
        ordered.append(part)
        start += part.size
    sequence = np.concatenate([part.ravel() for part in ordered])
    if not np.array_equal(np.sort(sequence), np.arange(n+n*(n+1)//2)):
        raise ValueError("The endpoint tiling does not cover every pair exactly once.")
    return sequence, [part.shape for part in ordered]


def build(delta, shapes, bits):
    import kickmix as km
    from dfthcsos.scoreinfra.circuits import SELECTION_REGISTER, word_register

    length, batch = delta.shape
    width = (length-1).bit_length()
    builder = km.CircuitBuilder()
    selection = builder.create_quantum_register(width, SELECTION_REGISTER)
    words = [builder.create_quantum_register(bits, word_register(i)) for i in range(batch)]
    ancillas = builder.alloc_qubits(width-1)
    parts = {}
    start = 0
    for high, low in shapes:
        table = delta[start:start + high*low].reshape(high, low, batch)
        high_values = table[:, 0]
        low_values = table[0] ^ table[0, 0]
        if not np.array_equal(high_values[:, None] ^ low_values[None, :], table):
            raise ValueError("The proposed high/low split failed the full word-table identity.")
        parts[start, high*low] = high_values, low_values
        start += high * low

    def emit(control, values):
        for i, value in enumerate(values):
            for bit in range(bits):
                if (int(value) >> bit) & 1:
                    builder.cx(control, words[i][bit])

    def branches(control, bit, depth, left, right):
        # Transform one computed branch control into the other with a CNOT.
        temp = ancillas[depth]
        builder.x(bit)
        builder.init_and(control, bit, temp)
        builder.x(bit)
        left(temp)
        builder.cx(control, temp)
        right(temp)
        builder.del_and(control, bit, temp)

    def lookup(control, positions, table, depth):
        if np.all(table == table[0]):
            emit(control, table[0])
            return
        half = len(table) // 2
        left, right = table[:half], table[half:]
        if np.array_equal(left, right):
            lookup(control, positions[1:], left, depth)
        else:
            branches(control, positions[0], depth,
                     lambda temp: lookup(temp, positions[1:], left, depth+1),
                     lambda temp: lookup(temp, positions[1:], right, depth+1))

    def prefix(control, lo, size, depth):
        live = delta[lo:min(lo+size, length)]
        if not len(live) or not np.any(live):
            return
        if np.all(live == live[0]):
            emit(control, live[0])
            return
        if (lo, size) in parts:
            high, low = parts[lo, size]
            low_width = (len(low)-1).bit_length()
            local_width = (size-1).bit_length()
            lookup(control, [selection[i] for i in reversed(range(low_width, local_width))], high, depth)
            lookup(control, [selection[i] for i in reversed(range(low_width))], low, depth)
            return
        half = size//2
        bit = selection[(half-1).bit_length()]
        if lo+half >= length:
            prefix(control, lo, half, depth)
        else:
            branches(control, bit, depth,
                     lambda temp: prefix(temp, lo, half, depth+1),
                     lambda temp: prefix(temp, lo+half, half, depth+1))

    split = 1 << (width-1)
    top = selection[width-1]
    builder.x(top)
    prefix(top, 0, split, 0)
    builder.x(top)
    prefix(top, split, split, 0)
    return builder.finish_circuit()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, required=True)
    parser.add_argument("source", type=Path, help="Canonical-order component made by coarse_basis.py")
    parser.add_argument("destination", type=Path, help="New component directory")
    parser.add_argument("--batches", type=int, nargs="+",
                        help="Batch widths to test. The default tests every width fitting the 128-qubit compiler.")
    args = parser.parse_args()
    sys.path[:0] = [str(args.data / "kickmix"), str(args.data / "verifiers")]
    from dfthcsos.example_submission.angle_k_reference_circuit import batch_deltas, write_kmx_family
    from dfthcsos.scoreinfra.circuits import recover_words_from_circuits, read_circuit_family, register_layout
    from dfthcsos.verify import load_inputs, resource_costs

    if args.destination.exists():
        raise FileExistsError(args.destination)
    with np.load(args.source / "submission.npz", allow_pickle=False) as values:
        result = dict(values)
    source = load_inputs(result)
    bits = register_layout(read_circuit_family(args.source)).brot
    n = source.num_orbitals
    permutation, shapes = pair_blocks(n)
    if source.w.shape[:2] != (1, len(permutation)-n):
        raise ValueError("Expected a complete pair basis on a single group.")
    take = permutation[n:] - n
    result["W"] = result["W"][:, take, :]
    result["U"] = result["U"][:, take, :]
    words = result["angle_words"] = result["angle_words"][permutation]
    price = np.inf
    trials = []
    address_workspace = 2 * (len(words) - 1).bit_length() - 1
    batches = args.batches if args.batches is not None else range(1, (128 - address_workspace) // bits + 1)
    for batch in batches:
        if batch < 1 or address_workspace + batch * bits > 128:
            raise ValueError(f"Invalid batch or required angle workspace exceeds the cap: {batch}")
        circuits = [build(delta, shapes, bits) for delta in batch_deltas(words, batch)]
        recovered, _, gates = recover_words_from_circuits(
            circuits, num_vectors=len(words), num_angles=n-1, shots_per_address=1, seed=42077)
        if not np.array_equal(recovered, words):
            raise ValueError(f"Failed the word check at batch size {batch}.")
        costs = resource_costs(source, circuits, bits, gates)
        trial = {key: costs[key] for key in ("angles_toffoli_per_pass", "toffoli", "qubits")}
        trials.append({"batch": batch, **trial})
        product = costs["toffoli"] * costs["qubits"]
        if product < price:
            best, price, best_batch = circuits, product, batch
    args.destination.mkdir(parents=True)
    np.savez_compressed(args.destination / "submission.npz", **result)
    write_kmx_family(best, args.destination, format="kmb", overwrite=False)
    print(json.dumps({"dyadic_blocks": len(shapes), "addresses": len(words),
                      "selected_batch": best_batch, "trials": trials}, indent=2))


if __name__ == "__main__":
    main()
