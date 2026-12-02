"""Rebuild the sparse FeMoCo transition inside the last shared public ANGLE loader."""
import argparse
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys

import numpy as np

from compile_even_words import factor_table


def bitset(values):
    return int.from_bytes(np.packbits(values, bitorder="little").tobytes(), "little")


class LinearFeatures:
    """Find an XOR of active wires and a possible constant for a given address function."""

    def __init__(self, size):
        self.pivots = {}
        self.add((1 << size) - 1, -1)

    def reduce(self, truth, wires):
        for pivot in sorted(self.pivots, reverse=True):
            if truth & (1 << pivot):
                row, representation = self.pivots[pivot]
                truth ^= row
                wires = wires ^ representation
        return truth, wires

    def add(self, truth, wire):
        residual, wires = self.reduce(truth, {wire})
        if residual:
            self.pivots[residual.bit_length() - 1] = residual, wires

    def expression(self, truth):
        residual, wires = self.reduce(truth, set())
        if residual:
            raise ValueError("The requested truth function lies outside the active wire span.")
        return wires - {-1}, -1 in wires


def controls(left, right):
    """Temporarily place two nonconstant independent affine forms on distinct wires."""
    a, ca = left
    b, cb = right
    qa = min(a)
    dependent = qa in b
    remainder = b ^ a if dependent else b
    if not remainder:
        raise ValueError("Dependent product controls in the published decomposition.")
    qb = min(remainder)
    pre = [f"CX q{q} q{qa}" for q in sorted(a - {qa})]
    if ca:
        pre.append(f"X q{qa}")
    pre.extend(f"CX q{q} q{qb}" for q in sorted(remainder - {qb}))
    if dependent:
        pre.append(f"CX q{qa} q{qb}")
    if cb ^ (dependent and ca):
        pre.append(f"X q{qb}")
    return pre, qa, qb


@dataclass
class CachedProduct:
    wire: int
    preparation: list
    left: int
    right: int

    def erase(self, operations):
        operations.extend(self.preparation)
        operations.extend((f"HMR q{self.wire} b0", f"CZ q{self.left} q{self.right} if b0"))
        operations.extend(reversed(self.preparation))


def native_final(original, size, data, transition=None):
    import kickmix as km

    if transition is not None and len(transition) != size:
        raise ValueError("The replacement plane must cover every valid address.")
    addresses = np.arange(size)
    banks, columns = addresses >> 4, addresses & 15
    active = LinearFeatures(size)
    registers = original.register_data
    selection = [q.id for q in registers["selection"]]
    words = [q.id for j in range(5) for q in registers[f"word_{j}"]]
    reserve = iter(sorted(set(range(128)) - set(selection + words)))
    operations = [line for line in str(original).splitlines() if "REGISTER" in line]
    wires = [-1]
    truths = [(1 << size) - 1]

    def track(wire, truth):
        wires.append(wire)
        truths.append(truth)
        active.add(truth, wire)

    def cache(x, y, track_result=True):
        pre, qa, qb = controls(active.expression(x), active.expression(y))
        wire = next(reserve)
        operations.extend(pre + [f"CCX q{qa} q{qb} q{wire}"] + pre[::-1])
        if track_result:
            track(wire, x & y)
        else:
            wires.append(wire)
            truths.append(x & y)
        return CachedProduct(wire, pre, qa, qb)

    for digit, wire in enumerate(selection):
        track(wire, bitset((addresses >> digit) & 1))
    pairs = ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3))
    for slot, (a, b) in enumerate(pairs):
        qa, qb = words[7 * slot + 5:7 * slot + 7]
        operations.append(f"CX q{qa} q{qb}")
        track(qb, bitset(((columns >> a) & (columns >> b)) & 1))
    high = [bitset((banks >> k) & 1) for k in range(7)]

    def parity(indices, values):
        result = 0
        for i in indices:
            if i != 255:
                result ^= values[i]
        return result

    basis_cache = []
    for row in data["ands"]:
        a, b = parity(row[:3], high), parity(row[3:], high)
        basis_cache.append(cache(a, b))
        high.append(a & b)
    low = [bitset((columns >> k) & 1) for k in range(4)]
    for digits, other in (((2,), 3), ((0, 1), 2), ((0, 1), 3), ((0, 2), 3),
                          ((1, 2), 3), ((0, 1, 2), 3)):
        lhs = truths[0]
        for digit in digits:
            lhs &= low[digit]
        basis_cache.append(cache(lhs, low[other]))
    bridges = []
    for i, table in enumerate(data["bank_bridges"]):
        column = data["bridge_columns"][int(i >= len(data["bank_bridges"]) - 4)]
        bridges.append(cache(bitset(columns == column), bitset(table[banks]), track_result=False))

    live_outputs = [w for i, w in enumerate(words) if i % 7 != 6]
    def selected(bits):
        return {wires[i] for i in np.flatnonzero(bits) if i}, bool(bits[0])

    for u, v, mask in zip(data["left"], data["right"], data["mask"], strict=True):
        targets = [live_outputs[i] for i in np.flatnonzero(mask) if transition is None or i != 13]
        if targets:
            pre, qa, qb = controls(selected(u), selected(v))
            fan = [f"CX q{targets[0]} q{q}" for q in targets[1:]]
            operations.extend(pre + fan + [f"CCX q{qa} q{qb} q{targets[0]}"] + fan[::-1] + pre[::-1])
    for i, (wire, row) in enumerate(zip(live_outputs, data["linear"], strict=True)):
        if transition is not None and i == 13:
            continue
        support, constant = selected(row)
        operations.extend(f"CX q{q} q{wire}" for q in sorted(support))
        if constant:
            operations.append(f"X q{wire}")
    for item in reversed(bridges):
        item.erase(operations)

    products = []
    if transition is not None:
        # One fresh bank feature completes the high-address span, using a released bridge qubit.
        qa, qb, extra = wires[5], wires[17], bridges[-1].wire
        operations.append(f"CCX q{qa} q{qb} q{extra}")
        active.add(truths[5] & truths[17], extra)
        table = np.zeros(((size + 15) // 16, 16), dtype=np.uint8)
        table.ravel()[:size] = transition
        remainder = size % 16
        if remainder:
            closest = np.argmin(np.count_nonzero(table[:-1, :remainder] != table[-1, :remainder], axis=1))
            table[-1, remainder:] = table[closest, remainder:]
        affine, products = factor_table(table)

        def on_address(form):
            h, l = form
            bank_bits = np.array([(h >> i) & 1 for i in range(len(table))], dtype=np.uint8)
            column_bits = np.array([(l >> i) & 1 for i in range(16)], dtype=np.uint8)
            return active.expression(bitset(bank_bits[banks] ^ column_bits[columns]))

        target = live_outputs[13]
        for lhs, rhs in products:
            pre, x, y = controls(on_address(lhs), on_address(rhs))
            operations.extend(pre + [f"CCX q{x} q{y} q{target}"] + pre[::-1])
        support, constant = on_address(affine)
        operations.extend(f"CX q{wire} q{target}" for wire in sorted(support))
        if constant:
            operations.append(f"X q{target}")
        operations.extend((f"HMR q{extra} b0", f"CZ q{qa} q{qb} if b0"))
    for item in reversed(basis_cache):
        item.erase(operations)
    for slot in reversed(range(5)):
        qa, qb = words[7 * slot + 5:7 * slot + 7]
        operations.append(f"CX q{qa} q{qb}")
    return km.Circuit("\n".join(operations)), len(products)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("source", type=Path, help="Pinned source dfthcsos/submission.npz")
    parser.add_argument("loaders", type=Path, help="Published optimized KMB family")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    if args.destination.exists():
        raise FileExistsError(args.destination)
    if hashlib.sha256(args.source.read_bytes()).hexdigest() != "33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec":
        raise ValueError("Expected the published seven-bit source factorization.")
    sys.path[:0] = [str(args.data / "kickmix"), str(args.data / "verifiers")]
    from dfthcsos.example_submission.angle_k_reference_circuit import write_kmx_family
    from dfthcsos.scoreinfra.circuits import read_circuit_family, recover_words_from_circuits
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors
    from dfthcsos.verify import evaluate_words, load_inputs, passes_accuracy

    with np.load(args.source, allow_pickle=False) as archive:
        params = dict(archive)
    family = list(read_circuit_family(args.loaders))
    words = params["angle_words"].copy()
    with np.load(Path(__file__).with_name("native_plane_update.npz"), allow_pickle=False) as patch:
        rows = patch["changed_rows"]
        if len(np.unique(rows)) != 215 or np.any(rows < 76) or np.any(rows >= len(words)):
            raise ValueError("Expected the pinned 215 distinct two-body rows.")
        words[rows, 72] ^= 2
        params["W"] += patch["weight_delta"]
        params["H2_I"] += patch["identity_delta"]
        transition = ((words[:, 72] ^ words[:, 67]) >> 1) & 1
        family[-1], mixed = native_final(family[-1], len(words), patch, transition)
    params["angle_words"] = words
    vectors = reconstruct_u_vectors(words / 64, params["tree_edges"])
    params["U"] = vectors[76:].reshape(*params["W"].shape[:2], 76)
    metrics = evaluate_words(load_inputs(params), words, params["tree_edges"], 7)
    if not passes_accuracy(metrics):
        raise ValueError(metrics)
    recovered, _, gates = recover_words_from_circuits(
        family, num_vectors=len(words), num_angles=75, shots_per_address=2, seed=44163)
    if not np.array_equal(recovered, words):
        raise ValueError("The decoded ANGLE words disagree with the fitted Hamiltonian.")
    args.destination.mkdir(parents=True)
    np.savez_compressed(args.destination / "submission.npz", **params)
    write_kmx_family(family, args.destination, format="kmb", overwrite=False)
    print(json.dumps({"changed_rows": len(rows), "paid_mixed_products": mixed, "extra_bank_product": 1,
                      "forward_toffolis": gates / 2, "metrics": metrics}, indent=2))


if __name__ == "__main__":
    main()
