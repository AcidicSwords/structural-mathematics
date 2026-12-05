"""Fit an exact fixed-tree orbital gauge to paid products in the public five-word loader."""

import argparse
import io
import json
from pathlib import Path
import zipfile

import numpy as np

from check_total_xor import prove
from native_product_rank import native_ops, pack, simulate
from projective_tree import active_nodes, reconstruct, tree_nodes
from total_xor_frame import CACHE, PAIRS, compile_frame, frame, minimum_changes


def add_equation(system, row, bit):
    while row:
        pivot = row.bit_length() - 1
        if pivot not in system:
            system[pivot] = (row, bit)
            return True
        other, rhs = system[pivot]
        row ^= other
        bit ^= rhs
    return bit == 0


def solution(system):
    x = 0
    for pivot, (row, rhs) in sorted(system.items()):
        if ((row & x).bit_count() ^ rhs) & 1:
            x |= 1 << pivot
    return x


def read_source(archive):
    import kickmix

    with zipfile.ZipFile(archive) as bundle:
        with np.load(io.BytesIO(bundle.read("dfthcsos/submission.npz"))) as data:
            params = dict(data)
        n = params["U"].shape[-1] + np.prod(params["W"].shape[:2])
        address = np.arange(n)
        previous = [0] * 35
        programs, words = [], []
        for k in range(15):
            source = io.BytesIO(bundle.read(f"dfthcsos/angle_k_{k}.kmb"))
            circuit = kickmix.Circuit.from_file(source, "kmb")
            text = io.BytesIO()
            circuit.to_file(text, "kmx")
            raw = text.getvalue()
            current, _, _ = simulate(native_ops(raw), address, previous, 11, 128)
            batch = np.zeros((n, 5), dtype=int)
            for i, truth in enumerate(current):
                bits = np.unpackbits(
                    np.frombuffer(truth.to_bytes((n + 7) // 8, "little"), np.uint8),
                    bitorder="little",
                )
                batch[:, i // 7] |= bits[:n].astype(int) << (i % 7)
            programs.append(raw)
            words.append(batch)
            previous = current
        return params, programs, np.concatenate(words, axis=1)


def sign_schedules(edges, programs):
    children, _ = tree_nodes(edges)
    equations = []
    for i, (left, right) in enumerate(children):
        left = 0 if left < 76 else 1 << (left - 76)
        right = 0 if right < 76 else 1 << (right - 76)
        equations.append((left ^ right, (1 << i) ^ left))

    available = [set()]
    for program in programs[1:]:
        _, _, events, rows, _ = frame(program)
        moves, _ = minimum_changes(events, rows, fold_z_phases=True)
        available.append({j for group in moves.values() for j, _ in group})
    schedules = {}
    for feature in (3, 4):
        system = {}

        def impose(row, rhs):
            if not add_equation(system, row, rhs):
                raise ValueError("No physical half-turn gauge for these frame switches")

        for same_sign, _ in equations:
            impose(same_sign, 0)
        for i in range(5):
            impose(equations[i][1], int(i == feature))
        for k in range(1, 15):
            if feature not in available[k]:
                for i in range(5):
                    impose(equations[5 * k + i][1] ^ equations[5 * k + i - 5][1], 0)
        signs = solution(system)
        flips = [(h & signs).bit_count() % 2 for _, h in equations]
        schedules[feature] = [
            sum(flips[5 * k + i] << i for i in range(5)) for k in range(15)
        ]
    return schedules


def build(archive, destination, joint_quadratic=False):
    import kickmix

    params, programs, source = read_source(archive)
    address = np.arange(len(source))
    schedules = sign_schedules(params["tree_edges"], programs)
    reconstructed = source.copy()
    previous = np.zeros((len(source), 5), dtype=int)
    destination.mkdir(parents=True, exist_ok=False)
    counts = []
    for k, raw in enumerate(programs):
        words = reconstructed[:, k * 5 : k * 5 + 5]
        extra = {}
        for j, masks in schedules.items():
            a, b = PAIRS[j]
            gamma = ((address >> a) & (address >> b)) & 1
            for lane in range(5):
                if masks[k] >> lane & 1:
                    words[:, lane] ^= 64 * gamma
            transition = masks[k] ^ (masks[k - 1] if k else 0)
            extra[j] = sum(1 << CACHE[i] for i in range(5) if transition >> i & 1)
        if k:
            text = compile_frame(raw, fold_z_phases=True, output_gauge=extra, joint_quadratic=joint_quadratic)
        else:
            text = raw.decode()
            for gate in ("CCX q0 q3 q38\n", "CCX q1 q3 q45\n"):
                if text.count(gate) != 1:
                    raise ValueError("Boot template has a different final cache write")
                text = text.replace(gate, "")
        delta = words ^ previous
        expected = [pack((delta[:, i // 7] >> (i % 7)) & 1) for i in range(35)]
        if not prove(text.encode(), address, expected):
            raise ValueError(f"Full XOR identity failed for batch {k}")
        previous = words
        circuit = kickmix.Circuit(text)
        circuit.to_file(str(destination / f"angle_k_{k}.kmb"), "kmb")
        counts.append(int(circuit.operation_statistics().num_toffoli_like))
    old = reconstruct(source, params["tree_edges"])
    new = reconstruct(reconstructed, params["tree_edges"])
    signs = np.sign(np.sum(old * new, axis=1))
    error = float(np.max(np.abs(old - signs[:, None] * new)))
    if error > 1e-13:
        raise ValueError("Physical projector check failed")
    params["angle_words"] = reconstructed
    np.savez(destination / "submission.npz", **params)
    return {
        "all_target_certificates": len(counts),
        "per_window_paid": counts,
        "static_total": sum(counts),
        "different_words": int(np.count_nonzero(source != reconstructed)),
        "projector_coordinate_discrepancy": error,
        "schedules": schedules,
    }


def terminal_products(raw, incoming):
    n = len(incoming)
    a = np.arange(n)
    registers = (
        [pack((a >> i) & 1) for i in range(11)]
        + [pack((incoming[:, i // 7] >> (i % 7)) & 1) for i in range(35)]
        + [0] * 82
    )
    labels = [0] * 128
    live = []
    used = 0
    for line in raw.decode().splitlines():
        op, *args = line.split()
        wires = [int(x[1:]) for x in args if x.startswith("q")]
        if op == "X":
            registers[wires[0]] ^= (1 << n) - 1
        elif op == "CX":
            x, y = wires
            registers[y] ^= registers[x]
            labels[y] ^= labels[x]
        elif op == "CCX":
            x, y, z = wires
            used |= labels[x] | labels[y]
            product = registers[x] & registers[y]
            registers[z] ^= product
            labels[z] ^= 1 << len(live)
            live.append(product)
        elif op == "HMR":
            z = wires[0]
            used |= labels[z]
            labels[z] = registers[z] = 0
        elif op in ("Z", "CZ", "CCZ"):
            for z in wires:
                used |= labels[z]
        elif op not in ("REGISTER", "APPEND_TO_REGISTER"):
            raise ValueError(f"Unsupported native operation {op}")
    outputs = []
    for j, feature in enumerate(live):
        if used >> j & 1:
            continue
        direction = sum((labels[11 + i] >> j & 1) << i for i in range(35))
        if direction:
            outputs.append((j, direction, feature))
    return outputs, live


def null_support(system, size):
    """Coordinates that vary in at least one homogeneous solution."""
    possible = 0
    for free in set(range(size)) - set(system):
        vector = 1 << free
        for j, (row, _) in sorted(system.items()):
            if (row & vector).bit_count() & 1:
                vector |= 1 << j
        possible |= vector
    return possible


def certify(archive):
    params, programs, words = read_source(archive)
    active = active_nodes(words, params["tree_edges"])
    n = len(words)
    results = []
    for k, program in enumerate(programs):
        previous = words[:, 5 * k - 5 : 5 * k] if k else np.zeros((n, 5), dtype=int)
        terminal, all_products = terminal_products(program, previous)
        system = {}
        forced = set()
        terminal_mask = (1 << len(terminal)) - 1
        first_plane = None
        features = np.array(
            [
                np.unpackbits(
                    np.frombuffer(f.to_bytes((n + 7) // 8, "little"), np.uint8),
                    bitorder="little",
                )[:n]
                for f in all_products
            ],
            dtype=np.uint8,
        )
        all_rows = [pack(bits) for bits in features.T]
        packed_rows = [pack(bits) for bits in features[[j for j, _, _ in terminal]].T]
        masks = dict.fromkeys(
            [
                1,
                2,
                3,
                4,
                6,
                7,
                8,
                12,
                14,
                15,
                16,
                24,
                28,
                30,
                31,
                32,
                48,
                56,
                60,
                62,
                63,
                *range(1, 64),
            ]
        )
        for mask in masks:
            for lane in range(5):
                active_gates = sum(
                    ((mask & (v >> (7 * lane))).bit_count() % 2) << j
                    for j, (_, v, _) in enumerate(terminal)
                )
                if not active_gates:
                    continue
                pos = 5 * k + lane
                visits = [pos] if not k else [pos, pos - 5]
                rigid = np.ones(n, dtype=bool)
                for t in visits:
                    sign_mask = (words[:, t] ^ (-words[:, t] % 128)) & mask
                    rigid &= active[:, t] & np.array(
                        [int(v).bit_count() % 2 == 0 for v in sign_mask]
                    )
                high = (n + 15) // 16
                parent = list(range(high + 16))
                potential = [0] * len(parent)
                coefficients = {}

                def find(node):
                    value = 0
                    while node != parent[node]:
                        value ^= potential[node]
                        node = parent[node]
                    return node, value

                for a in np.flatnonzero(rigid):
                    h, x = find(a // 16)
                    low, y = find(high + a % 16)
                    two_observations = (active_gates & packed_rows[a]) | (
                        all_rows[a] << len(terminal)
                    )
                    relation = two_observations ^ x ^ y
                    if h == low:
                        add_equation(system, relation & terminal_mask, 0)
                        add_equation(coefficients, relation >> len(terminal), 0)
                    else:
                        parent[low], potential[low] = h, relation
                ambiguous = null_support(coefficients, len(all_products))
                for j, (gate, _, _) in enumerate(terminal):
                    if (active_gates >> j & 1) and not (ambiguous >> gate & 1):
                        forced.add(gate)
            if mask == 1:
                first_plane = len(system)
            if len(system) == len(terminal) and len(forced) == len(terminal):
                break
        possible = null_support(system, len(terminal))
        results.append(
            {
                "window": k,
                "terminal_products": len(terminal),
                "first_plane_rank": first_plane,
                "full_constraint_rank": len(system),
                "possible_deletion_source_indices": [
                    gate for j, (gate, _, _) in enumerate(terminal) if possible >> j & 1
                ],
                "forced_with_arbitrary_output_remapping": len(forced),
                "unforced_with_arbitrary_output_remapping": [
                    gate for gate, _, _ in terminal if gate not in forced
                ],
            }
        )
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("portfolio", type=Path)
    parser.add_argument("--build", type=Path, help="Fresh component directory")
    parser.add_argument("--joint-quadratic", action="store_true", help="Minimize simultaneous cache products exactly")
    args = parser.parse_args()
    result = (
        build(args.portfolio, args.build, joint_quadratic=args.joint_quadratic) if args.build else certify(args.portfolio)
    )
    print(json.dumps(result, indent=2))
