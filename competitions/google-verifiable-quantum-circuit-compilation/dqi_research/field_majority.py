"""Compile the DQI phase for all field amplitudes on a fixed set of 71 sites."""

import argparse
from hashlib import sha256
from io import BytesIO
import json
from math import comb
from pathlib import Path

import kickmix as km
import numpy as np
from dqi import verify_submission_dqi as host

from majority_chart import M, N, POSITIONS, Q, T, execute, register_lines, relation

B = 12
WIDTH = B * N
SEED = 942573


def coordinate_frame(f, columns):
    """Synthesize the inverse of the binary expansion of the normalized Vandermonde."""
    tab = host.FieldTables(f)
    columns = np.asarray(columns[:N])
    exps = (
        tab.log[columns][:, None, :] + tab.log[1 << np.arange(B)][None, :, None]
    ) % M
    images = tab.antilog[exps].reshape(WIDTH, N)
    expanded = ((images.T[:, None, :] >> np.arange(B)[None, :, None]) & 1).reshape(
        WIDTH, WIDTH
    )
    rows = [
        int.from_bytes(raw, "little")
        for raw in np.packbits(expanded, axis=1, bitorder="little")
    ]
    ops = []

    def cx(a, b):
        rows[b] ^= rows[a]
        ops.append(f"CX q{a} q{b}")

    # Equal block patterns cancel with a single CNOT before the individual pivots.
    blocks = [(i, min(WIDTH, i + 6)) for i in range(0, WIDTH, 6)]
    for reverse in (False, True):
        for lo, hi in reversed(blocks) if reverse else blocks:
            seen = {}
            for i in range(hi - 1, -1, -1) if reverse else range(lo, WIDTH):
                pattern = (rows[i] >> lo) & ((1 << (hi - lo)) - 1)
                if pattern:
                    if pattern in seen:
                        cx(seen[pattern], i)
                    else:
                        seen[pattern] = i
            for j in range(hi - 1, lo - 1, -1) if reverse else range(lo, hi):
                if not rows[j] >> j & 1:
                    pivot = next(i for i in range(j + 1, WIDTH) if rows[i] >> j & 1)
                    cx(pivot, j)
                    cx(j, pivot)
                    cx(pivot, j)
                for i in range(j) if reverse else range(j + 1, WIDTH):
                    if rows[i] >> j & 1:
                        cx(j, i)
    assert rows == [1 << i for i in range(WIDTH)]
    return ops


def carry_phase(bits, threshold, measured):
    """Record only carries in clean qubits, overwriting one original bit for each sum."""
    ops, erasures = [], []
    bits = list(bits)
    while len(bits) > 3:
        carries = []
        while len(bits) >= 2:
            a, b = bits.pop(), bits.pop()
            c = bits.pop() if bits else None
            k = WIDTH + len(erasures)
            if c is None:
                u, v = a, b
                forms, sums = [], []
                linear = [a, b] if threshold % 2 else []
            else:
                u, v = b, c
                forms = [f"CX q{a} q{b}", f"CX q{a} q{c}"]
                sums = [f"CX q{b} q{a}", f"CX q{c} q{a}"]
                linear = [a]
                bits.append(a)
            ops.extend([*forms, f"CCX q{u} q{v} q{k}", *reversed(forms)])
            ops.extend(f"CX q{x} q{k}" for x in linear)
            ops.extend(sums)
            erase = [*reversed(sums), f"HMR q{k} b{measured}"]
            erase.extend(f"Z q{x} if b{measured}" for x in linear)
            erase.extend([*forms, f"CZ q{u} q{v} if b{measured}", *reversed(forms)])
            erasures.append(erase)
            carries.append(k)
        if threshold % 2:
            carries.extend(bits)
        bits = carries
        threshold = (threshold + 1) // 2
    assert len(bits) == 3 and threshold == 2
    a, b, c = bits
    ops.extend([f"CZ q{a} q{b}", f"CZ q{a} q{c}", f"CZ q{b} q{c}"])
    for erase in reversed(erasures):
        ops.extend(erase)
    return ops, len(erasures)


def build(f, weights, columns):
    frame = coordinate_frame(f, columns)
    ops = [*register_lines(), *frame]
    h = M * B
    pivot, coeff = h + B, h + 2 * B
    tmp, enabled, measured = h + 3 * B, h + 3 * B + 1, h + 3 * B + 2
    ops.extend(f"BIT_STORE0 b{h + k}" for k in range(B))
    for j, (w, pos) in enumerate(zip(weights, POSITIONS, strict=True)):
        for k in range(B):
            ops.append(f"BIT_STORE0 b{tmp}")
            v = int(f.mul(w, 1 << k))
            ops.extend(
                f"BIT_INVERT b{tmp} if b{B * pos + i}" for i in range(B) if v >> i & 1
            )
            ops.append(f"BIT_INVERT b{h + k} if b{tmp}")
            if j < N:
                ops.append(f"Z q{B * j + k} if b{tmp}")
    ops.append(f"BIT_STORE0 b{enabled}")
    for k in range(B):
        ops.append(f"BIT_STORE1 b{enabled} if b{h + k}")
    ops.append(f"PUSH_CONDITION if b{enabled}")
    projection = []
    # Select the highest active coefficient as the first coordinate of each word.
    for k in range(1, B):
        ops.extend([f"BIT_STORE0 b{pivot + k}", f"BIT_STORE1 b{pivot + k} if b{h + k}"])
        ops.extend(f"BIT_STORE0 b{pivot + k} if b{h + i}" for i in range(k + 1, B))
        ops.extend(
            [
                f"BIT_STORE0 b{coeff + k}",
                f"BIT_STORE1 b{coeff + k} if b{h + k}",
                f"PUSH_CONDITION if b{pivot + k}",
                f"BIT_STORE0 b{coeff + k}",
                f"BIT_STORE1 b{coeff + k} if b{h}",
                "POP_CONDITION",
            ]
        )
        projection.extend(
            f"SWAP q{B * j} q{B * j + k} if b{pivot + k}" for j in range(N)
        )
    for k in range(1, B):
        projection.extend(f"CX q{B * j + k} q{B * j} if b{coeff + k}" for j in range(N))
    majority, paid = carry_phase(range(0, WIDTH, B), T + 1, measured)
    ops.extend(
        [
            *projection,
            *majority,
            *reversed(projection),
            "POP_CONDITION",
            *reversed(frame),
        ]
    )
    src = ("\n".join(ops) + "\n").encode()
    circuit = km.Circuit.from_file(BytesIO(src), format="kmx")
    return circuit, dict(
        frame_cx_one_way=len(frame),
        clean_carries=paid,
        kmx_sha256=sha256(src).hexdigest(),
    )


def directed(f, weights):
    rng = np.random.default_rng(SEED)
    tables = host.FieldTables(f)
    basis = [[int(f.mul(w, 1 << k)) for k in range(B)] for w in weights]

    def dual(bits, j):
        return sum(((bits & v).bit_count() & 1) << k for k, v in enumerate(basis[j]))

    inverse = {dual(v, N): v for v in range(Q)}
    assert len(inverse) == Q
    cases = []
    for w in range(T + 1):
        for mode in range(8):
            mask = rng.integers(0, Q, size=M, dtype=np.int64)
            # At every positive weight exercise both zero and nonzero shifts.
            last = bool(w and mode % 2)
            chosen = list(map(int, rng.choice(N, w - int(last), replace=False)))
            if last:
                chosen.append(N)
            active = np.asarray([POSITIONS[j] for j in chosen], dtype=np.int64)
            amps = rng.integers(1, Q, size=w, dtype=np.int64)
            h = 0 if mode < 2 else 1 << (w % B) if mode < 4 else int(rng.integers(1, Q))
            mask[POSITIONS[-1]] = 0
            other = 0
            for j, pos in enumerate(POSITIONS[:N]):
                other ^= dual(int(mask[pos]), j)
            mask[POSITIONS[-1]] = inverse[h ^ other]
            lam = int(f.mul(int(amps[-1]), f.invert(weights[-1]))) if last else 0
            xi = [lam] * (N + 1)
            for j, val in zip(chosen, amps, strict=True):
                xi[j] ^= int(f.mul(int(val), f.invert(weights[j])))
            assert xi[-1] == 0 and xi.count(lam) >= T + 1
            correction = (lam & h).bit_count() & 1
            assert int(sum((v & h).bit_count() % 2 for v in xi) > T) == correction
            base = (
                sum(
                    (dual(int(mask[POSITIONS[j]]), j) & xi[j]).bit_count()
                    for j in range(N)
                )
                % 2
            )
            phase = sum(int(v).bit_count() for v in amps & mask[active]) % 2
            assert (base ^ correction) == phase
            exps = (
                np.arange(1, N + 1)[:, None] * active + tables.log[amps][None, :]
            ) % M
            syndrome = np.bitwise_xor.reduce(tables.antilog[exps], axis=1, initial=0)
            cases.append((syndrome, mask, phase, bool(h), correction))
    return cases


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--emit", type=Path, required=True)
    args = p.parse_args()
    if args.emit.exists() or args.output.exists():
        raise FileExistsError("Choose unused output paths")
    f = km.GF2Field(B)
    weights, columns = relation(f)
    circuit, receipt = build(f, weights, columns)
    circuit.to_file(str(args.emit), format="kmb")
    circuit = km.Circuit.from_file(str(args.emit), format="kmb")
    spec = host.ProblemSpecDQI.benchmark_instance()
    cases = directed(f, weights)
    receipt.update(
        field_modulus=int(f.modulus),
        positions=POSITIONS,
        seed=SEED,
        errors_in_domain=sum(comb(N + 1, i) * M**i for i in range(T + 1)),
        kmx_operations=len(circuit),
        physical_qubits=circuit.num_qubits,
        static_paid=circuit.operation_statistics().num_toffoli_like,
        kmb_sha256=sha256(args.emit.read_bytes()).hexdigest(),
        host_verifier_sha256=sha256(Path(host.__file__).read_bytes()).hexdigest(),
    )
    for flag in [False, True]:
        selected = [row for row in cases if row[3] == flag]
        shots = tuple(np.asarray([r[j] for r in selected]) for j in range(3))
        result = [execute(circuit, spec, shots, SEED + t) for t in (1, 2)]
        assert all(
            x["wrong_values"] == x["wrong_phase_among_restored"] == 0
            and x["charged_gates_per_shot"] == int(flag) * receipt["static_paid"]
            for x in result
        )
        receipt["nonzero_h" if flag else "zero_h"] = dict(
            tested_weights=list(range(T + 1)),
            majority_corrections=sum(r[4] for r in selected),
            replays=result,
        )
    outside = next(i for i in range(M) if i not in POSITIONS)
    masks = np.zeros((1, M), dtype=np.int64)
    masks[0, outside] = 1
    syndrome = host.FieldTables(f).antilog[(np.arange(1, N + 1) * outside) % M][None, :]
    result = execute(circuit, spec, (syndrome, masks, np.array([1])), SEED + 3)
    assert result["wrong_values"] == 0 and result["wrong_phase_among_restored"] == 1
    receipt["outside_unit_amplitude_mask"] = dict(position=outside, **result)
    with args.output.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(receipt, out, indent=2)
        out.write("\n")
    print(
        json.dumps(
            {k: receipt[k] for k in ("physical_qubits", "static_paid", "kmb_sha256")}
        )
    )


if __name__ == "__main__":
    main()
