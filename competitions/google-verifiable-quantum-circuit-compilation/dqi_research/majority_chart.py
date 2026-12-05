"""Construct and test the exact DQI majority subspace using the organizer's field and SDK."""

import argparse
from io import BytesIO
from hashlib import sha256
import json
from math import comb
from pathlib import Path

import kickmix as km
import numpy as np
from dqi import verify_submission_dqi as host

Q, N, M = 4096, 70, 4095
T = N // 2
POSITIONS = [(19 + 53 * j) % M for j in range(N + 1)]
SEED = 1839443


def relation(f):
    points = [f.pow(f.primitive_element, j) for j in POSITIONS]
    weights = []
    for j, x in enumerate(points):
        den = x
        for k, y in enumerate(points):
            if j != k:
                den = f.mul(den, x ^ y)
        weights.append(int(f.invert(den)))
    columns = [
        [int(f.mul(w, f.pow(x, i))) for i in range(1, N + 1)]
        for w, x in zip(weights, points)
    ]
    assert np.bitwise_xor.reduce(np.array(columns), axis=0).tolist() == [0] * N
    return weights, columns


def basis(columns):
    # Gauss--Jordan row additions on the 840-by-70 matrix of physical inputs.
    rows = [
        sum(((col[i] >> k) & 1) << j for j, col in enumerate(columns[:N]))
        for i in range(N)
        for k in range(12)
    ]
    ops = []

    def cx(a, b):
        ops.append(f"CX q{a} q{b}")
        rows[b] ^= rows[a]

    for j in range(N):
        pivot = next(i for i in range(j, len(rows)) if rows[i] >> j & 1)
        if pivot != j:
            cx(pivot, j)
            cx(j, pivot)
            cx(pivot, j)
        for i in range(len(rows)):
            if i != j and rows[i] >> j & 1:
                cx(j, i)
    assert rows == [1 << j for j in range(N)] + [0] * (840 - N)
    return ops


def register_lines():
    for i in range(N + M):
        physical = "q" if i < N else "b"
        name = f"S{i}" if i < N else f"E{i - N}"
        start = 12 * (i if i < N else i - N)
        for j in range(start, start + 12):
            yield f"APPEND_TO_REGISTER {physical}{j} r{i}"
        yield f'REGISTER r{i} "{name}"'


def build(columns, weights, dimension):
    ops = list(register_lines())
    frame = basis(columns)
    ops.extend(frame)
    bits = list(range(dimension))
    threshold = T + 1 - (3 if dimension == 65 else 0)
    cleanup = []
    fresh = N
    measured_bit = M * 12
    parity_bit = measured_bit + 1
    ops.append(f"BIT_STORE0 b{parity_bit}")
    for j, (pos, w) in enumerate(zip(POSITIONS, weights)):
        for k in range(12):
            if w >> k & 1:
                if j < N:
                    ops.append(f"Z q{j} if b{12 * pos + k}")
                ops.append(f"BIT_INVERT b{parity_bit} if b{12 * pos + k}")
    ops.append(f"PUSH_CONDITION if b{parity_bit}")
    while len(bits) > 3:
        # floor((weight + threshold % 2) / 2) >= ceil(threshold / 2).
        carries = []
        while len(bits) >= 2:
            a, b = bits.pop(), bits.pop()
            c = bits.pop() if bits else None
            s, k = fresh, fresh + 1
            fresh += 2
            summands = [a, b] if c is None else [a, b, c]
            linear_sum = [f"CX q{v} q{s}" for v in summands] if c is not None else []
            ops.extend(linear_sum)
            if c is None:
                forms, u, v = [], a, b
                extra = [a, b] if threshold % 2 else []
            else:
                forms, u, v = [f"CX q{a} q{b}", f"CX q{a} q{c}"], b, c
                extra = [a]
            linear = [f"CX q{x} q{k}" for x in extra]
            ops.extend([*forms, f"CCX q{u} q{v} q{k}", *reversed(forms), *linear])
            # X-basis erasure of k introduces its Boolean function as a sign
            # when the outcome is one. Reapply its linear and quadratic parts.
            erase = [f"HMR q{k} b{measured_bit}"]
            erase += [f"Z q{x} if b{measured_bit}" for x in extra]
            erase += [
                *forms,
                f"CZ q{u} q{v} if b{measured_bit}",
                *reversed(forms),
                *reversed(linear_sum),
            ]
            cleanup.append(erase)
            if c is not None:
                bits.append(s)
            carries.append(k)
        if bits and threshold % 2:
            carries.extend(bits)
        bits = carries
        threshold = (threshold + 1) // 2
    assert fresh <= 840 and len(bits) == 3 and threshold == 2
    a, b, c = bits
    ops.extend((f"CZ q{a} q{b}", f"CZ q{a} q{c}", f"CZ q{b} q{c}"))
    for layer in reversed(cleanup):
        ops.extend(layer)
    ops.append("POP_CONDITION")
    ops.extend(reversed(frame))
    source = "\n".join(ops) + "\n"
    return km.Circuit.from_file(BytesIO(source.encode()), format="kmx"), dict(
        frame_cx_one_way=len(frame),
        adders=len(cleanup),
        internal_syndrome_bits=fresh - N,
        kmx_sha256=sha256(source.encode()).hexdigest(),
    )


def phases_and_shots(f, weights, columns, dimension):
    rng = np.random.default_rng(SEED)
    repeats = 4
    masks = rng.integers(0, Q, size=(repeats * (dimension + 1), M), dtype=np.int64)
    spec = host.ProblemSpecDQI.benchmark_instance()
    tables = host.FieldTables(f)
    syndromes = np.zeros((len(masks), N), dtype=np.int64)
    phases = np.zeros(len(masks), dtype=bool)
    for row, mask in enumerate(masks):
        requested = row % (dimension + 1)
        indexes = sorted(rng.choice(dimension, size=requested, replace=False).tolist())
        if dimension == 65:
            indexes += [65, 66, 67]
        weight = len(indexes)
        active = indexes if weight <= T else sorted(set(range(N + 1)) - set(indexes))
        mb = [int(mask[pos] & w).bit_count() & 1 for pos, w in zip(POSITIONS, weights)]
        if (sum(mb) & 1) != row // (dimension + 1) % 2:
            mask[POSITIONS[-1]] ^= weights[-1] & -weights[-1]
            mb[-1] ^= 1
        expected = sum(mb[j] for j in indexes) & 1
        if weight > T:
            expected ^= sum(mb) & 1
        if active:
            vals = np.array([weights[j] for j in active])
            pos = np.array([POSITIONS[j] for j in active])
            exps = (
                tables.log[vals][None, :] + np.arange(1, N + 1)[:, None] * pos[None, :]
            ) % M
            syndromes[row] = np.bitwise_xor.reduce(tables.antilog[exps], axis=1)
            phases[row] = sum(int(z).bit_count() for z in (vals & mask[pos])) & 1
        assert int(phases[row]) == expected
        syn = (
            np.bitwise_xor.reduce(np.array([columns[j] for j in indexes]), axis=0)
            if indexes
            else np.zeros(N)
        )
        assert np.array_equal(syndromes[row], syn)
    return spec, (syndromes, masks, phases)


def execute(circ, spec, shots, seed):
    s, m, phase = shots
    qs, bs, anc = host.validate_registers(circ, spec)
    sim = km.Simulator(len(s), counting_operations=True, seed=seed)
    sim.use_same_registers_as(circ)
    bits = host.to_bits(s, 12)
    sim.write_across_shots(km.array(qs), bits)
    sim.write_across_shots(km.array(bs), host.to_bits(m, 12))
    sim.do(circ)
    val_err = np.any(bits != sim.read_across_shots(km.array(qs)), axis=0)
    if len(anc):
        val_err |= np.any(sim.read_across_shots(anc), axis=0)
    bad_sign = sim.read_phase_flipped_across_shots() != phase
    return dict(
        shots=len(s),
        wrong_values=int(sum(val_err)),
        wrong_phase_among_restored=int(sum(bad_sign & ~val_err)),
        charged_gates_per_shot=sim.operation_statistics().num_toffoli_like / len(s),
    )


def majority_degree(dimension):
    threshold = T + 1 - (3 if dimension == 65 else 0)
    coeff = [
        k for k in range(threshold, dimension + 1) if comb(k - 1, threshold - 1) % 2
    ]
    for h in range(dimension + 1):
        assert sum(comb(h, k) for k in coeff if k <= h) % 2 == int(h >= threshold)
    return coeff


def kernel_atlas(f):
    """Build 4,025 independent minimum-support relations on a fixed field basis."""
    tables = host.FieldTables(f)
    lo, ex = tables.log, tables.antilog
    base = np.array(POSITIONS[:N], dtype=np.int64)
    other = np.array(sorted(set(range(M)) - set(base)), dtype=np.int64)
    x = tables.antilog[base]
    z = tables.antilog[other]
    # normalized relation has coefficient one at the extra point
    denlog = np.array(
        [int(lo[v]) + sum(int(lo[v ^ u]) for u in x if u != v) for v in x],
        dtype=np.int64,
    )
    differences = lo[x[:, None] ^ z[None, :]]
    numer = lo[z] + np.sum(differences, axis=0, dtype=np.int64)
    wlog = (numer[None, :] - differences - denlog[:, None]) % M
    for i in range(1, N + 1):
        synd = np.bitwise_xor.reduce(ex[(wlog + i * base[:, None]) % M], axis=0)
        assert np.array_equal(synd, ex[(i * other) % M])
    denom, num = comb(M, T), comb(N + 1, T)
    return dict(
        relations=len(other),
        syndrome_coordinates_checked=len(other) * N,
        independent_binary_relations=12 * len(other),
        kernel_field_dimension=M - N,
        all_fixed_support_charts_needed_to_cover_weight_35_at_least=(denom + num - 1)
        // num,
        probability_fixed_71_locations_cover_weight_35=num / denom,
        domain_binary_syndromes=2**N,
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--emit", type=Path)
    p.add_argument("--comparison", type=Path)
    p.add_argument("--dimension", type=int, choices=(65, 70), default=65)
    args = p.parse_args()
    for out in (args.output, args.emit):
        if out is not None and out.exists():
            raise FileExistsError(out)
    f = km.GF2Field(12)
    weights, cols = relation(f)
    spec, shots = phases_and_shots(f, weights, cols, args.dimension)
    circ, receipt = build(cols, weights, args.dimension)
    receipt.update(
        positions=POSITIONS,
        weights=weights,
        dimension=args.dimension,
        threshold_anf_degrees=majority_degree(args.dimension),
        field_modulus=int(f.modulus),
        seed=SEED,
        physical_qubits=circ.num_qubits,
        operations=len(circ),
        static_paid=circ.operation_statistics().num_toffoli_like,
    )
    if args.emit:
        circ.to_file(str(args.emit), format="kmb")
        receipt["kmb_sha256"] = sha256(args.emit.read_bytes()).hexdigest()
        circ = km.Circuit.from_file(str(args.emit), format="kmb")
    receipt["conditional"] = execute(circ, spec, shots, SEED)
    assert not (
        receipt["conditional"]["wrong_values"]
        or receipt["conditional"]["wrong_phase_among_restored"]
    )
    for flag in (0, 1):
        selection = np.arange(len(shots[0])) // (args.dimension + 1) % 2 == flag
        result = execute(
            circ, spec, tuple(x[selection] for x in shots), SEED + 10 + flag
        )
        assert not (result["wrong_values"] or result["wrong_phase_among_restored"])
        assert result["charged_gates_per_shot"] == flag * receipt["static_paid"]
        receipt[f"mask_parity_{flag}"] = result
    outside = host.sample_shots(
        spec, host.FieldTables(f), np.random.default_rng(SEED + 1), 256
    )
    receipt["organizer_distribution_control"] = execute(circ, spec, outside, SEED + 2)
    assert (
        receipt["organizer_distribution_control"]["wrong_values"]
        + receipt["organizer_distribution_control"]["wrong_phase_among_restored"]
        > 0
    )
    if args.comparison:
        h = sha256()
        with args.comparison.open("rb") as fp:
            for chunk in iter(lambda: fp.read(1 << 20), b""):
                h.update(chunk)
        comparison = km.Circuit.from_file(str(args.comparison))
        receipt["previous_on_same_chart"] = execute(comparison, spec, shots, SEED)
        receipt["previous_sha256"] = h.hexdigest()
    receipt["host_verifier_sha256"] = sha256(
        Path(host.__file__).read_bytes()
    ).hexdigest()
    receipt["kernel_atlas"] = kernel_atlas(f)
    with args.output.open("x", encoding="utf-8") as fp:
        json.dump(receipt, fp, indent=2)
        fp.write("\n")
    print(
        json.dumps(
            {k: v for k, v in receipt.items() if k not in ("weights", "positions")}
        )
    )


if __name__ == "__main__":
    main()
