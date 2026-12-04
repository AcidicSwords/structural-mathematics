"""Construct a two-point sign with no extra qubits and replay a full reduced decoder."""

import argparse
from hashlib import sha256
from io import BytesIO
from itertools import combinations
import json
from pathlib import Path
from random import Random

import kickmix as km
import numpy as np
from dqi import verify_submission_dqi as host

from majority_chart import M, N, register_lines

SEED = 2638162


def ccx(a, b, c):
    return f"CCX q{a} q{b} q{c}"


def ladder(xs, dirty, target=None):
    """Dirty AND into target, or a diagonal AND sign when target is None."""
    xs = list(xs)
    terminal = 2 if target is not None else 3
    assert len(xs) >= terminal
    if len(xs) == terminal:
        return [
            ccx(*xs, target)
            if target is not None
            else "CCZ " + " ".join(f"q{x}" for x in xs)
        ]
    work = list(dirty[: len(xs) - terminal])
    assert len(work) == len(xs) - terminal and not set(work) & set(xs)
    gates = [ccx(xs[0], xs[1], work[0])]
    gates.extend(ccx(w, x, z) for w, x, z in zip(work[:-1], xs[2:], work[1:]))
    if target is not None:
        last = ccx(work[-1], xs[-1], target)
    else:
        last = f"CCZ q{work[-1]} q{xs[-2]} q{xs[-1]}"
    # The second traversal cancels every original dirty contribution.
    return [*gates, last, *reversed(gates), *gates[1:], last, *reversed(gates[1:])]


def phase_controls(controls, w):
    """Apply the AND sign on controls using the one unrestricted coordinate w."""
    if len(controls) <= 3:
        return [
            {1: "Z", 2: "CZ", 3: "CCZ"}[len(controls)]
            + " "
            + " ".join(f"q{x}" for x in controls)
        ]
    split = (len(controls) + 1) // 2
    a, b = controls[:split], controls[split:]
    toggle = ladder(a, b, w)
    sign = ladder([w, *b], a)
    return [*toggle, *sign, *toggle, *sign]


def block(n, point, spare, mask_indices, outbit):
    delta = point ^ spare
    if not delta or max(point, spare).bit_length() > n:
        raise ValueError("Need two distinct points in the data space")
    w = (delta & -delta).bit_length() - 1
    controls = [i for i in range(n) if i != w]
    frame = [f"CX q{w} q{i}" for i in controls if delta >> i & 1]
    image = point ^ ((delta ^ (1 << w)) if point >> w & 1 else 0)
    frame.extend(f"X q{i}" for i in controls if not image >> i & 1)
    prefix = [f"BIT_STORE0 b{outbit}"]
    prefix.extend(f"BIT_INVERT b{outbit} if b{j}" for j in mask_indices)
    return [
        *prefix,
        f"PUSH_CONDITION if b{outbit}",
        *frame,
        *phase_controls(controls, w),
        *reversed(frame),
        "POP_CONDITION",
    ]


def packed_syndrome(tab, bits, n, err):
    modulus = (1 << bits) - 1
    return sum(
        int(
            np.bitwise_xor.reduce(
                [tab.antilog[(int(tab.log[a]) + i * j) % modulus] for j, a in err],
                initial=0,
                dtype=np.int64,
            )
        )
        << (bits * (i - 1))
        for i in range(1, n + 1)
    )


def mask_bits(bits, error):
    return [j * bits + k for j, a in error for k in range(bits) if a >> k & 1]


def native(lines, out):
    circ = km.Circuit.from_file(
        BytesIO(("\n".join(lines) + "\n").encode()), format="kmx"
    )
    if out is None:
        serialized = BytesIO()
        circ.to_file(serialized, format="kmb")
        raw = serialized.getvalue()
        circ = km.Circuit.from_file(BytesIO(raw), format="kmb")
    else:
        circ.to_file(str(out), format="kmb")
        raw = out.read_bytes()
        circ = km.Circuit.from_file(str(out), format="kmb")
    return circ, sha256(raw).hexdigest()


def replay(circ, bits, observations, mask_indices, paid):
    """Given expected (input, packed local mask, sign, executed block count)."""
    wrong = flips = executed = 0
    qs = km.array([km.q(i) for i in range(bits)])
    bs = km.array([km.b(i) for i in mask_indices])
    for start in range(0, len(observations), 128):
        rows = observations[start : start + 128]
        sim = km.Simulator(len(rows), counting_operations=True, seed=SEED + start)
        sim.use_same_registers_as(circ)
        x = np.array(
            [[(point >> i) & 1 for point, _, _, _ in rows] for i in range(bits)],
            dtype=bool,
        )
        m = np.array(
            [
                [(mask >> i) & 1 for _, mask, _, _ in rows]
                for i in range(len(mask_indices))
            ],
            dtype=bool,
        )
        sim.write_across_shots(qs, x)
        sim.write_across_shots(bs, m)
        sim.do(circ)
        wrong += int(np.sum(np.any(sim.read_across_shots(qs) != x, axis=0)))
        flips += int(
            np.sum(sim.read_phase_flipped_across_shots() != [row[2] for row in rows])
        )
        executed += int(sim.operation_statistics().num_toffoli_like)
    expected = sum(row[3] for row in observations) * paid
    assert wrong == flips == 0 and executed == expected
    return dict(
        shots=len(observations),
        wrong_values=wrong,
        wrong_signs=flips,
        charged_operations=executed,
        expected_charged_operations=expected,
    )


def competition(output):
    rng = Random(SEED)
    f = km.GF2Field(12)
    tab = host.FieldTables(f)
    n = N * 12
    target = [(j, rng.randrange(1, M + 1)) for j in sorted(rng.sample(range(M), 35))]
    point, spare = packed_syndrome(tab, 12, N, target), 1 << (n - 12)
    indices = mask_bits(12, target)
    circ, digest = native(
        [*register_lines(), *block(n, point, spare, indices, 12 * M)], output
    )
    _, _, anc = host.validate_registers(circ, host.ProblemSpecDQI.benchmark_instance())
    assert len(anc) == 0 and circ.num_qubits == n
    paid = circ.operation_statistics().num_toffoli_like
    assert paid == 6680

    def panel(points):
        shots = []
        for p in points:
            for flag in (0, 1):
                mask = rng.getrandbits(len(indices))
                mask ^= (mask.bit_count() & 1) ^ flag
                shots.append((p, mask, flag if p in (point, spare) else 0, flag))
        return replay(circ, n, shots, indices, paid)

    ordinary = [
        packed_syndrome(
            tab,
            12,
            N,
            [(j, rng.randrange(1, M + 1)) for j in sorted(rng.sample(range(M), w))],
        )
        for w in range(36)
    ]
    return dict(
        seed=SEED,
        target_support_amplitudes=target,
        target_syndrome_hex=hex(point),
        invalid_syndrome_hex=hex(spare),
        kmb_sha256=digest,
        host_verifier_sha256=sha256(Path(host.__file__).read_bytes()).hexdigest(),
        physical_qubits=circ.num_qubits,
        static_paid=paid,
        native_operations=len(circ),
        both_targets=panel([point, spare]),
        every_single_coordinate_neighbor=panel(
            [v ^ (1 << j) for v in (point, spare) for j in range(n)]
        ),
        other_promised_weights_zero_through_35=panel(ordinary),
    )


def reduced_quadratic(promises):
    """A nonzero target shares a plane with three points on the excluded axes."""
    lines, planes = [], {}
    for p, bits in promises.items():
        if not p:
            continue
        u, v = p & 3, p >> 2
        t = next(x for x in range(1, 4) if x != v)
        plane = {p, u, t << 2, (t ^ v) << 2}
        assert plane & promises.keys() == {p}
        differences = [p ^ x for x in plane]
        rows = [
            r
            for r in range(1, 16)
            if all((r & d).bit_count() % 2 == 0 for d in differences)
        ]
        assert len(rows) == 3
        forms = []
        for r in rows[:2]:
            terms = [{i} for i in range(4) if r >> i & 1]
            if (r & p).bit_count() % 2 == 0:
                terms.append(set())
            forms.append(terms)
        poly = set()
        for first in forms[0]:
            for second in forms[1]:
                poly ^= {tuple(sorted(first | second))}
        assert () not in poly
        lines.append("BIT_STORE0 b6")
        lines.extend(f"BIT_INVERT b6 if b{j}" for j in bits)
        for term in sorted(poly):
            op = "Z" if len(term) == 1 else "CZ"
            lines.append(op + " " + " ".join(f"q{j}" for j in term) + " if b6")
        planes[p] = plane
    circ, digest = native(lines, None)
    assert circ.num_qubits == 4 and circ.operation_statistics().num_toffoli_like == 0
    shots = [
        (
            x,
            m,
            sum(
                (m >> j) & 1
                for p, plane in planes.items()
                if x in plane
                for j in promises[p]
            )
            % 2,
            0,
        )
        for m in range(64)
        for x in range(16)
    ]
    return dict(
        kmb_sha256=digest,
        static_paid=0,
        qubits=4,
        instructions=len(circ),
        **replay(circ, 4, shots, list(range(6)), 0),
    )


def reduced():
    degree, checks = 2, 2
    tab = host.FieldTables(km.GF2Field(degree))
    spare = 1 << degree
    promises = {0: []}
    lines = []
    active_masks = []
    for site in range(3):
        for a in range(1, 4):
            err = [(site, a)]
            p = packed_syndrome(tab, degree, checks, err)
            assert p not in promises and p != spare
            promises[p] = mask_bits(degree, err)
            active_masks.append(sum(1 << j for j in promises[p]))
            lines.extend(block(4, p, spare, promises[p], 6))
    circ, digest = native(lines, None)
    assert circ.num_qubits == 4 and len(promises) == 10
    observations = []
    for mask in range(64):
        count = sum((mask & t).bit_count() % 2 for t in active_masks)
        nonzero_words = sum(bool((mask >> (2 * j)) & 3) for j in range(3))
        # One-error specialization of the character enumerator.
        assert (
            count
            == (len(promises) - (1 + 3 * (3 - nonzero_words) - nonzero_words)) // 2
        )
        for p in range(16):
            sign = sum((mask >> j) & 1 for j in promises.get(p, [])) % 2
            if p == spare:
                sign = count % 2
            observations.append((p, mask, sign, count))
    probes = {}
    for p in promises:
        differences = {q ^ p for q in promises if q != p}

        def isolates(rows):
            return all(any((r & d).bit_count() % 2 for r in rows) for d in differences)

        picked = []
        live = differences.copy()
        while live:
            row = min(
                range(1, 16),
                key=lambda r: sum((r & d).bit_count() % 2 == 0 for d in live),
            )
            remaining = {d for d in live if (row & d).bit_count() % 2 == 0}
            assert 2 * len(remaining) < len(live)
            live = remaining
            picked.append(row)
        assert isolates(picked) and len(picked) <= len(promises).bit_length() - 1
        probes[p] = dict(
            greedy_rows=picked,
            minimum_rows=next(
                k
                for k in range(len(picked) + 1)
                if any(isolates(z) for z in combinations(range(1, 16), k))
            ),
        )
    return dict(
        field=4,
        sites=3,
        weight_limit=1,
        physical_qubits=4,
        legal_syndromes=len(promises),
        masks=64,
        paid_per_enabled_block=1,
        kmb_sha256=digest,
        pointwise_linear_probes=probes,
        quadratic_isolator_compiler=reduced_quadratic(promises),
        all_inputs_and_masks=replay(circ, 4, observations, list(range(6)), 1),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--emit", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists() or args.emit.exists():
        raise FileExistsError("Choose unused paths")
    n = 12
    p, z = 0x31D, 0xFA0
    circ, digest = native(block(n, p, z, [0], 1), None)
    paid = circ.operation_statistics().num_toffoli_like
    assert paid == 8 * (n - 5)
    observations = [
        (x, active, active and x in (p, z), active)
        for active in (0, 1)
        for x in range(1 << n)
    ]
    receipt = dict(
        small_complete=reduced(),
        twelve_wire_entire_cube=dict(
            kmb_sha256=digest,
            static_paid=paid,
            **replay(circ, n, observations, [0], paid),
        ),
        competition_single_pair=competition(args.emit),
    )
    with args.output.open("x", encoding="utf-8", newline="\n") as fp:
        json.dump(receipt, fp, indent=2)
        fp.write("\n")
    print(receipt["competition_single_pair"]["kmb_sha256"])


if __name__ == "__main__":
    main()
