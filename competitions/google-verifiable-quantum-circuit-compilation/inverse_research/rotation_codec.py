"""Construct and verify the inverse-phase readout on a supplied 32-bit selection word."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path

import kickmix as km
import numpy as np
from invsqrt import verify_submission_invsqrt as host

UNIT = 1 << 96
PERIOD = UNIT // 8
J = 1 << 24
D = 4 * round(Fraction(2668 * UNIT, 4 * 10**13))
A = (2 * PERIOD + D + 15) // 30
K = -((J - 1) * D - A) // D + 16
H = (4 * K + 1) * D // 4
SHIFT = (H - round(Fraction(556 * UNIT, 10**6))) // D
COARSE = UNIT >> 3
MASK64 = (1 << 64) - 1


def pulse_units():
    low = [-(D << i) if SHIFT >> i & 1 else D << i for i in range(24)]
    return [*low, H, *(A << i for i in range(4)), COARSE, 2 * COARSE, 4 * COARSE]


def readout():
    pulses = pulse_units()
    angles = [Fraction(2 * pulse, UNIT) for pulse in pulses]
    assert [host.z_pow_class(a) for a in angles] == ["rotation"] * 29 + [
        "t",
        "clifford",
        "clifford",
    ]
    with localcontext() as ctx:
        ctx.prec = 128
        lines = [
            f"Z_POW q{i} {Decimal(v.numerator) / Decimal(v.denominator):f}"
            for i, v in enumerate(angles[:-1])
        ]
        lines.append("Z q31")
    data = BytesIO()
    km.Circuit("\n".join(lines)).to_file(data, format="kmb")
    raw = data.getvalue()
    return km.Circuit.from_file(BytesIO(raw), format="kmb"), sha256(raw).hexdigest()


def select_indices(target):
    # Floating point selects a witness. Only the integer check can certify it.
    offsets = (
        np.array(
            [i * A + j * H - SHIFT * D for i in range(16) for j in range(2)],
            dtype=float,
        )
        / UNIT
    )
    residue = (target.astype(float)[:, None] / (1 << 64) - offsets) % 0.125
    j = np.clip(np.rint(residue / (D / UNIT)), 0, J - 1).astype(np.int64)
    gap = np.abs(residue - j * (D / UNIT))
    wrap = 0.125 - residue < gap
    j[wrap] = 0
    gap[wrap] = (0.125 - residue)[wrap]
    row = gap.argmin(axis=1)
    return row, j[np.arange(len(row)), row]


def verify(chunk, native):
    circuit, circuit_hash = readout()
    spec = host.ProblemSpecInvSqrt.for_n_p(10)
    assert spec.max_x == 3_133_452 and 0 < SHIFT < J
    pulses = pulse_units()
    # Independently decode the actual signed selections, eight wires at a time.
    groups = [
        [sum(pulses[8 * g + i] for i in range(8) if a >> i & 1) for a in range(256)]
        for g in range(4)
    ]
    wires = km.array([km.q(i) for i in range(32)])
    code_hash = sha256()
    min_slack = 1 << 64
    worst_err, worst_tol, worst_x = 0, 1, None
    min_x = None
    for start in range(1, spec.max_x + 1, chunk):
        xs = np.arange(start, min(start + chunk, spec.max_x + 1), dtype=np.uint64)
        targets, radii = host.reference_values(spec, xs)
        rows, indices = select_indices(targets)
        codes = np.empty(len(xs), dtype=np.uint64)
        phases = np.empty_like(codes)
        for n, (row, j, t, radius) in enumerate(
            zip(rows, indices, targets, radii, strict=True)
        ):
            i, mid = divmod(int(row), 2)
            j, t, radius = int(j), int(t), int(radius)
            base = i * A + mid * H + (j - SHIFT) * D
            coarse = (((t << 32) - base + PERIOD // 2) // PERIOD) % 8
            code = (j ^ SHIFT) | (mid << 24) | (i << 25) | (coarse << 29)
            delivered = sum(
                table[(code >> (8 * g)) & 255] for g, table in enumerate(groups)
            )
            assert delivered == base + coarse * PERIOD
            phase = ((delivered + (1 << 31)) >> 32) & MASK64
            error = abs(((phase - t + (1 << 63)) & MASK64) - (1 << 63))
            assert error < radius, (start + n, error, radius)
            codes[n], phases[n] = code, phase
            if radius - error < min_slack:
                min_slack, min_x = radius - error, start + n
            if error * worst_tol > worst_err * radius:
                worst_err, worst_tol, worst_x = error, radius, start + n
        code_hash.update(codes.astype("<u4").tobytes())
        if native:
            bits = host.to_bits(codes, 32)
            sim = km.Simulator(len(xs))
            sim.write_across_shots(wires, bits)
            sim.do(circuit)
            assert np.array_equal(sim.read_across_shots(wires), bits)
            native_phases = np.fromiter(
                (
                    host.half_turns_to_units(sim.read_shot_phase(i))
                    for i in range(len(xs))
                ),
                dtype=np.uint64,
                count=len(xs),
            )
            assert np.array_equal(native_phases, phases)
    return dict(
        format="29 fine rotations on externally supplied selector bits",
        host_verifier_sha256=sha256(Path(host.__file__).read_bytes()).hexdigest(),
        compiled_kmb_sha256=circuit_hash,
        first_x=1,
        last_x=spec.max_x,
        inputs=spec.max_x,
        native_readouts_replayed=spec.max_x if native else 0,
        fine_rotations=29,
        t_gates=1,
        clifford_phases=2,
        readout_wires=circuit.num_qubits,
        unit="2^-96 turns",
        D=D,
        A=A,
        H=H,
        shift=SHIFT,
        min_slack_2neg64_turns=min_slack,
        min_slack_x=min_x,
        worst_ratio=[worst_err, worst_tol],
        worst_ratio_x=worst_x,
        selected_u32le_codes_sha256=code_hash.hexdigest(),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--chunk", type=int, default=8192)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.output.exists() or args.chunk <= 0:
        raise ValueError("Choose a fresh output file and a positive chunk size")
    result = verify(args.chunk, args.native)
    with args.output.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(json.dumps(result))
