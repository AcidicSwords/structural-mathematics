"""Exact 30-angle inverse-root readout with a supplied 30-bit index and three coarse bits."""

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

STEP = 2_181_570_689  # integer units of 2^-64 turns
PERIOD = 1 << 61  # one eighth of a turn
COUNT = 1 << 30


def compile_readout():
    with localcontext() as ctx:
        ctx.prec = 100
        angles = [Fraction(STEP << j, 1 << 63) for j in range(30)]
        assert all(host.z_pow_class(a) == "rotation" for a in angles)
        lines = [
            f"Z_POW q{j} {Decimal(a.numerator) / Decimal(a.denominator):f}"
            for j, a in enumerate(angles)
        ]
    circuit = km.Circuit("\n".join([*lines, "Z_POW q30 0.25", "Z_POW q31 0.5", "Z q32"]))
    stream = BytesIO()
    circuit.to_file(stream, format="kmb")
    raw = stream.getvalue()
    return km.Circuit.from_file(BytesIO(raw), format="kmb"), sha256(raw).hexdigest()


def address(target):
    """Choose between the first pass through a target and the wrapped second pass."""
    r, coarse = target % PERIOD, target // PERIOD
    first = (r + STEP // 2) // STEP
    second = np.minimum((r + PERIOD + STEP // 2) // STEP, COUNT - 1)

    def gap(a, b):
        return np.maximum(a, b) - np.minimum(a, b)

    first_gap = gap(r, first * STEP)
    second_gap = gap(r + PERIOD, second * STEP)
    wrap = second_gap < first_gap
    index = np.where(wrap, second, first)
    coarse = (coarse + 8 - wrap.astype(np.uint64)) % 8
    return index, coarse, np.where(wrap, second_gap, first_gap), wrap


def verify(chunk, native):
    circuit, digest = compile_readout()
    spec = host.ProblemSpecInvSqrt.for_n_p(10)
    assert spec.max_x == 3_133_452 and COUNT * STEP > PERIOD and STEP % 2
    residue = PERIOD % STEP
    min_margin = 1 << 65
    worst = Fraction()
    most_error = wrap_count = 0
    margin_x = worst_x = None
    index_hash = sha256()
    wires = km.array([km.q(i) for i in range(33)])
    for start in range(1, spec.max_x + 1, chunk):
        xs = np.arange(start, min(start + chunk, spec.max_x + 1), dtype=np.uint64)
        target, tol = host.reference_values(spec, xs)
        index, coarse, error, wraps = address(target)
        assert np.all(index < COUNT) and np.all(error < tol)
        codes = index | (coarse << 30)
        index_hash.update(codes.astype("<u8").tobytes())
        if native:
            sim = km.Simulator(len(xs))
            bits = host.to_bits(codes, 33)
            sim.write_across_shots(wires, bits)
            sim.do(circuit)
            assert np.array_equal(sim.read_across_shots(wires), bits)
            actual = np.fromiter(
                (
                    host.half_turns_to_units(sim.read_shot_phase(i))
                    for i in range(len(xs))
                ),
                dtype=np.uint64,
                count=len(xs),
            )
            assert np.array_equal(actual, index * STEP + coarse * PERIOD)
            assert np.array_equal(
                np.abs((actual - target).view(np.int64)).view(np.uint64), error
            )
        wrap_count += int(wraps.sum())
        most_error = max(most_error, int(error.max()))
        remainder = tol - error
        i = int(remainder.argmin())
        if int(remainder[i]) < min_margin:
            min_margin, margin_x = int(remainder[i]), int(xs[i])
        # Floating comparison orders candidates only. The checked integer
        # inequalities below certify the final ratio for every row.
        j = int((error / tol).argmax())
        rat = Fraction(int(error[j]), int(tol[j]))
        if rat > worst:
            worst, worst_x = rat, int(xs[j])
    for start in range(1, spec.max_x + 1, chunk):
        xs = np.arange(start, min(start + chunk, spec.max_x + 1), dtype=np.uint64)
        target, tol = host.reference_values(spec, xs)
        _, _, err, _ = address(target)
        assert all(
            int(a) * worst.denominator <= int(b) * worst.numerator
            for a, b in zip(err, tol, strict=True)
        )
    return dict(
        host_verifier_sha256=sha256(Path(host.__file__).read_bytes()).hexdigest(),
        readout_kmb_sha256=digest,
        angle_step_in_2neg64_turns=STEP,
        period=PERIOD,
        period_quotient=PERIOD // STEP,
        period_remainder=residue,
        wrapped_overlap_in_2neg64_turns=(COUNT - 1) * STEP - PERIOD,
        first_x=1,
        last_x=spec.max_x,
        inputs=spec.max_x,
        native_phase_and_register_replays=spec.max_x if native else 0,
        readout_qubits=circuit.num_qubits,
        fine_rotations=30,
        t_gates=1,
        clifford_phases=2,
        wrapped_indices=wrap_count,
        selected_u64le_codes_sha256=index_hash.hexdigest(),
        maximum_error_units=most_error,
        minimum_margin_units=min_margin,
        minimum_margin_x=margin_x,
        worst_ratio=[worst.numerator, worst.denominator],
        worst_ratio_x=worst_x,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--chunk", type=int, default=32768)
    p.add_argument(
        "--native",
        action="store_true",
        help="Replay the decoded KMB on every selected index",
    )
    args = p.parse_args()
    if args.output.exists() or args.chunk < 1:
        raise ValueError("Choose a fresh output and positive chunk size")
    result = verify(args.chunk, args.native)
    with args.output.open("x", encoding="utf-8", newline="\n") as fp:
        json.dump(result, fp, indent=2)
        fp.write("\n")
    print(json.dumps(result))
