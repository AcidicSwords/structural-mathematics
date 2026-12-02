"""Replay the monic post-deflation circuit and its complete phase return in Kickmix."""

import argparse
from collections import Counter
import hashlib
import io
import json
import os
from pathlib import Path
import random
import sys
import tempfile

import numpy as np

from native_quotient_chart import MixedChart


def arithmetic_scope(build, src, temporary):
    sys.path.insert(0, str(src / "controller_work/after_v3/integration_v7"))
    os.chdir(src)
    import v7_pipeline as v7

    v7.configure()
    runs = build / "fixed_input/runs"
    sys.path[:0] = [
        str(build / "code"),
        str(runs / "20261118T033800Z-dqi-block-source"),
        str(runs / "20261118T032100Z-dqi-outer-splice"),
    ]
    import compact_finish as native
    import confluent_ext
    import fusion_hook
    import joint_finish_scope

    confluent_ext.install(v7)
    captured = {}
    previous, install = fusion_hook.arithmetic_scope, fusion_hook.install
    try:
        fusion_hook.install = lambda v, ce, out: captured.update(fusion_hook.arithmetic_scope(v))
        joint_finish_scope.install(v7, confluent_ext, temporary)
    finally:
        fusion_hook.install, fusion_hook.arithmetic_scope = install, previous
    return captured, native


def build_circuit(chart):
    import kickmix as km

    builder = km.CircuitBuilder()
    builder.set_max_qubits(889)

    def quantum(count, name):
        return [builder.create_quantum_register(12, name + str(i)) for i in range(count)]

    d = quantum(36, "d")
    z = quantum(35, "z")
    borrowed = builder.create_quantum_register(13, "occupied")
    masks = [builder.create_classical_register(12, "mask" + str(i)) for i in range(35)]
    builder.info_tag("forward")
    records = chart.stage(builder, d, z)
    builder.info_tag("observation")
    for word, mask in zip(z, masks):
        builder.cz(word, mask)
    builder.info_tag("reverse")
    chart.stage(builder, d, z, True, records)
    return builder.finish_circuit(), (d + z, borrowed, masks)


def charge_by_region(circuit):
    charges, depth, stage = Counter(), 0, ""
    for line in str(circuit).splitlines():
        if line.startswith("INFO_TAG"):
            stage = line.split('"')[1]
        elif line.startswith("PUSH_CONDITION"):
            depth += 1
        elif line.startswith("POP_CONDITION"):
            depth -= 1
        elif line.startswith(("CCX ", "CCZ ", "CSWAP ")):
            guarded = depth or " if b" in line
            charges[stage + ("_guard" if guarded else "_unconditional")] += 1
    if depth != 0:
        raise ArithmeticError("Unbalanced classical conditions")
    return dict(charges)


def fixtures(chart, count, seed):
    native, field, rng = chart.native, chart.field, random.Random(seed)
    physical = []
    primes = [[field.sqrt(m.d), 1, 1] for m in chart.places]
    for _ in range(count):
        site = rng.randrange(1, 4096)
        weight = rng.randrange(1, 4096)
        while True:
            factor = [rng.randrange(4096) for _ in range(34)] + [1]
            d = native.mul([site, 1], factor)
            if all(any(field.pmod(d, p)) for p in primes):
                break
        z = [rng.randrange(4096) for _ in range(32)]
        tau1, tau0, h = (rng.randrange(4096) for _ in range(3))
        a, even, eta = d[1::2], d[::2], z[1::2]
        top = native.pad(field.pmod(native.mul(a, eta), chart.modulus), 16)[-1]
        border = [h ^ field.mul(even[-1], tau0) ^ top, tau0 ^ field.mul(even[-1], tau1), tau1]
        f = native.add(field.pmod(native.mul(d, z), chart.p), native.mul(chart.p, border))
        value = field.peval(f, site)
        physical.append((d + z + [tau1, tau0, h], site, weight, value))
    return physical


def trace_dual(field, coefficient):
    return sum(field.trace(field.mul(coefficient, 1 << bit)) << bit for bit in range(12))


def replay(chart, physical, seeds):
    import kickmix as km

    circuit, (data_regs, borrowed, mask_regs) = build_circuit(chart)
    field = chart.field
    dual = [trace_dual(field, i) for i in range(4096)]
    signs, masks = [], []
    for _, site, weight, value in physical:
        q = field.peval(chart.q, site)
        multiplier = field.mul(weight, q)
        row = []
        for _ in mask_regs:
            row.append(dual[multiplier])
            multiplier = field.mul(multiplier, site)
        signs.append(bool(field.trace(field.mul(weight, value))))
        masks.append(row)
    values = np.array([row[0] for row in physical], dtype=np.uint32).T
    masks = np.asarray(masks, dtype=np.uint32).T

    def bits(word):
        return ((word[None, :] >> np.arange(12)[:, None]) & 1).astype(bool)

    dirty = np.random.default_rng(114).integers(0, 2, (13, len(physical))).astype(bool)
    helpers = km.array([km.q(i) for i in range(865, circuit.num_qubits)])
    counts = []
    for index, salt in enumerate((*seeds, seeds[0])):
        control = index == len(seeds)
        sim = km.Simulator(batch_size=len(physical), seed=salt, counting_operations=True)
        sim.use_same_registers_as(circuit)
        for reg, row in zip(data_regs, values):
            sim.write_across_shots(reg, bits(row))
        for reg, row in zip(mask_regs, masks):
            sim.write_across_shots(reg, bits(row) if not control else np.zeros_like(bits(row)))
        sim.write_across_shots(borrowed, dirty)
        sim.do(circuit)
        sign = sim.read_phase_flipped_across_shots()
        phase_errors = int(np.count_nonzero(sign ^ signs))
        data_errors = sum(
            int(np.count_nonzero(sim.read_across_shots(reg) ^ bits(row)))
            for reg, row in zip(data_regs, values)
        )
        data_errors += int(np.count_nonzero(sim.read_across_shots(borrowed) ^ dirty))
        data_errors += int(np.count_nonzero(sim.read_across_shots(helpers)))
        data_errors += sum(
            int(
                np.count_nonzero(
                    sim.read_across_shots(reg)
                    ^ (bits(row) if not control else np.zeros_like(bits(row)))
                )
            )
            for reg, row in zip(mask_regs, masks)
        )
        if data_errors or (not control and phase_errors):
            raise ArithmeticError(
                f"Chart {chart.displaced} has {data_errors} value errors and {phase_errors} phase errors"
            )
        if control and (phase_errors != sum(signs) or phase_errors == 0):
            raise ArithmeticError("The removed phase observation failed the negative control")
        counts.append(
            {
                "measurement_seed": salt,
                "muted_observation": control,
                "phase_mismatches_against_requested": phase_errors,
                "data_scratch_and_classical_errors": data_errors,
            }
        )
    binary = io.BytesIO()
    circuit.to_file(binary, format="kmb")
    return {
        "displaced_quadratic_derivatives": chart.displaced,
        "physical_inputs": len(physical),
        "native_qubits": circuit.num_qubits,
        "instructions": len(circuit),
        "charges": charge_by_region(circuit),
        "circuit_kmb_sha256": hashlib.sha256(binary.getbuffer()).hexdigest(),
        "public_scan_multiplier": chart.public_multiplier,
        "measurements": counts,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("source_root", type=Path, help="The extracted dqi_source/src directory")
    parser.add_argument("--shots", type=int, default=1024)
    parser.add_argument("--places", type=int, nargs="+", default=[0, 1, 2])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    output, src, build = (p.resolve() for p in (args.output, args.source_root, args.build))
    # The source kit writes an atexit receipt. Keep its directory alive until then.
    temporary = tempfile.TemporaryDirectory()
    import atexit

    atexit.register(temporary.cleanup)
    g, native = arithmetic_scope(build, src, Path(temporary.name))
    charts = [MixedChart(g, native, n) for n in args.places]
    physical = fixtures(charts[0], args.shots, 1217719)
    rows = []
    for chart in charts:
        rows.append(replay(chart, physical, (335, 336)))
        print(json.dumps(rows[-1]), flush=True)
    result = {
        "status": "PASS_NATIVE_MONIC_POST_DEFLATION",
        "physical_seed": 1217719,
        "kickmix_file_sha256": hashlib.sha256(Path(g["km"].__file__).read_bytes()).hexdigest(),
        "charts": rows,
    }
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
