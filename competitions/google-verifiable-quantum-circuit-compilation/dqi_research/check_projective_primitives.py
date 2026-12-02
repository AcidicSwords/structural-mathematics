"""Replay the published narrow quotient and reciprocal-bit reconstruction with the organizer's native simulator."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def run(output):
    import kickmix as km
    import numpy as np
    import compact_quotient
    from norm_division import divide
    from reciprocal_bit import fill_native, fill_pair_native
    from dqi.verify_submission_dqi import to_bits

    receipts = {}
    for variant in ("original", "compact", "unpaid", "reciprocal_bit", "reciprocal_pair"):
        builder = km.CircuitBuilder()
        value = builder.create_quantum_register(12, "value")
        divisor = builder.create_quantum_register(12, "divisor")
        if variant == "original":
            divide(builder, [value], divisor)
        elif variant.startswith("reciprocal_"):
            missing = (0,) if variant == "reciprocal_bit" else (0, 1)
            loan = km.array([value[j] for j in missing])
            mask = builder.alloc_bits(len(missing))
            builder.hmr(loan, mask)
            if len(missing) == 1:
                fill_native(builder, value, divisor)
            else:
                fill_pair_native(builder, value, divisor, missing)
            builder.cz(mask, loan)
            builder.free(mask)
        else:
            payment = compact_quotient.pay_original_norm
            if variant == "unpaid":
                compact_quotient.pay_original_norm = lambda *args: None
            try:
                compact_quotient.divide_one(builder, value, divisor)
            finally:
                compact_quotient.pay_original_norm = payment
        circuit = builder.finish_circuit()
        field = km.GF2Field(12)
        rng = np.random.default_rng(673945)
        value_errors = scratch_errors = phase_errors = total = 0
        for trial in range(4):
            for start in range(0, 4096, 256):
                ds = np.arange(start, start + 256, dtype=np.int64)
                xs = rng.integers(4096, size=256, dtype=np.int64)
                xs[ds == 0] = 0
                if variant.startswith("reciprocal_"):
                    xs = np.array([field.invert(int(d)) if d else 0 for d in ds], dtype=np.int64)
                    expected = xs
                else:
                    expected = np.array([field.mul(int(x), field.invert(int(d))) if d else 0
                                         for x, d in zip(xs, ds)], dtype=np.int64)
                sim = km.Simulator(batch_size=256, seed=68 + 16 * trial + start // 256,
                                   counting_operations=True)
                sim.use_same_registers_as(circuit)
                sim.write_across_shots(value, to_bits(xs[:, None], 12))
                sim.write_across_shots(divisor, to_bits(ds[:, None], 12))
                sim.do(circuit)
                delta = sim.read_across_shots(value) ^ to_bits(expected[:, None], 12)
                delta |= sim.read_across_shots(divisor) ^ to_bits(ds[:, None], 12)
                value_errors += int(delta.any(axis=0).sum())
                workspace = km.array([km.q(i) for i in range(24, circuit.num_qubits)])
                scratch_errors += int(sim.read_across_shots(workspace).any(axis=0).sum())
                phase_errors += int(sim.read_phase_flipped_across_shots().sum())
                total += sim.operation_statistics().num_toffoli_like
        receipts[variant] = dict(samples=16384, helpers=circuit.num_qubits - 24,
                                 static=circuit.operation_statistics().num_toffoli_like,
                                 mean=total / 16384, value_errors=value_errors,
                                 scratch_errors=scratch_errors, phase_errors=phase_errors)
    from cubic_trace_quotient20 import phase_trace_quotient_six

    field = km.GF2Field(6)
    traces = []
    for x in range(64):
        total = 0
        for _ in range(6):
            total ^= x
            x = field.mul(x, x)
        traces.append(total)
    for name, phase in (("trace_six_original", phase_trace_quotient_six),
                        ("trace_six_compact", compact_quotient.phase_trace_six_nine_helpers)):
        builder = km.CircuitBuilder()
        denominator = builder.create_quantum_register(6, "denominator")
        numerator = builder.create_quantum_register(6, "numerator")
        phase(builder, denominator, numerator)
        circuit = builder.finish_circuit()
        ancilla = km.array([km.q(j) for j in range(12, circuit.num_qubits)])
        total = value_errors = scratch_errors = phase_errors = 0
        for trial in range(4):
            for start in range(0, 4096, 256):
                cases = np.arange(start, start + 256)
                ds, ns = cases & 63, cases >> 6
                expected = np.array([traces[field.mul(int(n), field.invert(int(d)))] if d else 0
                                     for d, n in zip(ds, ns)], dtype=bool)
                sim = km.Simulator(batch_size=256, seed=501 + 16 * trial + start // 256, counting_operations=True)
                sim.use_same_registers_as(circuit)
                ds_bits, ns_bits = to_bits(ds[:, None], 6), to_bits(ns[:, None], 6)
                sim.write_across_shots(denominator, ds_bits)
                sim.write_across_shots(numerator, ns_bits)
                sim.do(circuit)
                delta = (sim.read_across_shots(denominator) ^ ds_bits) | (sim.read_across_shots(numerator) ^ ns_bits)
                value_errors += int(delta.any(axis=0).sum())
                scratch_errors += int(sim.read_across_shots(ancilla).any(axis=0).sum())
                phase_errors += int((sim.read_phase_flipped_across_shots() ^ expected).sum())
                total += sim.operation_statistics().num_toffoli_like
        receipts[name] = dict(samples=16384, helpers=circuit.num_qubits - 12,
                              static=circuit.operation_statistics().num_toffoli_like,
                              mean=total / 16384, value_errors=value_errors,
                              scratch_errors=scratch_errors, phase_errors=phase_errors)
    assert receipts["trace_six_compact"]["helpers"] == 9 and receipts["trace_six_compact"]["static"] == 23
    for variant in ("original", "compact", "reciprocal_bit", "reciprocal_pair", "trace_six_original", "trace_six_compact"):
        assert all(receipts[variant][key] == 0 for key in ("value_errors", "scratch_errors", "phase_errors"))
    assert receipts["compact"]["helpers"] == 12 and receipts["compact"]["static"] == 127
    assert receipts["reciprocal_bit"]["static"] == 10 and receipts["reciprocal_pair"]["static"] == 15
    assert receipts["unpaid"]["phase_errors"] > 1000
    text = json.dumps(receipts, indent=2) + "\n"
    output.write_text(text, encoding="utf-8")
    print(text, end="")


def bootstrap(source_build, official, output):
    # The upstream driver configures its pinned collection of arithmetic modules.
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        shadow = work / "code"
        shutil.copytree(source_build / "code", shadow)
        driver = shadow / "component.py"
        source = driver.read_text(encoding="utf-8")
        source = source.replace("Path('/tmp/conf_build')", f"Path({str(work / 'sources')!r})")
        skip = ("old_ext.write_text(_ap(", "import symmetric_debts;symmetric_debts.fix(",
                "terminal_guard.patch(CODE/")
        lines = source.splitlines()
        for step in skip:
            matched = [line for line in lines if line.strip().startswith(step)]
            if len(matched) != 1:
                raise ValueError(f"Expected installed source transform {step!r}")
            lines.remove(matched[0])
        source = "\n".join(lines) + "\n"
        marker = "if a.mode == 'prims':"
        if source.count(marker) != 1:
            raise ValueError("Expected the public primitive entry point")
        extra = (f"sys.path.insert(0,{str(Path(__file__).resolve().parent)!r})\n"
                 f"sys.path.insert(0,{str(official / 'verifiers')!r})\n"
                 f"import check_projective_primitives as tests\ntests.run(Path({str(output)!r}))\n"
                 "sys.exit(0)\n")
        source = source.replace(marker, extra + marker)
        driver.write_text(source, encoding="utf-8")
        subprocess.run([sys.executable, "-I", "-B", str(driver), "--src", str(source_build / "src"),
                        "--official", str(official), "--out", str(work), "prims"],
                       cwd=source_build, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_build", type=Path)
    parser.add_argument("official", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    bootstrap(args.source_build.resolve(), args.official.resolve(), args.output.resolve())
