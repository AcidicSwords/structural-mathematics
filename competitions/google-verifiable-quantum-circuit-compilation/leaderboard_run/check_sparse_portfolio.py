"""Challenge complete DQI circuits at every weight from zero through 23, under one fixed mask."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

import kickmix as km
import numpy as np
from dqi import verify_submission_dqi as host

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dqi_research"))
from check_native_width import fixed_mask_bits  # noqa: E402
from native_physical_field import host_tables  # noqa: E402


def challenge():
    powers, logs = host_tables()
    rng = np.random.default_rng(9570226)
    weights = np.repeat(np.arange(24), 64)
    syndromes = np.zeros((len(weights), 70), dtype=np.uint16)
    expected = np.zeros(len(weights), dtype=bool)
    positions = []
    raw = np.frombuffer(fixed_mask_bits(range(4095*12)), dtype=np.uint8)[:4095*12]
    mask = (raw.reshape(-1, 12) @ (1 << np.arange(12))).astype(np.uint16)
    orders = np.arange(1, 71)[:, None]
    for i, weight in enumerate(weights):
        sites = rng.choice(4095, size=weight, replace=False) if weight else np.empty(0, dtype=int)
        positions.append(sites)
        if weight:
            values = rng.integers(1, 4096, size=weight, dtype=np.uint16)
            syndromes[i] = np.bitwise_xor.reduce(powers[(logs[values] + orders*sites) % 4095], axis=1)
            expected[i] = sum(int(v).bit_count() for v in values & mask[sites]) % 2
    return weights, syndromes, mask, expected, positions


def evaluate(source, weights, syndromes, mask, expected):
    with source.open("rb") as stream:
        circuit_hash = hashlib.file_digest(stream, "sha256").hexdigest()
    circuit = km.Circuit.from_file(str(source), format="kmb")
    qubits, classical, ancilla = host.validate_registers(circuit, host.ProblemSpecDQI.benchmark_instance())
    batch = 256
    mask_inputs = host.to_bits(np.tile(mask, (batch, 1)), 12)
    value_errors = np.zeros(len(weights), dtype=bool)
    phase_errors = np.zeros_like(value_errors)
    for start in range(0, len(weights), batch):
        window = slice(start, start+batch)
        sim = km.Simulator(batch_size=batch, seed=880+start//batch, counting_operations=False)
        sim.use_same_registers_as(circuit)
        inputs = host.to_bits(syndromes[window], 12)
        sim.write_across_shots(km.array(qubits), inputs)
        sim.write_across_shots(km.array(classical), mask_inputs)
        sim.do(circuit)
        value_errors[window] = (sim.read_across_shots(km.array(qubits)) ^ inputs).any(axis=0)
        value_errors[window] |= sim.read_across_shots(km.array(ancilla)).any(axis=0)
        phase_errors[window] = (sim.read_phase_flipped_across_shots() ^ expected[window]) & ~value_errors[window]
    return dict(circuit_sha256=circuit_hash,
                value_errors_by_weight=[int(value_errors[weights == i].sum()) for i in range(24)],
                phase_errors_among_restored_by_weight=[int(phase_errors[weights == i].sum()) for i in range(24)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("circuits", type=Path, nargs="+")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    weights, syndromes, mask, expected, _ = challenge()
    results = [evaluate(path, weights, syndromes, mask, expected) for path in args.circuits]
    receipt = dict(input_seed=9570226, mask_seed=13377339, first_measurement_seed=880, batch_size=256,
                   weight_range=[0, 23], shots_per_weight=64,
                   syndromes_sha256=hashlib.sha256(syndromes.astype("<u2").tobytes()).hexdigest(),
                   classical_mask_sha256=hashlib.sha256(mask.astype("<u2").tobytes()).hexdigest(),
                   expected_phases_sha256=hashlib.sha256(expected.tobytes()).hexdigest(), circuits=results)
    out = json.dumps(receipt, indent=2) + "\n"
    args.output.write_text(out, encoding="utf-8", newline="\n")
    print(out, end="")
