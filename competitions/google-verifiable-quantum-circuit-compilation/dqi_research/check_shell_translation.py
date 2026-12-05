"""Replay the three-chart transfer on the current physical DQI circuit."""

import argparse
from hashlib import file_digest, sha256
import json
from pathlib import Path
import sys

import kickmix as km
import numpy as np
from dqi import verify_submission_dqi as host

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "leaderboard_run"))
from check_sparse_portfolio import challenge
from shell_translation import Field, boundary_example, chart, moments, small_check


def run(path):
    field = Field(12, 0x1053)
    weights, inputs, mask, expected, _ = challenge()
    supports = [[], list(range(18)), list(range(18, 36))]
    ds = [
        np.array(moments(field, {int(field.exp[i]): 1 for i in f}, 70), dtype=np.uint16)
        for f in supports
    ]
    # These planted vectors force use of the second nontrivial chart.
    extras, phases, ew = [], [], []
    for count in range(1, 18):
        sites = list(range(count))
        extras.append(moments(field, {int(field.exp[i]): 1 for i in sites}, 70))
        phases.append(sum(int(mask[i]) & 1 for i in sites) % 2)
        ew.append(count)
    extra_start = len(weights)
    inputs = np.vstack([inputs, np.array(extras, dtype=np.uint16)])
    expected = np.concatenate([expected, np.array(phases, dtype=bool)])
    weights = np.concatenate([weights, ew])
    choice = np.array([chart(field, s, ds[1], 35, 18) for s in inputs])
    assert np.array_equal(choice == 0, weights >= 18)
    assert np.all(choice[extra_start:] == 2)
    circ = km.Circuit.from_file(str(path), format="kmb")
    qubits, classical, ancilla = host.validate_registers(
        circ, host.ProblemSpecDQI.benchmark_instance()
    )
    result = []
    for k, sites in enumerate(supports):
        selected = np.flatnonzero(choice == k)
        flips = [
            f"X {qubits[12 * i + b]}"
            for i, v in enumerate(ds[k])
            for b in range(12)
            if int(v) >> b & 1
        ]
        signs = [f"NEG if {classical[12 * site]}" for site in sites]
        enter = km.Circuit("\n".join(flips))
        exit_chart = km.Circuit("\n".join([*flips, *signs]))
        value_fail = phase_fail = mask_fail = 0
        for at in range(0, len(selected), 256):
            indices = selected[at : at + 256]
            m = len(indices)
            sim = km.Simulator(
                batch_size=m, seed=880 + at // 256, counting_operations=False
            )
            sim.use_same_registers_as(circ)
            quantum = host.to_bits(inputs[indices], 12)
            classical_input = host.to_bits(np.tile(mask, (m, 1)), 12)
            sim.write_across_shots(km.array(qubits), quantum)
            sim.write_across_shots(km.array(classical), classical_input)
            sim.do(enter)
            assert np.array_equal(
                sim.read_across_shots(km.array(qubits)),
                host.to_bits(inputs[indices] ^ ds[k], 12),
            )
            sim.do(circ)
            sim.do(exit_chart)
            bad = (sim.read_across_shots(km.array(qubits)) ^ quantum).any(axis=0)
            bad |= sim.read_across_shots(km.array(ancilla)).any(axis=0)
            value_fail += int(bad.sum())
            mask_fail += int(
                (sim.read_across_shots(km.array(classical)) ^ classical_input)
                .any(axis=0)
                .sum()
            )
            phase_fail += int(
                (
                    (sim.read_phase_flipped_across_shots() ^ expected[indices]) & ~bad
                ).sum()
            )
        result.append(
            dict(
                chart=k,
                shots=len(selected),
                value_failures=value_fail,
                restored_phase_failures=phase_fail,
                mask_failures=mask_fail,
                x_per_translation=len(flips),
                mask_signs=len(signs),
            )
        )
    with path.open("rb") as stream:
        digest = file_digest(stream, "sha256").hexdigest()
    return dict(
        circuit_sha256=digest,
        mask_sha256=sha256(mask.astype("<u2").tobytes()).hexdigest(),
        organizer_directed_inputs=extra_start,
        adversarial_extras=len(extras),
        selector_prefix=52,
        tested_charts=result,
        exact_prefix_separator=boundary_example(field, 35, 18),
        finite_control=small_check(),
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("circuit", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    if args.output.exists():
        raise ValueError("Use a fresh receipt path")
    result = run(args.circuit)
    with args.output.open("x", encoding="utf-8", newline="\n") as fp:
        json.dump(result, fp, indent=2)
        fp.write("\n")
    print(result)
