"""Apply a common coherent translation circuit around the donor on mixed chart labels."""

import argparse
from hashlib import file_digest, sha256
from io import BytesIO
import json
from pathlib import Path
import sys

import kickmix as km
import numpy as np
from dqi import verify_submission_dqi as host

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "leaderboard_run"))
from check_sparse_portfolio import challenge
from shell_translation import Field, chart, moments


def compiled(lines):
    stream = BytesIO()
    km.Circuit("\n".join(lines)).to_file(stream, format="kmb")
    raw = stream.getvalue()
    return km.Circuit.from_file(BytesIO(raw), format="kmb"), sha256(raw).hexdigest()


def run(path):
    field = Field(12, 0x1053)
    weights, inputs, mask, expected, _ = challenge()
    groups = [list(range(18)), list(range(18, 36))]
    ds = [
        np.array(
            moments(field, {int(field.exp[i]): 1 for i in sites}, 70), dtype=np.uint16
        )
        for sites in groups
    ]
    for count in range(1, 18):
        extra = moments(field, {int(field.exp[i]): 1 for i in range(count)}, 70)
        inputs = np.vstack([inputs, extra])
        expected = np.append(
            expected, bool(sum(int(mask[i]) & 1 for i in range(count)) % 2)
        )
    choices = np.array([chart(field, s, ds[0], 35, 18) for s in inputs])
    assert set(choices) == {0, 1, 2}
    circ = km.Circuit.from_file(str(path), format="kmb")
    qs, bs, anc = host.validate_registers(
        circ, host.ProblemSpecDQI.benchmark_instance()
    )
    tags = [km.q(circ.num_qubits + i) for i in range(2)]
    flips, signs = [], []
    for i, (delta, sites) in enumerate(zip(ds, groups, strict=True)):
        flips.extend(
            f"CX {tags[i]} {qs[12 * j + k]}"
            for j, v in enumerate(delta)
            for k in range(12)
            if int(v) >> k & 1
        )
        signs.extend(f"Z {tags[i]} if {bs[12 * site]}" for site in sites)
    prep, prehash = compiled(flips)
    undo, posthash = compiled([*flips, *signs])

    def replay(seed):
        n = len(inputs)
        errors = dict(value=0, phase=0, mask=0, tag=0)
        # Mix all chart values rather than batching by the separately supplied label.
        order = np.random.default_rng(1006).permutation(n)
        for begin in range(0, n, 256):
            ix = order[begin : begin + 256]
            sim = km.Simulator(
                batch_size=len(ix), seed=seed + begin, counting_operations=False
            )
            sim.use_same_registers_as(circ)
            original = host.to_bits(inputs[ix], 12)
            tagbits = np.array([choices[ix] == 1, choices[ix] == 2])
            classical = host.to_bits(np.tile(mask, (len(ix), 1)), 12)
            sim.write_across_shots(km.array(qs), original)
            sim.write_across_shots(km.array(bs), classical)
            sim.write_across_shots(km.array(tags), tagbits)
            sim.do(prep)
            sim.do(circ)
            sim.do(undo)
            errors["tag"] += int(
                (sim.read_across_shots(km.array(tags)) ^ tagbits).any(axis=0).sum()
            )
            errors["value"] += int(
                (
                    (sim.read_across_shots(km.array(qs)) ^ original).any(axis=0)
                    | sim.read_across_shots(km.array(anc)).any(axis=0)
                ).sum()
            )
            errors["mask"] += int(
                (sim.read_across_shots(km.array(bs)) ^ classical).any(axis=0).sum()
            )
            errors["phase"] += int(
                (sim.read_phase_flipped_across_shots() ^ expected[ix]).sum()
            )
        return errors

    with path.open("rb") as f:
        parent = file_digest(f, "sha256").hexdigest()
    return dict(
        circuit_sha256=parent,
        prefix_kmb_sha256=prehash,
        suffix_kmb_sha256=posthash,
        total_wires=circ.num_qubits + 2,
        external_quantum_labels=2,
        input_count=len(inputs),
        chart_counts=np.bincount(choices).tolist(),
        cx_count=2 * len(flips),
        mask_conditioned_z=len(signs),
        added_charged_gates=0,
        seeds={seed: replay(seed) for seed in [880, 17035]},
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("circuit", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    if args.output.exists():
        raise ValueError("Use a fresh receipt path")
    result = run(args.circuit)
    with args.output.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(result)
