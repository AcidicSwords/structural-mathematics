"""Compare classical sketch predictions with fresh outputs of the organizer's DQI sampler."""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
from dqi import verify_submission_dqi as host

from phase_rate import PhasePartition, RANKING, host_weights


def parity(error, mask):
    return sum((int(mask[pos]) & amplitude).bit_count() for pos, amplitude in error) % 2


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--shots", type=int, default=102400)
    p.add_argument("--seed", type=int, default=931412)
    args = p.parse_args()
    if args.shots < 256 or args.shots % 256:
        raise ValueError("Use a positive multiple of 256 shots")
    native = np.random.default_rng(args.seed)
    observer = np.random.default_rng(args.seed)
    spec = host.ProblemSpecDQI.benchmark_instance()
    tables = host.FieldTables(host.km.GF2Field(spec.degree))
    weights = (
        host.optimal_dqi_weights(spec.m, spec.max_errors, spec.degree, spec.r) ** 2
    )
    assert np.allclose(weights, host_weights(), rtol=1e-12, atol=0)
    partitions = {bits: PhasePartition(bits) for bits in (705, 706)}
    failures = {bits: 0 for bits in partitions}
    membership = {bits: dict.fromkeys((1, 3, 6), 0) for bits in partitions}
    for _ in range(args.shots // 256):
        _, masks, truth = host.sample_shots(spec, tables, native, 256, weights)
        # Independently recover the encoder input from the same randomness.
        # The organizer generates and evaluates the ground truth in sample_shots.
        batch = observer.choice(len(weights), size=256, p=weights)
        duplicate = observer.integers(
            0, 4095, size=(256, spec.m), endpoint=True, dtype=np.int64
        )
        assert np.array_equal(masks, duplicate)
        for i, weight in enumerate(batch):
            support = (
                observer.choice(spec.m, size=int(weight), replace=False)
                if weight
                else []
            )
            amps = (
                observer.integers(1, 4095, size=int(weight), endpoint=True)
                if weight
                else []
            )
            error = sorted((int(a), int(b)) for a, b in zip(support, amps, strict=True))
            assert parity(error, masks[i]) == truth[i]
            rank = RANKING.encode(error)
            same_word = RANKING.decode(rank)
            assert same_word == error
            for bits, part in partitions.items():
                label = part.encode(rank)
                candidates = part.decode(label)
                assert rank in candidates
                membership[bits][len(candidates)] += 1
                votes = sum(
                    parity(same_word if r == rank else RANKING.decode(r), masks[i])
                    for r in candidates
                )
                failures[bits] += int(
                    bool(2 * votes > len(candidates)) != bool(truth[i])
                )
    result = {
        "scope": "classical mask-independent message and majority receiver",
        "host_sampler_sha256": hashlib.sha256(
            Path(host.__file__).read_bytes()
        ).hexdigest(),
        "seed": args.seed,
        "shots": args.shots,
        "phase_mismatches": failures,
        "observed_fiber_sizes": membership,
    }
    args.output.write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf-8", newline="\n"
    )


if __name__ == "__main__":
    main()
