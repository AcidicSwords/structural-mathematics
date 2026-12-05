"""Run the 69-word classical list receiver against independent organizer phases."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
from dqi import verify_submission_dqi as host

from syndrome_prefix import Field, list_prefix, moments


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--shots", type=int, default=512)
    parser.add_argument("--seed", type=int, default=70931)
    args = parser.parse_args()
    if args.shots <= 0:
        parser.error("Positive shot count required")
    spec = host.ProblemSpecDQI.benchmark_instance()
    tables = host.FieldTables(host.km.GF2Field(spec.degree))
    field = Field(spec.degree, int(host.km.GF2Field(spec.degree).modulus))
    assert np.array_equal(tables.antilog[:4095], field.exp[:4095])
    rng = np.random.default_rng(args.seed)
    sizes, wrong, fetched = Counter(), 0, 0
    for start in range(0, args.shots, 128):
        rows, masks, truth = host.sample_shots(
            spec, tables, rng, min(128, args.shots - start)
        )
        for words, mask, expected in zip(rows, masks, truth, strict=True):
            members = list_prefix(field, words[:-1], 35)
            sizes[len(members)] += 1
            assert members
            phases = [
                sum(
                    (int(mask[field.log[x]]) & a).bit_count() for x, a in member.items()
                )
                % 2
                for member in members
            ]
            if len(set(phases)) == 1:
                predicted = phases[0]
            else:
                fetched += 1
                choices = [
                    p
                    for p, e in zip(phases, members, strict=True)
                    if moments(field, e, 70)[-1] == words[-1]
                ]
                assert len(choices) == 1
                predicted = choices[0]
            wrong += predicted != bool(expected)
    assert wrong == 0
    result = dict(
        scope="classical query count on independently generated organizer input",
        shots=args.shots,
        seed=args.seed,
        list_sizes=sizes,
        last_words_queried=fetched,
        incorrect_phases=wrong,
        host_sampler_sha256=sha256(Path(host.__file__).read_bytes()).hexdigest(),
    )
    with args.output.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(result, out, indent=2)
        out.write("\n")


if __name__ == "__main__":
    main()
