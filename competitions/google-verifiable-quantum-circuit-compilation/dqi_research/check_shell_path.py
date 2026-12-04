"""Check exact-weight translation and its worst-case prefix on independent errors."""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import random

import numpy as np
from shell_translation import Field, boundary_example, first_shell, moments


def check(field, t, a, cases):
    sites = [int(v) for v in field.exp[: 2 * a - 1]]
    deltas = [
        np.array(moments(field, {v: 1}, t + a - 1), dtype=np.uint16) for v in sites
    ]
    hist = Counter()
    count = 0
    for err in cases:
        s = moments(field, err, t + a - 1)
        k = first_shell(field, s, deltas, t, a)
        shifted = dict(err)

        def w():
            return sum(v != 0 for v in shifted.values())

        for site in sites[:k]:
            assert w() < a
            shifted[site] = shifted.get(site, 0) ^ 1
        assert a <= w() <= t and (k == 0 or w() == a)
        hist[k] += 1
        count += 1
    assert hist[2 * a - 1] > 0
    return dict(
        inputs=count,
        prefix_moments=t + a - 1,
        offsets=2 * a,
        chosen_prefix_counts=dict(sorted(hist.items())),
        prefix_collision=boundary_example(field, t, a),
    )


def tiny():
    for k in range(4):
        for support in combinations(range(1, 8), k):
            for amplitudes in product(range(1, 8), repeat=k):
                yield dict(zip(support, amplitudes, strict=True))


def large(f):
    rng = random.Random(20261204)
    for w in range(36):
        for _ in range(8):
            yield {s: rng.randrange(1, 4096) for s in rng.sample(range(1, 4096), w)}
        yield {int(v): 1 for v in f.exp[:w]}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    f = Field(12, 0x1053)
    result = dict(
        small=check(Field(3, 0xB), 3, 3, tiny()), benchmark=check(f, 35, 35, large(f))
    )
    with args.output.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(result, out, indent=2)
        out.write("\n")
    print(result)
