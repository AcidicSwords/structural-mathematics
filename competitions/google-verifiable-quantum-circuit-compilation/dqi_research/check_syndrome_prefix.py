"""Count prefix collisions, enumerate a small field independently, and recover full-size witnesses."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
from random import Random

import numpy as np

from phase_rate import host_weights
from syndrome_prefix import Field, list_prefix, moments, solve


@cache
def full_support(q, k, s):
    if s <= k:
        return 0
    return (q - 1) * sum(
        (-1) ** j * comb(s - 1, j) * q ** (s - k - 1 - j) for j in range(s - k)
    )


def rivals(q, n, t, k, w):
    pairs = 0
    for u in range(t + 1):
        for i in range(max(0, w + u - n), min(w, u) + 1):
            if w + u - i <= k:
                continue
            sites = comb(w, i) * comb(n - w, u - i)
            for h in range(min(i, w + u - i - k - 1) + 1):
                s = w + u - i - h
                pairs += (
                    sites
                    * comb(i, h)
                    * full_support(q, k, s)
                    * (q - 1) ** h
                    * (q - 2) ** (i - h)
                )
    return Fraction(pairs, (q - 1) ** w)


def tiny():
    q, n, t = 8, 7, 3
    field = Field(3, 0xB)
    profiles = {}
    grouped = defaultdict(list)
    for w in range(t + 1):
        for support in combinations(range(1, q), w):
            for amps in product(range(1, q), repeat=w):
                error = dict(zip(support, amps, strict=True))
                signature = tuple(moments(field, error, 2 * t - 1))
                grouped[signature].append(tuple(error.items()))
    for k in (3, 4, 5):
        sizes = Counter()
        for signature, members in grouped.items():
            sizes[signature[:k]] += len(members)
        masses, total = Counter(), Counter()
        for signature, members in grouped.items():
            for error in members:
                total[len(error)] += 1
                masses[len(error)] += sizes[signature[:k]] - 1
        for w in range(t + 1):
            assert Fraction(masses[w], total[w]) == rivals(q, n, t, k, w)
        profiles[k] = dict(
            collision_pairs=sum(masses.values()), largest_list=max(sizes.values())
        )
    # Every ambiguous fiber and a seeded sample of the rest are decoded afresh.
    sample = Random(892).sample(sorted(grouped), 64)
    for sig in sorted(set(sample) | {s for s, v in grouped.items() if len(v) > 1}):
        found = list_prefix(field, sig, t)
        assert {tuple(sorted(e.items())) for e in found} == set(grouped[sig])
    return dict(
        errors=sum(map(len, grouped.values())),
        prefixes=len(grouped),
        decoded_prefixes=len(
            set(sample) | {s for s, v in grouped.items() if len(v) > 1}
        ),
        by_prefix_length=profiles,
    )


def difference_basis(field, t):
    """Split the preimages of every binary input direction into two legal errors."""
    count = 2 * t
    sites = np.arange(1, count + 1, dtype=np.uint16)
    matrix = np.array([moments(field, {int(x): 1}, count) for x in sites]).T
    checked = 0
    for i in range(count):
        unit = [int(i == j) for j in range(count)]
        vector, directions = solve(field, matrix, unit, count)
        assert not directions
        for j in range(field.degree):
            amps = field.multiply(vector, 1 << j)
            left = {
                int(x): int(a) for x, a in zip(sites[:t], amps[:t], strict=True) if a
            }
            right = {
                int(x): int(a) for x, a in zip(sites[t:], amps[t:], strict=True) if a
            }
            first, second = moments(field, left, count), moments(field, right, count)
            assert [a ^ b for a, b in zip(first, second, strict=True)] == [
                v << j for v in unit
            ]
            checked += 1
    return checked


def benchmarks():
    q, n, t = 4096, 4095, 35
    probabilities = host_weights()
    rows = {}
    for k in range(54, 71):
        means = [rivals(q, n, t, k, w) for w in range(t + 1)]
        if k == 69:
            assert not any(means[:-1])
            assert means[-1] == Fraction(comb(n - t, t), (q - 1) ** (t - 1))
        rows[k] = dict(
            weight35_mean_rivals=float(means[-1]),
            ambiguous_input_probability_upper=sum(
                float(p) * min(1, float(mean))
                for p, mean in zip(probabilities, means, strict=True)
            ),
        )
    field = Field(12, 0x1053)
    rng = Random(354095)
    for w in range(t + 1):
        err = {x: rng.randrange(1, q) for x in rng.sample(range(1, q), w)}
        found = list_prefix(field, moments(field, err, 69), t)
        assert err in found and len(found) == 1
    # Barycentric weights annihilate all polynomials through degree 68.
    sites = list(range(1, 71))
    rel = {}
    for x in sites:
        exponent = int(field.log[x]) + sum(
            int(field.log[x ^ y]) for y in sites if x != y
        )
        rel[x] = int(field.exp[(-exponent) % n])
    left = {x: rel[x] for x in sites[:t]}
    right = {x: rel[x] for x in sites[t:]}
    a, b = moments(field, left, 70), moments(field, right, 70)
    assert a[:-1] == b[:-1] and a[-1] != b[-1]
    found = list_prefix(field, a[:-1], t)
    assert left in found and right in found
    assert len({moments(field, e, 70)[-1] for e in found}) == len(found)
    return dict(
        random_weights_reconstructed=36,
        checked_binary_difference_directions=difference_basis(field, t),
        adversarial_list=len(found),
        last_word_left=a[-1],
        last_word_right=b[-1],
        by_prefix_length=rows,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    result = dict(tiny=tiny(), benchmark=benchmarks())
    with args.output.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(result, out, indent=2)
        out.write("\n")
