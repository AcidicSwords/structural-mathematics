"""Bound the maximum possible savings from the decoder's two affine gauge words."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path

from build_selector import RESIDUAL_MAPS, ROOTS, WIDTH, inverse, require_digest


def verify_independence(maps):
    support = defaultdict(dict)
    occurrences = Counter()
    with maps.open(encoding="ascii") as stream:
        for line in stream:
            if line.startswith("#"):
                continue
            index, word, *coefficients = line.split()
            index, word = int(index), int(word)
            if word in support[index]:
                raise ValueError("Duplicate matrix block")
            support[index][word] = [int(s, 16) for s in coefficients]
            occurrences[word] += 1
    if set(support) != set(range(ROOTS)) or Counter(occurrences.values()) != {1: ROOTS, ROOTS: 71}:
        raise ValueError("Unexpected mask support")
    for i, row in support.items():
        private = [matrix for word, matrix in row.items() if occurrences[word] == 1]
        if len(private) != 1:
            raise ValueError(f"Residual {i} needs exactly one private measurement word")
        inverse(private[0])  # Raises for a singular block.


def expected_maximum_upper_bound():
    field = 1 << WIDTH
    def k_site_hit(k):
        # Union bound on selecting k vanishing residuals for one fixed gauge.
        return Fraction(comb(ROOTS, k), field ** k) if k >= 1 else Fraction(1)

    def tail(k):
        # The three strata have zero, one or two guaranteed special-coordinate bonuses.
        return min(1, (field - 1) ** 2 * k_site_hit(k)
                   + 2 * (field - 1) * k_site_hit(k - 1) + k_site_hit(k - 2))

    cutoff = 24
    finite_sum = sum(tail(k) for k in range(1, cutoff + 1))
    # The remaining tails are nonincreasing. There are at most ROOTS+2 possible skips.
    return finite_sum + (ROOTS + 2 - cutoff) * tail(cutoff + 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maps", type=Path)
    args = parser.parse_args()
    require_digest(args.maps, RESIDUAL_MAPS)
    verify_independence(args.maps)
    bound = expected_maximum_upper_bound()
    print(f"4024 private full-rank words, 71 shared words; expected skips <= {float(bound):.12f}")
    print(f"Mean Toffoli savings against zero skips <= {float(11 * bound):.12f}")
