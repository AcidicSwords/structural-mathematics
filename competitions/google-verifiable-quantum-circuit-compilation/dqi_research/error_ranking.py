"""The minimum fixed-width mask-independent description of a promised sparse error."""

from bisect import bisect_left, bisect_right
from itertools import accumulate, combinations, product
from math import comb
from random import Random


class ErrorRanking:
    def __init__(self, positions, nonzero_symbols, max_weight):
        if not (0 <= max_weight <= positions and nonzero_symbols >= 1):
            raise ValueError("Invalid dimensions")
        self.positions = positions
        self.symbols = nonzero_symbols
        sizes = [comb(positions, w) * nonzero_symbols**w for w in range(max_weight + 1)]
        self.offsets = tuple(accumulate(sizes, initial=0))

    def encode(self, entries):
        entries = sorted(entries)
        weight = len(entries)
        places = [p for p, _ in entries]
        if weight >= len(self.offsets) - 1 or len(set(places)) != weight:
            raise ValueError("Invalid support")
        support_rank = digits = 0
        for i, (p, a) in enumerate(entries, 1):
            if not (0 <= p < self.positions and 1 <= a <= self.symbols):
                raise ValueError("Invalid position or amplitude")
            support_rank += comb(p, i)
            digits = digits * self.symbols + a - 1
        return self.offsets[weight] + support_rank * self.symbols**weight + digits

    def decode(self, index):
        if not (0 <= index < self.offsets[-1]):
            raise ValueError("Out of range")
        w = bisect_right(self.offsets, index) - 1
        support, digits = divmod(index - self.offsets[w], self.symbols**w)
        stop = self.positions
        entries = []
        for i in range(w, 0, -1):
            # Largest p < stop with C(p,i) <= support. comb(i-1,i)=0.
            p = (
                bisect_left(
                    range(stop), support + 1, lo=i - 1, key=lambda j: comb(j, i)
                )
                - 1
            )
            digits, amp = divmod(digits, self.symbols)
            entries.append((p, amp + 1))
            support -= comb(p, i)
            stop = p
        if support or digits:
            raise ArithmeticError("Incomplete unranking")
        return entries[::-1]


def verify():
    small = ErrorRanking(7, 3, 3)
    seen = set()
    for w in range(4):
        for support in combinations(range(7), w):
            for amplitudes in product(range(1, 4), repeat=w):
                error = list(zip(support, amplitudes))
                code = small.encode(error)
                assert small.decode(code) == error
                seen.add(code)
    assert seen == set(range(small.offsets[-1]))
    actual = ErrorRanking(4095, 4095, 35)
    rng = Random(9918471)
    trials = 0
    for lo, hi in zip(actual.offsets, actual.offsets[1:]):
        for code in [lo, hi - 1, *(rng.randrange(lo, hi) for _ in range(5))]:
            assert actual.encode(actual.decode(code)) == code
            trials += 1
    bits = (actual.offsets[-1] - 1).bit_length()
    assert bits == 707
    print(
        f"{bits} bits; {len(seen)} exhaustive reduced errors; {trials} competition round trips"
    )


if __name__ == "__main__":
    verify()
