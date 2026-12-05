"""Exact integer certificate for phase costs from quadratic sums on affine leaves."""

from itertools import combinations
from math import comb


def valuation(number):
    """The 2-adic order of a nonzero integer."""
    if not number:
        raise ValueError("A zero sum supplies no obstruction")
    return (number & -number).bit_length() - 1


def threshold_bias(width, threshold):
    return 2 * sum(comb(width, w) for w in range(threshold)) - (1 << width)


def check_quadratics():
    checked = 0
    for n in range(1, 5):
        full = (1 << (1 << n)) - 1
        inputs = [sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n)]
        basis = [full, *inputs, *(a & b for a, b in combinations(inputs, 2))]
        values = [0]
        for row in basis:
            values.extend([v ^ row for v in values])
        for value in values:
            bias = (1 << n) - 2 * value.bit_count()
            if bias % (1 << ((n + 1) // 2)):
                raise ArithmeticError("Quadratic-sum divisor failed")
        checked += len(values)
    return checked


if __name__ == "__main__":
    bias = threshold_bias(70, 36)
    if bias != comb(70, 35) or valuation(bias) != 3:
        raise ArithmeticError("Expected the central binomial coefficient")
    print("quadratic forms checked:", check_quadratics())
    print("bias:", bias, "valuation:", valuation(bias), "gate floor:", 70 - 2 * valuation(bias))
