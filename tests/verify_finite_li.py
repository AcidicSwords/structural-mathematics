"""Exact checks for finite Li reconstruction and the two sharpness examples.

Run with Python 3.10+ and no third-party packages.
"""

from fractions import Fraction
from itertools import islice


def require(condition, message):
    if not condition:
        raise ValueError(message)


def li_from_companion(coefficients, count):
    """Trace multiplication by w^n on Q[w]/Q(w), including multiplicities."""
    d = len(coefficients) - 1
    require(d > 0 and coefficients[0] == 1, "expected a monic polynomial")
    # Each column is a polynomial with coefficients in ascending order.
    columns = [[Fraction(i == j) for i in range(d)] for j in range(d)]
    tail = list(reversed(coefficients[1:]))
    moments = []
    for _ in range(count):
        next_columns = []
        for col in columns:
            shifted = [Fraction(0), *col[:-1]]
            next_columns.append(
                [value - col[-1] * tail[i] for i, value in enumerate(shifted)]
            )
        columns = next_columns
        moments.append(d - sum(col[j] for j, col in enumerate(columns)))
    return moments


def reconstruct(moments):
    """Recover a monic reciprocal polynomial of degree twice len(moments)."""
    d = 2 * len(moments)
    powers = [d - value for value in moments]
    first = [Fraction(1)]
    for n in range(1, len(moments) + 1):
        convolution = sum(first[n - j] * powers[j - 1] for j in range(1, n + 1))
        first.append(-convolution / n)
    return first + list(reversed(first[:-1]))


def circle_threshold_examples(m, r):
    good = [Fraction(1)] + [Fraction(0)] * (2 * m - 1) + [Fraction(1)]
    bad = good.copy()
    bad[m] = r**m + r**-m
    return good, bad


def cosine_multiples(cosine):
    """Stream cos(n theta), starting at n=1."""
    previous, current = Fraction(1), cosine
    while True:
        yield current
        previous, current = current, 2 * cosine * current - previous


def angular_moments(r, cosine=Fraction(3, 5)):
    """Li values for the reciprocal-conjugate quartet of radius r."""
    radial, inverse = r, 1 / r
    for current in cosine_multiples(cosine):
        yield 4 - 2 * (radial + inverse) * current
        radial *= r
        inverse /= r


def multiply(left, right):
    product = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            product[i + j] += x * y
    return product


def quartet(r, cosine):
    return multiply([1, -2 * cosine * r, r * r], [1, -2 * cosine / r, 1 / (r * r)])


def li_gram(values):
    """Form the compressed weighted Hermite matrix from 2m finite Li values."""
    require(len(values) % 2 == 0, "expected twice the matrix size in moments")
    offsets = [Fraction(0), *values]
    indices = range(1, len(values) // 2 + 1)
    return [[offsets[i + j] - offsets[abs(i - j)] for j in indices] for i in indices]


def verify_hermite():
    quartic = [1, -2, Fraction(301, 100), -2, 1]
    values = li_from_companion(quartic, 4)
    require(
        values == [2, Fraction(301, 50), Fraction(403, 50), Fraction(30199, 5000)],
        "Li values",
    )
    gram = li_gram(values)
    negative_direction = gram[0][0] - 2 * gram[0][1] + gram[1][1]
    require(negative_direction == Fraction(-301, 5000), "off-diagonal direction")
    # The transformed roots are -2, -1, 1, 1. Their interior weights are 3 and 6.
    polynomial = [1]
    for s in (-2, -1, 1, 1):
        polynomial = multiply(polynomial, [1, -s, 1])
    gram = li_gram(li_from_companion(polynomial, 8))
    left = [1, -1, 0, 1]
    right = [1, 1, 0, -1]
    expected = [
        [3 * left[i] * left[j] + 6 * right[i] * right[j] for j in range(4)]
        for i in range(4)
    ]
    require(
        gram == expected, "weighted PSD certificate with endpoint and multiplicities"
    )
    require(gram[0][0] * gram[1][1] - gram[0][1] ** 2 > 0, "interior rank")
    require(all(row[2] == 0 and row[1] + row[3] == 0 for row in gram), "kernel")
    print(
        "Hermite certificates: negative direction -301/5000 and rank-two PSD with two zero directions."
    )


def main():
    for m in range(1, 9):
        good, bad = circle_threshold_examples(m, Fraction(101, 100))
        a = li_from_companion(good, 2 * m)
        b = li_from_companion(bad, 2 * m)
        require(a[: m - 1] == b[: m - 1], "short prefixes differ")
        require(a[m - 1] != b[m - 1], "middle moments must distinguish")
        require(a[-1] == 4 * m and b[-1] < 0, "late sign mismatch")
        for poly, values in [(good, a), (bad, b)]:
            require(reconstruct(values[:m]) == poly, "reconstruction mismatch")
        # A separately chosen rational middle and nonzero outer coefficients.
        first = [Fraction(1)] + [Fraction(j * j - 5, j + 2) for j in range(1, m + 1)]
        general = first + list(reversed(first[:-1]))
        require(reconstruct(li_from_companion(general, m)) == general, "general case")
    good, bad = circle_threshold_examples(2, Fraction(2))
    ga, gb = (li_from_companion(poly, 4) for poly in (good, bad))
    pairs = [(ga[i], gb[i]) for i in (0, 1, 3)]
    require(pairs == [(4, 4), (4, Fraction(25, 2)), (8, Fraction(-225, 8))], "quartic")
    print("Checked 24 reconstruction instances in degrees 2 through 16.")
    print("Quartic value pairs for n = 1, 2, 4:", [(str(a), str(b)) for a, b in pairs])

    prefix = 32
    denominator = 2
    while True:
        r = 1 + Fraction(1, denominator)
        if all(value > 0 for value in islice(angular_moments(r), prefix)):
            break
        denominator *= 2
    missed = next(n for n, value in enumerate(angular_moments(r), 1) if value < 0)
    quartic = quartet(r, Fraction(3, 5))
    from_trace = li_from_companion(quartic, missed)
    require(
        from_trace == list(islice(angular_moments(r), missed)), "independent traces"
    )
    require(reconstruct(from_trace[:2]) == quartic, "off-circle quartic recovery")
    require(1 < r < Fraction(5, 3), "strip condition")
    print(
        f"Exact rational quartic at r = {r}: first {prefix} signs positive, first negative at {missed}."
    )
    for n in (1, 2, 3, 8, 17, 32):
        explicit_r = 1 + Fraction(1, 2 * n * 5 ** ((n + 1) // 2))
        margin = Fraction(2, 5**n)
        require(
            all(v >= margin for v in islice(angular_moments(explicit_r), n)),
            "prefix margin",
        )
    # On the grid of even indices, the quartet has radius 4 and cosine 9/20.
    grid = li_from_companion(quartet(Fraction(4), Fraction(9, 20)), 5)
    require(grid[0] == Fraction(7, 40), "sharp-grid first moment")
    require(all(v > 0 for v in grid[:4]) and grid[4] < 0, "sharp grid")
    print(
        "Checked explicit positivity margins and the four passing grid points before the fifth fails."
    )

    # Eight roots, two nonreal phases and negative real roots.
    c1, c2 = Fraction(4, 5), Fraction(5, 9)
    spectrum = multiply(multiply(quartet(Fraction(2), c1), [1, -2 * c2, 1]), [1, 2, 1])
    base, bound = 6, 6**2
    require(base % 2 == 0 and 2**base > 2 * (len(spectrum) - 1), "general gap premise")
    cos1 = list(islice(cosine_multiples(c1), base * bound))
    cos2 = list(islice(cosine_multiples(c2), base * bound))
    j = next(
        k
        for k in range(1, bound + 1)
        if min(cos1[base * k - 1], cos2[base * k - 1]) > Fraction(1, 2)
    )
    require(li_from_companion(spectrum, base * j)[-1] < 0, "two-angle sign cutoff")
    print(
        f"Two-angle degree-eight witness: both phases aligned and Li negative at index {base * j}."
    )
    verify_hermite()


if __name__ == "__main__":
    main()
