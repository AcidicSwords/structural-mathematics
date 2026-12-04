"""Independent rational checks for the examples in the science and logic survey."""

from fractions import Fraction as F
from itertools import combinations, product


def check_tomography():
    basis = ["".join(p) for p in product("IXYZ", repeat=2)]
    omitted = {"XI", "YI", "ZX", "ZY", "ZZ"}
    for a, b in combinations(omitted, 2):
        assert sum(x != y and x != "I" and y != "I" for x, y in zip(a, b)) % 2
    measured = [p for p in basis if p != "II" and p not in omitted]
    assert len(measured) == 10

    def expectation(p, diag):
        if "X" in p or "Y" in p:
            return 0
        return (
            sum(
                x * (-1) ** sum(z == "Z" and bit == 1 for z, bit in zip(p, bits))
                for x, bits in zip(diag, product((0, 1), repeat=2))
            )
            / 2
        )

    h = F(1, 2)
    for a, b, ratio in [
        ([1, 0, 0, 0], [0, 1, 0, 0], h),
        ([1, 0, 0, 0], [0, h, h, 0], F(1, 3)),
        ([h, 0, 0, h], [0, h, h, 0], 0),
    ]:
        x = [F(ai) - bi for ai, bi in zip(a, b)]
        assert sum(x) == 0 and sum(a) == sum(b) == 1
        assert sum(expectation(p, x) ** 2 for p in measured) == ratio * sum(
            t * t for t in x
        )


def multiply(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def check_projectors():
    p = [[1, 0], [0, 0]]
    q = [[F(9, 25), F(12, 25)], [F(12, 25), F(16, 25)]]
    h = [[p[i][j] + q[i][j] for j in range(2)] for i in range(2)]
    assert multiply(q, q) == q and trace(multiply(p, q)) == F(9, 25)
    assert trace(h) == F(2, 5) + F(8, 5)
    assert h[0][0] * h[1][1] - h[0][1] * h[1][0] == F(2, 5) * F(8, 5)
    # Coordinates scaled by diag(1,sqrt(3)) give rational matrices for the three lines.
    lines = [p] + [[[F(1, 4), s * F(3, 4)], [s * F(1, 4), F(3, 4)]] for s in [-1, 1]]
    assert all(multiply(a, a) == a and trace(a) == 1 for a in lines)
    assert all(trace(multiply(a, b)) == F(1, 4) for a, b in combinations(lines, 2))
    assert [[sum(a[i][j] for a in lines) for j in range(2)] for i in range(2)] == [
        [F(3, 2), 0],
        [0, F(3, 2)],
    ]


def check_decay():
    # At log(2) the slow mode contributes 1/2 and the fit 1/4.
    # At log(2)/2 the fit contributes 1/2 and the fast mode 1/4.
    slow_at_t, fast_at_t = F(1, 2), F(1, 16)
    fit_at_t = slow_at_t**2
    fit_at_half_t, fast_at_half_t = F(1, 2), F(1, 4)
    assert slow_at_t - fit_at_t == fit_at_half_t - fast_at_half_t == F(1, 4)
    midpoint = (slow_at_t + fast_at_t) / 2
    midpoint_later = (slow_at_t**2 + fast_at_t**2) / 2
    assert (
        midpoint_later - midpoint**2 == (slow_at_t - fast_at_t) ** 2 / 4 == F(49, 1024)
    )


def check_quantum_marginals():
    from sympy import Matrix, Rational, eye, kronecker_product

    bell = Matrix([1, 0, 0, 1])
    projector = bell * bell.T / 2
    penalty = (
        2 * eye(8)
        - kronecker_product(projector, eye(2))
        - kronecker_product(eye(2), projector)
    )
    assert penalty.eigenvals() == {Rational(1, 2): 2, Rational(3, 2): 2, 2: 4}


def cb04_readings(matrix):
    width = len(matrix)
    q = [row[2] for row in matrix[2:]]

    def coeff(poly, i):
        return poly[i] if 0 <= i < len(poly) else 0

    p = [coeff(q, i - 1) - matrix[i][3] for i in range(width - 2)]
    result = []
    for i, row in enumerate(matrix):
        predicted = [
            coeff(p, i - 1) + coeff(p, i - 2),
            -coeff(p, i - 2) - coeff(q, i),
            coeff(q, i - 2),
            -coeff(p, i) + coeff(q, i - 1),
        ]
        for j in range(4):
            if j <= 1 or (j == 2 and i < 2) or (j == 3 and i >= width - 2):
                result.append(row[j] - predicted[j])
            else:
                assert row[j] == predicted[j]
    return result


def check_tree():
    a, b = ([[F(0) for _ in range(4)] for _ in range(4)] for _ in range(2))
    a[1][0] = a[2][0] = b[0][3] = b[2][1] = F(1, 2)
    assert a != b and sum(map(sum, a)) == sum(map(sum, b)) == 1
    assert cb04_readings(a) == cb04_readings(b) and len(cb04_readings(a)) == 12
    diff = [[x - y for x, y in zip(row_a, row_b)] for row_a, row_b in zip(a, b)]
    # Rows 0,1,2 and columns 3,0,1 are triangular with three nonzero pivots.
    assert [[diff[i][j] for j in (3, 0, 1)] for i in (0, 1, 2)] == [
        [F(-1, 2), 0, 0],
        [0, F(1, 2), 0],
        [0, F(1, 2), F(-1, 2)],
    ]
    assert diff[3] == [0] * 4


def check_refinement():
    for n in range(2, 33):
        classes = [int(i == n - 1) for i in range(n)]
        for depth in range(n - 1):
            assert (classes[0] != classes[1]) == (depth >= n - 2)
            assert len(set(classes)) == depth + 2
            signatures = [(classes[i], classes[min(i + 1, n - 1)]) for i in range(n)]
            labels = {value: i for i, value in enumerate(dict.fromkeys(signatures))}
            classes = [labels[value] for value in signatures]
        assert len(set(classes)) == n


if __name__ == "__main__":
    for check in [
        check_quantum_marginals,
        check_tomography,
        check_projectors,
        check_decay,
        check_tree,
        check_refinement,
    ]:
        check()
        print(check.__name__ + " passed")
