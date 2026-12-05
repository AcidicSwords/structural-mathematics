"""Recompute maximal minors, both encoder charts and finite ranks independently."""

from itertools import combinations, product
import json
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.five_row_probes import SEEDS, PIVOTS, encode, readings


def rank_mod(matrix, p):
    rows = [[a % p for a in row] for row in matrix]
    pivot = 0
    for j in range(5):
        i = next((i for i in range(pivot, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        inverse = pow(rows[pivot][j], -1, p)
        for i in range(pivot + 1, len(rows)):
            scale = rows[i][j] * inverse
            rows[i] = [(a - scale * b) % p for a, b in zip(rows[i], rows[pivot])]
        pivot += 1
    return pivot


def identities():
    t, x, y, z = sp.symbols("t x y z")
    matrices = {
        k: sp.Matrix(
            [
                [sum(c * t**i for i, c in enumerate(entry)) for entry in row]
                for row in seed
            ]
        )
        for k, seed in SEEDS.items()
    }
    B, H = matrices[2], matrices[3]
    assert (B * H.T).applyfunc(sp.expand) == sp.zeros(3, 2)
    pairs = list(combinations(range(5), 2))
    minors = []
    for i, j in pairs:
        other = [h for h in range(5) if h not in (i, j)]
        dual = H[:, [i, j]].det().expand()
        assert dual == ((-1) ** (i + j - 1) * B[:, other].det()).expand()
        minors.append(dual)
    coeff = sp.Matrix(7, 10, lambda i, j: minors[j].coeff(t, i))
    free = [5, 7, 8]
    pivots = [j for j in range(10) if j not in free]
    assert abs(coeff[:, pivots].det()) == 1
    w = [-x - y, x + y, -z, x - z, x, x, 0, y, z, 0]
    assert (coeff * sp.Matrix(w)).applyfunc(sp.expand) == sp.zeros(7, 1)

    def at(i, j):
        return w[pairs.index((i, j))]

    q = [
        (at(i, j) * at(k, l) - at(i, k) * at(j, l) + at(i, l) * at(j, k)).expand()
        for i, j, k, l in combinations(range(5), 4)
    ]
    assert (q[2] - q[4]).expand() == x * x
    assert q[0].subs(x, 0) == -y * y and q[3].subs({x: 0, y: 0}) == z * z
    # Invert a specified nonzero response, the polynomial t, over arbitrary fields.
    preimage = [2 - x - y, x + y - 2, -z, x - z - 2, x - 1, x, 0, y, z, 1]
    assert (coeff * sp.Matrix(preimage)).applyfunc(sp.expand) == sp.eye(7)[:, 1]
    A, Bp, C, D, E, Fp, G, Hp, I, J = preimage
    quadrics = [
        A * Hp - Bp * Fp + C * E,
        A * I - Bp * G + D * E,
        A * J - C * G + D * Fp,
        Bp * J - C * I + D * Hp,
        E * J - Fp * I + G * Hp,
    ]
    quintic = z**5 - 6 * z**4 + 3 * z**3 + 4 * z**2 - 4 * z + 1
    substitutions = {x: 1 / (1 - z), y: z * (3 * z - 2) / (z - 1) ** 2}
    assert [sp.cancel(v.subs(substitutions)) for v in quadrics] == [
        sp.cancel(quintic / (z - 1) ** 4),
        0,
        0,
        sp.cancel(quintic / (z - 1) ** 3),
        0,
    ]
    assert quintic.subs(z, 1) == -1 and sp.Poly(quintic, z, modulus=2).is_irreducible
    assert sp.discriminant(quintic, z) == -4903 and sp.isprime(4903)
    assert quintic.subs(z, 1662) % 4903 == 0
    factors = (z**2 + 1, z**3 - z + 1)
    assert all(sp.Poly(g, z, modulus=3).is_irreducible for g in factors)
    assert sp.Poly(quintic - sp.prod(factors), z, modulus=3).is_zero
    defining = z**5 - z**4 - z**3 + 2 * z**2 - z - 1
    generator = z**4 - 2 * z**3 + z**2 + z - 1
    assert sp.rem(quintic.subs(z, generator), defining, z) == 0
    for k in (2, 3):
        assert abs(matrices[k].subs(t, 0)[:, PIVOTS[k]].det()) == 1
        kernel_word = encode(k, [[1] + [0] * (4 - k)])
        first = sp.Matrix(kernel_word)
        assert any(
            abs(first[:, cols].det()) == 1 for cols in combinations(range(5), k + 1)
        )
        left = [row if i < 2 else [0] * 5 for i, row in enumerate(kernel_word)]
        right = [
            [0] * 5 if i < 2 else [-v for v in row] for i, row in enumerate(kernel_word)
        ]
        assert (
            left != right
            and sp.Matrix(left).rank() <= 2
            and sp.Matrix(right).rank() <= 2
        )
        assert readings(k, left) == readings(k, right)
        for b in (k, 5, 7):
            params = [
                [(i + 2) ** (j + 1) - 7 for j in range(5 - k)] for i in range(b - k)
            ]
            polys = sp.Matrix(
                1,
                5 - k,
                lambda _, j: sum(t**i * row[j] for i, row in enumerate(params)),
            )
            columns = (polys * matrices[k]).applyfunc(sp.expand)
            expected = [[int(poly.coeff(t, i)) for poly in columns] for i in range(b)]
            assert expected == encode(k, params)
            count = k * (5 + b - k)
            assert readings(k, expected) == [0] * count
            units = []
            for i in range(b):
                for j in range(5):
                    unit = [[0] * 5 for _ in range(b)]
                    unit[i][j] = 1
                    units.append(readings(k, unit))
            assert sp.Matrix(units).rank() == count
    damaged = B.copy()
    damaged[2, 4] = 0
    breaker = [[damaged[2, j].coeff(t, i) for j in range(5)] for i in range(3)]
    assert sp.Matrix(breaker).rank() == 2
    return {
        "coefficient_pivot_determinant": int(coeff[:, pivots].det()),
        "damaged_seed_codeword_rank": 2,
        "quintic_response": "t",
        "minimum_realizing_extension_degree_over_F2_and_Q": 5,
        "fiber_discriminant": -4903,
        "square_root_elimination": ["x^2", "y^2", "z^2"],
    }


def evaluation_cost(k, b):
    """Compare independent sparse dot products to the actual recurrence's add/sub calls."""

    class Counted:
        def __init__(self):
            self.additions = 0

        def combine(self, other):
            self.additions += 1
            return self

        __add__ = __radd__ = __sub__ = __rsub__ = combine

        def __mul__(self, scalar):
            return self

        def __neg__(self):
            return self

    counter = Counted()
    outputs = len(readings(k, [[counter] * 5 for _ in range(b)]))
    nonzeros = 0
    bits = 0
    for row in range(b):
        for column in range(5):
            unit = [[0] * 5 for _ in range(b)]
            unit[row][column] = 1
            coefficients = readings(k, unit)
            nonzeros += sum(c != 0 for c in coefficients)
            bits = max(bits, max(abs(c).bit_length() for c in coefficients))
    return {
        "k": k,
        "b": b,
        "readings": outputs,
        "independent_dot_additions": nonzeros - outputs,
        "recurrence_additions": counter.additions,
        "largest_coefficient_bits": bits,
    }


def projective_inputs(n, p):
    for i in range(n):
        for tail in product(range(p), repeat=n - i - 1):
            yield (0,) * i + (1,) + tail


def exercise(k, b, p):
    s = 5 - k
    ranks = {}
    for v in projective_inputs(s * (b - k), p):
        parameters = [v[i : i + s] for i in range(0, len(v), s)]
        matrix = encode(k, parameters)
        r = rank_mod(matrix, p)
        assert r > k and not any(readings(k, matrix))
        ranks[r] = ranks.get(r, 0) + 1
    assert sum(ranks.values()) == (p ** (s * (b - k)) - 1) // (p - 1)
    return {"k": k, "b": b, "p": p, "rank_histogram": ranks}


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "integer_identities": identities(),
                "evaluation_costs": [
                    evaluation_cost(k, b) for k in (2, 3) for b in (5, 16, 64)
                ],
                "exhaustive": [exercise(k, 5, p) for k in (2, 3) for p in (2, 3)],
            },
            indent=2,
        )
    )
