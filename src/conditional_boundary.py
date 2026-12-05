"""Exact finite boundary certificates over rational weights and counting kernels."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

from sympy import Matrix
from sympy.matrices.exceptions import NonInvertibleMatrixError


def rational(value):
    if isinstance(value, bool) or not isinstance(value, (int, str, Fraction)):
        raise ValueError("use an integer or an exact rational")
    return Fraction(value)


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), Fraction(0))


def probability(values):
    result = tuple(map(rational, values))
    if not result or min(result) < 0 or sum(result) != 1:
        raise ValueError("expected a nonempty probability row")
    return result


def read_game(rows, tests):
    rows = tuple(map(probability, rows))
    tests = tuple(tuple(map(rational, test)) for test in tests)
    if not rows or not tests:
        raise ValueError("at least one source and one detector are required")
    width = len(rows[0])
    if any(len(x) != width for x in (*rows, *tests)):
        raise ValueError("inconsistent output alphabet")
    menu = set(tests)
    if any(min(f) < 0 or max(f) > 1 or tuple(1 - x for x in f) not in menu for f in tests):
        raise ValueError("detectors must lie in [0,1] and include their complements")
    return rows, tests


@dataclass(frozen=True)
class CenterCertificate:
    center: tuple
    radius: Fraction
    # Each atom uses an actual source row, a detector index and a positive mass.
    atoms: tuple


def check_center(rows, tests, cert):
    """Check both directions against the supplied rows, without solving an LP."""
    rows, tests = read_game(rows, tests)
    center, radius = probability(cert.center), rational(cert.radius)
    if len(center) != len(rows[0]) or radius < 0:
        raise ValueError("invalid center or radius")
    predicted = [dot(center, f) for f in tests]
    if any(dot(row, f) - value > radius for row in rows for f, value in zip(tests, predicted)):
        raise ValueError("a source detector exceeds the proposed upper bound")
    weights = []
    payoff = [Fraction(0) for _ in center]
    for i, j, weight in cert.atoms:
        if type(i) is not int or type(j) is not int or not (0 <= i < len(rows) and 0 <= j < len(tests)):
            raise ValueError("invalid source or detector index")
        w = rational(weight)
        if w <= 0:
            raise ValueError("dual masses must be positive")
        weights.append(w)
        value = dot(rows[i], tests[j])
        for b, entry in enumerate(tests[j]):
            payoff[b] += w * (value - entry)
    if sum(weights) != 1 or min(payoff) < radius:
        raise ValueError("dual mixture fails on an output column")
    return radius


def thin_mixture(weights, features, heights):
    """Keep all feature expectations and move uphill in the extra height."""
    weights = list(weights)
    while True:
        active = [i for i, w in enumerate(weights) if w]
        columns = [list((1, *features[i])) for i in active]
        kernel = Matrix(columns).T.nullspace()
        if not kernel:
            return weights
        direction = [Fraction(x) for x in kernel[0]]
        if dot(direction, [heights[i] for i in active]) < 0:
            direction = [-x for x in direction]
        step = min(weights[i] / -x for i, x in zip(active, direction) if x < 0)
        for i, x in zip(active, direction):
            weights[i] += step * x


def acquire_center(rows, tests):
    """Exact small-instance vertex search. A returned certificate checks independently."""
    rows, tests = read_game(rows, tests)
    n = len(rows[0])
    # Eliminate the last center coordinate. Each constraint is a.x >= rhs,
    # with x = (q[0], ..., q[n-2], radius). Keep one maximizing source per test.
    constraints = []
    for j, f in enumerate(tests):
        i = max(range(len(rows)), key=lambda k: dot(rows[k], f))
        normal = tuple(x - f[-1] for x in f[:-1]) + (1,)
        rhs = dot(rows[i], f) - f[-1]
        constraints.append((normal, rhs, (i, j)))
    for k in range(n - 1):
        constraints.append((tuple(int(j == k) for j in range(n)), 0, None))
    constraints.append(((-1,) * (n - 1) + (0,), -1, None))
    objective = Matrix([0] * (n - 1) + [1])
    for active in combinations(constraints, n):
        try:
            inverse = Matrix([c[0] for c in active]).inv()
        except NonInvertibleMatrixError:
            continue
        x = tuple(map(Fraction, inverse * Matrix([c[1] for c in active])))
        if any(dot(normal, x) < rhs for normal, rhs, _ in constraints):
            continue
        dual = tuple(map(Fraction, inverse.T * objective))
        if min(dual) < 0:
            continue
        raw = [(atom, w) for (_, _, atom), w in zip(active, dual) if atom is not None and w]
        features = [tuple(x - tests[j][-1] for x in tests[j][:-1]) for (_, j), _ in raw]
        heights = [dot(rows[i], tests[j]) - tests[j][-1] for (i, j), _ in raw]
        weights = thin_mixture([w for _, w in raw], features, heights)
        atoms = tuple((*atom, w) for (atom, _), w in zip(raw, weights) if w)
        q = (*x[:-1], 1 - sum(x[:-1]))
        center = thin_mixture(q, list(zip(*tests)), [0] * n)
        cert = CenterCertificate(tuple(center), x[-1], atoms)
        check_center(rows, tests, cert)
        return cert
    raise ArithmeticError("no optimal primal-dual basis found")


@dataclass(frozen=True)
class Split:
    first: int
    second: int
    target_class: int
    first_total: int
    second_total: int


def quotient_or_split(edges, labels):
    """Rows are lists of (target, natural multiplicity). Sum parallel edges."""
    if len(edges) != len(labels) or any(type(c) is not int or c < 0 for c in labels):
        raise ValueError("invalid encoding")
    classes = sorted(set(labels))
    if classes != list(range(len(classes))):
        raise ValueError("source names must be attained consecutive integers")
    common = {}
    for i, row in enumerate(edges):
        totals = [0] * len(classes)
        for j, weight in row:
            if type(j) is not int or not 0 <= j < len(edges) or type(weight) is not int or weight < 0:
                raise ValueError("invalid counting edge")
            totals[labels[j]] += weight
        key = labels[i]
        if key in common:
            rep, other = common[key]
            for b, (x, y) in enumerate(zip(other, totals)):
                if x != y:
                    return Split(rep, i, b, x, y)
        else:
            common[key] = (i, totals)
    return tuple(tuple((b, w) for b, w in enumerate(common[key][1]) if w) for key in classes)
