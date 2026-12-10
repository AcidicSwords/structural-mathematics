"""Exact puzzle interfaces: parity-coercivity certificates and Gaussian defects.

Discovery is separate from verification.  A cut certificate is checked against
the original weighted edge list, not just against a supplied slack matrix.
All arithmetic is rational.  The routines make no promise to find a certificate
for an arbitrary MAX-CUT instance.
"""

from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm


def matrix(rows):
    return [[Q(x) for x in row] for row in rows]


def zeros(n, m=None):
    return [[Q(0) for _ in range(n if m is None else m)] for _ in range(n)]


def primitive_row(row):
    """Return f = scale * z, where z is an actual primitive integer row."""
    row = list(map(Q, row))
    denominator = lcm(*(x.denominator for x in row)) if row else 1
    integers = [int(x * denominator) for x in row]
    content = gcd(*integers) if integers else 0
    if content == 0:
        return Q(0), integers
    return Q(content, denominator), [x // content for x in integers]


def laplacian(n, edges):
    result = zeros(n)
    for i, j, weight in edges:
        weight = Q(weight)
        if not (0 <= i < n and 0 <= j < n) or i == j:
            raise ValueError("Edges must join distinct supplied vertices")
        if weight < 0:
            raise ValueError("This contract uses nonnegative edge weights")
        result[i][i] += weight
        result[j][j] += weight
        result[i][j] -= weight
        result[j][i] -= weight
    return result


def cut_value(edges, signs):
    if any(s not in (-1, 1) for s in signs):
        raise ValueError("A cut witness must contain literal signs")
    return sum((Q(w) for i, j, w in edges if signs[i] != signs[j]), Q(0))


def acquire_clique_slack(n, cliques):
    """Produce F, W, mu and source edges from weighted clique records.

    A clique record is (vertices, weight). Overlapping edges add their weights.
    Each row of F is an actual clique indicator; no SDP solver is called.
    """
    edge_weights = {}
    rows, weights, mu = [], [], [Q(0)] * n
    for vertices, weight in cliques:
        vertices = tuple(vertices)
        weight = Q(weight)
        if len(set(vertices)) != len(vertices) or len(vertices) < 2:
            raise ValueError("Use distinct vertices and clique order at least two")
        if any(i < 0 or i >= n for i in vertices) or weight < 0:
            raise ValueError("Invalid source clique")
        rows.append([int(i in vertices) for i in range(n)])
        weights.append(weight / 4)
        for i in vertices:
            mu[i] += weight * len(vertices) / 4
        for at, i in enumerate(vertices):
            for j in vertices[at + 1:]:
                edge = tuple(sorted((i, j)))
                edge_weights[edge] = edge_weights.get(edge, Q(0)) + weight
    edges = [(i, j, w) for (i, j), w in sorted(edge_weights.items())]
    return {"n": n, "edges": edges, "F": rows, "weights": weights, "mu": mu}


def verify_cut_certificate(source, signs):
    """Verify a source-bound upper bound and optional attaining cut.

    The identity checked is Diag(mu) - L/4 = F^T Diag(weights) F.
    Rational rows are normalized before using parity. An unattained upper bound
    is returned as OPEN, never as a proof that no better cut exists.
    """
    n = source["n"]
    edges = source["edges"]
    F = matrix(source["F"])
    weights = list(map(Q, source["weights"]))
    mu = list(map(Q, source["mu"]))
    if len(mu) != n or len(signs) != n or len(F) != len(weights):
        raise ValueError("Dimension mismatch")
    if any(len(row) != n for row in F) or any(w < 0 for w in weights):
        raise ValueError("Invalid factor dimensions or weight signs")
    L = laplacian(n, edges)
    S = [[(mu[i] if i == j else 0) - L[i][j] / 4
          for j in range(n)] for i in range(n)]
    gram = [[sum((w * row[i] * row[j]
                  for row, w in zip(F, weights)), Q(0))
             for j in range(n)] for i in range(n)]
    if S != gram:
        return {"valid": False, "status": "REJECT", "reason": "source slack mismatch"}
    primitive = [primitive_row(row) for row in F]
    scaled_weights = [w * scale * scale
                      for (scale, _), w in zip(primitive, weights)]
    lower = sum((w * (sum(row) % 2)
                 for (_, row), w in zip(primitive, scaled_weights)), Q(0))
    upper_sdp = sum(mu, Q(0))
    upper_cut = upper_sdp - lower
    value = cut_value(edges, signs)
    residual = sum((w * sum(a * s for a, s in zip(row, signs)) ** 2
                    for row, w in zip(F, weights)), Q(0))
    if value != upper_sdp - residual or residual < lower:
        raise AssertionError("Exact source identity or parity calculation failed")
    return {
        "valid": True,
        "status": "OPTIMAL" if value == upper_cut else "OPEN",
        "cut": value,
        "sdp_dual_upper": upper_sdp,
        "residual_lower": lower,
        "combinatorial_upper": upper_cut,
        "actual_residual": residual,
        "primitive_rows": [row for _, row in primitive],
        "primitive_weights": scaled_weights,
    }


def sign_kernel_candidates(S):
    """Enumerate ker(S) intersect {+1,-1}^n in at most 2^corank candidates.

    Exact rational linear algebra is used; positivity is not assumed or inferred
    here. To certify an optimization face, the caller separately needs S >= 0
    and its source dual identity.
    """
    import sympy as sp
    S = sp.Matrix(S)
    n = S.cols
    basis = S.nullspace()
    if not basis:
        return {"corank": 0, "candidate_count": 1, "signs": []}
    V = sp.Matrix.hstack(*basis)
    r = V.cols
    pivots = list(V.T.rref()[1])
    inverse = V.extract(pivots, list(range(r))).inv()
    accepted = []
    for seed in product((-1, 1), repeat=r):
        candidate = V * inverse * sp.Matrix(seed)
        if all(x in (-1, 1) for x in candidate):
            accepted.append([int(x) for x in candidate])
    return {"corank": r, "candidate_count": 2 ** r, "signs": accepted}


def exterior_mul(a, b):
    """Exterior polynomials as mask -> rational coefficient, ascending order."""
    out = {}
    for i, ai in a.items():
        for j, bj in b.items():
            if i & j:
                continue
            swaps = sum((j & ((1 << k) - 1)).bit_count()
                        for k in range(i.bit_length()) if (i >> k) & 1)
            mask = i | j
            out[mask] = out.get(mask, Q(0)) + (-1) ** swaps * ai * bj
    return {mask: value for mask, value in out.items() if value}


def gaussian_coefficients(A, constant=1):
    """Divided exterior exponential. No ordinary exponential approximation."""
    A = matrix(A)
    n = len(A)
    if any(len(row) != n for row in A) or any(A[i][j] != -A[j][i]
           for i in range(n) for j in range(n)):
        raise ValueError("A must be alternating")
    result = {0: Q(constant)} if constant else {}
    for i in range(n):
        for j in range(i + 1, n):
            result = exterior_mul(result, {0: Q(1), (1 << i) | (1 << j): A[i][j]})
    return result


def pfaffian(A):
    """Independent recursive Pfaffian, intended for small exact certificates."""
    n = len(A)
    if n % 2:
        return Q(0)
    if n == 0:
        return Q(1)
    return sum(((-1) ** (j + 1) * Q(A[0][j]) * pfaffian(
        [[A[k][l] for l in range(n) if l not in (0, j)]
         for k in range(n) if k not in (0, j)])
                for j in range(1, n)), Q(0))


def four_leg_gaussian_residual(signature):
    """Return the exact Gaussian chart and quartic defect when f_empty != 0.

    Odd parity and the zero-constant chart require a different representation.
    They are rejected explicitly rather than silently projected away.
    """
    f = {int(mask): Q(v) for mask, v in signature.items() if v}
    if any(mask < 0 or mask >= 16 for mask in f):
        raise ValueError("Four supplied legs required")
    if any(mask.bit_count() % 2 for mask in f):
        return {"status": "OTHER_PARITY", "reason": "nonzero odd coefficient"}
    c = f.get(0, Q(0))
    if c == 0:
        return {"status": "OTHER_CHART", "reason": "zero constant coefficient"}
    P = zeros(4)
    for i in range(4):
        for j in range(i + 1, 4):
            P[i][j] = f.get((1 << i) | (1 << j), Q(0))
            P[j][i] = -P[i][j]
    delta = c * f.get(15, Q(0)) - pfaffian(P)
    G = gaussian_coefficients([[x / c for x in row] for row in P], c)
    return {"status": "GAUSSIAN" if delta == 0 else "QUARTIC_DEFECT",
            "constant": c, "delta": delta, "residual_coefficient": delta / c,
            "gaussian": G}
