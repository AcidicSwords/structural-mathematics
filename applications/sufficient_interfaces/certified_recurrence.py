"""Exact recurrence proposals, source certificates, and modular consequences.

Only Python's standard library is required. Prefix fitting returns a Proposal,
not an accepted all-time model. A finite explicit linear source supplies the
dimension premise used by certify_source. The residual certificate is scalar
and observer-relative: it need not annihilate the full ambient state vector.

The routines are small exact reference implementations, not asymptotically
fast Hankel/Berlekamp--Massey solvers or a practical factoring benchmark.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
import hashlib
import json


def matvec(a, x):
    return tuple(sum((aij * xj for aij, xj in zip(row, x)), Q(0)) for row in a)


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), Q(0))


def square_solve(a, b):
    """Rational Gaussian solve; None denotes a singular square matrix."""
    n = len(b)
    rows = [[Q(x) for x in row] + [Q(y)] for row, y in zip(a, b)]
    if any(len(row) != n + 1 for row in rows):
        raise ValueError("Expected square matrix")
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        z = rows[j][j]
        rows[j] = [x / z for x in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                z = rows[i][j]
                rows[i] = [x - z * y for x, y in zip(rows[i], rows[j])]
    return tuple(row[-1] for row in rows)


@dataclass(frozen=True)
class Proposal:
    """h[n+r] = sum(coefficients[i] * h[n+i]); finite-prefix status only."""
    coefficients: tuple
    observed_terms: int

    @property
    def order(self):
        return len(self.coefficients)

    @property
    def polynomial(self):
        return tuple(-x for x in self.coefficients) + (Q(1),)


def propose_from_prefix(values):
    """Smallest nonsingular leading-Hankel proposal fitting this prefix.

    Returning a proposal is never a claim that its order is the true rank.
    At least 2*r scalar observations are required for an order-r proposal.
    """
    h = tuple(map(Q, values))
    if not h:
        raise ValueError("An empty transcript supplies no model")
    if not any(h):
        return Proposal((), len(h))
    for r in range(1, len(h) // 2 + 1):
        hankel = [[h[i + j] for j in range(r)] for i in range(r)]
        coeff = square_solve(hankel, h[r : 2 * r])
        if coeff is None:
            continue
        if all(h[k + r] == dot(coeff, h[k : k + r]) for k in range(len(h) - r)):
            return Proposal(coeff, len(h))
    raise ValueError("No determined leading-Hankel proposal at this horizon")


@dataclass(frozen=True)
class LinearSource:
    A: tuple
    q: tuple
    v: tuple

    @staticmethod
    def from_data(A, q, v):
        a = tuple(tuple(map(Q, row)) for row in A)
        qq, vv = tuple(map(Q, q)), tuple(map(Q, v))
        n = len(vv)
        if n < 1 or len(a) != n or len(qq) != n or any(len(row) != n for row in a):
            raise ValueError("Source has inconsistent dimensions")
        return LinearSource(a, qq, vv)

    @property
    def dimension(self):
        return len(self.v)

    def observations(self, count):
        x, h = self.v, []
        for k in range(count):
            h.append(dot(self.q, x))
            if k + 1 < count:
                x = matvec(self.A, x)
        return tuple(h)

    def polynomial_vector(self, polynomial):
        out = (Q(0),) * self.dimension
        for c in reversed(polynomial):
            out = tuple(a + c * b for a, b in zip(matvec(self.A, out), self.v))
        return out

    def binding(self):
        data = [[list(map(str, row)) for row in self.A], list(map(str, self.q)), list(map(str, self.v))]
        return hashlib.sha256(json.dumps(data, separators=(",", ":")).encode()).hexdigest()


@dataclass(frozen=True)
class AcceptedRecurrence:
    coefficients: tuple
    initial: tuple
    source_sha256: str
    certificate: dict

    def term_mod(self, index, modulus):
        """Compute a certified consequence modulo modulus with unit denominators."""
        def reduce(x):
            x = Q(x)
            return x.numerator * pow(x.denominator, -1, modulus) % modulus
        return recurrence_term_mod(
            tuple(reduce(x) for x in self.coefficients),
            tuple(reduce(x) for x in self.initial), index, modulus
        )


def certify_source(source, proposal):
    """Return accepted observer recurrence or an actual earliest differing time.

    The explicit n-dimensional source is the premise. By Cayley--Hamilton,
    n consecutive zero values q A^k p(A)v certify every subsequent residual.
    """
    r, n = proposal.order, source.dimension
    h = source.observations(n + r)
    residuals = tuple(h[k + r] - dot(proposal.coefficients, h[k : k + r]) for k in range(n))
    bad = next((k for k, x in enumerate(residuals) if x), None)
    if bad is not None:
        return {
            "status": "counterexample",
            "source_sha256": source.binding(),
            "time": bad + r,
            "residual_time": bad,
            "actual": h[bad + r],
            "candidate": dot(proposal.coefficients, h[bad : bad + r]),
            "residual": residuals[bad],
            "preceding_residuals_zero": True,
        }
    return AcceptedRecurrence(
        proposal.coefficients,
        h[:r],
        source.binding(),
        {"kind": "explicit-source-Cayley-Hamilton",
         "source_dimension": n,
         "order": r,
         "residual_samples": n,
         "source_observations": n + r,
         "residuals": residuals,
         "source_polynomial_vector": source.polynomial_vector(proposal.polynomial)},
    )


def minimal_recurrence_from_dimension_bound(values, bound):
    """Known-bound scalar acquisition; the supplied bound is not inferred.

    The caller certifies a finite linear realization of dimension <= bound.
    This reference routine performs direct Hankel solves, not fast BM.
    """
    h = tuple(map(Q, values))
    if bound < 1 or len(h) < 2 * bound:
        raise ValueError("Require a known positive bound and 2*bound observations")
    if not any(h[:bound]):
        if any(h[:2*bound]):
            raise ValueError("Transcript contradicts the supplied dimension bound")
        return Proposal((), 2 * bound)
    for r in range(1, bound + 1):
        hankel = [[h[i + j] for j in range(r)] for i in range(r)]
        coeff = square_solve(hankel, h[r : 2 * r])
        if coeff is not None and all(h[k+r] == dot(coeff, h[k:k+r]) for k in range(bound)):
            return Proposal(coeff, 2 * bound)
    raise ValueError("Transcript contradicts the supplied dimension bound")


def recurrence_term_mod(coefficients, initial, index, modulus):
    """x**index modulo a monic recurrence polynomial, over any Z/modulus.

    No division is used after the recurrence has been acquired. Returns the
    value, polynomial remainder, and the actual multiplication counters.
    """
    if modulus < 2 or index < 0 or len(initial) != len(coefficients):
        raise ValueError("Bad modulus, index, or initial window")
    r = len(coefficients)
    if r == 0:
        return {"value": 0, "remainder": [], "polynomial_products": 0,
                "squarings": 0, "index_bits": index.bit_length()}
    c, init = [x % modulus for x in coefficients], [x % modulus for x in initial]
    counters = {"polynomial_products": 0, "squarings": 0}
    def multiply(a, b):
        counters["polynomial_products"] += 1
        v = [0] * (2*r-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                v[i+j] = (v[i+j] + x*y) % modulus
        for k in range(2*r-2, r-1, -1):
            z = v[k]
            for j in range(r):
                v[k-r+j] = (v[k-r+j] + z*c[j]) % modulus
        return v[:r]
    out = [1] + [0] * (r-1)
    base = [0,1] + [0] * (r-2) if r > 1 else [c[0]]
    power = index
    while power:
        if power & 1:
            out = multiply(out, base)
        power >>= 1
        if power:
            base = multiply(base, base)
            counters["squarings"] += 1
    return {"value": sum(x*y for x,y in zip(out, init)) % modulus,
            "remainder": out, **counters, "index_bits": index.bit_length()}

