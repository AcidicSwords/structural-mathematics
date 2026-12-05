"""Exact Boolean polynomial projection with shared residual spans.

Monomials are variable bit masks; polynomials are sets of masks over GF(2).
No truth-table acquisition outside bounded local source scopes. This is a
complete sparse elimination algorithm, not a worst-case polynomial SAT claim.
"""
from dataclasses import dataclass
from itertools import product

ZERO = frozenset()
ONE = frozenset((0,))


def key(m):
    return m.bit_count(), m


def mul(a, b):
    out = set()
    for x in a:
        for y in b:
            z = x | y
            if z in out:
                out.remove(z)
            else:
                out.add(z)
    return frozenset(out)


def value(p, bits):
    return sum((m & bits) == m for m in p) % 2


def restrict(p, bit, v):
    out = set()
    for m in p:
        if m & bit and not v:
            continue
        z = m & ~bit
        if z in out:
            out.remove(z)
        else:
            out.add(z)
    return frozenset(out)


class Basis:
    def __init__(self, rows=()):
        self.pivots = {}
        for p in rows:
            self.add(p)

    def reduce(self, p):
        for k in sorted(self.pivots, key=key, reverse=True):
            if k in p:
                p = p ^ self.pivots[k]
        return p

    def add(self, p):
        p = self.reduce(p)
        if p:
            self.pivots[max(p, key=key)] = p
        return p

    def rows(self):
        return tuple(self.pivots[k] for k in sorted(self.pivots, key=key, reverse=True))


def intersection(A, B):
    """Actual intersection via the kernel of B -> ambient/span(A)."""
    a = Basis(A)
    residual = {}
    common = Basis()
    for p in B:
        r, witness = a.reduce(p), p
        for k in sorted(residual, key=key, reverse=True):
            if k in r:
                t, q = residual[k]
                r, witness = r ^ t, witness ^ q
        if r:
            residual[max(r, key=key)] = (r, witness)
        else:
            assert not a.reduce(witness)
            common.add(witness)
    return common.rows()


def complement(U, V):
    basis = Basis(U)
    extra = []
    for p in V:
        r = basis.add(p)
        if r:
            extra.append(r)
    return tuple(extra)


def functional_pivot(rows, bit):
    """Acquire x+h from the source span by solving derivative = 1."""
    pivots = {}
    for p in rows:
        r = frozenset(m ^ bit for m in p if m & bit)
        witness = p
        for k in sorted(pivots, key=key, reverse=True):
            if k in r:
                t, q = pivots[k]
                r, witness = r ^ t, witness ^ q
        if r:
            pivots[max(r, key=key)] = (r, witness)
    r, w = ONE, ZERO
    for k in sorted(pivots, key=key, reverse=True):
        if k in r:
            t, q = pivots[k]
            r, w = r ^ t, w ^ q
    if r:
        return None
    assert frozenset(m for m in w if m & bit) == frozenset((bit,))
    return w ^ frozenset((bit,))


def project(rows, bit, use_functional=True):
    """Return exact projected equations and the actual selected mechanism."""
    h = functional_pivot(rows, bit) if use_functional else None
    if h is not None:
        out = Basis()
        work = 0
        for p in rows:
            p0, p1 = restrict(p, bit, 0), restrict(p, bit, 1)
            d = p0 ^ p1
            work += len(h)*len(d)
            out.add(p0 ^ mul(h, d))
        return out.rows(), ("functional", 0, 0, 0, work)
    V0 = Basis(restrict(p, bit, 0) for p in rows).rows()
    V1 = Basis(restrict(p, bit, 1) for p in rows).rows()
    U = intersection(V0, V1)
    A, B = complement(U, V0), complement(U, V1)
    out = Basis(U)
    work = 0
    for a in A:
        for b in B:
            work += len(a)*len(b)
            out.add(mul(a, b))
    return out.rows(), ("shared", len(U), len(A), len(B), work)


def point_poly(scope, assignment):
    p = ONE
    for i, v in zip(scope, assignment):
        q = frozenset((1 << i,))
        p = mul(p, q if v else ONE ^ q)
    return p


def compile_source(n, clauses):
    """Recover local identities from source scopes (each width <= 3).

    On each actual clause scope intersect all source clauses contained in it.
    Forbidden point indicators span ALL local vanishing functions. The
    collected equations define exactly the original formula, not its hull.
    """
    if type(n) is not int or n < 0:
        raise ValueError("invalid variable count")
    clauses = tuple(tuple(c) for c in clauses)
    if any(len(c) > 3 for c in clauses) or any(
            type(l) is not int or not 1 <= abs(l) <= n for c in clauses for l in c):
        raise ValueError("invalid 3-CNF")
    groups = tuple((c, frozenset(abs(l)-1 for l in c)) for c in clauses)
    scopes = sorted(set(s for _, s in groups), key=lambda s: tuple(sorted(s)))
    raw = []
    for s in scopes:
        scope = tuple(sorted(s))
        local = tuple(c for c, t in groups if t <= s)
        for a in product((0, 1), repeat=len(scope)):
            vals = dict(zip(scope, a))
            if any(not any(vals[abs(l)-1] == int(l > 0) for l in c) for c in local):
                raw.append(point_poly(scope, a))
    return Basis(raw).rows(), len(raw)


def satisfies(clauses, bits):
    return all(any(bool(bits & (1 << (abs(l)-1))) == (l > 0) for l in c)
               for c in clauses)


@dataclass(frozen=True)
class Receipt:
    order: tuple[int, ...]
    result: str
    witness: int | None
    steps: tuple[tuple, ...]
    initial_rows: int
    peak_rows: int
    peak_terms: int


def choose(rows, remaining):
    """Prefer an actually acquired sparse functional pivot, then low incidence."""
    candidates = []
    for i in remaining:
        bit = 1 << i
        incidence = sum(sum(bool(m & bit) for m in p) for p in rows)
        h = functional_pivot(rows, bit)
        candidates.append(((0, len(h)*incidence, i) if h is not None
                           else (1, incidence, i), i))
    return min(candidates)[1]


def decide(n, clauses, order=None, max_steps=None):
    """Exact SAT/UNSAT with source-bound replay; budget exhaustion is UNKNOWN."""
    clauses = tuple(tuple(c) for c in clauses)
    rows, _ = compile_source(n, clauses)
    if order is not None:
        order = tuple(order)
        if len(order) != n or set(order) != set(range(n)):
            raise ValueError("order must be a permutation")
    if max_steps is not None and (type(max_steps) is not int or max_steps < 0):
        raise ValueError("invalid step budget")
    remaining = set(range(n))
    history, steps, chosen = [], [], []
    initial = peak_rows = len(rows)
    peak_terms = sum(map(len, rows))
    while True:
        if not Basis(rows).reduce(ONE):
            return Receipt(tuple(chosen), "UNSAT", None, tuple(steps), initial, peak_rows, peak_terms)
        if not rows:
            bits = 0
            for i, old in reversed(history):
                if any(value(p, bits) for p in old):
                    bits |= 1 << i
                if any(value(p, bits) for p in old):
                    raise ArithmeticError("invalid projection lift")
            if not satisfies(clauses, bits):
                raise ArithmeticError("lift violates actual source")
            return Receipt(tuple(chosen), "SAT", bits, tuple(steps), initial, peak_rows, peak_terms)
        if max_steps is not None and len(chosen) == max_steps:
            return Receipt(tuple(chosen), "UNKNOWN", None, tuple(steps), initial, peak_rows, peak_terms)
        if not remaining:
            raise ArithmeticError("nonzero nonconstant residual with no variables")
        i = choose(rows, remaining) if order is None else order[len(chosen)]
        remaining.remove(i)
        chosen.append(i)
        history.append((i, rows))
        rows, info = project(rows, 1 << i)
        steps.append(info)
        peak_rows = max(peak_rows, len(rows))
        peak_terms = max(peak_terms, sum(map(len, rows)))


def replay(n, clauses, receipt):
    """Independent source binding by exact replay; never accept UNKNOWN as UNSAT."""
    clauses = tuple(tuple(c) for c in clauses)
    rows, _ = compile_source(n, clauses)
    if len(receipt.order) != len(set(receipt.order)) or any(
            type(i) is not int or not 0 <= i < n for i in receipt.order):
        return False
    initial = peak_rows = len(rows)
    peak_terms = sum(map(len, rows))
    steps = []
    for i in receipt.order:
        if not rows or not Basis(rows).reduce(ONE):
            return False
        rows, info = project(rows, 1 << i)
        steps.append(info)
        peak_rows = max(peak_rows, len(rows))
        peak_terms = max(peak_terms, sum(map(len, rows)))
    if (tuple(steps), initial, peak_rows, peak_terms) != (
            receipt.steps, receipt.initial_rows, receipt.peak_rows, receipt.peak_terms):
        return False
    if receipt.result == "UNSAT":
        return receipt.witness is None and not Basis(rows).reduce(ONE)
    if receipt.result == "SAT":
        w = receipt.witness
        return not rows and type(w) is int and 0 <= w < 1 << n and satisfies(clauses, w)
    return False
