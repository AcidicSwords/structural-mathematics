"""Exact Boolean polynomial projection with shared residual spans.

Monomials are variable bit masks; polynomials are sets of masks over GF(2).
No truth-table acquisition outside bounded local source scopes. This is a
complete sparse elimination algorithm, not a worst-case polynomial SAT claim.
"""
from dataclasses import dataclass
from itertools import product
from boolean_zdd import Manager, ZPoly
from receiver_span import TaggedSpan

ZERO = frozenset()
ONE = frozenset((0,))


def key(m):
    return m.bit_count(), m


def mul(a, b):
    if isinstance(a, ZPoly):
        return a.multiply(b)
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
    if isinstance(p, ZPoly):
        return p.value(bits)
    return sum((m & bits) == m for m in p) % 2


def restrict(p, bit, v):
    if isinstance(p, ZPoly):
        return p.restrict(bit, v)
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


def leading(p):
    return p.leading() if isinstance(p, ZPoly) else max(p, key=key)


def terms(p):
    return p.count() if isinstance(p, ZPoly) else len(p)


def same_domain(p, masks):
    return p.manager.from_terms(masks) if isinstance(p, ZPoly) else frozenset(masks)


def derivative(p, bit):
    if isinstance(p, ZPoly):
        return restrict(p, bit, 0) ^ restrict(p, bit, 1)
    return frozenset(m ^ bit for m in p if m & bit)


def contradictory(rows):
    return bool(rows) and not Basis(rows).reduce(same_domain(rows[0], ONE))


class Basis:
    def __init__(self, rows=()):
        self.chart = TaggedSpan(leading, order=key)
        for p in rows:
            self.add(p)

    def reduce(self, p):
        return self.chart.reduce(p)[0]

    def add(self, p):
        return self.chart.add(p)

    def rows(self):
        return self.chart.rows()


def intersection(A, B):
    """Actual intersection via the kernel of B -> ambient/span(A)."""
    a = Basis(A)
    residual = TaggedSpan(leading, order=key)
    origins = []
    common = Basis()
    for p in B:
        r = a.reduce(p)
        reduced, tag = residual.reduce(r)
        if reduced:
            residual.add(r)
            origins.append(p)
        else:
            witness = p
            for i, q in enumerate(origins):
                if tag >> i & 1:
                    witness = witness ^ q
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
    if not rows:
        return None
    image = TaggedSpan(leading, order=key)
    origins = []
    for p in rows:
        if image.add(derivative(p, bit)):
            origins.append(p)
    r, tag = image.reduce(same_domain(rows[0], ONE))
    if r:
        return None
    w = same_domain(rows[0], ZERO)
    for i, p in enumerate(origins):
        if tag >> i & 1:
            w = w ^ p
    assert derivative(w, bit) == same_domain(w, ONE)
    return w ^ same_domain(w, (bit,))


def project(rows, bit, use_functional=True):
    """Return exact projected equations and the actual selected mechanism."""
    h = functional_pivot(rows, bit) if use_functional else None
    if h is not None:
        out = Basis()
        work = 0
        for p in rows:
            p0, p1 = restrict(p, bit, 0), restrict(p, bit, 1)
            d = p0 ^ p1
            work += terms(h)*terms(d)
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
            work += terms(a)*terms(b)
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


def acquired_affine(n, clauses):
    """The entire affine intersection of the source polynomial row span.

    Pivots are ordered by decreasing degree, so any combination involving
    a nonlinear pivot retains its largest such pivot. No global oracle.
    The output equations use the same masks/rhs as affine_boundary.
    """
    rows, _ = compile_source(n, clauses)
    return tuple((sum(m for m in p if m), int(0 in p)) for p in rows
                 if all(m.bit_count() <= 1 for m in p))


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
    backend: str = "sparse"
    source_order: bool = False
    allocated_nodes: int = 0


def choose(rows, remaining):
    """Prefer an actually acquired sparse functional pivot, then low incidence."""
    candidates = []
    for i in sorted(remaining):
        bit = 1 << i
        incidence = sum(terms(derivative(p, bit)) for p in rows)
        h = functional_pivot(rows, bit)
        candidates.append(((0, terms(h)*incidence, i) if h is not None
                           else (1, incidence, i), i))
    return min(candidates)[1]


def decide(n, clauses, order=None, max_steps=None, backend="sparse"):
    """Exact SAT/UNSAT with source-bound replay; budget exhaustion is UNKNOWN."""
    clauses = tuple(tuple(c) for c in clauses)
    rows, _ = compile_source(n, clauses)
    if backend not in ("sparse", "zdd"):
        raise ValueError("invalid polynomial backend")
    manager = Manager(n) if backend == "zdd" else None
    if manager is not None:
        rows = tuple(manager.from_terms(p) for p in rows)
    if order is not None:
        order = tuple(order)
        if len(order) != n or set(order) != set(range(n)):
            raise ValueError("order must be a permutation")
    if max_steps is not None and (type(max_steps) is not int or max_steps < 0):
        raise ValueError("invalid step budget")
    remaining = set(range(n))
    history, steps, chosen = [], [], []
    initial = peak_rows = len(rows)
    peak_terms = sum(map(terms, rows))
    def finish(status, witness):
        return Receipt(tuple(chosen), status, witness, tuple(steps), initial, peak_rows, peak_terms,
                       backend, order is None, 0 if manager is None else len(manager.nodes)-2)
    while True:
        if contradictory(rows):
            return finish("UNSAT", None)
        if not rows:
            bits = 0
            for i, old in reversed(history):
                if any(value(p, bits) for p in old):
                    bits |= 1 << i
                if any(value(p, bits) for p in old):
                    raise ArithmeticError("invalid projection lift")
            if not satisfies(clauses, bits):
                raise ArithmeticError("lift violates actual source")
            return finish("SAT", bits)
        if max_steps is not None and len(chosen) == max_steps:
            return finish("UNKNOWN", None)
        if not remaining:
            raise ArithmeticError("nonzero nonconstant residual with no variables")
        i = choose(rows, remaining) if order is None else order[len(chosen)]
        remaining.remove(i)
        chosen.append(i)
        history.append((i, rows))
        rows, info = project(rows, 1 << i)
        steps.append(info)
        peak_rows = max(peak_rows, len(rows))
        peak_terms = max(peak_terms, sum(map(terms, rows)))


def replay(n, clauses, receipt):
    """Independent source binding by exact replay; never accept UNKNOWN as UNSAT."""
    clauses = tuple(tuple(c) for c in clauses)
    rows, _ = compile_source(n, clauses)
    if len(receipt.order) != len(set(receipt.order)) or any(
            type(i) is not int or not 0 <= i < n for i in receipt.order):
        return False
    if receipt.backend not in ("sparse", "zdd"):
        return False
    manager = Manager(n) if receipt.backend == "zdd" else None
    if manager is not None:
        rows = tuple(manager.from_terms(p) for p in rows)
    initial = peak_rows = len(rows)
    peak_terms = sum(map(terms, rows))
    steps = []
    remaining = set(range(n))
    for i in receipt.order:
        if not rows or contradictory(rows):
            return False
        if receipt.source_order and choose(rows, remaining) != i:
            return False
        remaining.remove(i)
        rows, info = project(rows, 1 << i)
        steps.append(info)
        peak_rows = max(peak_rows, len(rows))
        peak_terms = max(peak_terms, sum(map(terms, rows)))
    if (tuple(steps), initial, peak_rows, peak_terms) != (
            receipt.steps, receipt.initial_rows, receipt.peak_rows, receipt.peak_terms):
        return False
    conflict = contradictory(rows)
    if receipt.allocated_nodes != (0 if manager is None else len(manager.nodes)-2):
        return False
    if receipt.result == "UNSAT":
        return receipt.witness is None and conflict
    if receipt.result == "SAT":
        w = receipt.witness
        return not rows and type(w) is int and 0 <= w < 1 << n and satisfies(clauses, w)
    return False
