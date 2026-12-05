"""Exact four-address-bit quadratic translations; no ancillary qubits.

Optimal within the grammar of independent low-bit parity products,
linear corrections, and reversible CNOT broadcast to dirty targets.
"""
from collections import deque
from functools import lru_cache
from itertools import combinations

PAIRS4 = tuple(combinations(range(4), 2))


def support(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def normal_form(vectors):
    rows = {}
    for value in vectors:
        for pivot in sorted(rows, reverse=True):
            if value >> pivot & 1:
                value ^= rows[pivot]
        if value:
            pivot = value.bit_length() - 1
            for j in rows:
                if rows[j] >> pivot & 1:
                    rows[j] ^= value
            rows[pivot] = value
    return tuple(rows[j] for j in sorted(rows, reverse=True))


def span(basis):
    values = [0]
    for row in basis:
        values += [x ^ row for x in values]
    return values


def quadratic_part(u, v):
    return sum((((u >> i & 1) * (v >> j & 1)) ^
                ((u >> j & 1) * (v >> i & 1))) << k
               for k, (i, j) in enumerate(PAIRS4))


def factors():
    result = {}
    for u, v in combinations(range(1, 16), 2):
        q = quadratic_part(u, v)
        if q:
            key = lambda p: ((p[0] & p[1]).bit_count(),
                             p[0].bit_count() + p[1].bit_count(), p)
            if q not in result or key((u, v)) < key(result[q]):
                result[q] = (u, v)
    return result


FACTORS = factors()


@lru_cache(maxsize=None)
def minimum_basis(required):
    """Search superspaces in increasing dimension, retaining actual products."""
    queue = deque([required])
    seen = {required}
    while queue:
        space = queue.popleft()
        inside = [q for q in span(space) if q in FACTORS]
        chosen = []
        for q in inside:
            if len(normal_form(chosen + [q])) > len(chosen):
                chosen.append(q)
        if len(chosen) == len(space):
            return tuple(chosen)
        for q in range(1, 64):
            larger = normal_form(space + (q,))
            if larger not in seen:
                seen.add(larger)
                queue.append(larger)
    raise AssertionError("All six coordinate products are available")


def plan(directions):
    """Six masks -> (linear form, linear form, dirty-target direction)."""
    if len(directions) != 6 or any(d < 0 or d & 15 for d in directions):
        raise ValueError("Expected six nonnegative directions disjoint from low bits")
    targets = {}
    for k, direction in enumerate(directions):
        for j in support(direction):
            targets[j] = targets.get(j, 0) ^ (1 << k)
    basis = minimum_basis(normal_form(targets.values()))
    coefficients = {q: i for i, q in enumerate(span(basis))}
    out = [0] * len(basis)
    for j, q in targets.items():
        for k in support(coefficients[q]):
            out[k] ^= 1 << j
    return [(u, v, d) for q, d in zip(basis, out)
            for u, v in [FACTORS[q]] if d]


def lower(directions):
    """Emit exact CX/CCX sequence, restoring controls and all borrowed bits."""
    code = []
    for u, v, direction in plan(directions):
        target, *others = support(direction)
        p = next(support(u))
        uses_p = v >> p & 1
        remainder = v ^ (u if uses_p else 0)
        q = next(support(remainder))
        fan = [f"CX q{target} q{j}" for j in others]
        change = [f"CX q{j} q{p}" for j in support(u ^ (1 << p))]
        change += [f"CX q{j} q{q}" for j in support(remainder ^ (1 << q))]
        if uses_p:
            change.append(f"CX q{p} q{q}")
        code += fan + change + [f"CCX q{p} q{q} q{target}"] + change[::-1]
        code += [f"CX q{j} q{target}" for j in support(u & v)]
        code += fan[::-1]
    return code
