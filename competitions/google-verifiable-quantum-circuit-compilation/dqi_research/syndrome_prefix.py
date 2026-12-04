"""List the sparse errors consistent with 2t-1 native syndrome words."""

from __future__ import annotations

import numpy as np

from residue_observer import Field


def moments(field, error, count):
    """Keys are nonzero field elements; the first organizer moment uses power one."""
    x = np.array(sorted(error), dtype=np.uint16)
    terms = np.array([error[int(v)] for v in x], dtype=np.uint16)
    result = []
    for _ in range(count):
        terms = field.multiply(terms, x)
        result.append(int(np.bitwise_xor.reduce(terms, initial=0)))
    return result


def solve(field, rows, rhs, columns):
    """Particular solution and a basis for its nullspace, or None if inconsistent."""
    mat = np.zeros((len(rhs), columns + 1), dtype=np.uint16)
    if len(rhs):
        mat[:, :columns] = rows
        mat[:, -1] = rhs
    pivots = []
    for j in range(columns):
        r = len(pivots)
        choices = np.flatnonzero(mat[r:, j])
        if not len(choices):
            continue
        i = r + choices[0]
        mat[[r, i]] = mat[[i, r]]
        inv = field.exp[field.order - 1 - field.log[mat[r, j]]]
        mat[r] = field.multiply(mat[r], inv)
        factor = mat[:, j].copy()
        factor[r] = 0
        mat ^= field.multiply(factor[:, None], mat[r].copy())
        pivots.append(j)
    r = len(pivots)
    if np.any(mat[r:, -1]):
        return None
    point = np.zeros(columns, dtype=np.uint16)
    point[pivots] = mat[:r, -1]
    basis = []
    for j in sorted(set(range(columns)) - set(pivots)):
        vector = np.zeros(columns, dtype=np.uint16)
        vector[j] = 1
        vector[pivots] = mat[:r, j]
        basis.append(vector)
    return point, basis


def evaluate(field, coeffs, sites):
    result = np.zeros_like(sites)
    for coefficient in reversed(coeffs):
        result = field.multiply(result, sites) ^ coefficient
    return result


def recover(field, support, words):
    count = len(support)
    powers = support.copy()
    rows = []
    for _ in range(count):
        rows.append(powers)
        powers = field.multiply(powers, support)
    found = solve(field, rows, words[:count], count)
    if found is None or found[1] or np.any(found[0] == 0):
        return None
    error = dict(zip(map(int, support), map(int, found[0]), strict=True))
    return error if moments(field, error, len(words)) == list(words) else None


def list_prefix(field: Field, words, t):
    """Complete list for a promised <=t-sparse input over all nonzero field sites."""
    if len(words) != 2 * t - 1 or not 1 <= t or 2 * t > field.order - 1:
        raise ValueError("Use 2t-1 consecutive positive moments and 2t <= q-1")
    x = np.arange(1, field.order, dtype=np.uint16)
    words = list(map(int, words))
    rows = [words[i : i + t] for i in range(t - 1)]
    affine = solve(field, rows, words[t:], t)
    if affine is None:
        return []
    point, directions = affine
    rank = t - len(directions)
    # For weights < t, this Hankel rank is the true weight. Weight t has rank t-1.
    short = solve(field, [row[:rank] for row in rows], words[rank : rank + t - 1], rank)
    if short is not None and not short[1]:
        support = x[evaluate(field, [*short[0], 1], x) == 0]
        if len(support) == rank:
            error = recover(field, support, words)
            if error is not None:
                return [error]
    if len(directions) != 1:
        return []
    d0 = evaluate(field, [*point, 1], x)
    direction = evaluate(field, directions[0], x)
    if np.any((d0 == 0) & (direction == 0)):
        raise ValueError("Common root contradicts the full-weight input promise")
    active = direction != 0
    inverse = field.exp[field.order - 1 - field.log[direction[active]]]
    votes = field.multiply(d0[active], inverse)
    sites = x[active]
    histogram = np.bincount(votes, minlength=field.order)
    # A full-weight candidate contributes t distinct sites to one bucket.
    buckets = {int(u): [] for u in np.flatnonzero(histogram == t)}
    for site, u in zip(sites, votes, strict=True):
        if int(u) in buckets:
            buckets[int(u)].append(site)
    candidates = []
    for support in buckets.values():
        error = recover(field, np.array(support, dtype=np.uint16), words)
        if error is not None:
            candidates.append(error)
    return candidates
