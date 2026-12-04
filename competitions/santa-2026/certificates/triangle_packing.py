"""Bound target-producing arithmetic by forests of first uses and triangles of helper pairs."""

from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt

from one_new_value import possible_operand
from santa_packing import outputs, shared_pairs
from two_helper_join import doubles, partners


def forced_targets(pool, targets):
    known = pool | targets
    return {
        t
        for t in (targets - pool) - {1}
        if not any(
            b != t and b in known for a in known - {t} for b in possible_operand(t, a)
        )
    }


def single_ranks(forced, known, limit):
    """Rank of the available target-dependency edges for each single helper."""
    edges = defaultdict(list)
    for t in forced:
        for operand in known - {t}:
            source = operand if operand in forced else 0
            for helper, *_ in partners(t, operand, limit):
                if helper not in known:
                    edges[helper].append((source, t))
        for helper, _ in doubles(t):
            if helper not in known:
                edges[helper].append((0, t))
    ranks = Counter()
    for helper, links in edges.items():
        parent = {}

        def root(v):
            while v in parent:
                v = parent[v]
            return v

        for a, b in links:
            a, b = root(a), root(b)
            if a != b:
                parent[a] = b
                ranks[helper] += 1
    return ranks


def transforms(target):
    t = target
    return (
        (-1, t, 0, 1),
        (1, -t, 0, 1),
        (1, t, 0, 1),
        (0, t, 1, 0),
        (1, 0, 0, t),
        (t, 0, 0, 1),
    )


def compose(outer, inner):
    a, b, c, d = outer
    e, f, g, h = inner
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def apply(matrix, x):
    a, b, c, d = matrix
    numerator, denominator = a * x + b, c * x + d
    return (
        numerator // denominator if denominator and numerator % denominator == 0 else 0
    )


def fixed_points(matrix):
    a, b, c, d = matrix
    linear = d - a
    if c == 0:
        if linear == 0:
            return None if b == 0 else ()
        return (b // linear,) if b % linear == 0 else ()
    discriminant = linear * linear + 4 * c * b
    if discriminant < 0:
        return ()
    r = isqrt(discriminant)
    if r * r != discriminant:
        return ()
    return tuple(z // (2 * c) for z in (-linear + r, -linear - r) if z % (2 * c) == 0)


def triangle_placements(forced, known, limit):
    """Return (three helper values, three distinct target labels), or None for an identity."""
    maps = {t: transforms(t) for t in forced}
    placements = []
    for t, u, v in combinations(sorted(forced), 3):
        found = set()
        for first in maps[t]:
            for second in maps[u]:
                pair = compose(second, first)
                for third in maps[v]:
                    roots = fixed_points(compose(third, pair))
                    if roots is None:
                        return None
                    for a in roots:
                        if not 1 <= a <= limit or a in known:
                            continue
                        b = apply(first, a)
                        c = apply(second, b) if 1 <= b <= limit else 0
                        if (
                            not 1 <= c <= limit
                            or len({a, b, c}) < 3
                            or b in known
                            or c in known
                        ):
                            continue
                        if (
                            t in outputs(a, b, limit)
                            and u in outputs(b, c, limit)
                            and v in outputs(c, a, limit)
                        ):
                            found.add(tuple(sorted((a, b, c))))
        placements.extend((abc, (t, u, v)) for abc in found)
    return placements


def charge(pool, targets, limit, placements):
    known = pool | targets
    forced = forced_targets(pool, targets)
    if not forced:
        return 0
    singles = single_ranks(forced, known, limit)
    bonus = {}
    for t, u in combinations(sorted(forced), 2):
        for a, b in shared_pairs(t, u, known, limit):
            bonus[a, b] = len(forced & outputs(a, b, limit)) - 1
    neighbors = defaultdict(list)
    for (a, b), weight in bonus.items():
        neighbors[a].append(weight)
        neighbors[b].append(weight)
    incident = None
    if placements is not None:
        triples = {
            abc
            for abc, ts in placements
            if all(t in forced for t in ts) and all(a not in known for a in abc)
        }
        incident = Counter(a for abc in triples for a in abc)
    for h in range(1, len(forced) + 1):
        edges = h * (h - 1) // 2
        if incident is not None:
            per_vertex = (h - 1) * (h - 2) // 2
            top = sorted((min(n, per_vertex) for n in incident.values()), reverse=True)[
                :h
            ]
            max_triangles = sum(top) // 3
            while edges and 3 * max_triangles * h < 4 * edges * edges - h * h * edges:
                edges -= 1
        prices = (
            2 * singles[a] + sum(sorted(neighbors[a], reverse=True)[: h - 1])
            for a in singles.keys() | neighbors.keys()
        )
        if edges + sum(sorted(prices, reverse=True)[:h]) // 2 >= len(forced):
            return h
    # If even this relaxed capacity fails at h = |forced|, one more is a valid lower bound.
    return len(forced) + 1
