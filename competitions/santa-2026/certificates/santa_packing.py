"""Bound the number of auxiliary values by packing arithmetic target observations."""

import argparse
import csv
import json
from collections import Counter
from math import isqrt
from pathlib import Path


def outputs(a, b, limit):
    larger, smaller = max(a, b), min(a, b)
    results = {larger + smaller, larger - smaller, larger * smaller}
    if larger % smaller == 0:
        results.add(larger // smaller)
    return {value for value in results if 0 < value <= limit}


def single_operands(target, known, limit):
    possible = set()
    for b in known - {target}:
        possible.update((target - b, b - target, target + b, target * b))
        if target % b == 0:
            possible.add(target // b)
        if b % target == 0:
            possible.add(b // target)
    if target % 2 == 0:
        possible.add(target // 2)
    root = isqrt(target)
    if root * root == target:
        possible.add(root)
    return {a for a in possible - known if 1 <= a <= limit}


def shared_pairs(x, y, known, limit):
    # Write allowed results of a >= b as S=a+b, D=a-b, P=ab, Q=a/b.
    # Solve all six assignments of two distinct outputs; switching x,y
    # supplies both assignments of values to the named operations.
    for z, w in ((x, y), (y, x)):
        candidates = []
        if z > w and (z - w) % 2 == 0:  # (S,D)
            candidates.append(((z + w) // 2, (z - w) // 2))
        if z * z >= 4 * w:  # (S,P)
            disc = isqrt(z * z - 4 * w)
            if disc * disc == z * z - 4 * w and (z - disc) % 2 == 0:
                candidates.append(((z + disc) // 2, (z - disc) // 2))
        if z % (w + 1) == 0:  # (S,Q)
            b = z // (w + 1)
            candidates.append((w * b, b))
        disc = isqrt(z * z + 4 * w)  # (D,P)
        if disc * disc == z * z + 4 * w and (disc - z) % 2 == 0:
            b = (disc - z) // 2
            candidates.append((b + z, b))
        if w > 1 and z % (w - 1) == 0:  # (D,Q)
            b = z // (w - 1)
            candidates.append((w * b, b))
        if z % w == 0:  # (P,Q)
            b = isqrt(z // w)
            if b * b * w == z:
                candidates.append((w * b, b))
        for a, b in candidates:
            if 1 <= b < a <= limit and a not in known and b not in known:
                if {x, y} <= outputs(a, b, limit):
                    yield a, b


def packing(starts, targets, limit):
    known = starts | targets
    forced = set(targets - starts) - {1}
    for a in known:
        for b in known:
            forced -= outputs(a, b, limit) - {a, b}
    # C_j pools every predecessor branch. Arbitrarily many target writes may
    # occur before the next helper.
    early = []
    available = set(starts)
    for _ in range(2):
        while True:
            generated = set().union(
                *(outputs(a, b, limit) for a in available for b in available if a <= b)
            )
            hits = (targets - available) & generated
            if not hits:
                break
            available |= hits
        available |= generated
        early.append(available - known)
    return len(targets - starts) + auxiliary_floor(known, forced, limit, early)


def auxiliary_floor(known, forced, limit, early=()):
    """Lower-bound helpers beyond the granted values for the forced target writes."""
    ordered = sorted(forced)
    bonuses = {}
    for i, t in enumerate(ordered):
        for s in ordered[:i]:
            for a, b in shared_pairs(t, s, known, limit):
                bonuses[a, b] = len(outputs(a, b, limit) & forced) - 1
    supports = Counter(a for t in forced for a in single_operands(t, known, limit))
    neighbors = {}
    for (a, b), weight in bonuses.items():
        neighbors.setdefault(a, []).append(weight)
        neighbors.setdefault(b, []).append(weight)
    single = sorted(supports.values(), reverse=True)
    extra = sorted((w - 1 for w in bonuses.values() if w > 1), reverse=True)
    vertices = supports.keys() | neighbors.keys()
    helpers = 0
    while True:
        pairs = helpers * (helpers - 1) // 2
        capacity = sum(single[:helpers]) + 2 * pairs + sum(extra[:pairs])
        if capacity >= len(forced):
            weights = {
                a: 2 * supports[a]
                + sum(sorted(neighbors.get(a, ()), reverse=True)[: max(0, helpers - 1)])
                for a in vertices
            }
            twice = sum(sorted(weights.values(), reverse=True)[:helpers])
            for j, allowed in enumerate(early, 1):
                if j > helpers:
                    break
                inside = sorted(
                    (w for a, w in weights.items() if a in allowed), reverse=True
                )
                outside = sorted(
                    (w for a, w in weights.items() if a not in allowed), reverse=True
                )
                twice = min(
                    twice,
                    max(
                        sum(inside[:z]) + sum(outside[: helpers - z])
                        for z in range(j, helpers + 1)
                    ),
                )
            if pairs + twice // 2 >= len(forced):
                return helpers
        helpers += 1


def pair_selftest():
    for limit in (7, 14, 31):
        known = {1, 3, 7}
        edges = {}
        for a in range(1, limit + 1):
            for b in range(1, a):
                if a in known or b in known:
                    continue
                values = outputs(a, b, limit) - {1}
                for x in values:
                    for y in values:
                        if x < y:
                            edges.setdefault((x, y), set()).add((a, b))
        for y in range(2, limit + 1):
            for x in range(2, y):
                if set(shared_pairs(x, y, known, limit)) != edges.get((x, y), set()):
                    raise AssertionError((x, y, limit))
        for x in range(2, limit + 1):
            single = {
                h
                for h in range(1, limit + 1)
                if h not in known
                and (
                    x in outputs(h, h, limit)
                    or any(x in outputs(h, b, limit) for b in known - {x})
                )
            }
            if single_operands(x, known, limit) != single:
                raise AssertionError((x, limit))


def finite_check(limit=7):
    """Compare the packing floor to every selected exact optimum on a tiny machine."""
    from itertools import combinations
    from santa_optima import recipes

    universe = range(1, limit + 1)
    checked = 0
    for width in (1, 2):
        for initial in combinations(universe, width):
            starts = frozenset(initial)
            states = {starts}
            pending = [starts]
            while pending:
                state = pending.pop()
                for value in recipes(sorted(state), limit).keys() - state:
                    child = state | {value}
                    if child not in states:
                        states.add(child)
                        pending.append(child)
            for count in (1, 2, 3):
                for selection in combinations(universe, count):
                    targets = set(selection)
                    optimum = min(len(s) - len(starts) for s in states if targets <= s)
                    if packing(starts, targets, limit) > optimum:
                        raise AssertionError((initial, selection, optimum))
                    checked += 1
    return checked


if __name__ == "__main__":
    from santa_floor import floor

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("puzzles", type=Path)
    parser.add_argument("optima", type=Path)
    parser.add_argument("--bounded", type=Path, help="Receipt from santa_bounded.py")
    parser.add_argument(
        "--tiny-check",
        action="store_true",
        help="Compare every one/two-start, one-to-three-target puzzle at limit seven",
    )
    args = parser.parse_args()
    pair_selftest()
    if args.tiny_check:
        print(f"independent finite comparisons: {finite_check()}")
    exact = {r["id"]: r["optimum"] for r in json.loads(args.optima.read_text())}
    aux = {}
    if args.bounded:
        aux = {
            r["id"]: r["helpers"] + 1
            for r in json.loads(args.bounded.read_text())
            if r["outcome"] == "failure"
        }
    total = before = gained = 0
    with args.puzzles.open(newline="") as f:
        for r in csv.DictReader(f):
            starts = json.loads(r["starting_values"])
            targets = set(json.loads(r["targets"]))
            limit = int(r["value_limit"])
            _, previous = floor(starts, targets, limit)
            previous = max(previous, exact.get(r["id"], 0))
            after = max(
                previous,
                packing(set(starts), targets, limit),
                len(targets - set(starts)) + aux.get(r["id"], 0),
            )
            if r["id"] in exact and after > exact[r["id"]]:
                raise AssertionError("bound exceeds optimum")
            before += previous
            total += after
            gained += after > previous
    print(before, total, gained)
