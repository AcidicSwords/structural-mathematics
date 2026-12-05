"""Measure the exact register width of the first-write arithmetic order on every scored row."""

import argparse
import csv
import hashlib
from itertools import combinations_with_replacement, product
import json
from pathlib import Path

from santa_delete import replay


def first_write_order(program, starts, targets, limit):
    states, _ = replay(program, starts, targets, limit)
    known = set(starts)
    definitions = []
    for j, (op, left, right, dest) in enumerate(program):
        value = states[j + 1][dest]
        if value not in known:
            definitions.append((value, op, states[j][left], states[j][right]))
            known.add(value)
    needed = set(targets)
    selected = []
    for row in reversed(definitions):
        value, _, left, right = row
        if value in needed:
            selected.append(row)
            needed.update((left, right))
    return selected[::-1]


def exact_width(starts, order):
    """Return the minimum width and the attaining allocation for this fixed once-only order."""
    birth = dict.fromkeys(starts, 0)
    last = {}
    for j, (value, _, a, b) in enumerate(order, 1):
        if value in birth or a not in birth or b not in birth:
            raise ValueError("Expected the first-definition topological order")
        birth[value] = j
        last[a] = last[b] = j
    changes = [0] * (len(order) + 2)
    for v, end in last.items():
        begin = birth[v] + 1
        if begin < end:
            changes[begin] += 1
            changes[end] -= 1
    loads = []
    load = 1
    for j in range(1, len(order) + 1):
        load += changes[j]
        loads.append(load)
    width = max([len(starts), *loads])
    locations = {v: j for j, v in enumerate(starts) if v in last}
    free = set(range(width)) - set(locations.values())
    physical = []
    for j, (v, op, a, b) in enumerate(order, 1):
        left, right = locations[a], locations[b]
        for x in {a, b}:
            if last[x] == j:
                free.add(locations.pop(x))
        if not free:
            raise ValueError("Predicted width failed to allocate")
        dest = min(free)
        if v in last:
            free.remove(dest)
            locations[v] = dest
        physical.append([op, left, right, dest])
    return width, [j for j, k in enumerate(loads, 1) if k == width], physical


def read(path):
    with path.open(encoding="utf-8-sig", newline="") as f:
        return {r["id"]: r for r in csv.DictReader(f)}


def small_width_check():
    # Each fresh symbol has a chosen pair of earlier inputs. Try every legal
    # overwritten resident independently of the live-interval formula.
    tests = 0
    for operands in product(
        *(combinations_with_replacement(range(i), 2) for i in (2, 3, 4))
    ):
        order = [(j, "+", a, b) for j, (a, b) in enumerate(operands, 2)]
        minimum, _, _ = exact_width([0, 1], order)
        for cap in range(2, 6):
            states = {frozenset((0, 1))}
            for v, _, a, b in order:
                following = set()
                for state in states:
                    if a in state and b in state:
                        if len(state) < cap:
                            following.add(state | {v})
                        for old in state:
                            following.add((state - {old}) | {v})
                states = following
            if bool(states) != (minimum <= cap):
                raise ValueError("Independent register enumeration disagrees")
            tests += 1
    return tests


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("puzzles", type=Path)
    p.add_argument("portfolio", type=Path)
    p.add_argument("receipt", type=Path)
    a = p.parse_args()
    puzzles, portfolio = read(a.puzzles), read(a.portfolio)
    if puzzles.keys() != portfolio.keys():
        raise ValueError("Puzzle and program IDs differ")
    rows = []
    for ident, puzzle in puzzles.items():
        starts = json.loads(puzzle["starting_values"])
        targets = set(json.loads(puzzle["targets"]))
        limit = int(puzzle["value_limit"])
        original = json.loads(portfolio[ident]["program"])
        order = first_write_order(original, starts, targets, limit)
        width, peaks, candidate = exact_width(starts, order)
        if width <= 48:
            replay(candidate, starts, targets, limit)
        if len(candidate) < len(original):
            row = {
                "id": ident,
                "original_length": len(original),
                "first_write_length": len(candidate),
                "exact_once_only_width": width,
                "one_based_peak_writes": peaks,
            }
            if width <= 48:
                row["legal_improvement"] = candidate
            rows.append(row)
    receipt = {
        "puzzles_sha256": hashlib.sha256(a.puzzles.read_bytes()).hexdigest(),
        "portfolio_sha256": hashlib.sha256(a.portfolio.read_bytes()).hexdigest(),
        "puzzles_checked": len(puzzles),
        "independent_tiny_capacity_decisions": small_width_check(),
        "shorter_value_orders": rows,
        "instructions_saved_in_legal_orders": sum(
            r["original_length"] - r["first_write_length"]
            for r in rows
            if "legal_improvement" in r
        ),
    }
    with a.receipt.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(receipt, out, indent=2)
        out.write("\n")
    print(
        len(rows),
        "shorter value orders; legal saving",
        receipt["instructions_saved_in_legal_orders"],
    )


if __name__ == "__main__":
    main()
