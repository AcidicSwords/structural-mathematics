"""Shortest Santa programs by resident values and historical target coverage.

Standard library only. Give the host puzzle CSV and a JSON list of expected
optima. Each bound exhaustion is explicitly distinguished from infeasibility.
"""

from argparse import ArgumentParser
from collections import deque
from csv import DictReader
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path


class SearchLimit(Exception):
    """The configured state budget ran out before the search finished."""


def results(resident, limit):
    """Keep one operation for each legal result not already resident."""
    known = set(resident)
    witnesses = {}
    for x, y in combinations_with_replacement(resident, 2):
        options = [("+", x, y, x + y), ("*", x, y, x * y), ("-", y, x, y - x)]
        if y % x == 0:
            options.append(("/", y, x, y // x))
        for op, left, right, value in options:
            if 1 <= value <= limit and value not in known:
                witnesses.setdefault(value, (op, left, right))
    return witnesses


def materialize(starts, capacity, path):
    registers = list(starts) + [None] * (capacity - len(starts))
    program = []
    for op, left, right, result, evicted in path:
        i, j = registers.index(left), registers.index(right)
        if evicted is None:
            d = next(k for k, v in enumerate(registers) if v is None or registers.index(v) != k)
        else:
            d = registers.index(evicted)
        program.append([op, i, j, d])
        registers[d] = result
    return program


def shortest(starts, targets, limit, capacity, max_states=None):
    """Return (register program or None if infeasible, number of states admitted)."""
    if not (1 <= len(starts) <= capacity and limit >= 1):
        raise ValueError("invalid initial register count or value limit")
    if any(not 1 <= v <= limit for v in (*starts, *targets)):
        raise ValueError("value outside the puzzle range")
    if max_states is not None and max_states < 1:
        raise ValueError("state limit must permit the initial state")
    bits = {t: 1 << k for k, t in enumerate(sorted(set(targets)))}
    goal = (1 << len(bits)) - 1
    initial = tuple(sorted(set(starts)))
    root = initial, sum(bits.get(v, 0) for v in initial)
    if root[1] == goal:
        return [], 1
    queue = deque([root])
    parent = {root: None}
    while queue:
        state = queue.popleft()
        resident, seen = state
        for value, (op, left, right) in results(resident, limit).items():
            reached = seen | bits.get(value, 0)
            victims = resident if len(resident) == capacity else (None,)
            for victim in victims:
                kept = tuple(x for x in resident if x != victim)
                successor = tuple(sorted((*kept, value))), reached
                if successor in parent:
                    continue
                if max_states is not None and len(parent) >= max_states:
                    raise SearchLimit(f"reached the {max_states} state limit")
                step = (op, left, right, value, victim)
                parent[successor] = state, step
                if reached == goal:
                    path = []
                    cursor = successor
                    while cursor != root:
                        cursor, move = parent[cursor]
                        path.append(move)
                    return materialize(starts, capacity, reversed(path)), len(parent)
                queue.append(successor)
    return None, len(parent)


def evaluate(op, x, y, limit):
    if op == "+":
        result = x + y
    elif op == "-":
        result = x - y
    elif op == "*":
        result = x * y
    elif op == "/" and x % y == 0:
        result = x // y
    else:
        return None
    return result if 1 <= result <= limit else None


def replay(starts, limit, capacity, program):
    registers = list(starts) + [None] * (capacity - len(starts))
    seen = set(starts)
    for op, i, j, d in program:
        if not all(0 <= k < capacity for k in (i, j, d)):
            raise ValueError("invalid register")
        x, y = registers[i], registers[j]
        if x is None or y is None:
            raise ValueError("undefined source")
        value = evaluate(op, x, y, limit)
        if value is None:
            raise ValueError("illegal arithmetic")
        registers[d] = value
        seen.add(value)
    return registers, seen


def labelled_distance(starts, targets, limit, cap):
    """Literal register-machine graph, used only on tiny exhaustive tests."""
    goal = frozenset(targets)
    root = (tuple(starts) + (None,) * (cap - len(starts)), goal.intersection(starts))
    pending = deque([(root, 0)])
    reached = {root}
    while pending:
        (reg, history), distance = pending.popleft()
        if history == goal:
            return distance
        for i, j, d in product(range(cap), repeat=3):
            if reg[i] is None or reg[j] is None:
                continue
            for op in "+-*/":
                value = evaluate(op, reg[i], reg[j], limit)
                if value is None:
                    continue
                new = reg[:d] + (value,) + reg[d + 1 :], history | ({value} & goal)
                if new not in reached:
                    reached.add(new)
                    pending.append((new, distance + 1))
    return None


def self_test():
    limit, cap = 4, 2
    values = range(1, limit + 1)
    tests = 0
    for size in (1, 2):
        for starts in combinations_with_replacement(values, size):
            for target_count in range(limit + 1):
                for targets in combinations(values, target_count):
                    moves, _ = shortest(starts, targets, limit, cap)
                    distance = None if moves is None else len(moves)
                    if distance != labelled_distance(starts, targets, limit, cap):
                        raise AssertionError((starts, targets, distance))
                    if moves is not None and not set(targets) <= replay(starts, limit, cap, moves)[1]:
                        raise AssertionError("decoder failed")
                    tests += 1
    starts = [1, 3]
    restored, visited = replay(starts, 3, 2, [["-", 1, 0, 1], ["+", 0, 1, 1]])
    history = set(starts)
    if restored != starts or 2 not in visited or 2 in history:
        raise AssertionError("historical-credit discriminator failed")
    return tests


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("puzzles", type=Path)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--max-states", type=int, default=100_000)
    args = parser.parse_args()
    reference = json.loads(args.reference.read_text(encoding="utf-8"))
    expected = {row["id"]: row["optimum"] for row in reference}
    if len(expected) != len(reference):
        raise ValueError("duplicate reference ID")
    records = []
    with args.puzzles.open(encoding="utf-8", newline="") as data:
        for row in DictReader(data):
            ident = row["id"]
            if ident not in expected:
                continue
            starts = json.loads(row["starting_values"])
            targets = json.loads(row["targets"])
            limit, cap = int(row["value_limit"]), int(row["registers"])
            moves, states = shortest(starts, targets, limit, cap, args.max_states)
            if moves is None or len(moves) != expected.pop(ident):
                raise AssertionError(f"optimum mismatch for {ident}")
            if not set(targets) <= replay(starts, limit, cap, moves)[1]:
                raise AssertionError(f"invalid reconstruction for {ident}")
            records.append({"id": ident, "optimum": len(moves), "states": states, "program": moves})
    if expected:
        raise ValueError(f"missing puzzle IDs {sorted(expected)}")
    small_checks = self_test()
    if args.output:
        args.output.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
    print(f"{len(records)} host optima, {sum(r['optimum'] for r in records)} instructions, "
          f"{sum(r['states'] for r in records)} admitted states, {small_checks} tiny literal comparisons")


if __name__ == "__main__":
    main()
