"""Check a register lower bound for the fixed first-production DAG of scored_0470."""

import argparse
import csv
import hashlib
import json
from collections import Counter
from pathlib import Path


PUZZLE = "scored_0470"
PUZZLE_DIGEST = "880306ebe0b57b15fb27356a0abf4e7fc3063f603a2288fec4358329ef8e9de2"
PROGRAM_DIGEST = "20c87ca3996d55986a9ad596c1c6ec4a6e0a658e9db01282caa7f27c949cf0ea"
REGISTER_COUNT = 48
FLOW_UNITS = 49
WINDOW_START, WINDOW_STOP = 27, 186
PIVOT = 137


def digest(value):
    data = json.dumps(value, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(data).hexdigest()


def csv_row(path):
    with path.open(encoding="utf-8-sig", newline="") as source:
        matches = [row for row in csv.DictReader(source) if row["id"] == PUZZLE]
    if len(matches) != 1:
        raise ValueError(f"expected one row for {PUZZLE} in {path.name}")
    return matches[0]


def puzzle(path):
    if path.suffix.lower() == ".json":
        row = json.loads(path.read_text(encoding="utf-8-sig"))
        if not isinstance(row, dict) or row.get("id") != PUZZLE:
            raise ValueError(f"expected the JSON object for {PUZZLE}")
        fields = [row[k] for k in ("starting_values", "targets", "value_limit", "registers")]
    else:
        row = csv_row(path)
        fields = [json.loads(row[k]) for k in ("starting_values", "targets", "value_limit", "registers")]
    if digest(fields) != PUZZLE_DIGEST:
        raise ValueError("puzzle differs from the certified host row")
    return fields


def result(op, a, b):
    if op == "+":
        return a + b
    if op == "-":
        return a - b
    if op == "*":
        return a * b
    if op == "/" and a % b == 0:
        return a // b
    raise ValueError("invalid operation or inexact division")


def dependency_graph(fields, program):
    starts, targets, limit, registers = fields
    if digest(program) != PROGRAM_DIGEST:
        raise ValueError("incumbent row differs from the certified program")
    slots = starts + [None] * (registers - len(starts))
    seen = set(starts)
    first = {}
    for op, i, j, dest in program:
        if any(type(k) is not int or not 0 <= k < registers for k in (i, j, dest)):
            raise ValueError("invalid register")
        a, b = slots[i], slots[j]
        if a is None or b is None:
            raise ValueError("undefined operand")
        value = result(op, a, b)
        if not 1 <= value <= limit:
            raise ValueError("value outside host limits")
        slots[dest] = value
        if value not in seen:
            first[value] = (a, b)
            seen.add(value)
    needed = set(targets)
    if not needed <= seen:
        raise ValueError("missing target")
    for value in reversed(first):
        if value in needed:
            needed.update(first[value])
    nodes = [v for v in first if v in needed]
    if registers != REGISTER_COUNT or len(program) != 240 or len(nodes) != 239:
        raise ValueError("unexpected machine or graph size")
    ids = {v: i for i, v in enumerate(starts + nodes)}
    parents = [()] * len(starts) + [tuple(ids[a] for a in first[v]) for v in nodes]
    return parents, len(starts)


def cut_network(parents, initial_count):
    """Ordinary node i and its split copy n+i charge a resident value once."""
    n = len(parents)
    source, sink = 2 * n, 2 * n + 1
    capacity = {(i, n + i): 1 for i in range(n)}
    pivot = initial_count + PIVOT
    children = []
    for child, inputs in enumerate(parents):
        for parent in inputs:
            capacity[child, parent] = FLOW_UNITS
            capacity[n + parent, child] = FLOW_UNITS
        if pivot in inputs:
            children.append(child)
    if not children:
        raise ValueError("expected a pivot with a future use")
    for i in [*range(initial_count + WINDOW_START), pivot]:
        capacity[source, i] = FLOW_UNITS
    for i in [*range(initial_count + WINDOW_STOP, n), *children]:
        capacity[i, sink] = FLOW_UNITS
    return source, sink, capacity


def verify_paths(paths, source, sink, capacity):
    if not isinstance(paths, list) or len(paths) != FLOW_UNITS:
        raise ValueError("expected 49 source-to-sink paths")
    used = Counter()
    for path in paths:
        if not isinstance(path, list) or any(type(v) is not int for v in path):
            raise ValueError("each path must list integer node IDs")
        if not path or path[0] != source or path[-1] != sink or len(path) != len(set(path)):
            raise ValueError("invalid path or endpoint")
        used.update(zip(path, path[1:]))
    if any(count > capacity.get(edge, 0) for edge, count in used.items()):
        raise ValueError("missing arc or exceeded capacity")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("puzzle", type=Path, help="host puzzles.csv or one organizer puzzle as JSON")
    parser.add_argument("incumbent", type=Path, help="local submission CSV containing the certified row")
    parser.add_argument("--receipt", type=Path, default=Path(__file__).with_name("register_cut_paths.json"))
    args = parser.parse_args()
    program = json.loads(csv_row(args.incumbent)["program"])
    network = cut_network(*dependency_graph(puzzle(args.puzzle), program))
    paths = json.loads(args.receipt.read_text(encoding="utf-8"))
    verify_paths(paths, *network)
    print("scored_0470: 49 verified flow paths across the 159-operation scheduling window")


if __name__ == "__main__":
    main()
