"""Build the scored CSV from the published Santa frontier and exact small-row certificates."""

import argparse
import csv
import hashlib
import json
from pathlib import Path

from santa_optima import plan, recipes

FRONTIER = "badb1b3bf92e1a563620712e3f45c487e920c7981ee28ba0366fc3bb68320055"
PUZZLES = "b0c70d849eca078a0e1cf9a4f7b47fd40b7435663f6f84de6725f84724500428"


def from_helpers(starts, targets, limit, helpers):
    """Close all one-instruction targets around each helper, retaining the producing registers."""
    values = list(starts)
    slots = {v: i for i, v in enumerate(starts)}
    result = []

    def add(v, rule):
        op, a, b = rule
        if len(values) >= 48:
            raise ValueError("Persistent allocation is full")
        result.append([op, slots[a], slots[b], len(values)])
        slots[v] = len(values)
        values.append(v)

    for h in [*helpers, None]:
        while True:
            options = recipes(values, limit)
            available = sorted((targets - slots.keys()) & options.keys())
            if not available:
                break
            for v in available:
                add(v, options[v])
        if h is not None and h not in slots:
            if h not in options:
                raise ValueError(f"Unavailable helper {h}")
            add(h, options[h])
    if not targets <= slots.keys():
        raise ValueError("The helper witness missed a target")
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("puzzles", type=Path)
    p.add_argument("frontier", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument(
        "--helper-witness",
        type=Path,
        help="JSON mapping puzzle IDs to helper sequences",
    )
    a = p.parse_args()
    for file, expect in [(a.puzzles, PUZZLES), (a.frontier, FRONTIER)]:
        if hashlib.sha256(file.read_bytes()).hexdigest() != expect:
            raise ValueError("Unexpected input file " + file.name)
    exact = json.loads(
        Path(__file__).with_name("exact_santa.json").read_text(encoding="utf-8")
    )
    exact = {r["id"]: r for r in exact}
    w = json.loads(a.helper_witness.read_text()) if a.helper_witness else {}
    with a.puzzles.open(encoding="utf-8-sig", newline="") as stream:
        puzzles = {r["id"]: r for r in csv.DictReader(stream)}
    with (
        a.frontier.open(encoding="utf-8-sig", newline="") as src,
        a.output.open("x", encoding="utf-8", newline="") as dest,
    ):
        writer = csv.writer(dest, lineterminator="\n")
        writer.writerow(["id", "program"])
        for r in csv.DictReader(src):
            ident = r["id"]
            row = puzzles[ident]
            starts = json.loads(row["starting_values"])
            targets = set(json.loads(row["targets"]))
            limit = int(row["value_limit"])
            program = json.loads(r["program"])
            if ident in exact:
                h = exact[ident]["minimum_auxiliaries"]
                if h and plan(starts, targets, limit, h - 1) is not None:
                    raise ValueError("Stored lower bound contradicted")
                program = plan(starts, targets, limit, h)
                if program is None or len(program) != exact[ident]["optimum"]:
                    raise ValueError("Stored upper bound contradicted")
            if ident in w:
                competing = from_helpers(starts, targets, limit, w[ident])
                if len(competing) <= len(program):
                    program = competing
            writer.writerow([ident, json.dumps(program, separators=(",", ":"))])
    print(hashlib.sha256(a.output.read_bytes()).hexdigest(), a.output)


if __name__ == "__main__":
    main()
