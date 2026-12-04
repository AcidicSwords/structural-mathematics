"""Exact bounded search for Santa certificates by counting distinct auxiliary values."""

import argparse
import csv
import json
from pathlib import Path


def recipes(values, limit):
    known = {}
    for i, a in enumerate(values):
        for b in values[: i + 1]:
            if a + b <= limit:
                known[a + b] = ("+", a, b)
            if a * b <= limit:
                known[a * b] = ("*", a, b)
            if a > b:
                known[a - b] = ("-", a, b)
            if b > a:
                known[b - a] = ("-", b, a)
            if a % b == 0:
                known[a // b] = ("/", a, b)
            if b % a == 0:
                known[b // a] = ("/", b, a)
    return known


def plan(starts, targets, limit, budget):
    if len(set(starts) | set(targets)) + budget > 48:
        raise ValueError("in-place allocation would require a separate proof")

    def search(available, steps, remaining):
        while True:
            options = recipes(available, limit)
            hits = sorted((targets - set(available)) & options.keys())
            if not hits:
                break
            steps = steps + [(v, options[v]) for v in hits]
            available = available + hits
        if targets <= set(available):
            return steps
        if remaining:
            for v in sorted(options.keys() - set(available)):
                result = search(
                    available + [v], steps + [(v, options[v])], remaining - 1
                )
                if result is not None:
                    return result
        return None

    result = search(starts, [], budget)
    if result is None:
        return None
    loc = {v: i for i, v in enumerate(starts)}
    program = []
    for value, (op, a, b) in result:
        dst = len(loc)
        program.append([op, loc[a], loc[b], dst])
        loc[value] = dst
    return program


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("puzzles", type=Path)
    ap.add_argument(
        "input",
        type=Path,
        help="Candidate CSV or a previous optimum receipt identifying the selected instances",
    )
    ap.add_argument("receipt", type=Path)
    ap.add_argument("--max-length", type=int, default=8)
    args = ap.parse_args()
    with args.input.open(newline="") as data:
        if args.input.suffix.lower() == ".json":
            incumbents = {r["id"]: r["original"] for r in json.load(data)}
        else:
            incumbents = {
                r["id"]: len(json.loads(r["program"])) for r in csv.DictReader(data)
            }
    results = []
    with args.puzzles.open(newline="") as data:
        for r in csv.DictReader(data):
            if r["id"] not in incumbents:
                continue
            best = incumbents[r["id"]]
            if best > args.max_length:
                continue
            starts = json.loads(r["starting_values"])
            targets = set(json.loads(r["targets"]))
            mandatory = len(targets - set(starts))
            for budget in range(best - mandatory + 1):
                program = plan(starts, targets, int(r["value_limit"]), budget)
                if program is not None:
                    assert len(program) == mandatory + budget
                    results.append(
                        {
                            "id": r["id"],
                            "optimum": len(program),
                            "original": best,
                            "required_targets": mandatory,
                            "minimum_auxiliaries": budget,
                            "program": program,
                        }
                    )
                    break
            else:
                raise AssertionError("incumbent is reachable within the tested budget")
    args.receipt.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(
        "optimal",
        len(results),
        "shortened",
        sum(r["original"] > r["optimum"] for r in results),
    )


if __name__ == "__main__":
    main()
