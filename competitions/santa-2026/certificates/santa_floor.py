"""Aggregate admissible Santa lower bounds for the complete scored file."""

import argparse
import csv
import json
from pathlib import Path

from santa_optima import plan


def floor(starts, targets, limit):
    missing = sorted(targets - set(starts))
    upper = max(starts)
    steps = 0
    bound = len(missing)
    for i, x in enumerate(missing):
        while upper < x:
            upper = min(limit, max(2 * upper, upper * upper))
            steps += 1
        bound = max(bound, steps + len(missing) - i - 1)
    for helpers in range(2):
        if bound > len(missing) + helpers:
            continue
        if plan(starts, targets, limit, helpers) is None:
            bound = max(bound, len(missing) + helpers + 1)
    return len(missing), bound


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("puzzles", type=Path)
    ap.add_argument("optima", type=Path)
    args = ap.parse_args()
    exact = {r["id"]: r["optimum"] for r in json.loads(args.optima.read_text())}
    universal = combined = 0
    with args.puzzles.open(newline="") as f:
        for r in csv.DictReader(f):
            m, b = floor(
                json.loads(r["starting_values"]),
                set(json.loads(r["targets"])),
                int(r["value_limit"]),
            )
            universal += m
            combined += max(b, exact.get(r["id"], 0))
    print(universal, combined)


if __name__ == "__main__":
    main()
