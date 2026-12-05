"""Recompute the corpus lower bound from the packing and exhaustive helper decisions."""

import argparse
import csv
import hashlib
import json
from pathlib import Path

from santa_floor import floor
from santa_packing import packing


def lower_bounds(puzzles, decisions, earlier, exact):
    baseline = {r["id"]: r["helpers"] + 1 for r in earlier if r["outcome"] == "failure"}
    stronger = {}
    for r in decisions:
        if r.get("first") is not None:
            raise ValueError(
                "A single first-helper case cannot give a whole-puzzle lower bound"
            )
        if r["outcome"] == "exhausted":
            stronger[r["id"]] = max(stronger.get(r["id"], 0), r["helpers"] + 1)
    optimal = {r["id"]: r["optimum"] for r in exact}
    before = after = improved = 0
    for row in puzzles:
        ident = row["id"]
        starts, targets = (
            set(json.loads(row["starting_values"])),
            set(json.loads(row["targets"])),
        )
        aim = len(targets - starts)
        limit = int(row["value_limit"])
        _, growth = floor(sorted(starts), targets, limit)
        old = max(
            growth,
            optimal.get(ident, 0),
            packing(starts, targets, limit),
            aim + baseline.get(ident, 0),
        )
        new = max(old, aim + stronger.get(ident, 0))
        if ident in optimal and new > optimal[ident]:
            raise ValueError(f"Contradictory bound for {ident}")
        before += old
        after += new
        improved += old < new
    return {
        "previous_lower_bound": before,
        "new_lower_bound": after,
        "individually_improved_rows": improved,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("puzzles", type=Path)
    p.add_argument("decision_summary", type=Path)
    a = p.parse_args()
    here = Path(__file__).resolve().parent
    summary = json.loads(a.decision_summary.read_text(encoding="utf-8"))
    if hashlib.sha256(a.puzzles.read_bytes()).hexdigest() != summary["puzzles_sha256"]:
        raise ValueError("Puzzle file differs from the certified corpus")
    with a.puzzles.open(encoding="utf-8-sig", newline="") as stream:
        result = lower_bounds(
            csv.DictReader(stream),
            summary["decisions"],
            json.loads((here / "bounded_santa.json").read_text()),
            json.loads((here / "exact_santa.json").read_text()),
        )
    print(json.dumps(result, indent=2))
