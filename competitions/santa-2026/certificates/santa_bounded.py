"""Deterministic, node-limited exact helper search with a separate unknown outcome."""

import argparse
import csv
import json
from pathlib import Path

from santa_optima import recipes


def bounded(starts, targets, limit, helpers, node_limit):
    checked = 0
    failed = set()

    def visit(values, left):
        nonlocal checked
        if checked >= node_limit:
            return "unknown", None
        checked += 1
        choices = recipes(sorted(values), limit)
        added = []
        while True:
            hits = sorted((targets - values) & choices.keys())
            if not hits:
                break
            added.extend((v, choices[v]) for v in hits)
            values = values.union(hits)
            choices = recipes(sorted(values), limit)
        if targets <= values:
            return "witness", added
        state = (values, left)
        if left == 0 or state in failed:
            return "failure", None
        for helper in sorted(choices.keys() - values):
            status, path = visit(values | {helper}, left - 1)
            if status == "unknown":
                return status, None
            if status == "witness":
                return status, added + [(helper, choices[helper])] + path
        failed.add(state)
        return "failure", None

    status, path = visit(frozenset(starts), helpers)
    if path is not None and len(set(starts) | targets) + helpers > 48:
        raise ValueError("witness needs explicit register allocation")
    return status, checked, path


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("puzzles", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--nodes", type=int, default=60000)
    parser.add_argument(
        "--ids", help="Comma-separated IDs; the default tests the documented batch"
    )
    parser.add_argument("--helpers", type=int, default=4)
    args = parser.parse_args()
    ids = set(args.ids.split(",")) if args.ids else None
    results = []
    with args.puzzles.open(newline="") as f:
        for row in csv.DictReader(f):
            starts = json.loads(row["starting_values"])
            targets = set(json.loads(row["targets"]))
            if ids is not None and row["id"] not in ids:
                continue
            if (
                ids is None
                and (len(starts) > 2 or len(targets) > 14)
                and row["id"] not in {"scored_0149", "scored_0399", "scored_0892"}
            ):
                continue
            status, nodes, path = bounded(
                starts, targets, int(row["value_limit"]), args.helpers, args.nodes
            )
            results.append(
                {
                    "id": row["id"],
                    "helpers": args.helpers,
                    "outcome": status,
                    "nodes": nodes,
                    "node_limit": args.nodes,
                    "derivation": path,
                }
            )
    args.receipt.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print([(r["id"], r["outcome"], r["nodes"]) for r in results])
