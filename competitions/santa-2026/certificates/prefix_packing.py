"""Strengthen the unrestricted Santa lower bound by pricing an initial helper prefix."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path

from first_write_width import read
from one_new_value import possible_operand
from santa_floor import floor
from santa_packing import auxiliary_floor, outputs, packing


def grant(available, targets, limit, work_cap):
    while True:
        if len(available) * (len(available) + 1) // 2 > work_cap:
            return None
        generated = set()
        for a, b in combinations_with_replacement(available, 2):
            generated.update(outputs(a, b, limit))
        reached_targets = generated & targets - available
        if not reached_targets:
            return available | generated
        available = available | reached_targets


def price_prefix(starts, targets, limit, max_depth=3, work_cap=18000):
    price = len(targets - starts)
    pool = starts
    for depth in range(1, max_depth + 1):
        pool = grant(pool, targets, limit, work_cap)
        if pool is None or len(pool) > work_cap:
            break
        known = pool | targets
        # Classify the first write of t. A target already in the pool is free
        # in this relaxation, and t itself cannot be a first-write operand.
        forced = {
            t
            for t in (targets - pool) - {1}
            if not any(
                b != t and b in known
                for a in known - {t}
                for b in possible_operand(t, a)
            )
        }
        if forced:
            price = max(
                price,
                len(targets - starts) + depth + auxiliary_floor(known, forced, limit),
            )
    return price


def small_check():
    # Enumerate all legally producible persistent sets, independent of inverse joins.
    limit = 8
    compared = 0
    for starts in combinations(range(1, limit + 1), 2):
        start = frozenset(starts)
        pending, visited = [start], {start}
        while pending:
            state = pending.pop()
            for a, b in combinations_with_replacement(state, 2):
                for z in outputs(a, b, limit) - state:
                    nxt = state | {z}
                    if nxt not in visited:
                        pending.append(nxt)
                        visited.add(nxt)
        for mask in range(1 << limit):
            ts = {j + 1 for j in range(limit) if mask & (1 << j)}
            attainable = [len(s - start) for s in visited if ts <= s]
            if attainable:
                assert price_prefix(set(start), ts, limit) <= min(attainable)
                compared += 1
    return compared


def row(job):
    i, starts, targets, limit, historical = job
    cost = max(
        historical,
        packing(starts, targets, limit),
        floor(sorted(starts), targets, limit)[1],
    )
    return i, cost, max(cost, price_prefix(starts, targets, limit))


def corpus(puzzles):
    here = Path(__file__).parent
    earlier = {
        r["id"]: r["optimum"]
        for r in json.loads((here / "exact_santa.json").read_text())
    }
    decisions = json.loads((here / "bounded_santa.json").read_text())
    decisions += json.loads((here / "helper_frontier.json").read_text())["decisions"]
    for r in decisions:
        if r.get("first") is not None or r["outcome"] not in {"failure", "exhausted"}:
            continue
        p = puzzles[r["id"]]
        missing = set(json.loads(p["targets"])) - set(json.loads(p["starting_values"]))
        earlier[r["id"]] = max(earlier.get(r["id"], 0), len(missing) + r["helpers"] + 1)
    return [
        (
            i,
            set(json.loads(r["starting_values"])),
            set(json.loads(r["targets"])),
            int(r["value_limit"]),
            earlier.get(i, 0),
        )
        for i, r in sorted(puzzles.items())
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("puzzles", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    jobs = corpus(read(args.puzzles))
    with ProcessPoolExecutor(args.workers) as workers:
        rows = list(workers.map(row, jobs, chunksize=4))
    data = {
        "puzzles_sha256": sha256(args.puzzles.read_bytes()).hexdigest(),
        "old_unrestricted_floor": sum(before for _, before, _ in rows),
        "unrestricted_floor": sum(after for _, _, after in rows),
        "rows_improved": sum(before < after for _, before, after in rows),
        "tiny_checks": small_check(),
        "row_ids": "scored_0001 to scored_1000, in order",
        "row_floors": [x[2] for x in rows],
    }
    if [i for i, _, _ in rows] != [f"scored_{j:04}" for j in range(1, 1001)]:
        raise ValueError("Unexpected scored row order")
    args.output.write_text(
        json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n"
    )


if __name__ == "__main__":
    main()
