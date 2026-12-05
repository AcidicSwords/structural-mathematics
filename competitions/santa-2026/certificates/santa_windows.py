"""Build and certify variable-window arithmetic programs from the Santa puzzle CSV."""

import argparse
import csv
import hashlib
import json
from functools import lru_cache
from pathlib import Path


def dictionary(base, digits, shifts, limit):
    steps = [["/", 0, 0, 0]]
    regs = {1: 0}
    for value in range(2, min(digits, limit) + 1):
        steps.append(["+", regs[value - 1], 0, len(regs)])
        regs[value] = len(regs)
    powers = []
    power = 1
    for _ in range(shifts):
        old = power
        power *= base
        if power > limit:
            break
        if power not in regs:
            if len(regs) == 47:
                break
            steps.append(["*", regs[old], regs[base], len(regs)])
            regs[power] = len(regs)
        powers.append(power)
    return steps, regs, powers


def constructor(base, digits, shifts, limit):
    prefix, regs, powers = dictionary(base, digits, shifts, limit)
    one = {}
    for x, i in regs.items():
        for y, j in regs.items():
            for op, val in [("+", x + y), ("-", x - y), ("*", x * y)]:
                if 0 < val <= limit and val not in regs:
                    one.setdefault(val, [op, i, j, 47])

    @lru_cache(None)
    def cost(x):
        if x in regs:
            return 0, None
        if x in one:
            return 1, None
        best = (float("inf"), None)
        for p in powers:
            if p > x + digits:
                break
            q, d = divmod(x, p)
            if q and d <= digits:
                price = cost(q)[0] + 1 + (d != 0)
                if price < best[0]:
                    best = price, (q, p, d)
            if d and p - d <= digits and (q + 1) * p <= limit and q + 1 < x:
                price = cost(q + 1)[0] + 2
                if price < best[0]:
                    best = price, (q + 1, p, d - p)
        return best

    def emit(x, steps):
        if x in regs:
            return regs[x]
        if x in one:
            steps.append(one[x])
            return 47
        q, p, d = cost(x)[1]
        i = emit(q, steps)
        steps.append(["*", i, regs[p], 47])
        if d:
            steps.append(["+" if d > 0 else "-", 47, regs[abs(d)], 47])
        return 47

    return prefix, regs, cost, emit


def solve(starts, targets, limit, configs):
    if set(targets) <= set(starts):
        return [], None
    best = None
    for base, digits, shifts in configs:
        prefix, regs, cost, emit = constructor(base, digits, shifts, limit)
        todo = [t for t in targets if t not in regs and t not in starts]
        length = len(prefix) + sum(cost(t)[0] for t in todo)
        if best is None or length < best[0]:
            program = prefix.copy()
            for t in todo:
                emit(t, program)
            assert len(program) == length
            best = length, program, (base, digits, shifts)
        cost.cache_clear()
    if best is None:
        raise ValueError("no configuration fits this puzzle's limit")
    return best[1], best[2]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("puzzles", type=Path)
    ap.add_argument("submission", type=Path)
    ap.add_argument("--configs", default="2,31,12")
    args = ap.parse_args()
    configs = [tuple(map(int, s.split(","))) for s in args.configs.split("/")]
    if any(len(c) != 3 or not 2 <= c[0] <= c[1] <= 47 or c[2] < 1 for c in configs):
        ap.error(
            "each configuration needs 2 <= base <= digits <= 47 and at least one shift"
        )
    total = 0
    with (
        args.puzzles.open(newline="") as src,
        args.submission.open("w", newline="", encoding="utf-8") as dest,
    ):
        writer = csv.writer(dest, lineterminator="\n")
        writer.writerow(["id", "program"])
        for row in csv.DictReader(src):
            program, _ = solve(
                json.loads(row["starting_values"]),
                json.loads(row["targets"]),
                int(row["value_limit"]),
                configs,
            )
            writer.writerow([row["id"], json.dumps(program, separators=(",", ":"))])
            total += len(program)
    print(total, hashlib.sha256(args.submission.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
