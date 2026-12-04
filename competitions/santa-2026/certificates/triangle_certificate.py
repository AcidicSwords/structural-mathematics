"""Recompute a corpus floor by conditioning on the first auxiliary and checking helper triangles."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path

from first_write_width import read
from prefix_packing import grant
from santa_optima import recipes
from santa_packing import outputs, packing
from triangle_packing import charge, forced_targets, single_ranks, triangle_placements


def first_choices(starts, targets, limit):
    known = set(starts)
    while True:
        one = recipes(sorted(known), limit)
        free = (one.keys() & targets) - known
        if not free:
            return known, sorted(one.keys() - known - targets)
        known.update(free)


def priced_prefix(pool, targets, limit, placements, target_count, chosen, stop):
    cost = target_count + chosen
    for depth in range(4):
        if depth:
            pool = grant(pool, targets, limit, 18000)
            if pool is None or len(pool) > 18000:
                break
        beyond = charge(pool, targets, limit, placements)
        if beyond:
            cost = max(cost, target_count + chosen + depth + beyond)
        if cost >= stop:
            break
    return cost


def row(job):
    ident, starts, targets, limit, prior, selected = job
    known, first = first_choices(starts, targets, limit)
    missing = len(targets - starts)
    if targets <= known:
        return ident, max(prior, missing), None
    if not first:
        raise ValueError("No auxiliary is available for the remaining targets")
    if not selected:
        # Once a branch drops below the prior bound, the full minimum cannot improve it.
        certificate = None
        bound = None
        for x in first:
            current = len(known - starts) + 1 + packing(known | {x}, targets, limit)
            bound = current if bound is None else min(bound, current)
            if bound <= prior:
                break
        return ident, max(bound, prior), certificate
    placements = triangle_placements(
        forced_targets(starts, targets), starts | targets, limit
    )
    direct = priced_prefix(starts, targets, limit, placements, missing, 0, prior + 5)
    branches = [
        priced_prefix(known | {x}, targets, limit, placements, missing, 1, prior + 5)
        for x in first
    ]
    evidence = dict(
        pooled_before=prior,
        placements=None if placements is None else len(placements),
        unconditional_prefix=direct,
        first_auxiliaries=first,
        branch_bounds=branches,
    )
    return ident, max(prior, direct, min(branches)), evidence


def tiny_checks():
    import random

    rng = random.Random(901)
    triangle_checks = concrete = decisions = feasible = 0
    if single_ranks({21, 24}, {21, 24}, 100)[3] != 1:
        raise ValueError("Two opposite target dependencies must have rank one")
    for limit in (9, 15, 23):
        universe = set(range(1, limit + 1))
        for _ in range(30):
            starts = set(rng.sample(sorted(universe), rng.choice((1, 2))))
            targets = set(
                rng.sample(sorted(universe - starts), min(5, len(universe - starts)))
            )
            F = targets - {1}
            known = starts | targets
            enumerated = triangle_placements(F, known, limit)
            if enumerated is not None:
                brute = set()
                for a, b, c in combinations(sorted(universe - known), 3):
                    labels = (
                        F & outputs(a, b, limit),
                        F & outputs(b, c, limit),
                        F & outputs(c, a, limit),
                    )
                    for ts in product(*labels):
                        if len(set(ts)) == 3:
                            brute.add(((a, b, c), tuple(sorted(ts))))
                if set(enumerated) != brute:
                    raise ValueError(
                        "Matrix fixed points differ from brute-force triangles"
                    )
                triangle_checks += 1
                concrete += len(brute)
            lower = charge(starts, targets, limit, enumerated)
            for k in range(3):
                for auxiliary in combinations(sorted(universe - known), k):
                    have = starts | set(auxiliary)
                    while True:
                        nxt = (recipes(sorted(have), limit).keys() & targets) - have
                        if not nxt:
                            break
                        have |= nxt
                    feasible += targets <= have
                    if targets <= have and k < lower:
                        raise ValueError(
                            "Lower bound excluded a concrete set of auxiliaries"
                        )
                    decisions += 1
    # These labels have a genuine positive-integer triangle; the identity example
    # must take the fallback. Exercise both cases independently of random sets.
    target = {11, 13, 14}
    p = triangle_placements(target, target, 100)
    if p is None or ((5, 6, 8), (11, 13, 14)) not in p:
        raise ValueError("A realizable additive triangle disappeared")
    if triangle_placements({2, 3, 5}, set(), 30) is not None:
        raise ValueError("Identity cycle requires the unrestricted edge bound")
    return dict(
        brute_force_triangle_tables=triangle_checks,
        concrete_labeled_triangles=concrete,
        helper_sets=decisions,
        feasible_helper_sets=feasible,
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("puzzles", "portfolio", "output"):
        p.add_argument(name, type=Path)
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--strengthened-rows", type=int, default=16)
    args = p.parse_args()
    here = Path(__file__).parent
    pools = json.loads((here / "prefix_packing.json").read_text(encoding="utf-8"))
    radius = json.loads((here / "one_new_radius.json").read_text(encoding="utf-8"))
    puzzle_hash = sha256(args.puzzles.read_bytes()).hexdigest()
    portfolio_hash = sha256(args.portfolio.read_bytes()).hexdigest()
    if (
        pools["puzzles_sha256"] != puzzle_hash
        or radius["puzzles_sha256"] != puzzle_hash
        or radius["portfolio_sha256"] != portfolio_hash
    ):
        raise ValueError("The earlier bounds apply to different source data")
    puzzles = read(args.puzzles)
    port = read(args.portfolio)
    if sorted(port) != sorted(puzzles) or sorted(puzzles) != [
        f"scored_{j:04}" for j in range(1, 1001)
    ]:
        raise ValueError("Unexpected row IDs")
    prior = dict(zip(sorted(puzzles), pools["row_floors"], strict=True))
    local = {i: len(json.loads(r["program"])) for i, r in port.items()}
    for r in radius["rows_below_physical_witness"]:
        local[r["id"]] = r["one_new_persistent"]
    if sum(local.values()) != radius["one_new_persistent_minimum"]:
        raise ValueError("One-new lower bounds do not reproduce the certified sum")
    gap = sorted(((local[i] - prior[i], i) for i in puzzles), reverse=True)
    selected = {i for _, i in gap[: args.strengthened_rows]}
    jobs = [
        (
            i,
            set(json.loads(r["starting_values"])),
            set(json.loads(r["targets"])),
            int(r["value_limit"]),
            prior[i],
            i in selected,
        )
        for i, r in sorted(puzzles.items())
    ]
    with ProcessPoolExecutor(args.workers) as workers:
        rows = list(workers.map(row, jobs, chunksize=1))
    best = {i: v for i, v, _ in rows}
    if any(best[i] > len(json.loads(port[i]["program"])) for i in best):
        raise ValueError("A lower bound exceeds an attaining program")
    deltas = sorted((local[i] - best[i] for i in local), reverse=True)
    mixed = [sum(local.values())]
    for d in deltas:
        mixed.append(mixed[-1] - d)
        if mixed[-1] <= radius["leader_target"]:
            break
    result = dict(
        puzzles_sha256=puzzle_hash,
        portfolio_sha256=portfolio_hash,
        input_prefix_certificate_sha256=sha256(
            (here / "prefix_packing.json").read_bytes()
        ).hexdigest(),
        input_radius_certificate_sha256=sha256(
            (here / "one_new_radius.json").read_bytes()
        ).hexdigest(),
        unrestricted_floor_before=sum(prior.values()),
        unrestricted_floor=sum(best.values()),
        improved_rows=sum(best[i] > prior[i] for i in best),
        row_floors=[best[i] for i in sorted(best)],
        strengthened={i: e for i, _, e in rows if e is not None},
        leader_score=radius["leader_target"],
        one_new_persistent_floor=sum(local.values()),
        mixed_model_floors=mixed,
        tiny_checks=tiny_checks(),
    )
    with args.output.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(result["unrestricted_floor"], mixed[-3:], result["tiny_checks"])


if __name__ == "__main__":
    main()
