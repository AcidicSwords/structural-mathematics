"""Produce the operand forest and the complete finite three-helper placement catalog."""

import hashlib
import itertools
import json
import subprocess
from collections import defaultdict
from pathlib import Path

from first_write_width import first_write_order, read
from santa_delete import replay

from santa_packing import outputs, shared_pairs, single_operands
from triangle_packing import forced_targets, single_ranks, triangle_placements
from two_helper_join import partners


def catalog(starts, goals, limit):
    starts, goals = set(starts), sorted(set(goals) - set(starts))
    bits = {target: 1 << j for j, target in enumerate(goals)}
    known = starts | set(goals)
    forced = sum(bits[t] for t in forced_targets(starts, set(goals)))
    supports = defaultdict(int)
    for target in goals:
        for helper in single_operands(target, known, limit):
            supports[helper] |= bits[target]
    ranks = single_ranks(set(goals), known, limit)
    pair_set = set()
    for a, b in itertools.combinations(goals, 2):
        pair_set.update(shared_pairs(a, b, known, limit))
    triangles = triangle_placements(set(goals), known, limit)
    triples = None if triangles is None else {values for values, _ in triangles}
    for a, b in pair_set:
        labels = outputs(a, b, limit) & set(goals)
        if len(labels) >= 3:
            triples = None
            break
        if triples is None:
            continue
        for goal in set(goals) - labels:
            for endpoint in (a, b):
                for c, *_ in partners(goal, endpoint, limit):
                    if c not in known and c not in (a, b):
                        triples.add(tuple(sorted((a, b, c))))
    rows = [[forced, len(supports)]]
    rows.extend((v, supports[v], ranks[v]) for v in sorted(supports))
    rows.append([len(pair_set)])
    rows.extend(sorted(pair_set))
    rows.append([-1 if triples is None else len(triples)])
    if triples is not None:
        rows.extend(sorted(triples))
    return "\n".join(" ".join(map(str, row)) for row in rows) + "\n"


def instance(starts, goals, limit, preferred, helpers, branch, nodes, table):
    goals = sorted(set(goals) - set(starts))
    fields = [
        limit,
        len(starts),
        len(goals),
        len(preferred),
        helpers,
        branch,
        nodes,
        *starts,
        *goals,
        *preferred,
    ]
    return " ".join(map(str, fields)) + "\n" + table


def tiny(binary):
    inputs, expected = [], []
    for limit in (7, 9, 11):
        universe = tuple(range(1, limit + 1))
        for nstart in (1, 2):
            for seed in itertools.combinations(universe, nstart):
                initial = frozenset(seed)
                visited = {initial}
                stack = [initial]
                while stack:
                    old = stack.pop()
                    for a, b in itertools.combinations_with_replacement(old, 2):
                        for z in outputs(a, b, limit) - old:
                            state = old | {z}
                            if state not in visited:
                                visited.add(state)
                                stack.append(state)
                for count in (1, 2, 3):
                    for goals in itertools.combinations(set(universe) - initial, count):
                        goals = set(goals)
                        best = min(
                            (
                                len(state - initial - goals)
                                for state in visited
                                if goals <= state
                            ),
                            default=limit + 1,
                        )
                        table = catalog(initial, goals, limit)
                        for h in (1, 2, 3, 4):
                            expected.append(best <= h)
                            inputs.append(
                                instance(seed, goals, limit, [], h, -1, 1000000, table)
                            )
    result = subprocess.run(
        [binary], input="".join(inputs), text=True, capture_output=True, check=True
    )
    actual = [line.split()[0] for line in result.stdout.splitlines()]
    if len(actual) != len(expected) or any(
        a != ("witness" if e else "excluded")
        for a, e in zip(actual, expected, strict=True)
    ):
        raise ValueError(
            "The maintained checker disagrees with a complete tiny state graph"
        )
    print(len(expected), sum(expected))


def main():
    import argparse
    from concurrent.futures import ThreadPoolExecutor

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--tiny", action="store_true")
    parser.add_argument("--puzzles", type=Path)
    parser.add_argument("--portfolio", type=Path)
    parser.add_argument("--id", default="scored_0149")
    parser.add_argument("--helpers", type=int, default=9)
    parser.add_argument("--nodes", type=int, default=10_000_000_000)
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--expect", type=Path)
    args = parser.parse_args()
    binary = str(args.binary.resolve())
    if args.tiny:
        tiny(binary)
        return
    if not all((args.puzzles, args.portfolio, args.output)):
        parser.error("Supply the puzzle, portfolio and output paths")
    if args.workers < 1 or args.nodes < 1 or args.helpers < 2:
        parser.error(
            "This partition needs at least two helpers and positive run limits"
        )
    puzzle = read(args.puzzles)[args.id]
    steps = json.loads(read(args.portfolio)[args.id]["program"])
    starts = json.loads(puzzle["starting_values"])
    targets = set(json.loads(puzzle["targets"])) - set(starts)
    limit = int(puzzle["value_limit"])
    if not targets or len(targets) > 12 or not 1 <= limit <= 5_000_000:
        parser.error(
            "The dense implementation admits 1–12 remaining targets and limit at most 5,000,000"
        )
    replay(steps, starts, targets, limit)
    order = first_write_order(steps, starts, targets, limit)
    preferred = sorted({v for v, *_ in order} - targets - set(starts))
    table = catalog(starts, targets, limit)
    closed = set(starts)
    while True:
        direct = set().union(
            *(
                outputs(a, b, limit)
                for a, b in itertools.combinations_with_replacement(closed, 2)
            )
        )
        hits = direct & targets - closed
        if not hits:
            break
        closed.update(hits)
    if targets <= closed:
        parser.error("This row already reaches every target without auxiliary values")
    first_values = sorted(
        direct - closed - targets, key=lambda x: (x not in preferred, x)
    )

    def run(branch):
        text = instance(
            starts, targets, limit, preferred, args.helpers, branch, args.nodes, table
        )
        result = subprocess.run(
            [binary], input=text, text=True, capture_output=True, check=True
        ).stdout.split()
        status, n, visits, candidates, *helpers = result
        if int(n) != len(first_values) or status not in {
            "witness",
            "excluded",
            "unknown",
        }:
            raise ValueError("The first-write domains or decision codes disagree")
        path = list(map(int, helpers))
        if status == "witness":
            actual = set(starts)
            permitted = actual | targets | set(path)
            while True:
                extra = (
                    set().union(
                        *(
                            outputs(a, b, limit)
                            for a, b in itertools.combinations_with_replacement(
                                actual, 2
                            )
                        )
                    )
                    & permitted - actual
                )
                if not extra:
                    break
                actual.update(extra)
            if not targets <= actual or len(set(path)) > args.helpers:
                raise ValueError(
                    "The returned auxiliary values do not support every goal"
                )
        return dict(
            first=first_values[branch],
            status=status,
            visited=int(visits),
            terminal_checks=int(candidates),
            helpers=path,
        )

    with ThreadPoolExecutor(args.workers) as pool:
        rows = list(pool.map(run, range(len(first_values))))
    excluded = all(r["status"] == "excluded" for r in rows)
    lower = len(targets) + args.helpers + 1 if excluded else None
    if lower is not None and lower > len(steps):
        raise ValueError("The exclusion contradicts the replayed public program")
    receipt = dict(
        id=args.id,
        puzzles_sha256=hashlib.sha256(args.puzzles.read_bytes()).hexdigest(),
        portfolio_sha256=hashlib.sha256(args.portfolio.read_bytes()).hexdigest(),
        catalog_sha256=hashlib.sha256(table.encode()).hexdigest(),
        helpers=args.helpers,
        distinct_noninitial_targets=len(targets),
        register_limit=48,
        replayed_length=len(steps),
        unrestricted_lower=lower,
        proved_optimal=lower == len(steps),
        branches=rows,
    )
    out = json.dumps(receipt, indent=2) + "\n"
    args.output.write_text(out, encoding="utf-8")
    if args.expect and json.loads(args.expect.read_text(encoding="utf-8")) != receipt:
        raise ValueError("Fresh branch decisions differ from the reference receipt")
    print(
        f"{args.id} lower {lower}, feasible {len(steps)}, {len(rows)} complete partitions"
        if excluded
        else f"{args.id} decisions: " + str({r["status"] for r in rows})
    )


if __name__ == "__main__":
    main()
