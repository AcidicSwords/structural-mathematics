"""Exact persistent arithmetic cost when at most one value lies outside a dictionary."""

import argparse
from collections import defaultdict, deque
from concurrent.futures import ProcessPoolExecutor
import hashlib
from itertools import combinations, combinations_with_replacement
import json
from math import isqrt
from pathlib import Path

from first_write_width import read
from santa_delete import evaluate, replay


def outputs(a, b, limit):
    lo, hi = sorted((a, b))
    found = {hi + lo, hi - lo, hi * lo}
    if hi % lo == 0:
        found.add(hi // lo)
    return {z for z in found if 0 < z <= limit and z not in (a, b)}


def possible_operand(z, a):
    yield z - a
    yield z + a
    yield a - z
    yield z * a
    if z % a == 0:
        yield z // a
    if a % z == 0:
        yield a // z


def arithmetic_rules(starts, values, limit):
    domain = set(values)
    old = []
    first = defaultdict(list)
    later = defaultdict(set)
    for a, b in combinations_with_replacement(values, 2):
        for z in outputs(a, b, limit):
            if z in domain:
                old.append((z, a, b))
            else:
                first[z].append((a, b))
    for z in domain - starts:
        for a in domain - {z}:
            for h in possible_operand(z, a):
                if h in first:
                    later[h].add((z, h, a))
        for h in {z // 2, isqrt(z)}:
            if h in first and z in (2 * h, h * h):
                later[h].add((z, h, h))
        # The only further self-operation is h/h = 1. Any start yields s/s = 1.
    rank = {z: i for i, z in enumerate(values)}
    old.sort(key=lambda r: rank[r[0]])
    return old, first, later


def saturate(reach, rules, allowed, full):
    while True:
        grew = False
        for z, a, b in rules:
            new = reach[a] & reach[b] & allowed.get(z, full) & ~reach[z]
            if new:
                reach[z] |= new
                grew = True
        if not grew:
            return


def intersection(reach, targets, mask):
    for t in targets:
        mask &= reach[t]
    return mask


def joint_closure(starts, targets, old, h, rules, banned):
    known = starts.copy()
    while True:
        size = len(known)
        for z, a, b in old:
            if z not in banned and a in known and b in known:
                known.add(z)
        for z, a, b in rules:
            if z not in banned and a in known and b in known:
                known.add(z)
        if len(known) == size:
            return targets <= known and (h is None or h in known)


def maximum_omissions(starts, targets, old, h, rules, singles, minimum):
    # Every jointly omitted value is individually omittable with this h.
    for k in range(len(singles), minimum - 1, -1):
        for removed in combinations(singles, k):
            if joint_closure(starts, targets, old, h, rules, set(removed)):
                return removed
    return None


def solve(starts, targets, values, limit):
    if not starts or not starts | targets <= set(values):
        raise ValueError("Dictionary must contain positive starts and all targets")
    old, first, later = arithmetic_rules(starts, values, limit)
    if not joint_closure(starts, set(values), old, None, [], set()):
        raise ValueError("Source dictionary contains unreachable values")
    eligible = sorted(set(values) - starts - targets)
    full = (1 << len(eligible)) - 1
    allowed = {z: full ^ (1 << j) for j, z in enumerate(eligible)}
    base = {z: full if z in starts else 0 for z in values}
    saturate(base, old, allowed, full)

    def unpack(bits):
        return [z for j, z in enumerate(eligible) if bits & (1 << j)]

    base_bits = intersection(base, targets, full)
    base_free = unpack(base_bits)
    base_omitted = maximum_omissions(starts, targets, old, None, [], base_free, 0)
    n = len(values) - len(starts)
    best = n - len(base_omitted)
    original = best
    witnesses = []
    for h, after in sorted(later.items()):
        # Individually dispensable old values can conflict. Include base-feasible
        # singletons even when h only makes their joint omission feasible.
        usable = 0
        for a, b in first[h]:
            usable |= base[a] & base[b]
        if not usable:
            continue
        reach = dict(base)
        reach[h] = usable
        can_grow = any(
            reach[a] & reach[b] & allowed.get(z, full) & ~reach[z] for z, a, b in after
        )
        if can_grow:
            saturate(reach, [*after, *old], allowed, full)
        ok = intersection(reach, targets, usable)
        minimum = n + 2 - best
        if ok.bit_count() < minimum:
            continue
        rules = [(h, a, b) for a, b in first[h]] + sorted(after)
        removed = maximum_omissions(starts, targets, old, h, rules, unpack(ok), minimum)
        if removed is not None:
            best = n + 1 - len(removed)
            witnesses.append({"value": h, "omitted": list(removed), "cost": best})
    return {
        "old_persistent": original,
        "one_new_persistent": best,
        "first_values": len(first),
        "witnesses": witnesses,
    }


def run_row(job):
    ident, starts, targets, limit, program = job
    trace, _ = replay(program, starts, targets, limit)
    values = list(
        dict.fromkeys(
            [
                *starts,
                *(state[op[3]] for op, state in zip(program, trace[1:], strict=True)),
            ]
        )
    )
    row = solve(set(starts), targets, values, limit)
    return {
        "id": ident,
        "length": len(program),
        "target_floor": len(targets - set(starts)),
        **row,
    }


def small_oracle():
    # Direct BFS uses ordered operations and a bound on fresh values. It has no
    # inversion table, omission classifier, unlimited-helper shortcut, or closure.
    comparisons = 0
    limit = 8
    for initial in combinations(range(1, limit + 1), 2):
        start = frozenset(initial)
        queue = deque([start])
        all_states = {start}
        while queue:
            state = queue.popleft()
            for a in state:
                for b in state:
                    for op in ("+", "-", "*", "/"):
                        z = evaluate(op, a, b, limit)
                        if z is None or z in state:
                            continue
                        nxt = state | {z}
                        if nxt not in all_states:
                            all_states.add(nxt)
                            queue.append(nxt)
        # Among these reachable sets a witness may leave D only when its final
        # state leaves D. This uses persistence, so every prefix is a subset.
        for domain in sorted(all_states, key=lambda s: (len(s), sorted(s))):
            tail = sorted(domain - start)
            for k in range(1, min(2, len(tail)) + 1):
                for ts in combinations(tail, k):
                    targets = set(ts)
                    direct = min(
                        len(s - start)
                        for s in all_states
                        if targets <= s and len(s - domain) <= 1
                    )
                    got = solve(set(start), targets, sorted(domain), limit)
                    if got["one_new_persistent"] != direct:
                        raise ValueError((start, domain, targets, direct, got))
                    comparisons += 1
    return comparisons


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("puzzles", "portfolio", "output"):
        p.add_argument(name, type=Path)
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--leader", type=int, required=True)
    args = p.parse_args()
    puzzles, port = read(args.puzzles), read(args.portfolio)
    if puzzles.keys() != port.keys() or any(
        int(r["registers"]) != 48 for r in puzzles.values()
    ):
        raise ValueError("Expected aligned puzzle IDs and the 48-register machine")
    jobs = [
        (
            i,
            json.loads(r["starting_values"]),
            set(json.loads(r["targets"])),
            int(r["value_limit"]),
            json.loads(port[i]["program"]),
        )
        for i, r in sorted(puzzles.items())
    ]
    with ProcessPoolExecutor(args.workers) as pool:
        rows = list(pool.map(run_row, jobs, chunksize=4))
    floor = sum(r["one_new_persistent"] for r in rows)
    room = sorted(
        (r["one_new_persistent"] - r["target_floor"] for r in rows), reverse=True
    )
    mixed = [floor]
    for gain in room:
        mixed.append(mixed[-1] - gain)
        if mixed[-1] <= args.leader:
            break
    if mixed[0] <= args.leader:
        mixed = mixed[:1]
    data = {
        "puzzles_sha256": digest(args.puzzles),
        "portfolio_sha256": digest(args.portfolio),
        "rows": len(rows),
        "source_length": sum(r["length"] for r in rows),
        "old_persistent_minimum": sum(r["old_persistent"] for r in rows),
        "one_new_persistent_minimum": floor,
        "leader_target": args.leader,
        "first_values_over_all_rows": sum(r["first_values"] for r in rows),
        "row_sha256": hashlib.sha256(
            json.dumps(rows, sort_keys=True).encode()
        ).hexdigest(),
        "rows_below_physical_witness": [
            r for r in rows if r["one_new_persistent"] < r["length"]
        ],
        "mixed_model_floors_for_k_unrestricted_rows": mixed,
        "tiny_independent_BFS_comparisons": small_oracle(),
    }
    args.output.write_text(
        json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n"
    )


if __name__ == "__main__":
    main()
