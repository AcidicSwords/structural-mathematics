"""Run all single-deletion closures in parallel bit columns on every scored dictionary."""

import argparse
import hashlib
import itertools
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from first_write_width import read
from santa_delete import replay
from santa_optima import recipes


def edges(values, limit):
    idx = {v: i for i, v in enumerate(values)}
    table = []
    for i, a in enumerate(values):
        for j, b in enumerate(values[: i + 1]):
            hi, lo = max(a, b), min(a, b)
            out = {a + b, hi - lo, a * b}
            if hi % lo == 0:
                out.add(hi // lo)
            for z in out & idx.keys():
                if z <= limit and z != a and z != b:
                    table.append((idx[z], i, j))
    return sorted(table)


def row_search(job):
    ident, starts, targets, limit, prog = job
    states, _ = replay(prog, starts, targets, limit)
    values = list(
        dict.fromkeys(
            [*starts, *(s[op[3]] for op, s in zip(prog, states[1:], strict=True))]
        )
    )
    if len(starts) != len(set(starts)):
        raise ValueError("Expected distinct starting values")
    n = len(values)
    ns = len(starts)
    m = n - ns
    relation = edges(values, limit)
    all_columns = (1 << m) - 1
    reach = [all_columns] * ns + [0] * m
    allowed = [all_columns] * ns + [all_columns ^ (1 << j) for j in range(m)]
    changed = True
    while changed:
        changed = False
        for z, a, b in relation:
            new = reach[z] | (allowed[z] & reach[a] & reach[b])
            if new != reach[z]:
                changed = True
                reach[z] = new
    idx = {v: i for i, v in enumerate(values)}
    deletable = all_columns
    for t in targets:
        deletable &= reach[idx[t]]
    opt = [values[ns + j] for j in range(m) if deletable & (1 << j)]
    return dict(
        id=ident,
        source_length=len(prog),
        distinct_writes=m,
        indispensable=m - len(opt),
        removable=opt,
        edges=len(relation),
        dictionary_sha256=dictionary_hash(values),
        target_minimum=len(targets - set(starts)),
    )


def dictionary_hash(values):
    return hashlib.sha256(
        json.dumps(sorted(values), separators=(",", ":")).encode()
    ).hexdigest()


def small_checks():
    count = 0
    for initial in itertools.combinations(range(1, 8), 2):
        possible = sorted(set(range(1, 8)) - set(initial))
        for mask in range(1 << len(possible)):
            wanted = {v for j, v in enumerate(possible) if mask & (1 << j)}
            known = list(initial)
            while True:
                fresh = sorted((recipes(known, 7).keys() & wanted) - set(known))
                if not fresh:
                    break
                known.extend(fresh)
            if len(known) == len(initial):
                continue
            # Each column's one-bit closure also has a direct forward enumerator for comparison.
            G = edges(known, 7)
            m = len(known) - 2
            s = (1 << m) - 1
            bits = [s, s] + [0] * m
            while True:
                old = bits.copy()
                for z, a, b in G:
                    bits[z] |= bits[a] & bits[b] & (s if z < 2 else s ^ (1 << (z - 2)))
                if bits == old:
                    break
            for j, v in enumerate(known[2:]):
                reach = set(initial)
                while True:
                    nxt = reach | (
                        recipes(sorted(reach), 7).keys() & (set(known) - {v})
                    )
                    if nxt == reach:
                        break
                    reach = nxt
                projections = {x for k, x in enumerate(known) if bits[k] & (1 << j)}
                if projections != reach:
                    raise ValueError(
                        "Bit-parallel deletion differs from the direct closure"
                    )
                count += 1
    return count


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("puzzles", "portfolio", "output"):
        p.add_argument(name, type=Path)
    p.add_argument("--workers", type=int, default=1)
    p.add_argument("--row-bound", type=Path, action="append", default=[])
    p.add_argument("--leader-score", type=int)
    args = p.parse_args()
    puzzles = read(args.puzzles)
    port = read(args.portfolio)
    if puzzles.keys() != port.keys():
        raise ValueError("Puzzle and program IDs differ")
    jobs = [
        (
            i,
            json.loads(r["starting_values"]),
            set(json.loads(r["targets"])),
            int(r["value_limit"]),
            json.loads(port[i]["program"]),
        )
        for i, r in puzzles.items()
    ]
    with ProcessPoolExecutor(args.workers) as pool:
        rows = list(pool.map(row_search, jobs, chunksize=8))
    floor = sum(r["indispensable"] for r in rows)
    total = sum(r["source_length"] for r in rows)
    exceptions = [r for r in rows if r["indispensable"] != r["source_length"]]
    result = dict(
        puzzles_sha256=hashlib.sha256(args.puzzles.read_bytes()).hexdigest(),
        portfolio_sha256=hashlib.sha256(args.portfolio.read_bytes()).hexdigest(),
        rows=len(rows),
        source_total=total,
        distinct_outputs=sum(r["distinct_writes"] for r in rows),
        single_deletion_columns=sum(r["distinct_writes"] for r in rows),
        verified_closure_columns_on_tiny_sets=small_checks(),
        numerical_dictionary_floor=floor,
        rows_attaining_own_dictionary_floor=len(rows) - len(exceptions),
        remaining_rows=exceptions,
    )
    lower = {r["id"]: r["indispensable"] for r in rows}
    ids = {r["id"]: r for r in rows}
    bound_digests = {}
    for path in args.row_bound:
        proof = json.loads(path.read_text(encoding="utf-8"))
        r = ids[proof["id"]]
        if (
            proof["puzzles_sha256"] != result["puzzles_sha256"]
            or dictionary_hash(proof["dictionary_in_first_write_order"])
            != r["dictionary_sha256"]
        ):
            raise ValueError(
                "A physical lower bound refers to different values or puzzles"
            )
        cost = proof["dictionary_program_lower_bound"]
        if cost > r["source_length"]:
            raise ValueError("Candidate contradicts a physical lower bound")
        lower[r["id"]] = max(lower[r["id"]], cost)
        bound_digests[r["id"]] = hashlib.sha256(path.read_bytes()).hexdigest()
    combined = sum(lower.values())
    result["row_bound_digests"] = bound_digests
    result["physical_dictionary_floor"] = combined
    result["unresolved_after_physical_bounds"] = [
        r["id"] for r in rows if lower[r["id"]] < r["source_length"]
    ]
    if args.leader_score is not None:
        room = sorted(
            (lower[r["id"]] - r["target_minimum"] for r in rows), reverse=True
        )
        lower_with_k = [
            combined - gain for gain in itertools.accumulate(room, initial=0)
        ]
        needed = next(
            (k for k, cost in enumerate(lower_with_k) if cost <= args.leader_score),
            None,
        )
        result["leader_test"] = dict(
            score=args.leader_score,
            minimum_rows_introducing_new_values=needed,
            lower_bounds_by_number_of_new_value_rows=lower_with_k[: needed + 1]
            if needed is not None
            else lower_with_k,
        )
    with args.output.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(result, f, indent=2)
        f.write("\n")
    print(total, floor, len(rows) - len(exceptions), len(exceptions))


if __name__ == "__main__":
    main()
