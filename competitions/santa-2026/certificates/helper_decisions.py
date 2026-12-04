"""Run the canonical two-helper filter on the host's actual row IDs and independent tiny cases."""

import argparse
import csv
import itertools
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def line(ident, k, ss, tt, limit, budget):
    return " ".join(map(str, [ident, k, len(ss), len(tt), limit, budget, *ss, *tt]))


def invoke(binary, lines, options=()):
    proc = subprocess.run(
        [binary, *options],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        check=True,
    )
    return [r.split() for r in proc.stdout.splitlines()]


def tiny(binary):
    # State-graph distances enumerate all distinct reached values, with enough registers to keep all.
    tasks = []
    expected = []
    for nstart in (1, 2):
        for ss in itertools.combinations(range(1, 8), nstart):
            start = frozenset(ss)
            seen = {start}
            stack = [start]
            while stack:
                s = stack.pop()
                for a, b in itertools.product(s, repeat=2):
                    outputs = {a + b, a - b, a * b}
                    if a % b == 0:
                        outputs.add(a // b)
                    for v in outputs:
                        if v not in s and 1 <= v <= 7 and s | {v} not in seen:
                            seen.add(s | {v})
                            stack.append(s | {v})
            for n in (1, 2, 3):
                for tt in itertools.combinations(range(1, 8), n):
                    best = min(len(s - start) for s in seen if set(tt) <= s)
                    for k in range(4):
                        expected.append(best <= len(set(tt) - start) + k)
                        tasks.append(line(str(len(tasks)), k, ss, tt, 7, 500000))
    results = invoke(binary, tasks)
    assert len(results) == len(expected)
    for r, v in zip(results, expected, strict=True):
        assert r[2] in {"witness", "exhausted"} and (r[2] == "witness") == v, (r, v)
    print("Independent exact decisions:", len(results))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary")
    p.add_argument("--tiny", action="store_true")
    p.add_argument("--puzzles", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--ids")
    p.add_argument("--earlier", type=Path)
    p.add_argument("--helpers", type=int, default=6)
    p.add_argument("--nodes", type=int, default=200000)
    p.add_argument("--workers", type=int, default=4)
    p.add_argument(
        "--expect",
        type=Path,
        help="Check a fresh partition against the published complete receipt",
    )
    p.add_argument(
        "--partition",
        action="store_true",
        help="Split one puzzle by its smallest attainable first helper",
    )
    a = p.parse_args()
    if a.tiny:
        tiny(a.binary)
        return
    if not a.puzzles or not a.output or not (a.ids or a.earlier):
        p.error(
            "A non-tiny run requires puzzles, output and either IDs or an earlier receipt"
        )
    if min(a.nodes, a.workers) < 1 or a.helpers < 0:
        p.error(
            "A positive node limit and worker count and a nonnegative budget are required"
        )
    with a.puzzles.open(encoding="utf-8-sig", newline="") as stream:
        data = {r["id"]: r for r in csv.DictReader(stream)}
    ids = (
        a.ids.split(",")
        if a.ids
        else [
            r["id"]
            for r in json.loads(a.earlier.read_text())
            if r["outcome"] != "witness"
        ]
    )

    def input_line(id_):
        r = data[id_]
        ss = json.loads(r["starting_values"])
        tt = json.loads(r["targets"])
        return line(id_, a.helpers, ss, tt, int(r["value_limit"]), a.nodes)

    def run(job):
        id_, first = job
        options = [] if first is None else ["--first-helper", str(first)]
        (result,) = invoke(a.binary, [input_line(id_)], options)
        path = list(map(int, result[5:]))
        outcome = result[2]
        if outcome == "witness":
            row = data[id_]
            values = (
                set(json.loads(row["starting_values"]))
                | set(json.loads(row["targets"]))
                | set(path)
            )
            if len(values) > 48:
                outcome = "persistent_witness_requires_allocation"
        return dict(
            id=id_,
            first=first,
            helpers=a.helpers,
            outcome=outcome,
            nodes=int(result[3]),
            path=path,
            node_limit=a.nodes,
        )

    jobs = [(id_, None) for id_ in ids]
    if a.partition:
        if len(ids) != 1 or a.helpers < 1:
            p.error("Partition mode takes one puzzle and a positive helper budget")
        (id_,) = ids
        fields = input_line(id_).split()
        fields[1] = "0"
        (direct,) = invoke(a.binary, [" ".join(fields)])
        if direct[2] != "exhausted":
            p.error(
                "First-helper partition requires a puzzle with incomplete target closure"
            )
        (choices,) = invoke(a.binary, [input_line(id_)], ["--first-choices"])
        jobs = [(id_, int(first)) for first in choices]
        if not jobs:
            p.error("Empty first-helper partition; run the unsplit decision")
    expected = None
    if a.expect:
        if not a.partition:
            p.error("--expect is for a complete first-helper partition")
        proof = json.loads(a.expect.read_text(encoding="utf-8"))[ids[0]]
        if proof["excluded_helper_budget"] != a.helpers:
            raise ValueError("Receipt has a different helper budget")
        expected = {r["first"]: r["nodes"] for r in proof["first_helper_exclusions"]}
        if set(expected) != {first for _, first in jobs}:
            raise ValueError("Receipt misses a legal first helper")
    with a.output.open("x") as dest, ThreadPoolExecutor(a.workers) as pool:
        for r in pool.map(run, jobs):
            if expected is not None and (
                r["outcome"] != "exhausted" or r["nodes"] != expected[r["first"]]
            ):
                raise ValueError(f"Partition disagrees at {r['first']}")
            dest.write(json.dumps(r, separators=(",", ":")) + "\n")
            dest.flush()
            print(r["id"], r["outcome"], r["nodes"], flush=True)


if __name__ == "__main__":
    main()
