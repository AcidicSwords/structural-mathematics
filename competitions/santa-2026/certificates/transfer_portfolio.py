"""Transport rowwise Santa certificates to a later portfolio and recompute every changed row."""

import argparse
import json
from itertools import accumulate
from pathlib import Path

from first_write_width import read
from one_new_value import digest, run_row
from portfolio_dictionary import row_search


def examine(puzzles_path, previous_path, current_path):
    here = Path(__file__).resolve().parent
    source = {}
    for name in ("portfolio_dictionary", "one_new_radius", "triangle_certificate"):
        proof = json.loads((here / f"{name}.json").read_text(encoding="utf-8"))
        if proof["puzzles_sha256"] != digest(puzzles_path) or proof[
            "portfolio_sha256"
        ] != digest(previous_path):
            raise ValueError(f"Different source data in {name}")
        source[name] = proof
    fixed, expanded, triangles = source.values()
    puzzles, prev, cur = map(read, (puzzles_path, previous_path, current_path))
    ids = sorted(puzzles)
    if ids != sorted(prev) or ids != sorted(cur):
        raise ValueError("Portfolio rows differ")
    old = {i: json.loads(prev[i]["program"]) for i in ids}
    exists = {i: len(old[i]) for i in ids}
    if sum(exists.values()) != fixed["physical_dictionary_floor"]:
        raise ValueError("Rowwise equality requires an attained prior total")
    relaxed = exists.copy()
    for row in expanded["rows_below_physical_witness"]:
        relaxed[row["id"]] = row["one_new_persistent"]
    if sum(relaxed.values()) != expanded["one_new_persistent_minimum"]:
        raise ValueError("Inconsistent expanded dictionary total")
    physical = exists.copy()
    changed = {}
    for i in ids:
        new = json.loads(cur[i]["program"])
        if new == old[i]:
            continue
        p = puzzles[i]
        job = (
            i,
            json.loads(p["starting_values"]),
            set(json.loads(p["targets"])),
            int(p["value_limit"]),
            new,
        )
        if int(p["registers"]) != 48:
            raise ValueError("Unexpected register count")
        dictionary = row_search(job)
        same = (
            dictionary["dictionary_sha256"]
            == row_search((*job[:-1], old[i]))["dictionary_sha256"]
        )
        radius = run_row(job)
        physical[i] = max(
            dictionary["indispensable"],
            radius["one_new_persistent"],
            exists[i] if same else 0,
        )
        relaxed[i] = radius["one_new_persistent"]
        if physical[i] > len(new):
            raise ValueError("Physical exclusion contradicts attaining program")
        changed[i] = dict(
            old=len(old[i]),
            new=len(new),
            same_dictionary=same,
            fixed_floor=physical[i],
            one_new=radius,
        )
        exists[i] = len(new)
    floor = dict(zip(ids, triangles["row_floors"], strict=True))
    gains = sorted((relaxed[i] - floor[i] for i in ids), reverse=True)
    prefix = []
    for saved in accumulate(gains, initial=0):
        prefix.append(sum(relaxed.values()) - saved)
        if prefix[-1] <= triangles["leader_score"]:
            break
    return dict(
        puzzles_sha256=digest(puzzles_path),
        previous_sha256=digest(previous_path),
        current_sha256=digest(current_path),
        prior_certificate_sha256={
            name: digest(here / f"{name}.json") for name in source
        },
        changed_programs=changed,
        physical_witness=sum(exists.values()),
        fixed_dictionary_floor=sum(physical.values()),
        one_new_optimum=sum(relaxed.values()),
        unrestricted_floor=sum(floor.values()),
        leader_score=triangles["leader_score"],
        mixed_model_floors=prefix,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("puzzles", "previous", "current", "receipt"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    result = examine(args.puzzles, args.previous, args.current)
    with args.receipt.open("x", encoding="utf-8", newline="\n") as output:
        json.dump(result, output, indent=2)
        output.write("\n")
