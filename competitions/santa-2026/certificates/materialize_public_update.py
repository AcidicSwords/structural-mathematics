"""Reproduce the two public-row improvements to the certified December 4 Santa portfolio."""

import argparse
import csv
import hashlib
import json
from pathlib import Path

from first_write_width import read

BASE = "3009b56f10ccc111db99b2d988aae162f32998a150b9d3872b0ea5afb4218b85"
FRONTIER = "355d930e8ed2fe22bd5e956c16585f7a6e260006ee94780842a4a53f501fcd0e"
DAG_LNS = "a018f32ae626ff7934f9bc82dc75dc03599af63ae27edfbdabb56c480081d7bc"
RESULT = "8b47b7e4c473d5ec36303a601dcd50ec9d3b804900343339107a7a5e64a2f012"


def load(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f"Unexpected source digest for {path.name}")
    return read(path)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for item in ("certified", "frontier", "dag_lns", "output"):
        p.add_argument(item, type=Path)
    args = p.parse_args()
    programs = load(args.certified, BASE)
    programs["scored_0751"] = load(args.frontier, FRONTIER)["scored_0751"]
    programs["scored_0451"] = load(args.dag_lns, DAG_LNS)["scored_0451"]
    with args.output.open("x", encoding="utf-8", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(("id", "program"))
        for ident, row in programs.items():
            writer.writerow(
                (ident, json.dumps(json.loads(row["program"]), separators=(",", ":")))
            )
    digest = hashlib.sha256(args.output.read_bytes()).hexdigest()
    if digest != RESULT:
        raise ValueError("The constructed CSV differs from the scored artifact")
    print(digest)


if __name__ == "__main__":
    main()
