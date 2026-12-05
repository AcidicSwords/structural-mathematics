"""Bind two charged KMX intervals in the original native decoder and full-merit circuit."""

import argparse
from hashlib import file_digest, sha256
import json
from pathlib import Path
import re

PARENT = "5175e9e3c4cf47de85306d65e72614f32b37edab768685bd0af57250bbff82f2"
CANDIDATE = "2e44e02e91c3f7520280cf3da0ae89895c37ffa3cc4809f48e8814f60ab31788"
PARENT_LINES = 132100188
CUTS = (93045000, 99790899, 104769441)
PAID = ("CCX", "CCZ", "CSWAP")


def boundaries(path, cuts):
    """Locate offsets just after the numbered lines and count the complete stream."""
    offsets = []
    total = base = 0
    with path.open("rb") as stream:
        while chunk := stream.read(4 << 20):
            lines = chunk.count(b"\n")
            while len(offsets) < len(cuts) and cuts[len(offsets)] <= total + lines:
                target = cuts[len(offsets)] - total
                pos = 0
                for _ in range(target):
                    pos = chunk.index(b"\n", pos) + 1
                offsets.append(base + pos)
            base += len(chunk)
            total += lines
    if len(offsets) != len(cuts):
        raise ValueError("Missing a physical interface")
    return total, offsets


def scan(path, start, end):
    counts = dict.fromkeys(PAID, 0)
    pattern = re.compile(rb"^(CCX|CCZ|CSWAP) ", re.MULTILINE)
    digest = sha256()
    pending = b""
    with path.open("rb") as stream:
        stream.seek(start)
        while stream.tell() < end:
            chunk = stream.read(min(4 << 20, end - stream.tell()))
            if not chunk:
                raise ValueError("Short interval read")
            digest.update(chunk)
            complete, sep, pending = (pending + chunk).rpartition(b"\n")
            if sep:
                for op in pattern.findall(complete):
                    counts[op.decode()] += 1
    if pending:
        raise ValueError("Interface splits an operation")
    return {"bytes": end - start, "sha256": digest.hexdigest(), "paid_gates": counts}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("parent", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("output", type=Path)
    a = p.parse_args()
    for path, expected in ((a.parent, PARENT), (a.candidate, CANDIDATE)):
        with path.open("rb") as stream:
            if file_digest(stream, "sha256").hexdigest() != expected:
                raise ValueError("Unexpected native circuit")
    old_lines, old_offsets = boundaries(a.parent, CUTS)
    new_lines, _ = boundaries(a.candidate, ())
    if old_lines != PARENT_LINES or new_lines <= old_lines:
        raise ValueError("Unexpected physical layout")
    shift = new_lines - old_lines
    new_cuts = [cut + shift for cut in CUTS]
    _, new_offsets = boundaries(a.candidate, new_cuts)
    rows = {}
    for i, name in enumerate(("forward_conversion", "root_scan")):
        row = scan(a.parent, old_offsets[i], old_offsets[i + 1])
        if row != scan(a.candidate, new_offsets[i], new_offsets[i + 1]):
            raise ValueError(f"Changed native interval {name}")
        rows[name] = row
    receipt = {
        "parent_kmx_sha256": PARENT,
        "candidate_kmx_sha256": CANDIDATE,
        "parent_line_cuts": CUTS,
        "candidate_line_cuts": new_cuts,
        "candidate_inserted_lines": shift,
        "identical_intervals": rows,
    }
    with a.output.open("x", encoding="utf-8") as out:
        json.dump(receipt, out, indent=2)
        out.write("\n")
    print(json.dumps(rows))


if __name__ == "__main__":
    main()
