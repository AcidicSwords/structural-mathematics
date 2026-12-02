"""Reduce numerical discovery outputs to compact, untrusted exact witnesses.

Acceptance is performed only by certify_rotation_obstructions.py. This script
never overwrites its frozen witness by default; it writes into scratch/.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE_SHA = "4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09"


def assemble():
    data = json.loads((HERE / "rotation_pair_discovery.json").read_text())
    if data["source_sha256"] != SOURCE_SHA:
        raise ValueError("discovery source mismatch")
    rotations = []
    for row in data["rows"]:
        j = row["rotation"]
        if row["pair"] is not None:
            x, y = row["pair"]
            coefficients = [(x, 1), (y, -1)]
            origin = "two-input equal-feature relation"
        else:
            fit = json.loads((HERE / f"refit_drop{j}.json").read_text())
            if fit["source_sha256"] != SOURCE_SHA or fit["removed_rotations"] != [j]:
                raise ValueError("LP discovery source or removal mismatch")
            rows = fit["dual_witness"]["rows"]
            scale = math.lcm(*(Fraction(r["weight"]).denominator for r in rows))
            coefficients = [(r["x"], int(scale * Fraction(r["weight"])) * r["sign"])
                            for r in rows]
            gcd = math.gcd(*(a for _, a in coefficients))
            coefficients = [(x, a // gcd) for x, a in coefficients]
            origin = "integerized multi-input dual relation"
        rotations.append({"rotation": j, "origin": origin,
                          "coefficients": [{"x": x, "coefficient": a} for x,a in coefficients]})
    if [r["rotation"] for r in rotations] != list(range(33)):
        raise ValueError("missing or duplicated rotation")
    return {"source_sha256": SOURCE_SHA, "rotations": rotations}


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=HERE / "scratch/reassembled_witnesses.json")
    args = ap.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(assemble(), indent=2) + "\n")
