"""Factor true error positions out of the native monic locator on two fixed input families."""
import argparse
import hashlib
import json
from pathlib import Path

import numpy as np

from check_sparse_portfolio import challenge
from check_native_evaluator import circuit_coefficients
from check_native_physical_roots import kickmix_values, physical_data
from native_physical_field import host_tables


def survey(coefs, positions, powers, logs):
    # Every site within a shot is distinct, so synthetic division checks exactly
    # whether the full monic polynomial of true locations divides this native D.
    groups = {}
    for row, sites in zip(coefs, positions, strict=True):
        degree = len(sites)
        group = groups.setdefault(degree, {"shots": 0, "divisible": 0, "padding": set()})
        group["shots"] += 1
        poly = list(map(int, row))
        for site in sites:
            q = [0]*(len(poly)-1)
            acc = 0
            for i in range(len(poly)-1, 0, -1):
                acc = poly[i] ^ (powers[(logs[acc]+int(site)) % 4095] if acc else 0)
                q[i-1] = acc
            if poly[0] != (powers[(logs[acc]+int(site)) % 4095] if acc else 0):
                break
            poly = q
        else:
            group["divisible"] += 1
            group["padding"].add(tuple(poly))
    return {k: {"shots": v["shots"], "divisible": v["divisible"],
                "distinct_padding_polynomials": len(v["padding"]),
                "unique_padding_ascending": list(next(iter(v["padding"]))) if len(v["padding"]) == 1 else None}
            for k, v in sorted(groups.items())}


def analyze(binding, parent, captures):
    powers, logs = host_tables()
    powers, logs = list(map(int, powers)), list(map(int, logs))
    ordinary, support = physical_data()
    _, low, _, _, low_sites = challenge()
    low_bits = ((low[:, :, None] >> np.arange(12)) & 1).reshape(1536, 840).T.astype(bool)
    ordinary_sites = [np.flatnonzero(support[:, i]) for i in range(support.shape[1])]
    out = {}
    with np.load(binding, allow_pickle=False) as native:
        for i, (label, inputs, sites) in enumerate((
            ("organizer_distribution", ordinary, ordinary_sites), ("balanced_low_weights", low_bits, low_sites)
        )):
            if captures:
                raw = captures[i].read_bytes()
                values = np.unpackbits(np.frombuffer(raw, dtype=np.uint8).reshape(900, 192), axis=1, bitorder="little")
            else:
                values = kickmix_values(parent, inputs)
                raw = np.packbits(values, axis=1, bitorder="little").tobytes()
            coefficients = circuit_coefficients(native, values.T.astype(bool))
            groups = survey(coefficients, sites, powers, logs)
            out[label] = {"state_sha256": hashlib.sha256(raw).hexdigest(), "shots": len(sites),
                          "complete_divisions": sum(g["divisible"] for g in groups.values()), "by_weight": groups}
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binding", type=Path)
    parser.add_argument("receipt", type=Path)
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("--parent-kmx", type=Path)
    src.add_argument("--captures", nargs=2, type=Path, metavar=("ORDINARY", "LOW"))
    args = parser.parse_args()
    results = analyze(args.binding, args.parent_kmx, args.captures)
    args.receipt.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8", newline="\n")
    print({k: v["complete_divisions"] for k, v in results.items()})
