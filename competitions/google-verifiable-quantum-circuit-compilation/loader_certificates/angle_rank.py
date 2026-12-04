"""Fixed-table XOR/AND lower bounds on a downward-closed Boolean address set."""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np


def binary_rank(rows):
    pivots = {}
    for row in rows:
        value = int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")
        while value:
            pivot = value.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def transform(bits, n):
    coefficients = bits.copy()
    for j in range(n):
        stride = 1 << j
        blocks = coefficients.reshape((-1, 2 * stride, bits.shape[1]))
        blocks[:, stride:] ^= blocks[:, :stride]
    return coefficients


def bounds(table, bits):
    n = (table.shape[0] - 1).bit_length()
    size = 1 << n
    rows = len(table)
    values = (
        ((table[:, :, None] >> np.arange(bits)) & 1).reshape(rows, -1).astype(np.uint8)
    )
    padded = np.pad(values, ((0, size - rows), (0, 0)))
    full = transform(padded, n)
    if not np.array_equal(transform(full, n), padded):
        raise ValueError("Möbius inversion check failed")
    coefficients = full[:rows]
    degrees = np.array([x.bit_count() for x in range(rows)])
    ranks = [binary_rank(coefficients[degrees > d].T) for d in range(1, n)]
    bound = max([0] + [d - 1 + r for d, r in enumerate(ranks, 1) if r])
    return {"ranks_above_degrees_1_through_n_minus_1": ranks, "AND_lower_bound": bound}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("parameters", type=Path)
    ap.add_argument("--batch", type=int, default=5)
    ap.add_argument("--bits", type=int, default=7)
    ap.add_argument("--receipt", type=Path)
    args = ap.parse_args()
    with np.load(args.parameters, allow_pickle=False) as archive:
        words = archive["angle_words"]
    if np.any(words < 0) or np.any(words >= 2**args.bits):
        raise ValueError("angle word outside the declared bit width")
    padded = np.pad(words, ((0, 0), (0, -words.shape[1] % args.batch)))
    batches = padded.reshape(len(words), -1, args.batch).swapaxes(1, 0)
    deltas = batches.copy()
    deltas[1:] ^= batches[:-1]
    results = [bounds(table, args.bits) for table in deltas]
    report = {
        "parameter_sha256": hashlib.sha256(args.parameters.read_bytes()).hexdigest(),
        "downset_rows": len(words),
        "batch": args.batch,
        "bits": args.bits,
        "loaders": results,
        "total_AND_lower_bound": sum(r["AND_lower_bound"] for r in results),
    }
    result = json.dumps(report, indent=2)
    if args.receipt:
        args.receipt.write_text(result + "\n", encoding="utf-8")
    print(result)


if __name__ == "__main__":
    main()
