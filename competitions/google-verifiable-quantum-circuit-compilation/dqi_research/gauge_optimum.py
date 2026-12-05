"""Exact finite gauge optimization for a residual word vector; NumPy and Python 3.11+."""

import argparse
import hashlib
from itertools import product
import json
from pathlib import Path

import numpy as np

from build_selector import (
    RESIDUAL_MAPS,
    ROOTS,
    WIDTH,
    read_gauge_matrices,
    require_digest,
)


def images(matrices, width):
    """Row i of each binary matrix is the mask for output bit i."""
    if not 1 <= width <= 16:
        raise ValueError("Word width must be between one and sixteen")
    size = 1 << width
    if len(matrices) == 0 or any(
        len(m) != width or any(not 0 <= r < size for r in m) for m in matrices
    ):
        raise ValueError("Expected square binary matrices in row-mask form")
    columns = np.asarray(
        [
            [
                sum(((row >> bit) & 1) << j for j, row in enumerate(matrix))
                for matrix in matrices
            ]
            for bit in range(width)
        ],
        dtype=np.uint16,
    )
    table = np.zeros((size, len(matrices)), dtype=np.uint16)
    for bit in range(width):
        stride = 1 << bit
        table[stride : 2 * stride] = table[:stride] ^ columns[bit]
    return table


def exact_profile(table, residuals, anchors=(), incumbent=None):
    """Return a maximizing (mu, lambda), its merit, and exact anchor-constrained optima."""
    q, n = table.shape
    r = np.asarray(residuals)
    if (
        r.shape != (n,)
        or r.dtype.kind not in "iu"
        or np.any(r < 0)
        or np.any(r >= q)
        or any(i < 0 or i >= n for i in anchors)
    ):
        raise ValueError("Residual or anchor outside the input domain")
    r = r.astype(np.uint16, copy=False)
    result = {"merit": -1, "mu": 0, "lambda": 0, "anchored": [0] * len(anchors)}
    if incumbent is not None:
        mu, lam = map(int, incumbent)
        if not 0 <= mu < q or not 0 <= lam < q:
            raise ValueError("Incumbent outside the field")
        result["native"] = (
            int(np.count_nonzero(r ^ table[mu] == lam)) + (lam == 0) + (mu == 0)
        )
    block = min(32, q)
    for start in range(0, q, block):
        stop = min(start + block, q)
        lines = table[start:stop] ^ r
        offsets = q * np.arange(stop - start, dtype=np.int32)[:, None]
        counts = np.bincount(
            (lines + offsets).ravel(), minlength=q * (stop - start)
        ).reshape(-1, q)
        counts[:, 0] += 1
        if start == 0:
            counts[0] += 1
        row, lam = np.unravel_index(counts.argmax(), counts.shape)
        score = int(counts[row, lam])
        if score > result["merit"]:
            result.update(merit=score, mu=start + int(row), **{"lambda": int(lam)})
        for j, anchor in enumerate(anchors):
            best = counts[np.arange(stop - start), lines[:, anchor]].max()
            result["anchored"][j] = max(result["anchored"][j], int(best))
    return result


def check_small():
    """An independent scalar enumeration of every residual triple over two bits."""
    matrices = ((1, 2), (2, 3), (3, 1))
    table = images(matrices, 2)
    for r in product(range(4), repeat=3):
        measured = exact_profile(table, r, (0, 1, 2), (3, 0))
        opt = [-1] * 3
        best = (-1, 0, 0)
        for mu, lam in product(range(4), repeat=2):
            linear = [
                sum(((mu & row).bit_count() % 2) << j for j, row in enumerate(matrix))
                for matrix in matrices
            ]
            hits = [i for i in range(3) if r[i] ^ linear[i] == lam]
            score = len(hits) + (mu == 0) + (lam == 0)
            best = max(best, (score, -mu, -lam))
            for i in hits:
                opt[i] = max(opt[i], score)
            if (mu, lam) == (3, 0):
                assert measured["native"] == score
        assert (measured["merit"], -measured["mu"], -measured["lambda"]) == best
        assert measured["anchored"] == opt
    return 64


def snapshot_words(path, rows=ROOTS + 2):
    raw = np.fromfile(path, dtype="<u8")
    if path.stat().st_size != rows * WIDTH * 8:
        raise ValueError("Wrong bit-plane capture length")
    bits = np.unpackbits(
        raw.view(np.uint8).reshape(-1, WIDTH, 8), axis=2, bitorder="little"
    )
    return (bits * (1 << np.arange(WIDTH))[None, :, None]).sum(axis=1, dtype=np.uint16)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("maps", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument(
        "--snapshot",
        type=Path,
        help="Native little-endian bit planes from capture_profile.cpp",
    )
    p.add_argument("--samples", type=int, default=64)
    p.add_argument(
        "--candidate-snapshot",
        type=Path,
        help="Trace the emitted full-merit circuit on the same lanes",
    )
    p.add_argument("--seed", type=int, default=244109)
    args = p.parse_args()
    require_digest(args.maps, RESIDUAL_MAPS)
    matrices = read_gauge_matrices(args.maps)
    rows = [matrices[i] for i in range(ROOTS)]
    table = images(rows, WIDTH)
    anchors = [11, 149, 697]
    data = {
        "maps_sha256": RESIDUAL_MAPS,
        "anchors": anchors,
        "gauge_pairs_per_mask": len(table) ** 2,
    }
    if args.snapshot:
        words = snapshot_words(args.snapshot)
        residuals = words[:ROOTS].T
        incumbents = list(zip(words[ROOTS], words[ROOTS + 1], strict=True))
        data["input_sha256"] = hashlib.sha256(args.snapshot.read_bytes()).hexdigest()
    else:
        if args.candidate_snapshot:
            p.error("--candidate-snapshot requires the matched parent --snapshot")
        if args.samples < 1:
            p.error("--samples must be positive")
        rng = np.random.Generator(np.random.PCG64(args.seed))
        residuals = rng.integers(
            0, len(table), size=(args.samples, ROOTS), dtype=np.uint16
        )
        incumbents = [None] * args.samples
        data["uniform_residual_seed"] = args.seed
    data["profiles"] = [
        exact_profile(table, r, anchors, inc)
        for r, inc in zip(residuals, incumbents, strict=True)
    ]
    if args.candidate_snapshot:
        candidate = snapshot_words(args.candidate_snapshot)
        if not np.array_equal(candidate[:ROOTS].T, residuals):
            raise ValueError(
                "Candidate and reference did not enter the same residual state"
            )
        for lane, (r, profile) in enumerate(
            zip(residuals, data["profiles"], strict=True)
        ):
            mu, lam = map(int, candidate[ROOTS:, lane])
            merit = int(np.count_nonzero(r ^ table[mu] == lam)) + (mu == 0) + (lam == 0)
            if merit != max(profile["native"], *profile["anchored"]):
                raise ValueError(
                    f"Emitted selector did not realize its best option on lane {lane}"
                )
            profile["emitted"] = {"mu": mu, "lambda": lam, "merit": merit}
        data["candidate_snapshot_sha256"] = hashlib.sha256(
            args.candidate_snapshot.read_bytes()
        ).hexdigest()
    with args.output.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(data, stream, indent=2)
        stream.write("\n")
    print("Exact optima for", len(residuals), "residual vectors")


if __name__ == "__main__":
    main()
