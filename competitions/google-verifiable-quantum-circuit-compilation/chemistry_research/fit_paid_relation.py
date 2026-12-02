"""Fit a low-rank binary interaction to a physical ANGLE transition."""
import argparse
import json
from pathlib import Path

import numpy as np

from rank_bounds import inputs


def fit_relation(banks, columns, target, importance, rank, trials, seed):
    """Alternate exhaustive row-code and column-code updates in a fixed-width binary space."""
    size = 1 << rank
    codes = np.arange(size)
    parity = np.array([i.bit_count() % 2 for i in range(size)], dtype=np.uint8)
    signs = 1 - 2 * parity[codes[:, None] & codes[None, :]].astype(float)
    weighted = np.zeros((int(banks.max()) + 1, int(columns.max()) + 1))
    weighted[banks, columns] = importance * (1.0 - 2.0*target)
    rows, cols = weighted.shape
    rng = np.random.default_rng(seed)
    best = -np.inf
    for start in range(trials):
        low = rng.integers(size, size=cols)
        low_bias = rng.choice((-1, 1), size=cols)
        if start == 0 and size >= cols:
            low = np.arange(cols)
            low_bias = np.ones(cols)
        previous = -np.inf
        for _ in range(30):
            scores = weighted @ (signs[:, low] * low_bias).T
            high = np.argmax(np.abs(scores), axis=1)
            high_bias = np.where(scores[np.arange(rows), high] >= 0, 1, -1)
            scores = weighted.T @ (signs[:, high] * high_bias).T
            low = np.argmax(np.abs(scores), axis=1)
            low_bias = np.where(scores[np.arange(cols), low] >= 0, 1, -1)
            value = np.abs(scores[np.arange(cols), low]).sum()
            if value <= previous + 1e-14:
                break
            previous = value
        if value > best:
            best = value
            truth = (high_bias[:, None] * signs[high[:, None], low[None, :]] * low_bias) < 0
            mismatches = truth[banks, columns] != target
            result = {"rank_limit": rank, "high_codes": high.tolist(), "low_codes": low.tolist(),
                      "high_bias": (high_bias < 0).tolist(), "low_bias": (low_bias < 0).tolist(),
                      "source_bits_mismatched": int(mismatches.sum()),
                      "weighted_mismatch": float(importance @ mismatches),
                      "weighted_mismatch_fraction": float((importance @ mismatches) / importance.sum())}
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--data", type=Path, required=True)
    p.add_argument("source", type=Path)
    p.add_argument("--angle", type=int, default=72)
    p.add_argument("--bit", type=int, choices=range(7), default=1)
    p.add_argument("--rank", type=int, choices=range(10), default=4)
    p.add_argument("--trials", type=int, default=100)
    p.add_argument("--seed", type=int, default=1777)
    args = p.parse_args()
    if not 5 <= args.angle < 75 or args.trials < 1:
        p.error("Choose an angle from 5 through 74 and a positive trial count.")
    model, _, projectors = inputs(args.data.resolve(), args.source)
    with np.load(args.source, allow_pickle=False) as source:
        words = source["angle_words"][model.num_orbitals:]
        edges = source["tree_edges"]
    shape = model.w.shape
    coupled = (model.w @ model.w.swapaxes(1, 2)) @ projectors.reshape(*shape[:2], -1)
    importance = np.sum(coupled**2, axis=2).ravel()
    amplitudes = np.zeros((len(words), model.num_orbitals))
    amplitudes[:, 0] = 1
    for angle, (left, right) in enumerate(edges[:args.angle + 1]):
        branch = amplitudes[:, left].copy()
        if angle == args.angle:
            importance *= 4 * (np.pi/64)**2 * branch**2
            break
        phase = np.pi * words[:, angle] / 64
        amplitudes[:, left] = branch * np.cos(phase)
        amplitudes[:, right] = branch * np.sin(phase)
    addresses = np.arange(len(words)) + model.num_orbitals
    target = ((words[:, args.angle] ^ words[:, args.angle - 5]) >> args.bit) & 1
    result = fit_relation(addresses >> 4, addresses & 15, target, importance,
                          args.rank, args.trials, args.seed)
    result.update(angle=args.angle, previous_angle=args.angle - 5, word_bit=args.bit,
                  trials=args.trials, seed=args.seed)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
