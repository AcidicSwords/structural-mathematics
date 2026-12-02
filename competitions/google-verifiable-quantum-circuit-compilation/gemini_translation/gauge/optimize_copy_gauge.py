#!/usr/bin/env python3
"""Search orthogonal copy gauges of the pinned, real DFTHC coefficient file.

The objective is the two-body part of the LCU normalization, not a substitute
for the official verifier. Columns label sum-of-squares copies; rows contain
the B Majorana coefficients followed by their identity coefficient. A common
orthogonal right action preserves the complete coefficient covariance.

This is an implementation of an established gauge optimization, not a claim
that column rotations or squared one-norm minimization are new. The search
checks every sign interval for each two-column rotation, including its exact
analytic stationary point; floating point is used to evaluate candidates.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import math
import time
import zipfile
from pathlib import Path

import numpy as np


HERE = Path(__file__).resolve().parent
TRANSPORT = HERE.parents[1] / "structure_transport"
SOURCE_NPZ_SHA256 = "33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec"


def pair_minimum(x: np.ndarray, y: np.ndarray) -> tuple[float, float]:
    """Globally minimize the pair objective over a complete rotation period.

For fixed signs, the squared one-norm sum is a+b*cos(2t)+c*sin(2t).
Sign changes can only occur when a rotated row coordinate vanishes. Thus
interval endpoints and the analytic stationary minima exhaust candidates.
Returned cost is independently evaluated on the rotated vectors.
"""
    period = math.pi / 2
    nonzero = (x != 0) | (y != 0)
    if not np.any(nonzero):
        return 0.0, 0.0
    bounds = np.unique(np.r_[0.0, np.mod(np.arctan2(y[nonzero], x[nonzero]), period), period])
    mids = (bounds[:-1] + bounds[1:]) * 0.5
    c, s = np.cos(mids), np.sin(mids)
    sign_x = np.sign(x[:, None] * c + y[:, None] * s)
    sign_y = np.sign(-x[:, None] * s + y[:, None] * c)
    aa = np.sum(sign_x * x[:, None], axis=0)
    bb = np.sum(sign_x * y[:, None], axis=0)
    cc = np.sum(sign_y * y[:, None], axis=0)
    dd = -np.sum(sign_y * x[:, None], axis=0)
    cosine = 0.5 * (aa * aa + cc * cc - bb * bb - dd * dd)
    sine = aa * bb + cc * dd
    stationary = np.mod(0.5 * (np.arctan2(sine, cosine) + math.pi), math.pi)
    inside = (stationary > bounds[:-1]) & (stationary < bounds[1:])
    candidates = np.r_[bounds, stationary[inside]]
    cp, sp = np.cos(candidates), np.sin(candidates)
    nx = np.sum(np.abs(x[:, None] * cp + y[:, None] * sp), axis=0)
    ny = np.sum(np.abs(-x[:, None] * sp + y[:, None] * cp), axis=0)
    cost = nx * nx + ny * ny
    k = int(np.argmin(cost))
    return float(candidates[k]), float(cost[k])


def lambda2(a: np.ndarray) -> float:
    return float(np.sum(np.sum(np.abs(a), axis=1) ** 2) / 4)


def load_source(path: Path) -> tuple[dict[str, np.ndarray], bytes]:
    with zipfile.ZipFile(path) as archive:
        names = [n for n in archive.namelist() if n.endswith("submission.npz")]
        if len(names) != 1:
            raise ValueError("Expected exactly one source submission.npz")
        raw = archive.read(names[0])
    if hashlib.sha256(raw).hexdigest() != SOURCE_NPZ_SHA256:
        raise ValueError("Pinned source NPZ hash mismatch")
    with np.load(io.BytesIO(raw), allow_pickle=False) as data:
        arrays = {k: data[k].copy() for k in data.files}
    return arrays, raw


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=TRANSPORT / "reference_inputs/chemistry_source.zip")
    parser.add_argument("--out", type=Path, default=HERE / "evidence")
    parser.add_argument("--sweeps", type=int, default=3)
    parser.add_argument("--min-improvement", type=float, default=1e-12)
    parser.add_argument("--seed", type=int, default=20261202)
    args = parser.parse_args()
    if args.sweeps < 1 or args.min_improvement < 0:
        parser.error("Require positive sweep count and nonnegative threshold")
    arrays, raw = load_source(args.source)
    w, h = arrays["W"], arrays["H2_I"]
    if w.shape != (9, 127, 46) or h.shape != (9, 46):
        raise ValueError("Unexpected pinned coefficient shape")
    original = np.concatenate([w, h[:, None, :]], axis=1)
    current = original.copy()
    transforms = np.tile(np.eye(w.shape[2]), (w.shape[0], 1, 1))
    rng = np.random.default_rng(args.seed)
    start = time.perf_counter()
    history = []
    rotations = []
    pairs = [(i, j) for i in range(w.shape[2]) for j in range(i + 1, w.shape[2])]
    for sweep in range(args.sweeps):
        before = lambda2(current)
        accepted = 0
        for r in range(w.shape[0]):
            for p in rng.permutation(len(pairs)):
                i, j = pairs[int(p)]
                x, y = current[r, :, i].copy(), current[r, :, j].copy()
                old = float(np.sum(np.abs(x)) ** 2 + np.sum(np.abs(y)) ** 2)
                angle, cost = pair_minimum(x, y)
                if cost >= old - args.min_improvement:
                    continue
                c, s = math.cos(angle), math.sin(angle)
                current[r, :, i], current[r, :, j] = c * x + s * y, -s * x + c * y
                ox, oy = transforms[r, :, i].copy(), transforms[r, :, j].copy()
                transforms[r, :, i], transforms[r, :, j] = c * ox + s * oy, -s * ox + c * oy
                rotations.append([r, i, j, angle])
                accepted += 1
        # Rebuild from the source to reduce accumulation error in coefficient rows.
        current = original @ transforms
        after = lambda2(current)
        row = {"sweep": sweep + 1, "accepted": accepted, "lambda2_before": before,
               "lambda2_after": after, "elapsed_seconds": time.perf_counter() - start}
        history.append(row)
        print(json.dumps(row), flush=True)
        if accepted == 0:
            break
    covariance = original @ np.swapaxes(original, 1, 2)
    new_covariance = current @ np.swapaxes(current, 1, 2)
    delta = new_covariance - covariance
    args.out.mkdir(parents=True, exist_ok=True)
    output = None
    if rotations and lambda2(current) < lambda2(original):
        output_arrays = {k: v.copy() for k, v in arrays.items()}
        output_arrays["W"], output_arrays["H2_I"] = current[:, :-1], current[:, -1]
        output = args.out / "gauge_candidate.npz"
        np.savez_compressed(output, **output_arrays)
        np.savez_compressed(args.out / "orthogonal_transforms.npz", rotations=transforms)
    report = {
        "status": "CANDIDATE_NEEDS_OFFICIAL_VERIFICATION" if output else "NO_IMPROVING_ROTATION_FOUND",
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "candidate_sha256": hashlib.sha256(output.read_bytes()).hexdigest() if output else None,
        "numpy_version": np.__version__, "seed": args.seed,
        "lambda2_before": lambda2(original), "lambda2_after": lambda2(current),
        "lambda2_reduction": lambda2(original) - lambda2(current),
        "coefficient_covariance_max_abs_delta": float(np.max(np.abs(delta))),
        "coefficient_covariance_frobenius_delta": float(np.linalg.norm(delta)),
        "orthogonality_max_abs_defect": float(np.max(np.abs(
            np.swapaxes(transforms, 1, 2) @ transforms - np.eye(w.shape[2])))),
        "unchanged_array_keys": [k for k in arrays if k not in ("W", "H2_I")],
        "history": history, "accepted_rotation_count": len(rotations),
        "elapsed_seconds": time.perf_counter() - start,
        "caveat": "Floating-point gauge candidate; full scorer and error/gap margins must be checked. No leaderboard claim.",
    }
    (args.out / "search.json").write_text(json.dumps(report, indent=2) + "\n")
    (args.out / "rotation_log.json").write_text(json.dumps(rotations) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
