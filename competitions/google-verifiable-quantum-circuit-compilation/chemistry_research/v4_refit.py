"""Rebuild or recompute the measured fixed-H1 tangent step on Loose Goose's V4 FeMoCo weights."""
import argparse
import hashlib
from pathlib import Path

import numpy as np

SOURCE = "0f0459976ff70d1080c3c2a7b22e565f599b8f9ebf698b2398776f44a71991ef"
CUTS = (.001, .0001, .00001, .000001, .001, .0001, .00001)


def search(params, model, target, projectors):
    from fit_weights import FixedGeometry

    geometry = FixedGeometry(model, target, projectors)
    fitted = model.w
    for cutoff in CUTS:
        fitted = geometry.step(fitted, cutoff)
    params["W"] = model.w + .98 * (fitted - model.w)
    params["H2_I"] = model.W + params["W"].sum(axis=1)


def materialize(params, update):
    # Transposing byte planes before compression keeps this lossless patch below 200 kB.
    for name in ("W", "H2_I"):
        original = params[name]
        if original.dtype.str != "<f8":
            raise ValueError("Expected little-endian IEEE binary64 parameters.")
        patch = update[name]
        if patch.shape != (8, original.size) or patch.dtype != np.uint8:
            raise ValueError(f"Invalid byte planes for {name}.")
        changed = original.view(np.uint8).reshape(-1, 8) ^ patch.T
        params[name] = np.ascontiguousarray(changed).view("<f8").reshape(original.shape)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source", type=Path, help="Pinned V4 submission.npz")
    ap.add_argument("output", type=Path, help="New submission.npz alongside the V4 angle loaders")
    ap.add_argument("--refit", metavar="ORGANIZER_DATA", type=Path, help="Recompute the optimization")
    args = ap.parse_args()
    if hashlib.sha256(args.source.read_bytes()).hexdigest() != SOURCE:
        raise ValueError("Expected the pinned Loose Goose V4 factorization.")
    with np.load(args.source, allow_pickle=False) as archive:
        parameters = dict(archive)
    if args.refit:
        from rank_bounds import inputs

        model, target, projectors = inputs(args.refit.resolve(), args.source.resolve())
        search(parameters, model, target, projectors)
    else:
        with np.load(Path(__file__).with_name("v4_refit.npz"), allow_pickle=False) as masks:
            materialize(parameters, masks)
    with args.output.open("xb") as stream:
        np.savez_compressed(stream, **parameters)
