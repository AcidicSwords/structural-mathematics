"""Optimize FeMoCo square amplitudes using exact pair-space contractions."""

import argparse
from pathlib import Path

import numpy as np

from fit_weights import FixedGeometry
from rank_bounds import inputs


def weighted_tangent(gradient, weights, offset, mobility):
    result = np.zeros_like(gradient)
    for k, (g, w, v, m) in enumerate(zip(gradient, weights, offset, mobility, strict=True)):
        active = np.abs(v + w.sum(axis=0)) < 1e-5
        norm = m @ (v * v)
        inv = np.divide(1., norm, out=np.zeros_like(norm), where=norm > 1e-30)
        row_projection = (m * g) @ v
        correction = np.zeros_like(g)
        if active.any():
            cross = m[:, active] * v[active]
            schur = np.diag(m[:, active].sum(axis=0)) - cross.T @ (inv[:, None] * cross)
            target = (m * g).sum(axis=0)[active] - cross.T @ (row_projection * inv)
            multipliers = np.linalg.lstsq(schur, target, rcond=1e-12)[0]
            row_projection -= cross @ multipliers
            correction[:, active] = multipliers
        correction += (row_projection * inv)[:, None] * v
        result[k] = m * (g - correction)
    return result


def change_gram(kernel, delta):
    return (kernel @ delta[None] @ kernel.swapaxes(-1, -2)).sum(axis=1)


def slopes(a, b):
    direct = a @ b.swapaxes(-1, -2)
    return direct + direct.swapaxes(-1, -2)


def lambda_two(weights, offset):
    mass = np.abs(weights).sum(axis=1) + np.abs(offset + weights.sum(axis=1))
    return np.sum(mass * mass) / 4


def quartic_step(geom, w, iteration):
    error, initial_cost, error_gradient, cost_gradient = geom.evaluate(w)
    scales = (.001, .0002, .003, .00005, .01, .00001)
    cutoffs = (1e-6, 1e-7, 1e-5, 2e-8)
    movement = np.where(np.abs(w) > cutoffs[(iteration // len(scales)) % len(cutoffs)],
                        np.minimum(np.abs(w) / scales[iteration % len(scales)], 1)**2, 0.)
    price = weighted_tangent(cost_gradient, w, geom.offsets, movement)
    constraint = weighted_tangent(error_gradient, w, geom.offsets, movement)
    denominator = np.sum(error_gradient * constraint)
    if denominator < 1e-30:
        return w
    tangent = -price + constraint * (np.sum(error_gradient * price) / denominator)
    tangent /= max(np.max(np.abs(tangent)), 1e-25)
    normal = -constraint / max(np.max(np.abs(constraint)), 1e-24)
    directions = np.stack((slopes(w, tangent), slopes(w, normal),
                           tangent @ tangent.swapaxes(-1, -2), slopes(tangent, normal),
                           normal @ normal.swapaxes(-1, -2)))
    delta = w @ w.swapaxes(-1, -2) - geom.initial_gram
    projection = geom.initial_projection + change_gram(geom.kernel, delta)
    linear = 2 * np.einsum("rab,irab->i", projection, directions)
    quadratic = np.einsum("irab,jrab->ij", directions,
                          np.stack([change_gram(geom.kernel, g) for g in directions]))
    target = (.02 - 7e-10)**2
    best = w
    for x in np.geomspace(1e-8, .015, 77):
        y = 0.
        for _ in range(10):
            powers = np.array([x, y, x*x, x*y, y*y])
            residual = error + linear @ powers + powers @ quadratic @ powers - target
            slope = (linear + 2*quadratic @ powers) @ np.array([0, 1, 0, x, 2*y])
            if abs(residual) < 3e-17 or abs(slope) < 1e-16:
                break
            y -= residual / slope
        powers = np.array([x, y, x*x, x*y, y*y])
        candidate_error = error + linear @ powers + powers @ quadratic @ powers
        if not np.isfinite(candidate_error) or candidate_error > target + 2e-15 or abs(y) > .1:
            continue
        trial = w + x*tangent + y*normal
        cost = lambda_two(trial, geom.offsets)
        if cost < initial_cost:
            initial_cost, best = cost, trial
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("--steps", type=int, default=120)
    parser.add_argument("source", type=Path, help="Source seven-bit submission.npz")
    parser.add_argument("output", type=Path, help="New fixed-offset submission.npz")
    args = parser.parse_args()
    if args.output.exists():
        raise FileExistsError(args.output)
    model, target, projectors = inputs(args.data.resolve(), args.source.resolve())
    geometry = FixedGeometry(model, target, projectors)
    w = model.w.copy()
    for cutoff in (.001, .0001, .00001, .000001) * 2:
        w = geometry.step(w, cutoff)
    for iteration in range(args.steps):
        w = quartic_step(geometry, w, iteration)
    with np.load(args.source, allow_pickle=False) as archive:
        params = dict(archive)
    params["W"] = w
    params["H2_I"] = model.W + w.sum(axis=1)
    with args.output.open("xb") as handle:
        np.savez_compressed(handle, **params)
    error, cost, _, _ = geometry.evaluate(w)
    print(f"two-body error {np.sqrt(error):.12g}, lambda_2 {cost:.12g}")


if __name__ == "__main__":
    main()
