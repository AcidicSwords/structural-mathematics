"""Bound normalization gains from reciprocal per-copy rescaling at fixed H1 and fixed gap."""
import argparse
import json
from pathlib import Path

import numpy as np


def bound(weights, offsets, target, projectors, metrics):
    groups, atoms, copies = weights.shape
    x = (weights.transpose(0, 2, 1) @ projectors.reshape(groups, atoms, -1)).reshape(groups * copies, -1)
    residual = x.T @ x - target
    baseline_squared = np.linalg.norm(residual)**2
    a = (x * (x @ residual)).sum(axis=1)
    b = (x @ x.T)**2
    native = offsets.ravel()
    d = native**2
    mass = np.abs(weights).sum(axis=1).ravel()
    trace = weights.sum(axis=1).ravel()
    sign = np.where(trace + native >= 0, 1., -1.)
    p = (mass + sign * trace)**2 / 4
    center, direction, normal = np.linalg.solve(b, np.column_stack((-a, p, d))).T
    radius_squared = .02**2 - baseline_squared - a @ center
    free = center - np.sqrt(radius_squared / (p @ direction)) * direction
    if free @ d >= 0:
        support = p @ free
    else:
        length = d @ normal
        projected = center - normal * ((d @ center) / length)
        tangent = direction - normal * ((d @ direction) / length)
        section = radius_squared - (d @ center)**2 / length
        support = p @ projected - np.sqrt(max(0., section) * max(0., p @ tangent))
    change = max(0., -float(support))
    baseline = metrics["lambda_eff"]
    return {"baseline_squared_h2_error": baseline_squared, "gap": metrics["E_gap"],
            "original_lambda_eff": baseline,
            "fixed_gap_lambda2_decrease_upper_bound": change,
            "fixed_gap_lambda_eff_decrease_upper_bound":
                baseline - np.sqrt(baseline**2 - 2 * metrics["E_gap"] * change)}


def report(data, source):
    from rank_bounds import inputs
    model, target, projectors = inputs(data, source)
    from dfthcsos.verify import evaluate_words
    with np.load(source, allow_pickle=False) as archive:
        metrics = evaluate_words(model, archive["angle_words"], archive["tree_edges"], 7)
    return bound(model.w, model.W, target, projectors, metrics)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--data", required=True, type=Path)
    p.add_argument("source", type=Path)
    a = p.parse_args()
    print(json.dumps(report(a.data.resolve(), a.source.resolve()), indent=2))
