"""Search the measured fixed-H1 tangent directions of the public FeMoCo weights."""
import argparse
from pathlib import Path

import numpy as np

from rank_bounds import inputs


def projected_direction(gradient, weights, offsets, movement):
    """Apply the weighted projection onto fixed W*offset and small identity entries."""
    answer = np.zeros_like(gradient)
    for group, (local, current, offset, mobility) in enumerate(
            zip(gradient, weights, offsets, movement, strict=True)):
        rows, cols = np.nonzero(mobility)
        if not len(rows):
            continue
        identity_entries = np.flatnonzero(np.abs(offset + current.sum(axis=0)) < 1e-5)
        nrow = len(current)
        constraints = np.zeros((nrow + len(identity_entries), len(rows)))
        constraints[rows, np.arange(len(rows))] = offset[cols]
        constraints[nrow:] = cols[None, :] == identity_entries[:, None]
        scale = mobility[rows, cols]
        weighted = constraints * scale
        multipliers = np.linalg.lstsq(weighted @ constraints.T,
                                      weighted @ local[rows, cols], rcond=1e-12)[0]
        answer[group, rows, cols] = scale * (local[rows, cols] - constraints.T @ multipliers)
    return answer


class FixedGeometry:
    """Evaluate an update by contractions in the symmetric orbital-pair basis."""

    def __init__(self, model, target, projectors):
        rank, bases, copies = model.w.shape
        self.offsets = model.W
        packed = projectors.reshape(rank, bases, -1)
        overlaps = projectors @ projectors.T
        self.kernel = overlaps.reshape(rank, bases, rank, bases).transpose(0, 2, 1, 3)
        physical = (model.w.swapaxes(1, 2) @ packed).reshape(rank * copies, -1)
        discrepancy = physical.T @ physical - target
        self.initial_error_squared = np.linalg.norm(discrepancy) ** 2
        self.initial_gram = model.w @ model.w.swapaxes(1, 2)
        self.initial_projection = packed @ discrepancy @ packed.swapaxes(1, 2)

    def evaluate(self, w):
        change = w @ w.swapaxes(1, 2) - self.initial_gram
        projected = (self.kernel @ change[None, :] @ self.kernel.swapaxes(-1, -2)).sum(axis=1)
        error_squared = self.initial_error_squared + ((2 * self.initial_projection + projected) * change).sum()
        identity = self.offsets + w.sum(axis=1)
        column_norm = np.abs(w).sum(axis=1) + np.abs(identity)
        lambda_two = (column_norm ** 2).sum() / 4
        residual_gradient = 4 * (self.initial_projection + projected) @ w
        cost_gradient = column_norm[:, None, :] / 2 * (np.sign(w) + np.sign(identity)[:, None, :])
        return error_squared, lambda_two, residual_gradient, cost_gradient

    def step(self, w, cutoff):
        _, best_cost, residual, cost = self.evaluate(w)
        movement = np.where(np.abs(w) > cutoff, np.minimum(np.abs(w) / .01, 1) ** 2, 0)
        cost_tangent = projected_direction(cost, w, self.offsets, movement)
        error_tangent = projected_direction(residual, w, self.offsets, movement)
        denominator = (error_tangent * residual).sum()
        if denominator <= 0:
            return w
        direction = -cost_tangent + error_tangent * ((cost_tangent * residual).sum() / denominator)
        direction /= max(np.max(np.abs(direction)), 1e-20)
        normal = -error_tangent / denominator
        best = w
        for step in np.geomspace(1e-10, .02, 70):
            trial = w + step * direction
            distance = 0.0
            for _ in range(8):
                error, _, derivative, _ = self.evaluate(trial + distance * normal)
                excess = error - (.02 - 1e-10) ** 2
                slope = (derivative * normal).sum()
                if abs(excess) < 1e-14 or abs(slope) < 1e-10:
                    break
                distance -= excess / slope
            candidate = trial + distance * normal
            error, cost, _, _ = self.evaluate(candidate)
            if error < .02 ** 2 and cost < best_cost:
                best, best_cost = candidate, cost
        return best


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("submission", type=Path, help="Published dfthcsos/submission.npz")
    parser.add_argument("output", type=Path, help="New NPZ with W and H2_I")
    args = parser.parse_args()
    model, target, projectors = inputs(args.data.resolve(), args.submission.resolve())
    geometry = FixedGeometry(model, target, projectors)
    weights = model.w
    for cutoff in (.001, .0001, .00001):
        weights = geometry.step(weights, cutoff)
    with args.output.open("xb") as stream:
        np.savez_compressed(stream, W=weights, H2_I=model.W + weights.sum(axis=1))
