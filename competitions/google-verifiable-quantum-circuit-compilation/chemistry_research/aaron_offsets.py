"""Refine the native identity shifts on a fixed dictionary at a guarded physical gap."""

import argparse
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import linear_sum_assignment


class OffsetGeometry:
    def __init__(self, model, words, edges):
        from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors

        n = model.num_orbitals
        orbitals = reconstruct_u_vectors(words / 64, edges)
        orbitals /= np.linalg.norm(orbitals, axis=1, keepdims=True)
        self.orbitals = orbitals[:n]
        self.row, self.col = np.tril_indices(n)
        self.scale = np.where(self.row == self.col, 1.0, np.sqrt(2.0))
        packed = orbitals[:, self.row] * orbitals[:, self.col] * self.scale
        self.one_body = packed[:n]
        groups, atoms, copies = model.w.shape
        factors = model.w.swapaxes(1, 2) @ packed[n:].reshape(groups, atoms, -1)
        self.factors = factors.reshape(groups * copies, -1)
        h0 = model.ref["h1_thc"] - model.ref["electrons"] * model.S / 2 + model.beta_1 * np.eye(n)
        self.h0 = h0[self.row, self.col] * self.scale
        self.gap_constant = model.energy_upper - model.ref["ecore"] + model.ref["electrons"] * model.beta_1
        self.tau = model.w.sum(axis=1).ravel()
        self.mass = np.abs(model.w).sum(axis=1).ravel()
        self.sign = np.where(self.tau > 0, -1., 1.)

    def evaluate(self, offset):
        pair_vector = self.h0 - offset @ self.factors
        n = len(self.one_body)
        h = np.empty((n, n))
        h[self.row, self.col] = pair_vector / self.scale
        h[self.col, self.row] = h[self.row, self.col]
        eigenvalues, axes = eigh(h, driver="evd", check_finite=False)
        _, assignment = linear_sum_assignment(-np.abs(self.orbitals @ axes))
        ordered = self.one_body[np.argsort(assignment)]
        projectors = ((axes[self.row] * axes[self.col]) * self.scale[:, None]).T
        residual = eigenvalues @ ordered - pair_vector
        error = residual @ residual
        d_error = 2 * (self.factors @ (residual - (ordered @ residual) @ projectors))
        positive = eigenvalues > 0
        gap = self.gap_constant - 2*eigenvalues[eigenvalues < 0].sum() + .5*(offset @ offset)
        d_gap = offset + 2*(self.factors @ projectors[eigenvalues < 0].sum(axis=0))
        norm = self.mass + np.abs(self.tau + offset)
        cost = np.sqrt(gap * (2 * (np.abs(eigenvalues).sum() + norm @ norm / 4) - gap))
        # This gradient is for 2*Lambda - gap in the noncancelling sign chamber.
        d_objective = -2*(self.factors @ projectors[positive].sum(axis=0)) + norm*self.sign - offset
        return cost, d_objective, gap, d_gap, error, d_error


def optimize(model, words, edges, steps):
    physics = OffsetGeometry(model, words, edges)
    offset = model.W.ravel().copy()
    required_gap, allowed_error = 3.914898025, .019999992
    sign = np.sign(physics.tau)

    def constraints(o):
        _, _, gap, d_gap, error, d_error = evaluate(o.tobytes())
        return np.array([gap - required_gap, 1000*(error - allowed_error**2)]), np.stack((d_gap, 1000*d_error))

    @lru_cache(maxsize=4)
    def evaluate(key):
        return physics.evaluate(np.frombuffer(key, dtype=offset.dtype))

    def right_inverse(jacobian, movement):
        return (movement[:, None] * jacobian.T) @ np.linalg.inv((jacobian*movement) @ jacobian.T)

    for iteration in range(steps):
        margin = np.abs(offset + physics.tau)
        movement = np.minimum(margin / (.15, .03, .003, .5)[iteration % 4], 1)**2
        movement[margin < 1e-6] = 0
        best_cost, gradient, *_ = evaluate(offset.tobytes())
        _, jacobian = constraints(offset)
        correction = right_inverse(jacobian, movement)
        step = -movement*gradient + correction @ (jacobian @ (movement*gradient))
        step /= max(np.max(np.abs(step)), 1e-15)
        best = offset
        for scale in (.03, .009, .003, .001, .0003, .00009, .00003, .000009, .000003, .0000009, 0):
            trial = offset + scale*step
            if np.max(sign*(trial + physics.tau)) > 1e-9:
                continue
            for _ in range(22):
                slack, jac = constraints(trial)
                if abs(slack[0]) < 3e-11 and abs(slack[1]) < 2e-11:
                    cost, _, gap, _, error, _ = evaluate(trial.tobytes())
                    if cost < best_cost and gap > 3.914898001 and error < .02**2:
                        best_cost, best = cost, trial
                    break
                move = right_inverse(jac, movement) @ slack
                if np.max(np.abs(move)) > .35:
                    break
                trial = trial - move
                if np.max(sign*(trial + physics.tau)) > 4e-8:
                    break
        offset = best
    cost, _, gap, _, error, _ = physics.evaluate(offset)
    print(f"lambda_eff {cost:.12g}, gap {gap:.12g}, one-body error {np.sqrt(error):.12g}")
    return (offset + physics.tau).reshape(model.W.shape)


if __name__ == "__main__":
    import sys

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", required=True, type=Path)
    parser.add_argument("--steps", type=int, default=45)
    parser.add_argument("source", type=Path, help="Fixed-weight seven-bit parameter file")
    parser.add_argument("output", type=Path, help="New shifted parameter file")
    args = parser.parse_args()
    if args.output.exists():
        raise FileExistsError(args.output)
    data = args.data.resolve()
    sys.path[:0] = [str(data / "kickmix"), str(data / "verifiers")]
    from dfthcsos.verify import load_inputs

    model = load_inputs(args.source)
    with np.load(args.source, allow_pickle=False) as archive:
        params = dict(archive)
    params["H2_I"] = optimize(model, params["angle_words"], params["tree_edges"], args.steps)
    with args.output.open("xb") as handle:
        np.savez_compressed(handle, **params)
