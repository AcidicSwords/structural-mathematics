"""Train jointly on integer orbital angles and physical square factors with a smooth lattice continuation."""
import argparse
import json
from pathlib import Path

import numpy as np


def prepare(args):
    from rank_bounds import inputs

    model, target, _ = inputs(args.data.resolve(), args.source)
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors

    with np.load(args.source, allow_pickle=False) as source:
        n = model.num_orbitals
        edges = source["tree_edges"]
        initial = source["angle_words"][n:] / 2.0
        if args.geometry:
            vectors = reconstruct_u_vectors(2 * initial / 64, edges)
            with np.load(args.geometry, allow_pickle=False) as geometry:
                edges = geometry["tree_edges"]
            for i in reversed(range(len(edges))):
                left, right = edges[i]
                initial[:, i] = np.arctan2(vectors[:, right], vectors[:, left]) * 32 / np.pi
                vectors[:, left] = np.hypot(vectors[:, left], vectors[:, right])
    with args.destination.open("xb") as stream:
        np.savez(stream, target=target, weights=model.w, angles=initial, tree_edges=edges)


def tree_paths(edges, n):
    leaves = [[] for _ in range(n)]
    prefixes = []
    for i, (left, right) in enumerate(edges):
        path = leaves[left]
        prefixes.append(path)
        leaves[left] = [*path, (i, False)]
        leaves[right] = [*path, (i, True)]
    return leaves, prefixes


def train(args):
    import torch

    torch.set_num_threads(2)
    torch.backends.cuda.matmul.allow_tf32 = False
    def tensor(array, dtype=torch.float32):
        return torch.as_tensor(array, dtype=dtype, device=args.device)

    def path_table(paths):
        size = max(map(len, paths))
        indices = np.zeros((len(paths), size), dtype=int)
        sines = np.zeros_like(indices, dtype=bool)
        selected = np.zeros_like(indices, dtype=bool)
        for row, path in enumerate(paths):
            for j, (edge, right) in enumerate(path):
                indices[row, j] = edge
                sines[row, j] = right
                selected[row, j] = True
        return tensor(indices, torch.long), tensor(sines, torch.bool), tensor(selected, torch.bool)

    def amplitudes(angles, table):
        indices, sines, selected = table
        phases = angles[:, indices] * (np.pi / 32)
        values = torch.where(sines, torch.sin(phases), torch.cos(phases))
        return torch.where(selected, values, 1.0).prod(dim=2)

    with np.load(args.bundle, allow_pickle=False) as data:
        groups, bases, copies = data["weights"].shape
        edges = data["tree_edges"]
        n = len(edges) + 1
        leaf_paths, prefixes = tree_paths(edges, n)
        leaf_table = path_table(leaf_paths)
        prefix_table = path_table(prefixes)
        row, col = np.tril_indices(n)
        pack_scale = tensor(np.where(row == col, 1.0, np.sqrt(2)))
        row, col = tensor(row, torch.long), tensor(col, torch.long)
        target = tensor(data["target"])
        rng = np.random.default_rng(args.seed)
        initial = data["angles"]
        angles = torch.nn.Parameter(tensor(initial + rng.uniform(-0.08, 0.08, size=initial.shape)))
        weights = torch.nn.Parameter(tensor(data["weights"]))
    optimizer = torch.optim.Adam([{"params": [angles], "lr": args.angle_rate},
                                  {"params": [weights], "lr": args.weight_rate}], betas=(0.85, 0.96))

    def physical_loss(words):
        vectors = amplitudes(words, leaf_table)
        projectors = (vectors[:, row] * vectors[:, col] * pack_scale).view(groups, bases, -1)
        factors = (weights.transpose(1, 2) @ projectors).reshape(groups * copies, -1)
        return (factors.T @ factors - target).square().sum(), projectors

    def sensitivity():
        branch = amplitudes(angles, prefix_table)
        _, projectors = physical_loss(angles)
        coupled = (weights @ weights.transpose(1, 2)) @ projectors
        mass = coupled.square().sum(dim=2).reshape(-1, 1)
        return branch.square() * mass * (4 * (np.pi / 32)**2)

    history = []
    best = np.inf
    with torch.no_grad():
        importance = sensitivity()
    for step in range(args.steps + 1):
        fraction = step / args.steps
        anneal = np.clip((fraction - 0.12) / 0.74, 0, 1)
        strength = args.penalty * (0.004 + 1.8 * anneal**2)
        sharpness = max(0, (fraction - 0.08) / 0.85) * 6
        smooth = angles
        if sharpness > 0:
            lower = torch.floor(angles.detach())
            smooth = lower + 0.5 + 0.5 * torch.tanh(sharpness * (angles - lower - 0.5)) / np.tanh(sharpness / 2)
        distance, _ = physical_loss(smooth)
        loss = distance + strength * (importance * torch.sin(np.pi * angles).square()).sum()
        if step % 20 == 0 or step == args.steps:
            with torch.no_grad():
                snapped = angles.round()
                hard = float(physical_loss(snapped)[0].sqrt())
                if hard < best:
                    best = hard
                    best_angles = (snapped.cpu().numpy().astype(np.int64) % 64).copy()
                    best_weights = weights.detach().cpu().numpy().copy()
                if step % 100 == 0 or step == args.steps:
                    history.append({"step": step, "hard": hard, "best": best})
        if step == args.steps:
            break
        optimizer.zero_grad(set_to_none=True)
        loss.backward()
        optimizer.step()
        if step > 0 and step % 100 == 0:
            with torch.no_grad():
                importance = sensitivity()
    with args.destination.open("xb") as stream:
        np.savez_compressed(stream, angles=best_angles, W=best_weights, tree_edges=edges)
    print(json.dumps({"history": history, "seed": args.seed, "device": args.device,
                      "steps": args.steps, "penalty": args.penalty, "angle_rate": args.angle_rate,
                      "weight_rate": args.weight_rate}, indent=2))


def check(args):
    from rank_bounds import inputs
    from tree_geometry import refit_error

    model, target, _ = inputs(args.data.resolve(), args.source)
    from dfthcsos.scoreinfra.dfthc_math import reconstruct_u_vectors

    with np.load(args.state, allow_pickle=False) as state:
        weights = state["W"].astype(np.float64)
        vectors = reconstruct_u_vectors(state["angles"] / 32, state["tree_edges"])
    n = model.num_orbitals
    row, col = np.tril_indices(n)
    scale = np.where(row == col, 1.0, np.sqrt(2))
    groups, bases, copies = weights.shape
    blocks = (vectors[:, row] * vectors[:, col] * scale).reshape(groups, bases, -1)
    factors = (weights.swapaxes(1, 2) @ blocks).reshape(groups * copies, -1)
    measured = np.linalg.norm(factors.T @ factors - target)
    floor, refitted = refit_error(blocks, target, weights, args.sweeps)
    print(json.dumps({"weight_shape": list(weights.shape), "two_body_error": float(measured),
                      "fixed_dictionary_span_floor": floor, "refit_sweeps": args.sweeps,
                      "refit_two_body_error": refitted}, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True)
    prepare_cli = commands.add_parser("prepare", help="Export the fixed FCIDUMP target using the organizer runtime")
    prepare_cli.add_argument("--data", type=Path, required=True)
    prepare_cli.add_argument("--geometry", type=Path, help="Use the tree_edges in a tree_geometry.py result")
    prepare_cli.add_argument("source", type=Path)
    prepare_cli.add_argument("destination", type=Path)
    prepare_cli.set_defaults(run=prepare)
    fit_cli = commands.add_parser("fit", help="Train on the exported target using PyTorch")
    fit_cli.add_argument("bundle", type=Path)
    fit_cli.add_argument("destination", type=Path)
    fit_cli.add_argument("--steps", type=int, default=10_000)
    fit_cli.add_argument("--device", default="cuda")
    fit_cli.add_argument("--seed", type=int, default=2609)
    fit_cli.add_argument("--angle-rate", type=float, default=0.03)
    fit_cli.add_argument("--weight-rate", type=float, default=0.00012)
    fit_cli.add_argument("--penalty", type=float, default=0.4)
    fit_cli.set_defaults(run=train)
    check_cli = commands.add_parser("check", help="Decode an integer state and remeasure its H2 error in float64")
    check_cli.add_argument("--data", type=Path, required=True)
    check_cli.add_argument("source", type=Path)
    check_cli.add_argument("state", type=Path)
    check_cli.add_argument("--sweeps", type=int, default=180)
    check_cli.set_defaults(run=check)
    args = parser.parse_args()
    if hasattr(args, "destination") and args.destination.exists():
        parser.error(f"Output already exists: {args.destination}")
    if hasattr(args, "steps") and args.steps < 1:
        parser.error("--steps must be positive")
    args.run(args)


if __name__ == "__main__":
    main()
