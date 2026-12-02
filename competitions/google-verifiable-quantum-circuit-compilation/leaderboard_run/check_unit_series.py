"""Replay the 17-word in-place multiplier and its inverse with the organizer's Kickmix."""

import argparse
import hashlib
import json
from pathlib import Path

import kickmix as km
import numpy as np


def multiply(x, y):
    """Independent vectorized carryless multiplication modulo X¹²+X⁶+X⁴+X+1."""
    a = x.copy()
    b = y.copy()
    value = np.zeros_like(a)
    for _ in range(12):
        value ^= np.where(b & 1, a, np.uint16(0))
        b >>= 1
        a <<= 1
        a ^= np.where(a & 4096, np.uint16(4179), np.uint16(0))
    return value


def bits(words):
    return ((words.T[:, None, :] >> np.arange(12, dtype=np.uint16)[None, :, None]) & 1
            ).astype(bool).reshape(-1, words.shape[0])


def inputs(length, dense):
    n_u = 12 * (length - 1)
    n_x = 12 * length
    rows = n_u * n_x + n_x + n_u + 1 + dense
    u = np.zeros((rows, length - 1), dtype=np.uint16)
    x = np.zeros((rows, length), dtype=np.uint16)
    pair = np.arange(n_u * n_x)
    ub, xb = pair // n_x, pair % n_x
    u[pair, ub // 12] = 1 << (ub % 12)
    x[pair, xb // 12] = 1 << (xb % 12)
    ind = np.arange(n_x)
    x[len(pair) + ind, ind // 12] = 1 << (ind % 12)
    ind = np.arange(n_u)
    u[len(pair) + n_x + ind, ind // 12] = 1 << (ind % 12)
    rng = np.random.default_rng(364105)
    u[-dense:] = rng.integers(0, 4096, (dense, length - 1), dtype=np.uint16)
    x[-dense:] = rng.integers(0, 4096, (dense, length), dtype=np.uint16)
    return u, x


def compare(sim, reg, expected, label):
    if not np.array_equal(sim.read_across_shots(reg), bits(expected)):
        raise RuntimeError(f"Incorrect {label}")


def check(forward, inverse, length=17, dense=512):
    paths = [forward, inverse]
    circuits = [km.Circuit.from_file(p) for p in paths]
    u, x = inputs(length, dense)
    y = x.copy()
    for i in range(length):
        for k in range(1, i + 1):
            y[:, i] ^= multiply(u[:, k - 1], x[:, i - k])
    sim = km.Simulator(batch_size=len(x), seed=364105, counting_operations=True)
    operands = 12 * (2 * length - 1)
    max_width = max(c.num_qubits for c in circuits)
    first = circuits[0].register_data
    sim.write_across_shots(first["unit_tail"], bits(u))
    sim.write_across_shots(first["data"], bits(x))
    costs = []
    for c, expected in zip(circuits, (y, x), strict=True):
        if c.num_qubits < operands:
            raise ValueError("Missing operand wires")
        before = sim.operation_statistics().num_toffoli_like
        sim.do(c)
        compare(sim, c.register_data["unit_tail"], u, "unit coefficients")
        compare(sim, c.register_data["data"], expected, "data")
        if np.any(sim.read_phase_flipped_across_shots()):
            raise RuntimeError("Unexpected phase")
        if max_width > operands:
            scratch = km.array([km.q(i) for i in range(operands, max_width)])
            if np.any(sim.read_across_shots(scratch)):
                raise RuntimeError("Temporary register did not return to zero")
        incurred = sim.operation_statistics().num_toffoli_like - before
        if incurred != c.operation_statistics().num_toffoli_like * len(x):
            raise ArithmeticError("Static and native executed costs disagree")
        costs.append(incurred // len(x))
    return {
        "organizer_kickmix_sha256": hashlib.sha256(Path(km.__file__).read_bytes()).hexdigest(),
        "degree_of_truncation": length, "qubits": max_width, "additional_qubits": max_width - operands,
        "binary_coefficient_basis_pairs": (12 * (length-1)) * (12 * length),
        "extra_zero_and_single_input_cases": 12 * (2 * length - 1) + 1,
        "dense_input_pairs": dense, "native_trajectories_per_direction": len(x),
        "charged_gates_per_direction": costs, "phase_and_value_mismatches": 0,
        "instruction_counts": [len(c) for c in circuits],
        "native_input_kmx_sha256": [hashlib.sha256(p.read_bytes()).hexdigest() for p in paths],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("forward", type=Path)
    parser.add_argument("inverse", type=Path)
    parser.add_argument("--length", type=int, default=17)
    args = parser.parse_args()
    print(json.dumps(check(args.forward, args.inverse, args.length), indent=2))
