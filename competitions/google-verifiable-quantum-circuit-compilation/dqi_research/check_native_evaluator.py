"""Calibrate the native amplitude scale and independently verify every organizer-field position."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import numpy as np

from check_native_physical_roots import SHOTS, kickmix_values, physical_data
from native_evaluator import OrganizerField
from native_locator import interpolate


def covering_data(field):
    rng = np.random.default_rng(20261203)
    permutations = [rng.permutation(4095).reshape(117, 35) for _ in range((SHOTS + 116) // 117)]
    positions = np.vstack(permutations)[:SHOTS].astype(np.uint16)
    amplitudes = rng.integers(1, 4096, size=positions.shape, dtype=np.uint16)
    syndrome = np.zeros((SHOTS, 70), dtype=np.uint16)
    exponents = positions.astype(np.int32)
    for k in range(70):
        values = field.exponents[(field.logs[amplitudes] + (k + 1) * exponents) % 4095]
        syndrome[:, k] = np.bitwise_xor.reduce(values, axis=1)
    inputs = ((syndrome[:, :, None] >> np.arange(12)) & 1).reshape(SHOTS, 840).T.astype(bool)
    shots = np.repeat(np.arange(SHOTS), 35)
    return inputs, shots, positions.ravel(), amplitudes.ravel()


def state(parent, captured, inputs):
    if captured:
        packed = np.frombuffer(captured.read_bytes(), dtype=np.uint8).reshape(900, SHOTS // 8)
        return np.unpackbits(packed, axis=1, bitorder="little").T.astype(bool)
    return kickmix_values(parent, inputs).T


def circuit_coefficients(binding, values):
    linear = binding["host_wire_coefficients"]
    offset = binding["host_zero_input_coefficients"]
    result = np.broadcast_to(offset, (len(values), len(offset))).copy()
    for wire, shift in enumerate(linear):
        if shift.any():
            result[values[:, wire], :len(shift)] ^= shift
    return result


def pointwise(field, rows, points):
    result = np.zeros(len(points), dtype=np.uint16)
    for column in rows.T[::-1]:
        result = field.mul(result, points) ^ column
    return result


def source_values(field, values, locator, evaluator, shots, positions):
    points = field.exponents[positions]
    d = circuit_coefficients(locator, values)
    v = circuit_coefficients(evaluator, values)
    at_roots = pointwise(field, d[shots], points)
    if np.any(at_roots):
        raise ValueError("Native monic locator missed a physically occupied site")
    return points, pointwise(field, v[shots], points)


def audit(locator_path, evaluator_path, parent, sampled_cut, covering_cut):
    field = OrganizerField()
    with np.load(locator_path, allow_pickle=False) as locator, np.load(evaluator_path, allow_pickle=False) as evaluator:
        inputs, errors = physical_data(return_amplitudes=True)
        positions, shots = np.nonzero(errors)
        amplitudes = errors[positions, shots]
        active = np.isin(positions, locator["host_positions"])
        shots, positions, amplitudes = shots[active], positions[active], amplitudes[active]
        sample_state = state(parent, sampled_cut, inputs)
        points, v = source_values(field, sample_state, locator, evaluator, shots, positions)
        ratios = field.div(v, amplitudes)
        unique, first = np.unique(positions, return_index=True)
        # 160 sites determine a candidate. The remaining sites and all independent
        # full-weight inputs test both the degree and the pointwise scale.
        fit = interpolate(field, points[first], ratios[first][None, :], 160)[0]
        scale = np.trim_zeros(fit, "b")
        if len(scale) != 100 or np.any(scale[:3]) or np.any(scale[4::2]):
            raise ValueError("Unexpected public amplitude-weight polynomial")
        square_root = field.power(scale[3::2], 2048)
        if square_root[0] != 1:
            raise ValueError("Unexpected normalized public square root")
        weights = pointwise(field, scale[None, :], points)
        if not np.array_equal(field.mul(amplitudes, weights), v):
            raise ValueError("Source calibration failed at a sampled occupied site")
        full = np.arange(4096, dtype=np.uint16)
        zeros = np.flatnonzero(pointwise(field, scale[None, :], full) == 0).tolist()
        if zeros != [0]:
            raise ValueError("The physical scale must be invertible at every nonzero field point")

        inputs, second_shots, second_positions, second_amplitudes = covering_data(field)
        covering_state = state(parent, covering_cut, inputs)
        points, v = source_values(field, covering_state, locator, evaluator, second_shots, second_positions)
        weights = pointwise(field, scale[None, :], points)
        if not np.array_equal(field.mul(second_amplitudes, weights), v):
            raise ValueError("The fitted amplitude polynomial failed the independent covering inputs")
        coverage = np.bincount(second_positions, minlength=4095)
        previously_missing = sorted(set(locator["host_positions"].tolist()) - set(unique.tolist()))
        missing_weights = [int(pointwise(field, scale[None, :], field.exponents[[i]])[0]) for i in previously_missing]
    def digest(array):
        return hashlib.sha256(np.packbits(array.T, axis=1, bitorder="little").tobytes()).hexdigest()
    return dict(sampled_seed=67341260, sampled_shots=SHOTS, sampled_scanned_events=len(shots),
                sampled_distinct_scanned_positions=len(unique), sampled_state_sha256=digest(sample_state),
                number_of_positions_used_for_calibration=160, amplitude_scale_degree=len(scale) - 1,
                scale_formula="W(X) = X^3 H(X)^2 in the organizer field, coefficients of H in increasing degree",
                H_coefficients=square_root.tolist(), scale_zeros=zeros,
                covering_seed=20261203, covering_shots=SHOTS, covering_weight=35,
                covering_checked_root_values=len(second_shots), covering_checked_amplitudes=len(second_shots),
                covered_physical_positions=int(np.count_nonzero(coverage)),
                minimum_events_per_position=int(coverage.min()), covering_state_sha256=digest(covering_state),
                previously_unhit_organizer_positions=previously_missing,
                weights_at_previously_unhit_positions=missing_weights, locator_mismatches=0, amplitude_mismatches=0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("locator_binding", type=Path)
    parser.add_argument("evaluator_binding", type=Path)
    parser.add_argument("--parent-kmx", type=Path)
    parser.add_argument("--sampled-cut", type=Path)
    parser.add_argument("--covering-cut", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    if not args.parent_kmx and not (args.sampled_cut and args.covering_cut):
        parser.error("provide the canonical parent KMX or both 900-wire packed captures")
    result = json.dumps(audit(args.locator_binding, args.evaluator_binding, args.parent_kmx,
                              args.sampled_cut, args.covering_cut), indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(result, encoding="utf-8", newline="\n")
    print(result, end="")
