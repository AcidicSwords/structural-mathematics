"""Recover the physical pre-division D,N banks and verify the native Bézout identity on three challenges."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import numpy as np

from check_native_evaluator import covering_data, circuit_coefficients, pointwise
from check_native_physical_roots import CUT, SHOTS, kickmix_values, physical_data
from native_evaluator import OrganizerField

EARLY_CUT = 93_045_000
TRAIN = 960
# Common monic divisor of the 17 nonzero adjacent shift defects of the final
# native bilinear operator, in increasing organizer-field coefficient order.
P30 = np.asarray([0, 0, 1504, 0, 1094, 0, 3935, 0, 1398, 0, 2224, 0, 388, 0, 3951,
                  0, 1, 0, 2101, 0, 1267, 0, 2584, 0, 1, 0, 3818, 0, 1, 0, 1], dtype=np.uint16)


def ratio_factor(field, half):
    """Divide H of W=X^3 H^2 by the monic square root of P30/X^2."""
    divisor = field.power(P30[2::2], 2048)
    rest = np.asarray(half, dtype=np.uint16).copy()
    quotient = np.zeros(len(rest) - len(divisor) + 1, dtype=np.uint16)
    for i in range(len(quotient) - 1, -1, -1):
        quotient[i] = rest[i + len(divisor) - 1]
        rest[i:i + len(divisor)] ^= field.mul(quotient[i], divisor)
    if np.any(rest) or len(quotient) != 35:
        raise ValueError("The public amplitude scale does not have the expected degree-34 factor")
    return quotient


def low_inputs(field):
    rng = np.random.default_rng(9570226)
    weights = np.repeat(np.arange(24), 64)
    syndrome = np.zeros((SHOTS, 70), dtype=np.uint16)
    rows = np.arange(1, 71)[:, None]
    for i, weight in enumerate(weights):
        if weight:
            positions = rng.choice(4095, int(weight), replace=False)
            amplitudes = rng.integers(1, 4096, size=int(weight), dtype=np.uint16)
            syndrome[i] = np.bitwise_xor.reduce(
                field.exponents[(field.logs[amplitudes][None, :] + rows * positions[None, :]) % 4095], axis=1)
    return ((syndrome[:, :, None] >> np.arange(12)) & 1).reshape(SHOTS, 840).T.astype(bool)


def monic_product(field, points):
    roots = points.reshape(SHOTS, 35)
    coefficients = np.ones((SHOTS, 1), dtype=np.uint16)
    for x in roots.T:
        new = np.zeros((SHOTS, coefficients.shape[1] + 1), dtype=np.uint16)
        new[:, :-1] = field.mul(coefficients, x[:, None])
        new[:, 1:] ^= coefficients
        coefficients = new
    return coefficients


def physical_numerator(field, d, shots, points, amplitudes, factor):
    scale = field.mul(points, field.power(pointwise(field, factor[None, :], points), 2))
    amount = field.mul(amplitudes, scale)
    divided = np.ones((len(shots), 35), dtype=np.uint16)
    for degree in range(33, -1, -1):
        divided[:, degree] = d[shots, degree + 1] ^ field.mul(points, divided[:, degree + 1])
    result = np.zeros((len(d), 35), dtype=np.uint16)
    np.bitwise_xor.at(result, shots, field.mul(amount[:, None], divided))
    return result


def packed_rows(bits):
    return [int.from_bytes(row.tobytes(), "little") for row in np.packbits(bits, axis=1, bitorder="little")]


def fit_map(values, outputs):
    """Fit only the first 960 shots and verify all outputs on the held-out 576 shots."""
    rows = [(1 << len(values)) - 1] + packed_rows(values.T)
    train = (1 << TRAIN) - 1
    basis = {}
    for i, entire in enumerate(rows):
        value, image = entire & train, 1 << i
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value, image
                break
            reference, label = basis[pivot]
            value ^= reference
            image ^= label
    if len(basis) != 841:
        raise ValueError("The native full-weight witness must have dimension 840 plus the affine constant")
    width = outputs.shape[1]
    coefficients = np.zeros((901, width), dtype=np.uint16)
    output_bits = ((outputs[:, :, None] >> np.arange(12)) & 1).reshape(len(values), -1).T
    for k, target in enumerate(packed_rows(output_bits)):
        value, label = target & train, 0
        while value:
            reference, image = basis[value.bit_length() - 1]
            value ^= reference
            label ^= image
        reconstruction = 0
        while label:
            lowest = label & -label
            j = lowest.bit_length() - 1
            coefficients[j, k // 12] ^= 1 << (k % 12)
            reconstruction ^= rows[j]
            label ^= lowest
        if reconstruction != target:
            raise ValueError("Held-out full-weight coefficient failed its measured affine map")
    return coefficients


def bezout_remainder(field, d, v, n):
    product = np.zeros((len(d), 69), dtype=np.uint16)
    for j in range(18):
        product[:, 2*j:2*j + 35] ^= field.mul(d[:, 2*j+1, None], v)
    for j, coefficient in enumerate(P30):
        if coefficient:
            product[:, j:j + 35] ^= field.mul(coefficient, n)
    for j in range(68, 34, -1):
        product[:, j - 35:j] ^= field.mul(product[:, j, None], d[:, :35])
    return product[:, :35]


def read_cut(parent, captures, key, inputs, cut):
    if captures:
        raw = np.fromfile(captures[key], dtype=np.uint8).reshape(900, SHOTS // 8)
        return np.unpackbits(raw, axis=1, bitorder="little").T.astype(bool)
    return kickmix_values(parent, inputs, cut=cut).T


def audit(locator, evaluator, scale, out, parent=None, captures=None):
    field = OrganizerField()
    factor = ratio_factor(field, scale["H_coefficients"])
    inputs, shots, positions, amps = covering_data(field)
    points = field.exponents[positions]
    c_early = read_cut(parent, captures, "covering_early", inputs, EARLY_CUT)
    c_late = read_cut(parent, captures, "covering_late", inputs, CUT)
    d = monic_product(field, points)
    n = physical_numerator(field, d, shots, points, amps, factor)
    joint = fit_map(c_early, np.column_stack((d[:, :35], n)))
    data = dict(wire_coefficients=joint[1:], offset=joint[0], C34=factor, P30=P30,
                native_cut_after_line=np.uint32(EARLY_CUT))
    source_support = joint[1:] != 0
    d_active, n_active = source_support[:, :35].any(axis=1), source_support[:, 35:].any(axis=1)
    if (d_active.sum(), n_active.sum(), (d_active & n_active).sum()) != (420, 420, 0):
        raise ValueError("The source does not expose two disjoint complete 35-word banks")
    report = {}
    def check(label, early, late, expected_n=None):
        projected = circuit_coefficients(dict(host_wire_coefficients=joint[1:], host_zero_input_coefficients=joint[0]), early)
        d = circuit_coefficients(locator, late)
        v = circuit_coefficients(evaluator, late)
        if not np.array_equal(projected[:, :35], d[:, :35]):
            raise ValueError(f"Locator mismatch on {label} trajectories")
        if np.any(bezout_remainder(field, d, v, projected[:, 35:])):
            raise ValueError(f"Native Bézout relation failed on {label} trajectories")
        if expected_n is not None and not np.array_equal(projected[:, 35:], expected_n):
            raise ValueError(f"Organizer residue numerator mismatch on {label} trajectories")
        inactive = ~(d_active | n_active)
        report[label] = dict(shots=len(early), locator_words_compared=35*len(early),
                             bezout_remainder_words_checked=35*len(early),
                             independent_physical_numerator_checked=expected_n is not None,
                             other_nonzero_wires=np.flatnonzero(early.any(axis=0) & inactive).tolist(),
                             early_state_sha256=hashlib.sha256(np.packbits(early.T, axis=1, bitorder="little").tobytes()).hexdigest())
    check("covering_weight_35", c_early, c_late, n)
    inputs, errors = physical_data(return_amplitudes=True)
    s_early = read_cut(parent, captures, "sampled_early", inputs, EARLY_CUT)
    s_late = read_cut(parent, captures, "sampled_late", inputs, CUT)
    positions, shot = np.nonzero(errors)
    d = circuit_coefficients(locator, s_late)
    n = physical_numerator(field, d, shot, field.exponents[positions], errors[positions, shot], factor)
    check("organizer_weight_distribution", s_early, s_late, n)
    inputs = low_inputs(field)
    check("weights_0_through_23", read_cut(parent, captures, "low_early", inputs, EARLY_CUT),
          read_cut(parent, captures, "low_late", inputs, CUT))
    np.savez_compressed(out, **data)
    return dict(native_cut_after_line=EARLY_CUT, evaluator_cut_after_line=CUT, fitted_seed=20261203,
                fit_shots=TRAIN, heldout_full_weight_shots=SHOTS-TRAIN, disjoint_bank_wire_counts=[420, 420],
                public_weight_identity="W/P30 = X C34(X)^2", bezout_identity="D' V = P30 N mod D",
                P30=P30.tolist(), C34=factor.tolist(), trajectory_groups=report, total_trajectories=3*SHOTS,
                native_locator_mismatches=0, native_bezout_mismatches=0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("locator", "evaluator", "amplitude_receipt", "output"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--parent-kmx", type=Path)
    parser.add_argument("--capture-manifest", type=Path, help="JSON paths for six packed 900-wire cuts")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    if not (args.parent_kmx or args.capture_manifest):
        parser.error("provide the canonical public parent KMX or a capture manifest")
    captures = None
    if args.capture_manifest:
        captures = {k: args.capture_manifest.parent / v for k, v in json.loads(args.capture_manifest.read_text()).items()}
    with np.load(args.locator, allow_pickle=False) as locator, np.load(args.evaluator, allow_pickle=False) as evaluator:
        receipt = audit(locator, evaluator, json.loads(args.amplitude_receipt.read_text()), args.output, args.parent_kmx, captures)
    result = json.dumps(receipt, indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(result, encoding="utf-8", newline="\n")
    print(result, end="")
