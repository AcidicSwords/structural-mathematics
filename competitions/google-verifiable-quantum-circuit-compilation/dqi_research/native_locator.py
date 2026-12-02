"""Recover and verify the 900-qubit donor's monic locator from the serialized root-phase covectors."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import numpy as np

from native_field_action import apply_rows, matrix_rows, recover_field
from native_physical_field import transport

WIRE_COUNT = 900
DEGREE = 35
FORMS_SHA256 = "2f5dbb015024cb8a54c2e5678c40d6276ccadeee64efc0fd2ca8786abc9d3eb8"


class NativeField:
    def __init__(self, primitive):
        rows = matrix_rows(primitive)
        powers = []
        value = 1
        for _ in range(4095):
            powers.append(value)
            value = apply_rows(rows, value)
        if value != 1 or len(set(powers)) != 4095:
            raise ValueError("A native field generator must cycle through all nonzero words")
        self.exponents = np.asarray(powers, dtype=np.uint16)
        self.logs = np.zeros(4096, dtype=np.int32)
        self.logs[self.exponents] = np.arange(4095, dtype=np.int32)

    def mul(self, left, right):
        nonzero = (np.asarray(left) != 0) & (np.asarray(right) != 0)
        return np.where(nonzero, self.exponents[(self.logs[left] + self.logs[right]) % 4095], 0).astype(np.uint16)

    def div(self, left, right):
        if np.any(np.asarray(right) == 0):
            raise ZeroDivisionError("Zero native-field denominator")
        return np.where(np.asarray(left) != 0, self.exponents[(self.logs[left] - self.logs[right]) % 4095],
                        0).astype(np.uint16)

    def power(self, values, exponent):
        return np.where(np.asarray(values) != 0, self.exponents[(self.logs[values] * exponent) % 4095],
                        int(exponent == 0)).astype(np.uint16)


def pivot_rows(field, matrix, width):
    """Gauss-Jordan elimination on the left width columns, carrying all augmented columns with them."""
    for j in range(width):
        choices = np.flatnonzero(matrix[j:, j])
        if not choices.size:
            raise ValueError(f"Rank failure at field coefficient {j}")
        src = j + int(choices[0])
        matrix[[j, src]] = matrix[[src, j]]
        matrix[j] = field.div(matrix[j], matrix[j, j])
        column = matrix[:, j].copy()
        column[j] = 0
        matrix ^= field.mul(column[:, None], matrix[j])


def interpolate(field, positions, values, count):
    """Return one coefficient row per supplied evaluation row."""
    source = positions[:count]
    matrix = np.column_stack([field.power(source, j) for j in range(count)] + [row[:count] for row in values])
    pivot_rows(field, matrix, count)
    return matrix[:, count:].T.copy()


def evaluate(field, positions, coefficients):
    value = np.zeros((len(coefficients), len(positions)), dtype=np.uint16)
    for column in coefficients.T[::-1]:
        value = field.mul(value, positions[None, :]) ^ column[:, None]
    return value


def read_forms(source):
    data = json.loads(source.read_bytes())
    if len(data["cells"]) != 4026 or data["agreement"][:12] != [4026] * 12:
        raise ValueError("Unexpected locator register or guard dependence")
    native = [[int(w, 16) for w in cell[:12]] for cell in data["forms"]]
    packed = b"".join(v.to_bytes(113, "little") for cell in native for v in cell)
    bits = np.unpackbits(np.frombuffer(packed, dtype=np.uint8).reshape(4026, 12, 113), axis=2, bitorder="little")
    values = np.zeros((901, 4026), dtype=np.uint16)
    for j in range(12):
        values ^= bits[:, j, :901].T.astype(np.uint16) << j
    linear = [[w & ((1 << WIRE_COUNT) - 1) for w in cell] for cell in native]
    return data, linear, values[:900], values[900]


def systematic_generator(field, native):
    independent = []
    basis = {}
    for i, row in enumerate(native):
        values = row[:DEGREE].copy()
        for j in sorted(basis):
            if values[j]:
                values ^= field.mul(values[j], basis[j])
        support = np.flatnonzero(values)
        if support.size:
            j = int(support[0])
            basis[j] = field.div(values, values[j])
            independent.append(i)
        if len(basis) == DEGREE:
            break
    if len(basis) != DEGREE:
        raise ValueError("The first 35 cells do not span the full message space")
    generator = native[independent].copy()
    pivot_rows(field, generator, DEGREE)
    return generator


def recover_positions(field, generator):
    """Use ratios of systematic Lagrange rows to recover the native projective coordinates and units."""
    n = generator.shape[1]
    outside = generator[:, DEGREE:]
    positions = np.zeros(n, dtype=np.uint16)
    positions[0] = 4096  # Extended Reed-Solomon evaluation at infinity.
    positions[DEGREE:] = field.div(outside[0], outside[1])
    x = positions[DEGREE:]
    slopes = np.ones(DEGREE, dtype=np.uint16)
    for j in range(1, DEGREE):
        ratio = field.div(outside[0], outside[j])
        slope = field.div(ratio[0] ^ ratio[1], x[0] ^ x[1])
        intercept = ratio[0] ^ field.mul(slope, x[0])
        if not np.array_equal(ratio, field.mul(slope, x) ^ intercept):
            raise ValueError("The native evaluation columns do not form a projective rational curve")
        slopes[j] = slope
        positions[j] = field.div(intercept, slope)
    if len(np.unique(positions)) != n:
        raise ValueError("Duplicate projective evaluation points")
    units = np.ones(n, dtype=np.uint16)
    product = np.ones(n - DEGREE, dtype=np.uint16)
    for j in range(1, DEGREE):
        product = field.mul(product, x ^ positions[j])
    units[DEGREE:] = field.div(outside[0], product)
    for j in range(1, DEGREE):
        denominator = np.uint16(1)
        for k in range(1, DEGREE):
            if k != j:
                denominator = field.mul(denominator, positions[j] ^ positions[k])
        units[j] = field.div(slopes[j], denominator)
    rebuilt = np.zeros_like(generator)
    rebuilt[0, 0] = 1
    for j in range(DEGREE):
        row = units[1:].copy()
        for k in range(1, DEGREE):
            if j != k:
                row = field.mul(row, positions[1:] ^ positions[k])
        rebuilt[j, 1:] = row if j == 0 else field.div(row, row[j - 1])
    if not np.array_equal(generator, rebuilt):
        raise ValueError("Full native systematic Vandermonde check failed")
    return positions, units


def monic_coordinates(field, positions, units, bias):
    omitted = sorted(set(range(4097)) - set(positions.tolist()))
    a, b = omitted[:2]
    finite = positions != 4096
    z = np.ones_like(positions)
    weight = units.copy()
    z[finite] = field.div(positions[finite] ^ a, positions[finite] ^ b)
    weight[finite] = field.mul(units[finite], field.power(field.div(positions[finite] ^ b, a ^ b), 34))
    weight[~finite] = field.div(units[~finite], field.power(a ^ b, 34))

    # The first native cell uses a distinct template. Use only the ordinary cells to locate the pole.
    comparator_target = np.full_like(bias, 3)
    comparator_target[0] = 4095
    values = field.div(bias ^ comparator_target, weight)
    pair = np.stack((values, field.mul(values, z)))
    low = interpolate(field, z[1:], pair[:, 1:], 36)
    remainder = evaluate(field, z[1:], low) ^ pair[:, 1:]
    support = remainder[0] != 0
    candidates = np.unique(field.div(remainder[1, support], remainder[0, support]))
    if len(candidates) != 1 or np.any(remainder[1, ~support]):
        raise ValueError("The ordinary native affine coset does not have a single pole")
    pole = int(candidates[0])
    t = field.div(1, z ^ pole)
    units_monic = field.div(field.power(t, 34), weight)
    target = field.mul(units_monic, bias ^ comparator_target)
    coefficients = interpolate(field, t[1:], target[None, 1:], 36)[0]
    leading = int(coefficients[-1])
    units_monic = field.div(units_monic, leading)
    coefficients = field.div(coefficients, leading)
    corrections = evaluate(field, t, coefficients[None, :])[0] ^ field.mul(units_monic, bias ^ comparator_target)
    if np.any(corrections) or coefficients[-1] != 1:
        raise ValueError("Unexpected native affine correction or leading term")
    return t, units_monic, coefficients, corrections, pole, leading


def native_pair(field, sites, units):
    """Return two covectors on each native comparator word in the centered GF(4) frame."""
    alpha = field.mul(field.power(sites, -17), units)
    powers = np.arange(12, dtype=np.uint16)
    basis = np.array(1 << powers, dtype=np.uint16)
    result = []
    for multiplier in (alpha, field.mul(alpha, field.exponents[1365])):
        result.append(np.sum((field.mul(multiplier[:, None], basis[None, :]) & 1) << powers,
                             axis=1, dtype=np.uint16))
    return result


def reconstruct(source, out):
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if digest != FORMS_SHA256:
        raise ValueError("Expected the pinned 4,026-cell native covectors")
    data, covectors, native, bias = read_forms(source)
    primitive, fourth_field, constraints = recover_field(covectors)
    field = NativeField(primitive)
    generator = systematic_generator(field, native)
    positions, units = recover_positions(field, generator)
    sites, monic, offset, exceptions, pole, leading = monic_coordinates(field, positions, units, bias)
    normalized = field.mul(native, monic[None, :])
    coefficients = interpolate(field, sites, normalized, DEGREE)
    for i in range(0, WIRE_COUNT, 32):
        if not np.array_equal(evaluate(field, sites, coefficients[i:i + 32]), normalized[i:i + 32]):
            raise ValueError("At least one physical quantum-wire direction changes the locator incorrectly")
    first, second = native_pair(field, sites, monic)
    physical = transport(field, sites, monic, coefficients, offset)
    np.savez_compressed(out, **physical, field_exponents=field.exponents, physical_wire_coefficients=coefficients,
                        site_points=sites, site_units=monic, zero_input_coefficients=offset,
                        exceptional_corrections=exceptions, first_pair_lines=np.asarray(data["cells"]),
                        centered_first=first, centered_second=second)
    return dict(forms_sha256=digest, native_primitive_matrix=hex(primitive),
                native_order_three_matrices=[hex(m) for m in fourth_field], independent_action_constraints=constraints,
                common_field_dimension=12, field_control_dimension=35,
                physical_wire_support=int(np.count_nonzero(coefficients.any(axis=1))),
                root_comparator_words=len(sites), ordinary_target_at_first_ccx=3, first_cell_target_at_first_ccx=4095, projective_points_omitted=4097 - len(sites),
                checked_systematic_field_entries=generator.size, checked_physical_field_entries=native.size,
                degree=35, leading_coefficient=int(offset[-1]), native_simple_pole=pole, organizer_primitive_image=3885,
                organizer_affine_scale=1848, organizer_affine_shift=3686,
                leading_before_normalization=leading,
                exceptional_cell_indices=np.flatnonzero(exceptions).tolist(), exceptional_field_values=exceptions[exceptions != 0].tolist(),
                native_cut_before_kmx_line=data["start"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("forms", type=Path)
    parser.add_argument("binding", type=Path)
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    result = json.dumps(reconstruct(args.forms, args.binding), indent=2) + "\n"
    if args.receipt:
        with args.receipt.open("w", encoding="utf-8", newline="\n") as output:
            output.write(result)
    print(result, end="")
