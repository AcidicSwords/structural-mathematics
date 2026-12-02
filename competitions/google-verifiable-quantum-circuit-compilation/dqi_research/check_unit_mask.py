"""Check the unit-mask repair on all nonzero elements of the competition field."""

import argparse
import importlib.util
import json
from pathlib import Path

import numpy as np

from residue_observer import Field


def remainder(field, a, b):
    return field.pdiv(a, b)[1]


def inverse_mod(field, a, modulus):
    previous, now = modulus, a
    first, second = [0], [1]
    while now != [0]:
        quotient, new = field.pdiv(previous, now)
        previous, now = now, new
        first, second = second, field.add(first, field.pmul(quotient, second))
    if len(previous) != 1 or not previous[0]:
        raise ValueError("The source node polynomial shares an observed root")
    return field.scale(first, field.inv(previous[0]))


def evaluate_all(field, coefficients):
    points = field.exp[:field.order - 1]
    result = np.zeros(len(points), np.uint16)
    for c in reversed(coefficients):
        result = field.multiply(result, points) ^ c
    return result


def go(oracle_path):
    spec = importlib.util.spec_from_file_location("cf_oracle", oracle_path)
    oracle = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(oracle)
    arithmetic = oracle.Field(12, 0x1053)
    field = Field(12, 0x1053)
    points = field.exp[:4095]
    padding = [0, 1]
    for c in range(0, 70, 2):
        k = arithmetic.mul(c, c) ^ c ^ arithmetic.K
        padding = arithmetic.pmul(padding, [k, 1, 1])
    vanishing = [1] + [0] * 4094 + [1]
    reduced = remainder(arithmetic, vanishing, padding)
    inverse = inverse_mod(arithmetic, reduced, padding)
    rng = np.random.default_rng(347511)
    results = []
    for _ in range(4):
        coeff = rng.integers(0, 4096, size=4095, dtype=np.uint16).tolist()
        physical = evaluate_all(field, coeff)
        missing = set(range(4096)).difference(map(int, physical))
        c = min(missing)
        shifted = coeff.copy()
        shifted[0] ^= c
        # Prescribe 1 mod the nonphysical padding, keeping the mask shift on every base point.
        payload = arithmetic.add([1], remainder(arithmetic, shifted, padding))
        lift = remainder(arithmetic, arithmetic.pmul(payload, inverse), padding)
        unit = arithmetic.add(shifted, arithmetic.pmul(vanishing, lift))
        updated_values = evaluate_all(field, unit)
        if np.any(updated_values == 0) or not np.array_equal(updated_values, physical ^ c):
            raise AssertionError("Physical value changed unexpectedly")
        if remainder(arithmetic, unit, padding) != [1]:
            raise AssertionError("Nonunit on a known padding factor")

        sites = rng.choice(len(points), size=35, replace=False)
        residues = rng.integers(1, 4096, size=len(sites), dtype=np.uint16)
        field_before = np.bitwise_xor.reduce(field.multiply(physical[sites], residues))
        field_after = np.bitwise_xor.reduce(field.multiply(updated_values[sites], residues))
        a34 = np.bitwise_xor.reduce(residues)
        if int(field_after ^ field.multiply(c, a34)) != int(field_before):
            raise AssertionError("The leading coefficient failed to repair the shift")
        mask = rng.integers(0, 4096, size=len(points), dtype=np.uint16)
        ratios = field.multiply(mask, field.exp[(4095 - field.log[points]) % 4095])
        omitted = min(set(range(4096)).difference(map(int, ratios)))
        new_mask = mask ^ field.multiply(omitted, points)
        if np.any(new_mask == 0):
            raise AssertionError("Physical mask is not a unit")
        s1 = np.bitwise_xor.reduce(field.multiply(residues, points[sites]))
        err = np.bitwise_xor.reduce(field.multiply((new_mask ^ mask)[sites], residues))
        if int(err) != int(field.multiply(omitted, s1)):
            raise AssertionError("The syndrome correction failed")
        results.append(dict(omitted_values=len(missing), shift=c, unit_degree=len(unit) - 1,
                            physical_shift=omitted))
    return dict(cases=results, tested_physical_sites_per_case=4095, protected_padding_degree=len(padding) - 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    print(json.dumps(go(parser.parse_args().oracle), indent=2))
