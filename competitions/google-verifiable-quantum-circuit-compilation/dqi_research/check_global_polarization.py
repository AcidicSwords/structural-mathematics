"""Check the four-translation global residue phase, including simple and multiple poles."""

import argparse
import json
from pathlib import Path
import random

import numpy as np

from check_dirty_tail import independent_tail, load_oracle
from residue_observer import Field, remainder_coefficient


def scalar_weights(f, stride):
    scales = [1, 2, 4]

    def power(value, n):
        return f.exp[(f.log[value] * n) % 4095]

    rows = [[power(x, exponent) for x in scales] + [target]
            for exponent, target in [(stride, 1), (1, 0), (stride + 1, 0)]]
    for j in range(3):
        pivot = next(k for k in range(j, 3) if rows[k][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [f.div(x, rows[j][j]) for x in rows[j]]
        for k in range(3):
            if k != j:
                multiple = rows[k][j]
                rows[k] = [a ^ f.mul(multiple, b) for a, b in zip(rows[k], rows[j], strict=True)]
    return scales, [row[-1] for row in rows]


def jets(f, coefficients, points, order):
    result = np.zeros((order, len(points)), dtype=np.uint16)
    for a in reversed(coefficients):
        result[1:] = f.multiply(result[1:], points) ^ result[:-1]
        result[0] = f.multiply(result[0], points) ^ a
    return result


def evaluate(f, coefficients, points):
    result = np.zeros(len(points), dtype=np.uint16)
    for a in reversed(coefficients):
        result = f.multiply(result, points) ^ a
    return result


def reciprocal(f, vector):
    return np.where(vector, f.exp[(4095 - f.log[vector]) % 4095], 0).astype(np.uint16)


def power(f, values, exponent):
    return f.exp[(f.log[values] * exponent) % 4095]


class Contraction:
    def __init__(self, field, source, mask):
        self.f = field
        self.order = 16
        self.cut = 270
        # 315 divides 4095 and exceeds the degree-303 product interpolation requirement.
        # Its inverse in characteristic two is 1.
        self.points = field.exp[np.arange(315) * 13]
        y_inverse = reciprocal(field, power(field, self.points, self.order))
        monomial_weights = [evaluate(field, mask[r::self.order], y_inverse)
                            for r in range(self.order)]
        self.weights = np.zeros((self.order, len(self.points)), dtype=np.uint16)
        for j in range(self.order):
            for r in range(j + 1):
                if r & ~j == 0:
                    self.weights[j] ^= field.multiply(
                        monomial_weights[r], power(field, self.points, j - r)
                    )
        self.b = jets(field, source, self.points, self.order)
        self.nonpole = self.b[0] != 0
        self.simple = (~self.nonpole) & (self.b[1] != 0)
        self.repeated = (~self.nonpole) & (~self.simple)
        self.reciprocal_0 = reciprocal(field, self.b[0])
        self.reciprocal_1 = reciprocal(field, self.b[1])
        self.point_power = power(field, self.points, self.cut)

    def features(self, element):
        f = self.f
        values = jets(f, element, self.points, self.order)
        zero = values[0].copy()
        derivative = values[1].copy()
        for j in range(self.order):
            for k in range(1, j + 1):
                values[j] ^= f.multiply(self.b[k], values[j-k])
            values[j] = f.multiply(values[j], self.reciprocal_0)
        left = np.bitwise_xor.reduce(f.multiply(values, self.weights), axis=0)
        left[self.simple] = f.multiply(
            f.multiply(zero, self.reciprocal_1), self.weights[-1]
        )[self.simple]
        # The cutoff is even, so the derivative of t^N R(t) at a simple pole is t^N R'(t).
        right = f.frobenius(
            f.multiply(self.point_power, np.where(self.simple, derivative, zero)), self.order
        )
        return left, right

    def pairing(self, left, right):
        return int(np.bitwise_xor.reduce(self.f.multiply(left, right)))


def check(path, repeats):
    source = load_oracle(path)
    gf = source.Field(12, 0x1053)
    f = Field(12, 0x1053)
    scales, coeffs = scalar_weights(gf, 16)
    rng = random.Random(10063713)
    numeric = np.random.default_rng(2988719)
    cs = list(range(0, 70, 2))
    examined = 0
    simple = 0
    multiple = 0
    with_poles = 0
    chart_exceptions = 0
    for weight in range(36):
        for _ in range(repeats):
            roots = rng.sample(range(1, 4096), weight)
            residues = [rng.randrange(1, 4096) for _ in roots]
            ks, _, true_a, true_b, values = source.data(gf, cs, roots, residues)
            heads, _ = source.extract(gf, cs, ks, values)
            a, b, _ = source.synth(gf, ks, heads)
            if gf.pmul(a, true_b) != gf.pmul(b, true_a):
                chart_exceptions += 1
                continue
            raw_a = np.array(a, np.uint16)
            raw_b = np.array(b, np.uint16)
            mask = numeric.integers(0, 4096, 4095, dtype=np.uint16)
            cases = [(raw_a, raw_b)]
            if weight == 35:
                # Replace two linear factors with a double root at the fixed interpolation point 1.
                swapped = gf.pdiv(gf.pdiv(b, [roots[0], 1])[0], [roots[1], 1])[0]
                cases.append((raw_a, np.array(gf.pmul(swapped, [1, 0, 1]), np.uint16)))
            for numerator, locator in cases:
                target = remainder_coefficient(f, numerator, locator, mask)
                a_chart = np.pad(numerator, (0, 35-len(numerator)))[::-1]
                rev_tail = independent_tail(gf, locator.tolist(), 270)
                r_chart = np.array((rev_tail + [0] * (35 - len(rev_tail)))[::-1], np.uint16)
                contract = Contraction(f, locator[::-1], mask)
                left_a, right_a = contract.features(a_chart)
                _, right_r = contract.features(r_chart)
                base = int(np.bitwise_xor.reduce(left_a[contract.nonpole]))
                cross = contract.pairing(left_a, right_r)
                diagonal = contract.pairing(left_a, right_a)
                isolated = gf.mul(coeffs[0] ^ coeffs[1] ^ coeffs[2], diagonal)
                for scalar, coefficient in zip(scales, coeffs, strict=True):
                    shifted = a_chart ^ f.multiply(scalar, r_chart)
                    left, right = contract.features(shifted)
                    isolated ^= gf.mul(coefficient, contract.pairing(left, right))
                if base ^ cross != target or isolated != cross:
                    raise AssertionError(f"Global phase failed at weight {weight}")
                examined += 1
                simple += int(contract.simple.sum())
                multiple += int(contract.repeated.sum())
                with_poles += int(np.any(~contract.nonpole))
    return dict(physical_chart_trials=36*repeats, chart_exceptions=chart_exceptions,
                checked_charts_including_repeated_root_controls=examined, field="GF(4096)",
                stride=16, reciprocal_length=270, fixed_interpolation_points=315,
                simple_poles=simple, repeated_poles=multiple, charts_with_poles=with_poles,
                nonzero_translation_scalars=scales, field_coefficients=coeffs,
                dirty_translation_calls_per_global_pairing=4, coefficient_mismatches=0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("--repeats", type=int, default=2)
    args = parser.parse_args()
    print(json.dumps(check(args.oracle, args.repeats), indent=2))
