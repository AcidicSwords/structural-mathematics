"""Verify dirty-tail Frobenius translations on actual squarefree DQI synthesis charts."""

import argparse
import importlib.util
import json
from pathlib import Path
import random


def trim(poly):
    poly = list(poly)
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def square_mod(f, poly, modulus):
    squared = [0] * (2 * len(poly) - 1)
    squared[::2] = [f.mul(x, x) for x in poly]
    return f.pdiv(trim(squared), modulus)[1]


def iterate(f, poly, modulus, times):
    for _ in range(times):
        poly = square_mod(f, poly, modulus)
    return poly


def independent_tail(f, locator, count):
    b = locator[::-1]
    h = len(b) - 1
    c = [1]
    for i in range(1, count):
        value = 0
        for j in range(1, min(h, i) + 1):
            value ^= f.mul(b[j], c[i - j])
        c.append(value)
    product = f.add(f.pmul(b, c), [1])
    if any(product[:count]):
        raise AssertionError("Incorrect inverse-series prefix")
    tail = product[count:]
    tail += [0] * (h - len(tail))
    return trim(tail[::-1])


def load_oracle(path):
    spec = importlib.util.spec_from_file_location("cf_oracle", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module



def evaluate(f, coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = f.mul(value, x) ^ coefficient
    return value


def jet(f, coefficients, point, order):
    result = [0] * order
    for coefficient in reversed(coefficients):
        for k in range(order - 1, 0, -1):
            result[k] = f.mul(result[k], point) ^ result[k - 1]
        result[0] = f.mul(result[0], point) ^ coefficient
    return result


def field_power(f, a, exponent):
    while exponent > 1:
        a = f.mul(a, a)
        exponent //= 2
    return a


def dirty_observation(f, numerator, denominator, tail, stride, rng):
    h = len(denominator) - 1
    batch = h // (stride + 1)
    points, probes = [], []
    while len(points) < batch:
        candidate = rng.randrange(1, 4096)
        if candidate not in points and evaluate(f, denominator, candidate):
            points.append(candidate)
    while len(probes) < batch:
        candidate = rng.randrange(1, 4096)
        if candidate not in points and candidate not in probes:
            probes.append(candidate)
    vanishing = [1]
    for point in points:
        vanishing = f.pmul(vanishing, [field_power(f, point, stride)] + [0] * (stride - 1) + [1])
    directions = []
    for j, probe in enumerate(probes):
        word = vanishing
        for i, other in enumerate(probes):
            if i != j:
                word = f.pmul(word, [other, 1])
        directions.append(f.scale(word, f.inv(evaluate(f, word, probe))))
    if any(len(w) > h for w in directions):
        raise AssertionError("Dirty directions exceed the numerator bank")
    weights = [[rng.randrange(4096) for _ in range(stride)] for _ in points]
    divisor_jets = [jet(f, denominator, point, stride) for point in points]

    def observations(a):
        values = []
        for point, b, w in zip(points, divisor_jets, weights, strict=True):
            items = jet(f, a, point, stride)
            for j in range(stride):
                for k in range(1, j + 1):
                    items[j] ^= f.mul(b[k], items[j-k])
                items[j] = f.div(items[j], b[0])
            result = 0
            for q, coeff in zip(items, w, strict=True):
                result ^= f.mul(q, coeff)
            values.append(result)
        return values

    def transvection(a):
        shifted = a
        for w, point in zip(directions, points, strict=True):
            shifted = f.add(shifted, f.scale(w, field_power(f, evaluate(f, a, point), stride)))
        return shifted

    def phase(a):
        result = 0
        for u, probe in zip(observations(a), probes, strict=True):
            result ^= f.trace(f.mul(u, evaluate(f, a, probe)))
        return result

    def translate(a):
        # Four reversible steps: T, translation by R, T, translation by R.
        return f.add(transvection(f.add(transvection(a), tail)), tail)

    shifted = translate(numerator)
    target = 0
    for u, point in zip(observations(numerator), points, strict=True):
        target ^= f.trace(f.mul(u, field_power(f, evaluate(f, tail, point), stride)))
    if phase(numerator) ^ phase(shifted) != target or translate(shifted) != trim(numerator):
        raise AssertionError("A dirty phase or restoration identity failed")
    return batch

def verify(path):
    module = load_oracle(path)
    f = module.Field(12, 0x1053)
    rng = random.Random(299411)
    h = 35
    cs = list(range(0, 2 * h, 2))
    splits = [(8, 542, 18, 5), (16, 270, 19, 4), (32, 134, 21, 3)]
    checks = 0
    phase_batches = 0
    phase_points = 0
    zero_constant = 0
    for weight in range(36):
        roots = rng.sample(range(1, 4096), weight)
        residues = [rng.randrange(1, 4096) for _ in roots]
        kappas, _, n, d, values = module.data(f, cs, roots, residues)
        heads, _ = module.extract(f, cs, kappas, values)
        numerator, locator, _ = module.synth(f, kappas, heads)
        if f.pmul(numerator, d) != f.pmul(locator, n):
            raise AssertionError("Unexpected synthesis chart")
        if f.gcd(locator, f.derivative(locator)) != [1]:
            raise AssertionError("The selected chart is not squarefree")
        zero_constant += int(locator[0] == 0)
        dirty = [rng.randrange(4096) for _ in range(h)]
        if iterate(f, dirty, locator, 24) != trim(dirty):
            raise AssertionError("The claimed Frobenius order is not valid on the source chart")
        for stride, count, monomial, steps in splits:
            if count + h - 1 != monomial * 2 ** steps or count * stride < 4095:
                raise AssertionError("Invalid cutoff")
            shift = [0] * monomial + [1]
            tail = independent_tail(f, locator, count)
            if iterate(f, shift, locator, steps) != tail:
                raise AssertionError("Wrong reversed tail")
            before = iterate(f, dirty, locator, 24 - steps)
            after = iterate(f, f.add(before, shift), locator, steps)
            if after != f.add(dirty, tail):
                raise AssertionError("Dirty accumulator failed to translate")
            if stride in (8, 16):
                reversed_tail = (tail + [0] * (h - len(tail)))[::-1]
                phase_points += dirty_observation(f, dirty, locator[::-1], reversed_tail, stride, rng)
                phase_batches += 1
            checks += 1

    # A repeated root makes squaring non-injective: X is nonzero mod X^2 but squares to zero.
    if square_mod(f, [0, 1], [0, 0, 1]) != [0]:
        raise AssertionError("Nilpotent negative control failed")
    return dict(weights=list(range(36)), physical_input_charts=36,
                source_locators_with_zero_constant=zero_constant,
                frobenius_order_24_checks=36, dirty_tail_and_series_checks=checks,
                dirty_phase_batches=phase_batches, dirty_jet_point_contractions=phase_points,
                splits=[dict(stride=d, reciprocal_length=n, monomial_degree=j, squarings=k)
                        for d,n,j,k in splits], repeated_root_negative_control="X mod X^2")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    print(json.dumps(verify(parser.parse_args().oracle), indent=2))
