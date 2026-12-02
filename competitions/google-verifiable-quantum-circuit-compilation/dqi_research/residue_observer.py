"""Evaluate the pre-CONVERT residue functional and count a wide Frobenius-split circuit."""

import argparse
import importlib.util
import json
from pathlib import Path
import random

import numpy as np


class Field:
    def __init__(self, degree, modulus):
        self.degree = degree
        self.order = 1 << degree
        exp = [1]
        for _ in range(self.order - 2):
            x = exp[-1] << 1
            exp.append(x ^ modulus if x >= self.order else x)
        if len(set(exp)) != self.order - 1:
            raise ValueError("The polynomial basis must have primitive element X")
        self.exp = np.array(exp * 2, dtype=np.uint16)
        self.log = np.zeros(self.order, dtype=np.int32)
        self.log[self.exp[: self.order - 1]] = np.arange(self.order - 1)

    def multiply(self, x, y):
        x, y = np.asarray(x), np.asarray(y)
        return np.where((x != 0) & (y != 0), self.exp[self.log[x] + self.log[y]], 0).astype(np.uint16)

    def frobenius(self, x, power):
        x = np.asarray(x)
        return np.where(x != 0, self.exp[(power * self.log[x]) % (self.order - 1)], 0).astype(np.uint16)

    def product(self, x, y):
        result = np.zeros(len(x) + len(y) - 1, dtype=np.uint16)
        for i, value in enumerate(x):
            if value:
                result[i:i + len(y)] ^= self.multiply(value, y)
        return result

    def trace(self, x):
        result = 0
        for j in range(self.degree):
            result ^= int(self.frobenius(x, 1 << j))
        return result


def remainder_coefficient(field, numerator, denominator, mask):
    product = field.product(numerator, mask)
    h = len(denominator) - 1
    for i in range(len(product) - 1, h - 1, -1):
        if product[i]:
            product[i - h:i] ^= field.multiply(product[i], denominator[:-1])
    return int(product[h - 1])


def split_coefficient(field, numerator, denominator, mask, split):
    h = len(denominator) - 1
    stride = 1 << split
    values = np.pad(numerator, (0, h - len(numerator)))[::-1]
    reversed_denominator = denominator[::-1]
    if reversed_denominator[0] != 1:
        raise ValueError("The locator must be monic")
    for j in range(split):
        step = 1 << j
        grown = np.zeros(len(values) + h * step, dtype=np.uint16)
        for k, coefficient in enumerate(field.frobenius(reversed_denominator, step)):
            grown[k * step:k * step + len(values)] ^= field.multiply(coefficient, values)
        values = grown

    count = (len(mask) + stride - 1) // stride
    reciprocal = np.zeros(count, dtype=np.uint16)
    reciprocal[0] = 1
    for k in range(1, count):
        length = min(k, h)
        reciprocal[k] = np.bitwise_xor.reduce(
            field.multiply(reversed_denominator[1:length + 1], reciprocal[k - length:k][::-1])
        )
    offsets = np.arange(len(values))[:, None] + stride * np.arange(count)[None, :]
    padded = np.pad(mask, (0, max(0, offsets[-1, -1] + 1 - len(mask))))
    weighted = np.bitwise_xor.reduce(field.multiply(values[:, None], padded[offsets]), axis=0)
    return int(np.bitwise_xor.reduce(field.multiply(weighted, field.frobenius(reciprocal, stride))))


def ledger(h=35, degree=12):
    rows = []
    for split, multiplications_for_power in enumerate((0, 1, 2, 2, 3, 3), 1):
        stride = 1 << split
        low_words = h * stride
        high_words = ((1 << degree) - 2 + stride) // stride
        high_products = 0
        m = 2
        while m < high_words:
            length = m // 2
            # Even outputs skip the constant b_0 term. Odd and even middle products
            # are transposes of full convolution of lengths length and kernel.
            even_kernel = min(h // 2, m - 1)
            odd_kernel = min((h + 1) // 2, m)
            high_products += (length + even_kernel - 1) + (length + odd_kernel - 1)
            m *= 2
        low_products = low_words * (1 + multiplications_for_power)
        rows.append(dict(split=split, streamed_evaluations=low_words, reciprocal_words=high_words,
                         reciprocal_products_at_most=high_products, evaluation_products=low_products,
                         full_width_forward_toffoli_bound=42 * (low_products + high_products),
                         live_qubits_before_stream_temporaries=2 * h * degree + degree * (high_words - 2)))
    return rows


def run_witness(source, repeats):
    # Load only a user-specified, reviewed copy of the published classical oracle.
    spec = importlib.util.spec_from_file_location("cf_oracle", source)
    oracle = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(oracle)
    reference = oracle.Field(12, 0x1053)
    field = Field(12, 0x1053)
    rng = random.Random(66031285)
    numeric = np.random.default_rng(33715317)
    n = 35
    node_indices = list(range(0, 2 * n, 2))
    kappas = [reference.mul(i, i) ^ i ^ reference.K for i in node_indices]
    p = [1]
    for k in kappas:
        p = reference.pmul(p, [k, 1, 1])

    dual = [sum(reference.trace(reference.mul(x, 1 << j)) << j for j in range(12))
            for x in range(4096)]
    if len(set(dual)) != 4096:
        raise AssertionError("Degenerate trace pairing")

    checked, padding, chart_exceptions = 0, 0, 0
    for weight in range(n + 1):
        for _ in range(repeats):
            roots = rng.sample(range(1, 4096), weight)
            errors = [rng.randrange(1, 4096) for _ in roots]
            scale = [reference.mul(root, reference.ev(p, root)) for root in roots]
            residues = [reference.mul(e, factor) for e, factor in zip(errors, scale, strict=True)]
            ks, _, canonical_n, canonical_d, values = oracle.data(reference, node_indices, roots, residues)
            heads, _ = oracle.extract(reference, node_indices, ks, values)
            a, b, _ = oracle.synth(reference, ks, heads)
            if b[-1] != 1 or len(b) != n + 1 or reference.pmul(a, canonical_d) != reference.pmul(b, canonical_n):
                chart_exceptions += 1
                continue
            if b != canonical_d:
                padding += 1
            mask = numeric.integers(0, 4096, size=4095, dtype=np.uint16)
            # A uniformly random length-4095 polynomial gives uniform independent point masks
            # because the nonzero field-point evaluation map and the local scales are invertible.
            truth = 0
            expected_field = 0
            for root, error, factor, residue in zip(roots, errors, scale, residues, strict=True):
                s = 0
                for coeff in reversed(mask):
                    s = reference.mul(s, root) ^ int(coeff)
                measurement_word = dual[reference.mul(s, factor)]
                truth ^= (error & measurement_word).bit_count() & 1
                expected_field ^= reference.mul(s, residue)
            a = np.array(a, dtype=np.uint16)
            b = np.array(b, dtype=np.uint16)
            # trim() in the reference leaves a single zero numerator on the zero-error instance.
            direct = remainder_coefficient(field, a, b, mask)
            split = [split_coefficient(field, a, b, mask, s) for s in (2, 3, 4)]
            if any(x != expected_field for x in (direct, *split)) or field.trace(direct) != truth:
                raise AssertionError(f"Residue pairing failed at weight {weight}")
            checked += 1
    return dict(seed_roots=66031285, seed_masks=33715317, weights=list(range(n + 1)),
                trials=36 * repeats, tested_synthesis_charts=checked, common_factor_cases=padding,
                chart_exceptions=chart_exceptions, validated_splits=[2, 3, 4])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, help="Published pro_q2_897/playbook/exp/cf_check/audit.py")
    parser.add_argument("--repeats", type=int, default=2)
    args = parser.parse_args()
    result = {"field_products": ledger()}
    if args.oracle:
        result["classical_witness"] = run_witness(args.oracle, args.repeats)
    print(json.dumps(result, indent=2))
