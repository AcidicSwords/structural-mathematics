"""Decide whether three scalar orbits of binary products span field multiplication."""

import argparse
from itertools import product
import json
from pathlib import Path

import numpy as np


class BinaryField:
    def __init__(self, bits, modulus):
        self.bits = bits
        self.n = (1 << bits) - 1
        self.exp = np.empty(self.n, dtype=np.uint16)
        self.log = np.zeros(self.n + 1, dtype=np.int32)
        value = 1
        for i in range(self.n):
            self.exp[i] = value
            self.log[value] = i
            value <<= 1
            if value > self.n:
                value ^= modulus
        assert value == 1 and len(set(self.exp.tolist())) == self.n

    def mul(self, a, b):
        return (
            int(self.exp[(int(self.log[a]) + int(self.log[b])) % self.n])
            if a and b
            else 0
        )

    def div(self, a, b):
        assert b
        return int(self.exp[(int(self.log[a]) - int(self.log[b])) % self.n]) if a else 0

    def trace(self, a):
        total = 0
        for _ in range(self.bits):
            total ^= a
            a = self.mul(a, a)
        assert total in (0, 1)
        return total


def synthesize(field, h, ratio):
    n, bits = field.n, field.bits
    assert n % h == 0 and 0 < ratio < h
    left = np.repeat(np.arange(n // h, dtype=np.int32), n)
    right = np.tile(np.arange(n, dtype=np.int32), n // h)
    powers = [
        (2**i - 1, 2**j - 1)
        for i, j in product(range(bits), repeat=2)
        if (i or j) and ((2**i - 1) + ratio * (2**j - 1)) % h == 0
    ]
    result = dict(order=h, action=ratio, orbits=len(left), aliases=len(powers))
    if not powers:
        return {**result, "terms": [[0, 0, 1]]}

    columns = [field.exp[(a * left + b * right) % n] for a, b in powers]
    first = columns[0]
    projected = [p ^ first for p in columns[1:]]
    pivot = np.zeros_like(first)
    for p in projected:
        np.copyto(pivot, p, where=pivot == 0)
    dead = pivot == 0

    def terms(indices, coefficients):
        return [
            [
                int(left[i]),
                int(right[i]),
                field.div(c, int(field.exp[(left[i] + right[i]) % n])),
            ]
            for i, c in zip(indices, coefficients, strict=True)
        ]

    short = np.flatnonzero(dead & (first != 1))
    if len(short):
        s = short[0]
        beta = field.div(1, 1 ^ int(first[s]))
        return {**result, "terms": terms([0, s], [beta ^ 1, beta])}

    def normalize(vector):
        out = field.exp[(field.log[vector] - field.log[pivot]) % n]
        out[vector == 0] = 0
        return out

    tag = normalize(1 ^ first)
    block_size = 64 // bits
    keys = []
    for start in range(0, len(projected), block_size):
        key = np.zeros(len(left), dtype=np.uint64)
        for p in projected[start : start + block_size]:
            key = (key << bits) | normalize(p)
        keys.append(key)
    active = np.flatnonzero(~dead)
    if not len(active):
        return {**result, "terms": None}
    order = active[np.lexsort(tuple(k[active] for k in keys))]
    same = np.ones(len(order) - 1, dtype=bool)
    for k in keys:
        same &= k[order[:-1]] == k[order[1:]]
    hits = np.flatnonzero(same & (tag[order[:-1]] != tag[order[1:]]))
    result.update(
        projective_classes=len(order) - int(same.sum()),
        redundant_adjacent=int(same.sum()),
        terms=None,
    )
    if len(hits):
        s, t = order[hits[0] : hits[0] + 2]
        common = int(tag[s] ^ tag[t])
        beta = field.div(field.div(1, int(pivot[s])), common)
        gamma = field.div(field.div(1, int(pivot[t])), common)
        result["terms"] = terms([0, s, t], [1 ^ beta ^ gamma, beta, gamma])
    return result


def replay(field, model):
    n, h, ratio = field.n, model["order"], model["action"]
    gates = []
    for left, right, value in model["terms"]:
        for i in range(h):
            shift = (n // h) * i
            u = int(field.exp[(left + shift) % n])
            v = int(field.exp[(right + ratio * shift) % n])
            weight = field.mul(value, int(field.exp[-((1 + ratio) * shift) % n]))
            gates.append((u, v, weight))
    for x, y in product(range(n + 1), repeat=2):
        out = 0
        for a, b, c in gates:
            if field.trace(field.mul(a, x)) & field.trace(field.mul(b, y)):
                out ^= c
        assert out == field.mul(x, y)
    return (n + 1) ** 2


def main(output):
    tiny = []
    for degree, polynomial, h in [(2, 0b111, 3), (3, 0b1011, 7), (4, 0b10011, 3)]:
        f = BinaryField(degree, polynomial)
        model = synthesize(f, h, 1)
        assert model["terms"]
        tiny.append(dict(degree=degree, **model, input_pairs=replay(f, model)))
    f = BinaryField(12, 0x1053)
    cases = [synthesize(f, 13, r) for r in range(1, 13)]
    assert all(m["terms"] is None for m in cases)
    result = dict(modulus=0x1053, small_constructive_controls=tiny, benchmark=cases)
    with output.open("x", encoding="utf-8", newline="\n") as fp:
        json.dump(result, fp, indent=2)
        fp.write("\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    main(p.parse_args().output)
