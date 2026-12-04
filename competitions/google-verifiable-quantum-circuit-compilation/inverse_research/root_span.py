"""Check the four-digit inverse optimum and the nine-digit forward degree bound."""

import argparse
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

import numpy as np


# Each pair specifies two XORs of input and previously generated columns.
# Bit zero indexes input bit zero. Readout masks also include the constant first.
SEVEN_GATES = (
    (1, 2), (6, 256), (64, 128), (200, 776),
    (144, 2072), (48, 6280), (1248, 6184),
)
OUTPUT = (3, 6, 520, 1936, 4401, 14800, 35073, 49504)
# Products generating a closed subspace on the entire four-digit domain.
FULL_CLOSURE = ((1, 2), (6, 256), (200, 776))
# A smaller obstruction. Each row denotes the legal unencoded value z.
SMALL_ROWS = (64, 80, 94, 98, 117, 120, 129, 161, 174, 176, 179, 184, 188, 190, 192, 209, 230, 246)
SMALL_CLOSURE = ((1, 2), (1, 4), (1, 8), (1, 16), (3, 4))


def seam(z, digits):
    odd = isqrt(z) | 1
    high = (odd >> 1) - (1 << (digits - 2))
    return (high << (digits + 2)) | ((z - odd * odd) % (1 << (digits + 2)))


def linear(columns, mask):
    if mask >= 1 << len(columns):
        raise ValueError("Read before definition")
    out = 0
    while mask:
        bit = mask & -mask
        out ^= columns[bit.bit_length() - 1]
        mask ^= bit
    return out


def columns(words, width):
    return [sum(((v >> j) & 1) << i for i, v in enumerate(words)) for j in range(width)]


def generated(inputs, gates):
    current = list(inputs)
    for a, b in gates:
        current.append(linear(current, a) & linear(current, b))
    return current


def span(vectors):
    values = {0}
    for v in vectors:
        values.update([u ^ v for u in values])
    return values


def obstruction(rows, gates, all_pairs):
    one = (1 << len(rows)) - 1
    inputs = columns([seam(z, 4) for z in rows], 8)
    outputs = columns(rows, 8)
    target = span([one, *inputs, *outputs])
    initial = span([one, *inputs])
    basis = generated(inputs, gates)
    reached = span([one, *basis])
    if not initial <= reached < target or all(x in reached for x in outputs):
        raise ValueError("Expected a proper separating space")
    if len(initial) != 512 or len(target) != 32768:
        raise ValueError("The proposed six-gate envelope is not forced")
    if all_pairs:
        # Dropping the constant halves the list. Complementing either operand
        # changes a product by an element of the current linear space.
        factors = sorted(span(basis))
        for a, b in combinations(factors, 2):
            if (a & b) in target and (a & b) not in reached:
                raise ValueError("The supplied space is not closed")
    else:
        # For fixed a the product is linear in b. Reduce simultaneously in the
        # two quotients by target and by reached. A kernel for the first map
        # must be in the kernel of the second map.
        def reducers(values):
            pivots = {}
            for v in values:
                while v and v.bit_length() in pivots:
                    v ^= pivots[v.bit_length()]
                if v:
                    pivots[v.bit_length()] = v
            return sorted(pivots.items(), reverse=True)

        def remainder(x, pivots):
            for p, v in pivots:
                if x & (1 << (p - 1)):
                    x ^= v
            return x

        left = reducers([one, *inputs, *outputs])
        right = reducers([one, *basis])
        for a in span(basis):
            pivots = {}
            for b in basis:
                x = remainder(a & b, left)
                y = remainder(a & b, right)
                while x and x.bit_length() in pivots:
                    u, v = pivots[x.bit_length()]
                    x ^= u
                    y ^= v
                if x:
                    pivots[x.bit_length()] = (x, y)
                elif y:
                    raise ValueError("Kernel inclusion failed")
    dims = [(len(s).bit_length() - 1) for s in (initial, reached, target)]
    return {"points": len(rows), "dimensions_input_closed_target": dims}


def degree_bound(digits):
    n = 2 * digits
    size = 1 << (n - 2)
    words = np.fromiter((seam(z, digits) for z in range(size, 4 * size)), np.int64)
    first, second, third = np.split(words, 3)
    # The unique representative with no monomial containing both high bits.
    coeffs = np.concatenate((first ^ second ^ third, words))
    for i in range(n):
        view = coeffs.reshape(-1, 2, 1 << i)
        view[:, 1] ^= view[:, 0]
    weights = np.fromiter((v.bit_count() for v in range(1 << n)), np.uint8)
    if np.any(coeffs[3 * size:]):
        raise ValueError("Top product survived normalization")
    bounds = {}
    for degree in range(1, n):
        # Each coefficient is a word of output bits, so row rank measures
        # independent outputs in the quotient by degree <= degree.
        pivots = {}
        for val in np.unique(coeffs[weights > degree]):
            x = int(val)
            while x and x.bit_length() in pivots:
                x ^= pivots[x.bit_length()]
            if x:
                pivots[x.bit_length()] = x
        if pivots:
            bounds[degree] = len(pivots)
    return {"digits": digits, "ranks_above_degree": bounds,
            "minimum_gates_lower_bound": max(d - 1 + r for d, r in bounds.items())}


def run():
    rows = list(range(64, 256))
    vals = generated(columns([seam(z, 4) for z in rows], 8), SEVEN_GATES)
    cols = [(1 << len(rows)) - 1, *vals]
    if [linear(cols, m) for m in OUTPUT] != columns(rows, 8):
        raise ValueError("Seven-AND program failed to recover the inputs")
    return {"inverse_four_digits": {
        "minimum_ands": 7,
        "upper_witness_rows": len(rows),
        "full_pair_enumeration": obstruction(rows, FULL_CLOSURE, True),
        "compressed_kernel_witness": obstruction(SMALL_ROWS, SMALL_CLOSURE, False),
        "compressed_rows": SMALL_ROWS,
    }, "forward": [degree_bound(k) for k in range(3, 10)]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(run(), indent=2) + "\n"
    if args.output:
        with args.output.open("x", encoding="utf-8", newline="\n") as out:
            out.write(result)
    else:
        print(result, end="")
