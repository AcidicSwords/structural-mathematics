"""Recover and certify two eight-layer pencil windows in the public 900-qubit DQI.

The input is the organizer's canonical KMX text export of KMB SHA-256
3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f.
Only native CNOT and Toffoli gates occur between the anchors in each layer.
"""

import argparse
from collections import deque
import hashlib
import itertools
import json
from pathlib import Path
import random


WINDOWS = {
    "forward": [
        (84553522, 84713274), (84713601, 84823012), (84823348, 84922996),
        (84923332, 85012513), (85012825, 85105265), (85105575, 85194933),
        (85195236, 85285480), (85285809, 85375652),
    ],
    "return": [
        (128614913, 128778336), (128778582, 128889416), (128889716, 128987557),
        (128987864, 129078257), (129078578, 129169477), (129169768, 129258924),
        (129259249, 129350063), (129350377, 129440211),
    ],
}
WIRES = 900
LONG_BITS = 312
GROUP_SIZE = 42
PRODUCTS = 27
PARENT_SHA256 = "3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f"


def positions(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


class Basis:
    """Incremental binary basis with coordinates in order of independent selection."""

    def __init__(self, vectors=()):
        self.raw = []
        self.pivots = {}
        for v in vectors:
            self.add(v)

    def reduce(self, vector):
        coordinates = 0
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in self.pivots:
                break
            row, label = self.pivots[pivot]
            vector ^= row
            coordinates ^= label
        return vector, coordinates

    def add(self, vector):
        residue, label = self.reduce(vector)
        if residue:
            pivot = residue.bit_length() - 1
            self.pivots[pivot] = residue, label ^ (1 << len(self.raw))
            self.raw.append(vector)

    def coordinates(self, vector):
        residue, label = self.reduce(vector)
        if residue:
            raise ArithmeticError("Vector lies outside the proposed subspace")
        return label


def canonical_rows(vectors):
    basis = Basis(vectors)
    rows = {pivot: value[0] for pivot, value in basis.pivots.items()}
    for pivot in sorted(rows):
        for high in rows:
            if high > pivot and (rows[high] >> pivot) & 1:
                rows[high] ^= rows[pivot]
    return [rows[k] for k in sorted(rows, reverse=True)]


def read_layer(lines):
    gates = []
    nonlinear = [0] * WIRES
    short_forms, long_forms = [], []
    linear = [1 << i for i in range(WIRES)]
    digest = hashlib.sha256()
    for line in lines:
        digest.update(line)
        tokens = line.split()
        if tokens[0] not in (b"CX", b"CCX") or len(tokens) != len(tokens[0]) + 1:
            raise ValueError(f"Unexpected native instruction: {line!r}")
        if any(not token.startswith(b"q") for token in tokens[1:]):
            raise ValueError(f"Unexpected wire: {line!r}")
        q = tuple(int(token[1:]) for token in tokens[1:])
        gates.append(q)
        if len(q) == 2:
            x, y = q
            linear[y] ^= linear[x]
            nonlinear[y] ^= nonlinear[x]
        else:
            x, y, z = q
            if nonlinear[x] or nonlinear[y]:
                raise ArithmeticError("A Toffoli consumes a nonlinear control")
            nonlinear[z] ^= 1 << len(short_forms)
            short_forms.append(linear[x])
            long_forms.append(linear[y])
    if len(short_forms) != GROUP_SIZE * PRODUCTS:
        raise ArithmeticError("Expected 27 groups of 42 Toffolis")
    directions = []
    dual = [1 << i for i in range(WIRES)]
    for q in reversed(gates):
        if len(q) == 2:
            x, y = q
            dual[x] ^= dual[y]
        else:
            directions.append(dual[q[-1]])
    directions.reverse()
    short = Basis(canonical_rows(short_forms[:42]) + canonical_rows(short_forms[42:84]))
    long = Basis(long_forms)
    result = Basis(directions)
    if [len(b.raw) for b in (short, long, result)] != [24, 312, 312]:
        raise ArithmeticError("Unexpected binary dimensions at this window")
    matrices = [[0] * LONG_BITS for _ in range(24)]
    for u, v, w in zip(short_forms, long_forms, directions, strict=True):
        left, right, target = short.coordinates(u), long.coordinates(v), result.coordinates(w)
        for z in positions(target):
            for a in positions(left):
                matrices[a][z] ^= right
    rank_triplets = []
    for first in range(0, len(short_forms), GROUP_SIZE):
        sl = slice(first, first + GROUP_SIZE)
        rank_triplets.append([len(Basis(s[sl]).raw) for s in (short_forms, long_forms, directions)])
    if any(r != [12, 12, 12] for r in rank_triplets):
        raise ArithmeticError("Unexpected dimensions in a 42-gate group")
    return matrices, {"sha256_raw_kmx": digest.hexdigest(),
                      "cx": len(gates) - len(short_forms), "ccx": len(short_forms)}


def inverse(rows):
    n = len(rows)
    augmented = [row | (1 << (n + i)) for i, row in enumerate(rows)]
    for j in range(n):
        pivot = next(i for i in range(j, n) if (augmented[i] >> j) & 1)
        augmented[pivot], augmented[j] = augmented[j], augmented[pivot]
        for i in range(n):
            if i != j and (augmented[i] >> j) & 1:
                augmented[i] ^= augmented[j]
    return [row >> n for row in augmented]


def combine(rows, mask):
    out = 0
    for i in positions(mask):
        out ^= rows[i]
    return out


def compose(left, right):
    return [combine(right, row) for row in left]


def apply(matrix, vector):
    return sum(((row & vector).bit_count() & 1) << i for i, row in enumerate(matrix))


def polynomial_divide(a, b):
    quotient = 0
    while a.bit_length() >= b.bit_length():
        power = a.bit_length() - b.bit_length()
        a ^= b << power
        quotient ^= 1 << power
    return quotient, a


def polynomial_multiply(a, b):
    out = 0
    for i in positions(b):
        out ^= a << i
    return out


def gcd(a, b):
    while b:
        a, b = b, polynomial_divide(a, b)[1]
    return a


def cyclic_basis(generator):
    rng = random.Random(103312)
    for _ in range(256):
        seed = rng.getrandbits(LONG_BITS)
        vector, basis = seed, Basis()
        for _ in range(LONG_BITS):
            if not basis.reduce(vector)[0]:
                break
            basis.add(vector)
            vector = apply(generator, vector)
        if len(basis.raw) == LONG_BITS:
            modulus = (1 << LONG_BITS) ^ basis.coordinates(vector)
            return seed, basis, modulus
    raise ArithmeticError("Failed to find a cyclic vector")


def certify(matrices):
    base_inverse = inverse(matrices[0])
    normalized = [compose(base_inverse, m) for m in matrices]
    generator = normalized[12]
    seed, basis, modulus = cyclic_basis(generator)
    coefficients = []
    for element in normalized:
        if compose(element, generator) != compose(generator, element):
            raise ArithmeticError("Normalized matrix falls outside the cyclic algebra")
        coefficients.append(basis.coordinates(apply(element, seed)))
    if coefficients[0] != 1 or coefficients[12] != 2:
        raise ArithmeticError("Unexpected coordinates of identity or generator")

    def product(a, b):
        return polynomial_divide(polynomial_multiply(a, b), modulus)[1]

    constants = Basis(coefficients[:12])
    multiples = Basis(product(c, 2) for c in constants.raw)
    if len(constants.raw) != 12 or len(Basis(coefficients).raw) != 24:
        raise ArithmeticError("Expected two independent field words")
    for element in coefficients[12:]:
        multiples.coordinates(element)
    for a in constants.raw:
        for b in constants.raw:
            constants.coordinates(product(a, b))
    values = [0]
    for c in constants.raw:
        values += [v ^ c for v in values]
    for c in values[1:]:
        if gcd(c, modulus) != 1:
            raise ArithmeticError("Nonzero candidate field element failed to be a unit")
    for c in values:
        if gcd(1 ^ product(2, c), modulus) != 1:
            raise ArithmeticError("Singular projective slope")

    frobenius = 2
    subfields = {}
    for j in range(1, 25):
        frobenius = product(frobenius, frobenius)
        if 24 % j == 0:
            subfields[j] = gcd(frobenius ^ 2, modulus).bit_length() - 1
    if subfields[24] != LONG_BITS or any(d for j, d in subfields.items() if j < 24):
        raise ArithmeticError("Unexpected degree distribution of the CRT factors")
    return {"gf2_minimal_polynomial_hex": hex(modulus),
            "gf2_minimal_polynomial_degree": LONG_BITS, "irreducible_factor_degrees": [24] * 13,
            "coefficient_field_order": len(values), "all_nonzero_coefficient_inputs_invertible": 2**24 - 1}


def inspect(source):
    receipt = {"parent_kmb_sha256": PARENT_SHA256, "layers": []}
    position = 0
    with source.open("rb") as stream:
        for name, windows in WINDOWS.items():
            for i, (first, last) in enumerate(windows):
                deque(itertools.islice(stream, first - position - 1), maxlen=0)
                matrices, layer = read_layer(itertools.islice(stream, last - first + 1))
                layer.update(certify(matrices))
                layer.update(window=name, layer=i, first_kmx_line=first, last_kmx_line=last)
                receipt["layers"].append(layer)
                position = last
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kmx", type=Path)
    args = parser.parse_args()
    print(json.dumps(inspect(args.kmx), indent=2))
