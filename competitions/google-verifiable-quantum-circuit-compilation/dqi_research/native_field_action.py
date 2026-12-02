"""Recover the common binary field action of the 900-qubit decoder's native locator forms."""

from functools import reduce
import operator
import random

NATIVE_BITS = 12
IDENTITY = sum(1 << (13 * j) for j in range(NATIVE_BITS))


def bits(value):
    while value:
        low = value & -value
        yield low.bit_length() - 1
        value ^= low


def apply_rows(rows, word):
    return sum(((row & word).bit_count() & 1) << j for j, row in enumerate(rows))


def combine(rows, word):
    return reduce(operator.xor, (rows[i] for i in bits(word)), 0)


def matrix_rows(matrix):
    return [(matrix >> (12 * j)) & 4095 for j in range(12)]


def compose(left, right):
    vectors = matrix_rows(right)
    return sum(combine(vectors, row) << (12 * j) for j, row in enumerate(matrix_rows(left)))


def power(matrix, exponent):
    result = IDENTITY
    while exponent:
        if exponent & 1:
            result = compose(matrix, result)
        matrix = compose(matrix, matrix)
        exponent >>= 1
    return result


def echelon_insert(row, basis):
    while row:
        j = row.bit_length() - 1
        if j not in basis:
            basis[j] = row
            return
        row ^= basis[j]


def impose_map(forms, images):
    """Transport arbitrary images along exact binary relations among the supplied physical covectors."""
    basis = {}
    for row, image in zip(forms, images, strict=True):
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row, image
                break
            stored, other = basis[pivot]
            row ^= stored
            image ^= other
        else:
            yield image


def recover_field(forms):
    """Find the native intertwining matrices, prove their dimension, and recover a primitive field element."""
    covectors = [value for cell in forms for value in cell]
    rng = random.Random(151)
    constraints = {}
    for _ in range(3):
        sample = rng.getrandbits(900)
        images = (column << (12 * j) for cell in forms
                  for column in [sum(((v & sample).bit_count() & 1) << i for i, v in enumerate(cell))]
                  for j in range(12))
        for equation in impose_map(covectors, images):
            echelon_insert(equation, constraints)
    solutions = []
    for free in sorted(set(range(144)) - constraints.keys()):
        vector = 1 << free
        for j in sorted(constraints):
            if (vector & constraints[j]).bit_count() & 1:
                vector ^= 1 << j
        rows = matrix_rows(vector)
        exact_images = (combine(cell, r) for cell in forms for r in rows)
        if any(impose_map(covectors, exact_images)):
            raise ValueError("A candidate field action failed full covector verification")
        solutions.append(vector)
    if len(solutions) != 12:
        raise ValueError("The source does not carry the expected twelve-dimensional common action")
    family = [0]
    for vector in solutions:
        family += [x ^ vector for x in family]
    primitive = next(x for x in family if power(x, 4095) == IDENTITY
                     and all(power(x, 4095 // p) != IDENTITY for p in (3, 5, 7, 13)))
    generators = [x for x in family if compose(x, x) ^ x == IDENTITY]
    if len(generators) != 2:
        raise ValueError("Expected the two nontrivial GF(4) elements")
    return primitive, generators, len(constraints)
