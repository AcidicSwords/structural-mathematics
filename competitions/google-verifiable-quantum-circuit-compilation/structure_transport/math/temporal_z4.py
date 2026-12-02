"""Exact Z/4 column-module elimination on packed Boolean FUNCTION values.

Data bitplanes index actual input evaluations, never ANF monomials. Witness
bitplanes index ordinary Z/4 coefficients of the submitted physical features.
Those are different modules; arithmetic is coordinatewise in each valid one.
"""
from __future__ import annotations


def add(a, b):
    return a[0] ^ b[0], a[1] ^ b[1] ^ (a[0] & b[0])


def neg(a):
    return a[0], a[1] ^ a[0]


def sub(a, b):
    return a[0] ^ b[0], a[1] ^ b[1] ^ ((~a[0]) & b[0])


class Z4Span:
    def __init__(self):
        self.odd = {}
        self.even = {}
        self.features = []
        self.seen = set()
        self.columns_examined = 0
        self.carry_generators = 0

    def _even_insert(self, value, witness):
        while value:
            pivot = value.bit_length() - 1
            if pivot not in self.even:
                self.even[pivot] = value, witness
                return True
            row, representation = self.even[pivot]
            value ^= row
            witness = sub(witness, representation)
        return False

    def add_column(self, value, feature):
        self.columns_examined += 1
        if value == (0, 0) or value in self.seen:
            return
        self.seen.add(value)
        index = len(self.features)
        self.features.append(feature)
        witness = 1 << index, 0
        was_odd = bool(value[0])
        # Doubling any odd column gives an additional legitimate even column.
        if value[0]:
            self._even_insert(value[0], (0, 1 << index))
        while value[0]:
            pivot = value[0].bit_length() - 1
            if pivot not in self.odd:
                self.odd[pivot] = value, witness
                return
            row, representation = self.odd[pivot]
            value = sub(value, row)
            witness = sub(witness, representation)
        if self._even_insert(value[1], witness) and was_odd:
            self.carry_generators += 1

    def solve(self, value):
        representation = (0, 0)
        while value[0]:
            pivot = value[0].bit_length() - 1
            if pivot not in self.odd:
                return None
            row, witness = self.odd[pivot]
            value = sub(value, row)
            representation = add(representation, witness)
        high = value[1]
        while high:
            pivot = high.bit_length() - 1
            if pivot not in self.even:
                return None
            row, witness = self.even[pivot]
            high ^= row
            representation = add(representation, witness)
        return [(self.features[i], ((representation[0] >> i) & 1) +
                  2 * ((representation[1] >> i) & 1))
                for i in range(len(self.features))
                if (representation[0] | representation[1]) >> i & 1]


def brute_audit():
    """Compare exact generated modules and extracted witnesses on finite cases."""
    import itertools
    import random
    rng = random.Random(441609)
    checked = 0
    for _ in range(80):
        height, width = 3, 4
        columns = [tuple(rng.randrange(4) for _ in range(height)) for _ in range(width)]
        engine = Z4Span()
        for j, column in enumerate(columns):
            engine.add_column((sum((x & 1) << i for i, x in enumerate(column)),
                               sum((x >> 1) << i for i, x in enumerate(column))), j)
        actual = {tuple(sum(c[j] * columns[j][i] for j in range(width)) % 4
                        for i in range(height))
                  for c in itertools.product(range(4), repeat=width)}
        for value in itertools.product(range(4), repeat=height):
            encoded = (sum((x & 1) << i for i, x in enumerate(value)),
                       sum((x >> 1) << i for i, x in enumerate(value)))
            solution = engine.solve(encoded)
            assert (solution is not None) == (value in actual)
            if solution is not None:
                replay = tuple(sum(coef * columns[j][i] for j, coef in solution) % 4
                               for i in range(height))
                assert replay == value
            checked += 1
    return {"status": "PASS_EXACT_Z4_MODULE_ORACLE", "target_cases": checked,
            "random_generator_matrices": 80,
            "scope": "Independent exhaustive finite module and witness comparison; no circuit gain claim."}
