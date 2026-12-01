"""Exact attainable sets on binary rectangular instances, independent of RREF."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from probe_compression import optimal_full


IRREDUCIBLE = [1, 1, 0, 0, 1]  # X^4 + X + 1 over F_2


def row_bits(matrix, a, b):
    return tuple(sum(matrix[i*b+j] << j for j in range(b)) for i in range(a))


def apply_rows(probe, rows, b):
    output = 0
    for i, mask in enumerate(probe):
        row = 0
        for j, value in enumerate(rows):
            if (mask >> j) & 1:
                row ^= value
        output |= row << (b*i)
    return output


def attainable(probe, alphabet, b):
    image = {0}
    for generator in alphabet:
        value = apply_rows(probe, generator, b)
        image |= {x ^ value for x in image}
    return image


def ambient_by_columns(probe, a, b):
    """The columns of the ambient matrix range independently over F_2^a."""
    columns = {tuple((row & column).bit_count() % 2 for row in probe) for column in range(1 << a)}
    alphabet = tuple(sum(bit << (i*b) for i, bit in enumerate(column)) for column in columns)
    return {sum(value << j for j, value in enumerate(selected)) for selected in product(alphabet, repeat=b)}


class FiniteFieldProbeTests(unittest.TestCase):
    def test_all_attainable_sets_and_dependent_rows(self):
        for a, b in ((3, 4), (4, 3)):
            basis = optimal_full(2, a, b, 2, IRREDUCIBLE)
            self.assertEqual(len(basis), 8)
            alphabet = [row_bits(matrix, a, b) for matrix in basis]
            counts = Counter()
            for rows in product(range(1 << a), repeat=2):
                actual = attainable(rows, alphabet, b)
                self.assertEqual(actual, ambient_by_columns(rows, a, b), (a, b, rows))
                counts[len(actual)] += 1
            n = (1 << a) - 1
            self.assertEqual(counts, {1: 1, 1 << b: 3*n, 1 << (2*b): n*(n-1)})
            self.assertEqual(attainable((0, 0), alphabet, b), {0})
            self.assertTrue(all((out & ((1 << b)-1)) == (out >> b)
                                for out in attainable((1, 1), alphabet, b)))

    def test_promoting_one_probe_to_two_loses_outputs(self):
        alphabet = [row_bits(matrix, 3, 4) for matrix in optimal_full(2, 3, 4, 1, IRREDUCIBLE)]
        for row in range(8):
            self.assertEqual(attainable((row,), alphabet, 4), ambient_by_columns((row,), 3, 4))
        smaller = attainable((1, 2), alphabet, 4)
        required = ambient_by_columns((1, 2), 3, 4)
        self.assertEqual((len(smaller), len(required)), (16, 256))
        self.assertIn(1, required - smaller)

    def test_reducibility_degree_and_probe_range(self):
        for modulus, k, reason in (
            ([0, 0, 0, 0, 1], 2, "reducible modulus"),
            ([1, 1, 0, 1], 2, "extension degree"),
            (IRREDUCIBLE, 0, "probe rank"),
            (IRREDUCIBLE, 4, "probe rank"),
        ):
            with self.assertRaisesRegex(ValueError, reason):
                optimal_full(2, 3, 4, k, modulus)


if __name__ == "__main__":
    unittest.main()
