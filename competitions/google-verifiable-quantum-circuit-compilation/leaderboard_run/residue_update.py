"""Compile the two-word projection of a product of DQI residue polynomials."""

import argparse
from functools import cache
import json
from pathlib import Path
import sys

from native_quotient_chart import FieldProducts
from unit_series import lagrange, xor_sum


class ResidueUpdate(FieldProducts):
    """The packed fwalk interpolates products from later sites to one earlier site."""

    def __init__(self, scope, native):
        super().__init__(scope, native)
        self.original = scope["update_residues"]

    @cache
    def factors(self, i, end, c_words):
        native, field = self.native, self.field
        place = native.places[i]
        later = native.places[i + 1 : end]
        n = 2 * len(later)
        modulus = list(native.factors(i + 1, end))
        nodes = list(range(n + 1))
        later_basis = [
            list(native.basis(i + 1, end, j, axis)) for j in range(i + 1, end) for axis in (0, 1)
        ]

        # H = c / m_i mod modulus. Build the input forms on the c coefficient basis.
        quotients = []
        for j in range(c_words):
            c = [0] * j + [1]
            quotients.append(
                native.interp(
                    i + 1, end, [m.quotient(m.reduce(c), m.reduce(place.poly)) for m in later]
                )
            )
        terms = []
        for j, point in enumerate(nodes):
            left = [field.peval(h, point) for h in quotients]
            card = lagrange(nodes, j)
            right = [
                native.pad(field.pmod(native.mul(card, v), modulus), n)[n - 1] for v in later_basis
            ]
            output = native.kmul(place, place.reduce(modulus), (point ^ 1, 1))
            terms.append((left, right, output))

        # All three maps are GF(4096)-linear in each entry. Checking the two
        # input bases identifies the complete tensor, including all word values.
        for j in range(c_words):
            for k, v in enumerate(later_basis):
                expected = place.reduce(field.pmod(native.mul([0] * j + [1], v), modulus))
                actual = tuple(
                    xor_sum(
                        field.mul(field.mul(left[j], right[k]), out[t])
                        for left, right, out in terms
                    )
                    for t in (0, 1)
                )
                if actual != tuple(expected):
                    raise ArithmeticError(f"Incorrect residue tensor at {(i, j, k)}")
        return terms

    def emit(self, b, c, rows, i, end, back):
        m = end - i - 1
        if (2 * m + 1) * 42 >= m * 99:
            return self.original(b, c, rows, i, end, back)
        g = self.g
        chart = g["chart"](len(c), self.native.places[i].d)
        scale = g["tail_scalar"](i, end)
        if not back:
            for row in rows:
                g["transform"](b, row[:2], scale)
        g["transform"](b, c, chart, True)
        for row in rows:
            for term in self.factors(i, end, len(c)):
                self.tensor_term(b, c, row[2 : 2 + 2 * m], row[:2], term)
        g["transform"](b, c, chart)
        if back:
            for row in rows:
                g["transform"](b, row[:2], scale, True)


def audit(fixed_input):
    runs = fixed_input / "runs"
    sys.path[:0] = [
        str(runs / "20261118T033800Z-dqi-block-source"),
        str(runs / "20261118T032100Z-dqi-outer-splice"),
    ]
    import compact_finish
    import held_pencil

    chart = ResidueUpdate({"update_residues": None}, compact_finish)
    rows = []
    for i in range(7):
        m = 7 - i
        n = 2 * m
        terms = chart.factors(i, 8, n + 2)
        source_left, _, _, _ = held_pencil.pencil(i, 8)
        rows.append(
            {
                "remaining_places": m,
                "basis_pairs": (n + 2) * n,
                "direct_field_products": len(terms),
                "published_pencil_field_products": len(source_left) + 1,
                "pairwise_binary_products": 99 * m,
                "pencil_binary_products": 42 * len(terms),
            }
        )
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixed_input", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = json.dumps(audit(args.fixed_input.resolve()), indent=2) + "\n"
    if args.output:
        args.output.write_text(result, encoding="utf-8")
    print(result, end="")
