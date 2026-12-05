"""Shared GF(2) receiver-span acquisition with actual-generator provenance.

Rows may be packed truth columns, sparse polynomial supports, or canonical
DAG polynomials. The adapter supplies a common ordered coordinate system:
XOR is addition, truthiness is nonzero, contains tests a coefficient, and
leading returns the largest nonzero coordinate. No semantic completeness or
polynomial-time bound follows from this linear-algebra kernel alone.
"""
from operator import contains


class TaggedSpan:
    def __init__(self, leading, has=contains, order=lambda p: p):
        self.leading = leading
        self.has = has
        self.order = order
        self.pivots = {}
        self.generators = []

    def reduce(self, row):
        """Return (residual, tag), with row = residual XOR selected generators."""
        tag = 0
        for p in sorted(self.pivots, key=self.order, reverse=True):
            if self.has(row, p):
                r, t = self.pivots[p]
                row = row ^ r
                tag ^= t
        return row, tag

    def add(self, row):
        """Retain an actual independent row; return its echelon residual."""
        r, tag = self.reduce(row)
        if r:
            self.pivots[self.leading(r)] = (r, tag ^ (1 << len(self.generators)))
            self.generators.append(row)
        return r

    def rows(self):
        return tuple(self.pivots[p][0] for p in sorted(self.pivots, key=self.order, reverse=True))

    def reconstruct(self, tag, zero):
        if type(tag) is not int or tag < 0 or tag.bit_length() > len(self.generators):
            raise ValueError("tag outside acquired generators")
        while tag:
            bit = tag & -tag
            zero = zero ^ self.generators[bit.bit_length()-1]
            tag ^= bit
        return zero


def packed_span():
    return TaggedSpan(lambda v: v.bit_length()-1, lambda v,p: bool(v >> p & 1))
