#!/usr/bin/env python3
"""Exact graded Walsh-response calculus over Z/(2**b).

Physical state space has size 2**k; represented 'moments' are subset sums
m[S] modulo 2**(b-|S|) for |S|<b. Operators are integer linear combinations
of Weyl generators Z_a X_h (phase after XOR translation).

No divisions, floating point, Walsh inversion, or hidden reconstruction of
physical states.  The encoding preserves *all* Walsh character responses and
is closed under the supplied Weyl operator grammar.  The full physical state
is deliberately NOT preserved at even modulus.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations
from collections import defaultdict


def parity(x: int) -> int:
    return x.bit_count() & 1


def sign(x: int) -> int:
    return -1 if parity(x) else 1


def graded_basis(k: int, b: int):
    if k < 0 or b < 1:
        raise ValueError('k>=0, b>=1 required')
    return tuple(sum(1 << j for j in comb)
                 for r in range(min(b, k + 1))
                 for comb in combinations(range(k), r))


@dataclass(frozen=True)
class Grade:
    k: int
    b: int

    @property
    def n(self) -> int:
        return 1 << self.k

    @property
    def modulus(self) -> int:
        return 1 << self.b

    @property
    def basis(self):
        return graded_basis(self.k, self.b)

    @property
    def bits(self) -> int:
        return sum(self.b - s.bit_count() for s in self.basis)

    def normalize(self, c: dict[int, int]) -> dict[int, int]:
        return {s: int(c.get(s, 0)) % (1 << (self.b - s.bit_count()))
                for s in self.basis}

    def impulse(self, x: int):
        if not 0 <= x < self.n:
            raise ValueError('invalid address')
        return {s: int((s & x) == s) for s in self.basis}

    def from_dense(self, vec: list[int]) -> dict[int, int]:
        if len(vec) != self.n:
            raise ValueError('invalid physical state size')
        # Integral Boolean zeta transform m[S] = sum_{x superset S} v(x)
        arr = [int(v) for v in vec]
        for i in range(self.k):
            bit = 1 << i
            for s in range(self.n):
                if not s & bit:
                    arr[s] += arr[s | bit]
        return {s: arr[s] % (1 << (self.b - s.bit_count())) for s in self.basis}

    def character(self, c: dict[int, int], a: int) -> int:
        if not 0 <= a < self.n:
            raise ValueError('invalid character')
        total = 0
        for s in self.basis:
            if (s & a) == s:
                total += (-2) ** s.bit_count() * c[s]
        return total % self.modulus

    def shift(self, c: dict[int, int], h: int) -> dict[int, int]:
        """X_h v(x)=v(x xor h).  No scalar inverses or precision lift."""
        if not 0 <= h < self.n:
            raise ValueError('invalid shift')
        out = {}
        for s in self.basis:
            flipped = s & h
            kept = s ^ flipped
            total = 0
            t = flipped
            while True:
                total += sign(t) * c[kept | t]
                if t == 0:
                    break
                t = (t - 1) & flipped
            out[s] = total % (1 << (self.b - s.bit_count()))
        return out

    def phase(self, c: dict[int, int], a: int) -> dict[int, int]:
        """Z_a v(x)=(-1)^(a.x)v(x); graded subset expansion."""
        if not 0 <= a < self.n:
            raise ValueError('invalid phase')
        out = {}
        for s in self.basis:
            budget = self.b - s.bit_count()
            free = a & ~s
            bits = [1 << j for j in range(self.k) if free & (1 << j)]
            total = 0
            for d in range(min(budget, len(bits) + 1)):
                factor = (-2) ** d
                for comb in combinations(bits, d):
                    t = s
                    for bit in comb:
                        t |= bit
                    total += factor * c[t]
            out[s] = (sign(a & s) * total) % (1 << budget)
        return out

    def operator(self, c: dict[int, int], terms: list[tuple[int, int, int]]) -> dict[int, int]:
        """Apply A=sum_{weight,a,h} weight*Z_a*X_h."""
        result = {s: 0 for s in self.basis}
        for weight, a, h in terms:
            if weight % self.modulus == 0:
                continue
            transformed = self.phase(self.shift(c, h), a)
            for s in self.basis:
                M = 1 << (self.b - s.bit_count())
                result[s] = (result[s] + weight * transformed[s]) % M
        return result


def physical_operator(vec: list[int], terms: list[tuple[int, int, int]], modulus: int):
    """Independent dense-state oracle.  Intended for small k only."""
    n = len(vec)
    return [sum(weight * sign(a & x) * vec[x ^ h] for weight, a, h in terms) % modulus
            for x in range(n)]


def physical_char(vec: list[int], a: int, modulus: int) -> int:
    return sum(sign(a & x) * v for x, v in enumerate(vec)) % modulus


def weyl_product(left: tuple[int, int], right: tuple[int, int]):
    """(Z_a X_h)(Z_c X_d) = (-1)^(c.h) Z_(a xor c) X_(h xor d)."""
    a, h = left
    c, d = right
    return sign(c & h), (a ^ c, h ^ d)


def weyl_word_oracle(stages: list[list[tuple[int, int, int]]], b: int, x0: int,
                     queries: list[int], max_terms: int = 1_000_000):
    """Independent exact operator-word expansion without any moment transforms.

    Only use for checks on moderate numbers of nonzero Weyl monomials.
    It retains signs from the noncommuting multiplication grammar.
    """
    modulus = 1 << b
    acc = {(0, 0): 1}
    work = 0
    peaks = []
    for stage in stages:
        new = defaultdict(int)
        for weight, a, h in stage:
            if weight % modulus == 0:
                continue
            for (c, d), coeff in acc.items():
                signum, key = weyl_product((a, h), (c, d))
                new[key] += weight * coeff * signum
                work += 1
        acc = {key: val % modulus for key, val in new.items() if val % modulus}
        peaks.append(len(acc))
        if len(acc) > max_terms:
            raise RuntimeError('Weyl witness too large for independent check')
    outputs = {q:sum(coeff * sign((q ^ a) & (x0 ^ h))
                      for (a, h), coeff in acc.items()) % modulus for q in queries}
    return outputs, {'peak_weyl_terms': max(peaks, default=0),
                     'final_weyl_terms': len(acc), 'term_multiplications': work}


def full_character_profile_size(k: int, b: int) -> dict:
    g = Grade(k, b)
    n = 1 << k
    return {'k': k, 'b': b, 'physical_coordinates': n,
            'moments': len(g.basis),
            'full_state_bits': n*b,
            'wave_profile_minimal_bits': g.bits,
            'wave_profile_cardinality_power_of_two': g.bits,
            'compression_factor_bits': round(n*b/g.bits, 3)}


if __name__ == '__main__':
    print(full_character_profile_size(20, 4))