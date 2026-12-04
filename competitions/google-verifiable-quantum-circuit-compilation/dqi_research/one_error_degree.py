"""Exact Boolean extension degree of a later mask on a one-error Reed–Solomon promise."""

import argparse
from itertools import combinations
import json
from pathlib import Path
from random import Random

from syndrome_prefix import Field, moments


def rank(columns):
    basis = {}
    for col in columns:
        while col:
            lead = col.bit_length()
            if lead not in basis:
                basis[lead] = col
                break
            col ^= basis[lead]
    return len(basis)


def frequencies(n, order, k):
    """Normalized exponents modulo the multiplicative order, using a dyadic comb."""
    if k == 0:
        return set()
    scale = 1 << (k - 1)
    inverse = pow(scale, -1, order)
    return {(v * inverse) % order for v in range(scale, n * scale + 1)}


def monomial(n, order, k, s):
    """Moment indices and binary Frobenius exponents realizing a given mask frequency."""
    period = (order + 1).bit_length() - 1
    weights = [1] if k == 1 else [1, 1] + [1 << i for i in range(1, k - 1)]
    scale = sum(weights)
    lo = scale + ((s * scale - scale) % order)
    if lo > n * scale:
        raise ValueError("Frequency outside the degree window")
    rest = lo - scale
    indices = []
    for weight in reversed(weights):
        extra = min(rest // weight, n - 1)
        indices.append(1 + extra)
        rest -= extra * weight
    assert rest == 0
    return [
        (i, (w.bit_length() - 1 - (k - 1)) % period)
        for i, w in zip(indices, reversed(weights), strict=True)
    ]


def small_domain(b, modulus, n):
    f = Field(b, modulus)
    q = 1 << b
    data = [{}] + [{x: a} for x in range(1, q) for a in range(1, q)]
    inputs = [
        sum(int(a) << (b * i) for i, a in enumerate(moments(f, e, n))) for e in data
    ]
    packed = [
        next(((x - 1) * b, a) for x, a in e.items()) if e else (0, 0) for e in data
    ]
    mask_columns = [
        sum(((a << offset) >> j & 1) << i for i, (offset, a) in enumerate(packed))
        for j in range((q - 1) * b)
    ]
    linear = [
        sum(((v >> j) & 1) << i for i, v in enumerate(inputs)) for j in range(n * b)
    ]
    all_terms = [(1 << len(inputs)) - 1]
    rows = []
    for deg in range(1, 9):
        for indices in combinations(range(n * b), deg):
            col = all_terms[0]
            for j in indices:
                col &= linear[j]
            all_terms.append(col)
        dim = rank(all_terms) + rank(mask_columns) - rank([*all_terms, *mask_columns])
        expected = b * len(frequencies(n, q - 1, deg))
        assert dim == expected
        rows.append(dim)
        if dim == rank(mask_columns):
            break
    return dict(
        field=q, moments=n, valid_inputs=len(inputs), exact_mask_dimensions=rows
    )


def full():
    q, n = 4096, 70
    m = q - 1
    f = Field(12, 0x1053)
    rng = Random(6569)
    rows = []
    for k in range(1, 8):
        window = frequencies(n, m, k)
        assert len(window) == min(m, (n - 1) * (1 << (k - 1)) + 1)
        for s in sorted(window):
            factors = monomial(n, m, k, s)
            assert sum(1 << p for i, p in factors) % m == 1
            assert sum(i * (1 << p) for i, p in factors) % m == s
            # Independent physical evaluation in the organizer polynomial basis.
            site = rng.randrange(1, q)
            amplitude = rng.randrange(1, q)
            z = 1
            for i, p in factors:
                value = int(f.exp[(int(f.log[amplitude]) + i * int(f.log[site])) % m])
                z = int(f.multiply(z, f.frobenius(value, 1 << p)))
            assert z == f.exp[(int(f.log[amplitude]) + s * int(f.log[site])) % m]
        rows.append(
            dict(
                degree=k,
                frequencies=len(window),
                binary_mask_dimension=12 * len(window),
            )
        )
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = dict(
        small_truth_table_rank=[
            small_domain(*v)
            for v in ((2, 7, 2), (3, 11, 2), (3, 11, 4), (4, 19, 3), (4, 19, 4))
        ],
        competition=full(),
    )
    with args.output.open("x", encoding="utf-8", newline="\n") as out:
        json.dump(result, out, indent=2)
        out.write("\n")
