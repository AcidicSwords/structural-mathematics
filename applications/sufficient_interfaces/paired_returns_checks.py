"""Exact checks of paired-return and hidden-source contracts.

The general statements are proved in paired_returns.md. No floating-point
eigenvalue or unknown prime factor is used to accept a certificate.
"""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import json
import random
import sympy as sp


def schur(h, boundary):
    a = h[:boundary, :boundary]
    b = h[:boundary, boundary:]
    d = h[boundary:, boundary:]
    return a - b * d.inv() * b.T


def check_paired_source(a, b, d, e, f, delta):
    n, k, l = a.rows, d.rows, f.rows
    zero = sp.zeros(n, l)
    full = a.row_join(b).row_join(zero).col_join(
        b.T.row_join(d).row_join(delta * e)
    ).col_join(zero.T.row_join(delta * e.T).row_join(f))
    dd = d - delta**2 * e * f.inv() * e.T
    s = a - b * dd.inv() * b.T
    s0 = a - b * d.inv() * b.T
    assert schur(full, n) == s
    defect = -delta**2 * b * dd.inv() * e * f.inv() * e.T * d.inv() * b.T
    assert s - s0 == defect
    assert a - b * (d - (-delta)**2 * e * f.inv() * e.T).inv() * b.T == s
    # Actual hidden sources distinguish the signed coupling.
    g = sp.ones(l, 1)
    rhs = sp.zeros(n + k, 1).col_join(g)
    x = full.inv() * rhs
    assert s * x[:n, :] == delta * b * dd.inv() * e * f.inv() * g
    return s, s0


def main():
    rng = random.Random(20261209)
    cases = 0
    for n, k, l in [(1, 1, 1), (1, 2, 2), (2, 2, 1), (2, 3, 2)]:
        for _ in range(12):
            b = sp.Matrix(n, k, lambda i, j: rng.randint(-2, 2))
            e = sp.Matrix(k, l, lambda i, j: rng.randint(-2, 2))
            rd = sp.Matrix(k, k, lambda i, j: rng.randint(-2, 2))
            rf = sp.Matrix(l, l, lambda i, j: rng.randint(-2, 2))
            d, f = rd.T * rd + 20 * sp.eye(k), rf.T * rf + 20 * sp.eye(l)
            a = 20 * sp.eye(n)
            delta = sp.Rational(rng.choice([-2, -1, 1, 2]), 5)
            check_paired_source(a, b, d, e, f, delta)
            cases += 1
    vals = [sp.Matrix([[x]]) for x in (10, 3, 5, 2, 7)]
    s, s0 = check_paired_source(*vals, sp.Rational(1, 2))
    assert s[0] == sp.Rational(277, 34)
    assert s0[0] == sp.Rational(41, 5)
    assert (s - s0)[0] == -sp.Rational(9, 170)
    # Positive zero quadratic coefficient implies exact invisibility of this
    # fixed paired block, not merely vanishing of a finite Taylor prefix.
    for delta in (sp.Rational(-1, 2), sp.Rational(1, 3), sp.Rational(1, 2)):
        zs, zs0 = check_paired_source(sp.Matrix([[4]]), sp.Matrix([[1, 0]]),
                                     sp.diag(3, 5), sp.Matrix([0, 1]),
                                     sp.Matrix([[2]]), delta)
        assert zs == zs0
    arithmetic = []
    assert (1*1 + 2*2) % 5 == 0
    for delta in range(5):
        closed_response = (2 - pow(1-delta*delta*(1+4), -1, 5)) % 5
        assert closed_response == 1
        assert (delta*(1*1 + 2*0)) % 5 == delta
    for p in (2, 3, 5, 7, 11, 13):
        for k in (1, 2, 3):
            delta, modulus = p**k, p**(2*k)
            inv = pow(1-delta*delta, -1, modulus)
            closed = (-delta*delta*inv) % modulus
            sourced = (delta*inv) % modulus
            assert closed == 0
            assert gcd(sourced, modulus) == p**k
            actual_output = delta * pow(1-2*delta*delta, -1, modulus) % modulus
            assert actual_output == sourced
            arithmetic.append({"p": p, "k": k, "modulus": modulus,
                               "closed_defect": closed, "hidden_transfer": sourced,
                               "gcd": gcd(sourced, modulus)})
    result = {"random_exact_block_sources": cases,
              "positive_exact_invisibility_sources": 3,
              "finite_field_isotropic_return_cases": 5,
              "scalar_example": {"response": str(s[0]), "baseline": str(s0[0]),
                                 "defect": str((s-s0)[0]), "hidden_transfer": "3/34"},
              "prime_power_cases": arithmetic,
              "scope": "Exact source identities and fixtures; general proofs in paired_returns.md. Prime-power fixtures illustrate information loss, not acquisition from an unknown factor."}
    path = Path(__file__).resolve().parent / 'evidence/paired_returns_checks.json'
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({"status": "PASS", "exact_block_sources": cases + 4,
                      "prime_power_cases": len(arithmetic),
                      "finite_field_isotropic_cases": 5}))


if __name__ == '__main__':
    main()
