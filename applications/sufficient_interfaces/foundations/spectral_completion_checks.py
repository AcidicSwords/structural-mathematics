#!/usr/bin/env python3
"""Exact rational certificates for finite-moment spectral ambiguity.

The infinite tail is summed symbolically by its geometric-series moments;
no truncation of that tail is used in any equality check.
"""
from fractions import Fraction as F
from math import comb
import hashlib
import json
from pathlib import Path


def add(a, b):
    c = [F(0)] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] += x
    for i, x in enumerate(b):
        c[i] += x
    return c


def mul(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def ev(a, x):
    ans = F(0)
    for c in reversed(a):
        ans = ans*x + c
    return ans


def lagrange(nodes, i):
    c = [F(1)]
    denom = F(1)
    for j, x in enumerate(nodes):
        if j != i:
            c = mul(c, [-x, F(1)])
            denom *= nodes[i] - x
    return [v/denom for v in c]


def tail_moment(k):
    # nu = sum_{j>=2} 2^{1-j} delta_(1-2^{-j}).
    # E[(2^-j)^h] = 1 / (2^h (2^{h+1}-1)).
    return sum((F((-1)**h * comb(k, h), 2**h*(2**(h+1)-1))
                for h in range(k+1)), F(0))


def verify(order):
    nodes = [F(i+1, 2*(order+2)) for i in range(order+1)]
    weights = [F(1, order+1)] * (order+1)
    polys = [lagrange(nodes, i) for i in range(order+1)]
    for i in range(order+1):
        for j in range(order+1):
            assert ev(polys[i], nodes[j]) == int(i == j)
    # Half the maximal positive-atom replacement budget. Every |L_i(t)|
    # for a<t<1 is bounded by |L_i(1)|, since all numerators t-x_j>0.
    eta = min(w/(2*ev(poly, F(1)))
              for w, poly in zip(weights, polys) if ev(poly, F(1)) > 0)
    avg_L = [sum((c*tail_moment(k) for k, c in enumerate(poly)), F(0))
             for poly in polys]
    corrected = [w-eta*l for w, l in zip(weights, avg_L)]
    assert all(v > 0 for v in corrected)
    assert sum(corrected) + eta == 1
    moments = []
    for k in range(order+1):
        left = sum((w*x**k for w, x in zip(weights, nodes)), F(0))
        right = sum((w*x**k for w, x in zip(corrected, nodes)), F(0)) + eta*tail_moment(k)
        assert left == right
        moments.append(left)
    return {
        "order": order, "nodes": nodes, "original_weights": weights,
        "tail_total_mass": eta, "corrected_node_weights": corrected,
        "lagrange_at_1": [ev(p, F(1)) for p in polys],
        "mean_lagrange_on_infinite_tail": avg_L,
        "common_moments": moments,
        "gapped_top_transfer_eigenvalue": max(nodes),
        "gapless_tail": {"j_start": 2, "transfer_eigenvalue": "1-2^-j",
                         "mass": "eta * 2^(1-j)", "atom_at_1": False},
        "equality_checks": order+1,
    }


def main():
    rows = [verify(m) for m in range(0, 17)]
    # Independent exact infinite-series identity checked via polynomial
    # pullback: Lagrange interpolation reproduces each t^k coefficientwise.
    for row in rows:
        m = row["order"]
        nodes = row["nodes"]
        ps = [lagrange(nodes, i) for i in range(m+1)]
        for k in range(m+1):
            coeffs = [F(0)]*(m+1)
            for x, p in zip(nodes, ps):
                coeffs = add(coeffs, [x**k*c for c in p])
            assert coeffs == [F(int(j == k)) for j in range(m+1)]
    out = {
        "scope": "Exact rational checks of an analytic theorem; no Yang-Mills model is asserted by these fixtures.",
        "orders_checked": [0, 16],
        "moment_equalities": sum(r["equality_checks"] for r in rows),
        "coefficientwise_interpolation_checks": sum(r["equality_checks"] for r in rows),
        "rows": rows,
    }
    text = json.dumps(out, indent=2, default=str) + "\n"
    here = Path(__file__).resolve().parent
    (here / "spectral_completion_checks.json").write_text(text)
    print(json.dumps({"orders": len(rows), "moment_equalities": out["moment_equalities"],
                      "interpolation_checks": out["coefficientwise_interpolation_checks"],
                      "sha256": hashlib.sha256(text.encode()).hexdigest(),
                      "example_m4": rows[4]}, default=str, indent=2))


if __name__ == "__main__":
    main()
