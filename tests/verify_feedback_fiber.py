"""Replay the six-state output-feedback realization over Z, F_2, and F_32."""

import json
from itertools import product
from pathlib import Path
import sys

import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.five_row_probes import SEEDS


def realization(s, t):
    seed = sp.Matrix([[sum(c * t**i for i, c in enumerate(entry)) for entry in row]
                      for row in SEEDS[3]])
    # Polynomial form of s^3 H(1+1/s), valid at s=0 as well.
    transformed = seed.applyfunc(lambda h: sum(
        h.coeff(t, i) * (s + 1)**i * s**(3-i) for i in range(4)
    ).expand())
    pivot, other = [4, 0], [1, 2, 3]
    mix = seed.subs(t, 1)[:, other]
    assert seed.subs(t, 1)[:, pivot] == sp.eye(2)
    d = transformed[:, pivot]
    n = (transformed[:, other] - d * mix).applyfunc(sp.expand)
    def coefficient(matrix, i):
        return matrix.applyfunc(lambda entry: entry.coeff(s, i))
    assert coefficient(d, 3) == sp.eye(2) and coefficient(n, 3) == sp.zeros(2, 3)
    identity, zero = sp.eye(2), sp.zeros(2)
    a = sp.BlockMatrix([[-coefficient(d, 2), identity, zero],
                        [-coefficient(d, 1), zero, identity],
                        [-coefficient(d, 0), zero, zero]]).as_explicit()
    b = sp.Matrix.vstack(*(coefficient(n, i) for i in (2, 1, 0)))
    c = sp.Matrix.hstack(identity, zero, zero)
    return seed, d, n, a, b, c


def verify():
    s, t, z = sp.symbols("s t z")
    seed, d, n, a, b, c = realization(s, t)
    # Unit minors certify controllability and observability after reduction in every field.
    controllability_minor = sp.Matrix.hstack(b, a * b).det()
    observability_minor = sp.Matrix.vstack(c, c * a, c * a**2).det()
    assert controllability_minor == observability_minor == 1
    variables = sp.symbols("k0:6")
    generic = sp.Matrix(3, 2, variables)
    closed_loop = a - b * generic * c
    charpoly = closed_loop.charpoly(s).as_expr()
    # Symbolic coefficient identity, including singular plants and arbitrary gains.
    assert sp.Poly(charpoly - (d + n * generic).det(), s, *variables).is_zero
    target = s**6 + s**5
    assert sp.expand(s**6 * (1 + 1/s) - target) == 0
    def observed_binary_gain(values):
        gain = sp.Matrix(3, 2, values)
        actual = (a - b * gain * c).charpoly(s).as_expr()
        return sp.Poly(actual - target, s, modulus=2).is_zero
    binary_hits = sum(observed_binary_gain(v) for v in product(range(2), repeat=6))
    assert binary_hits == 0

    f = sp.Poly(z**5 - 6*z**4 + 3*z**3 + 4*z**2 - 4*z + 1, z, modulus=2)
    assert f.is_irreducible
    def scalar(expr):
        return sp.Poly(expr, z, modulus=2).rem(f).as_expr()
    def inverse(expr):
        return sp.Poly(expr, z, modulus=2).invert(f).as_expr()
    def zero_polynomial(expr, variable):
        return all(scalar(value) == 0 for value in sp.Poly(expr, variable).all_coeffs())
    x = inverse(1-z)
    y = scalar(z * (3*z - 2) * inverse((z-1)**2))
    # An actual constant frame. The last two rows give an identity minor.
    frame = sp.Matrix([[x-z-2, z], [0, -x], [z, -y], [1, 0], [0, 1]]).applyfunc(scalar)
    assert zero_polynomial((seed * frame).det() - t, t)
    chart = (seed.subs(t, 1) * frame).applyfunc(scalar)
    assert scalar(chart.det()) == 1
    # In the chart the frame is [I; K] in the reordered and sheared coordinates.
    # chart.det()=1 makes the adjugate its inverse in this field.
    gain = (frame[[1, 2, 3], :] * chart.adjugate()).applyfunc(scalar)
    assert (gain * chart - frame[[1, 2, 3], :]).applyfunc(scalar) == sp.zeros(3, 2)
    # Substitute the extension gain into the actual closed-loop matrix.
    actual = (a - b * gain * c).charpoly(s).as_expr()
    assert zero_polynomial(actual - target, s)
    return {"states": 6, "gain_shape": [3, 2],
            "controllability_minor": int(controllability_minor),
            "observability_minor": int(observability_minor),
            "symbolic_gain_identity": True, "target": str(target),
            "binary_gains_checked": 64, "binary_target_hits": binary_hits,
            "extension_modulus": str(f.as_expr()),
            "extension_gain": [[str(entry) for entry in row] for row in gain.tolist()]}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
