#!/usr/bin/env python3
"""Exact checks for common_structure.md; no floating-point pass criteria."""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import hashlib
import json
import sympy as s

HERE = Path(__file__).resolve().parent
checks = []


def check(name, condition, detail=None):
    if not bool(condition):
        raise AssertionError(name)
    checks.append({"name": name, "passed": True, "detail": detail})


T = s.diag(s.Rational(1, 4), s.Rational(1, 2))
v = s.Matrix([1, 1])
moments = [(v.T * T**k * v)[0] for k in range(25)]
expected = [s.Rational(2), s.Rational(3, 4), s.Rational(5, 16),
            s.Rational(9, 64), s.Rational(17, 256)]
check("two_mode_first_five_moments", moments[:5] == expected)
delta1 = moments[2] - moments[1] ** 2 / moments[0]
check("one_direction_has_nonzero_escape", delta1 == s.Rational(1, 32))

X = s.Matrix.hstack(v, T * v)
G = X.T * X
B = X.T * T * X
F = X.T * T.T * T * X
C = G.inv() * B
R = T * X - X * C
D = F - B.T * G.inv() * B
check("two_mode_gram_positive", G[0, 0] > 0 and G.det() > 0)
check("finite_closure_actual_residual", R == s.zeros(2))
check("gram_residual_equals_actual_squared", D == R.T * R)
check("gram_closure_zero", D == s.zeros(2))
check("word_closure_nontrivial_power", T**19 * X == X * C**19)

b = s.Matrix(moments[2:4])
c = G.inv() * b
delta2 = moments[4] - (b.T * G.inv() * b)[0]
check("companion_coefficients", c == s.Matrix([-s.Rational(1, 8), s.Rational(3, 4)]))
check("exact_hankel_flatness", delta2 == 0)
for k in range(23):
    check(f"all_future_recurrence_example_{k}",
          moments[k + 2] == c[0] * moments[k] + c[1] * moments[k + 1])

gap_matrix = G / 2 - B
check("sharp_contraction_certificate", gap_matrix ==
      s.Matrix([[s.Rational(1, 4), s.Rational(1, 16)],
                [s.Rational(1, 16), s.Rational(1, 64)]]))
check("sharp_contraction_is_psd", gap_matrix.det() == 0 and gap_matrix.trace() > 0)
too_strong = s.Rational(3, 8) * G - B
check("one_direction_rate_fails_after_acquisition", too_strong.det() < 0)

z = s.symbols("z")
e0 = s.Matrix([1, 0])
resolvent_acquired = (e0.T * G * (z * s.eye(2) - C).inv() * e0)[0]
resolvent_true = (v.T * (z * s.eye(2) - T).inv() * v)[0]
resolvent_expected = (2*z - s.Rational(3,4))/(z*z - s.Rational(3,4)*z + s.Rational(1,8))
check("rational_resolvent_matches_source", s.cancel(resolvent_acquired - resolvent_true) == 0)
check("rational_resolvent_display", s.cancel(resolvent_true - resolvent_expected) == 0)

# A multi-operator core which fails closure gives the precise escaping vector.
A = s.Matrix([[1, 2, 0], [0, 1, 3], [4, 0, 2]])
X2 = s.Matrix([[1, 1], [0, 1], [0, 0]])
G2 = X2.T * X2
B2 = X2.T * A * X2
F2 = X2.T * A.T * A * X2
R2 = A * X2 - X2 * G2.inv() * B2
D2 = F2 - B2.T * G2.inv() * B2
check("nonorthogonal_core_schur_identity", D2 == R2.T * R2)
check("nonorthogonal_core_has_escaping_direction", D2 != s.zeros(2))
check("escaping_image_is_orthogonal_to_core", X2.T * R2 == s.zeros(2))

# Positive small residual does not remove a slow atom.
epsilon = s.symbols("epsilon", positive=True)
p_at_one = (1-s.Rational(1,4))*(1-s.Rational(1,2))
check("small_residual_slow_atom_formula", s.expand(epsilon*p_at_one**2) == s.Rational(9,64)*epsilon)

# Composite arithmetic: finite rank discrepancy produces a factor.
Hn = s.Matrix([[2, 7], [7, 37]])
check("rank_split_determinant", Hn.det() == 25)
check("rank_split_proper_factor", gcd(int(Hn.det()), 35) == 5)


def rank_mod(A, prime):
    M = [[int(x) % prime for x in row] for row in A.tolist()]
    rows, cols = len(M), len(M[0])
    rank = 0
    for col in range(cols):
        pivot = next((i for i in range(rank, rows) if M[i][col]), None)
        if pivot is None:
            continue
        M[rank], M[pivot] = M[pivot], M[rank]
        inv = pow(M[rank][col], -1, prime)
        M[rank] = [(inv*x) % prime for x in M[rank]]
        for i in range(rows):
            if i != rank:
                a = M[i][col]
                M[i] = [(x-a*y) % prime for x,y in zip(M[i], M[rank])]
        rank += 1
        if rank == rows:
            break
    return rank


check("rank_mod_five", rank_mod(Hn,5) == 1)
check("rank_mod_seven", rank_mod(Hn,7) == 2)

# The central finite-field counterexample: all computations mod 5.
Af = s.Matrix([[0,1,2],[1,1,0],[2,0,0]])
vf = s.Matrix([1,0,0])
mf = [int((vf.T * Af**k * vf)[0]) % 5 for k in range(4)]
rf = Af * vf
check("isotropy_matrix_symmetric", Af == Af.T)
check("isotropy_first_four_moments", mf == [1,0,0,1])
check("isotropy_actual_residual_nonzero", any(int(a)%5 for a in rf))
check("isotropy_residual_squared_zero", int((rf.T*rf)[0])%5 == 0)
check("isotropy_hankel_flatness", (mf[2] - mf[1]**2)%5 == 0)
check("isotropy_proposed_recurrence_false", mf[3] != 0)

report_path = HERE / "common_structure.md"
if not report_path.exists():
    report_path = HERE / "RWLC_ARITHMETIC_AND_WAVE_FOUNDATIONS.md"
receipt = {
    "scope": "Exact illustrative rational and modular algebra; general proofs are in common_structure.md.",
    "check_count": len(checks),
    "checks": checks,
    "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "report_sha256": hashlib.sha256(report_path.read_bytes()).hexdigest() if report_path.exists() else None,
    "two_mode_companion": str(C),
    "isotropy_moments_mod_5": mf,
    "rank_split_factor": 5,
}
(HERE / "common_structure_checks.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"checks": len(checks), "passed": True,
                  "receipt": str(HERE / "common_structure_checks.json")}))
