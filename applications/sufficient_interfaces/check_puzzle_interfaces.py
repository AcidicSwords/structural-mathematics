"""Reproducible exact examples and rejected certificates for puzzle interfaces."""

import itertools
import json
import random
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from puzzle_interfaces import (
    acquire_clique_slack, cut_value, exterior_mul, four_leg_gaussian_residual,
    gaussian_coefficients, laplacian, pfaffian, sign_kernel_candidates,
    verify_cut_certificate,
)

ROOT = Path(__file__).resolve().parent / 'evidence'
ROOT.mkdir(exist_ok=True)
CHECKS = 0


def check(condition):
    global CHECKS
    assert condition
    CHECKS += 1


def asq(x):
    return Q(int(sp.numer(x)), int(sp.denom(x)))


def qmatrix(A):
    return [[asq(x) for x in row] for row in A.tolist()]


def exact_maxcut(n, edges):
    return max(cut_value(edges, signs) for signs in itertools.product((-1, 1), repeat=n))


def stringify(obj):
    if isinstance(obj, Q):
        return str(obj)
    if isinstance(obj, dict):
        return {str(k): stringify(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [stringify(x) for x in obj]
    return obj


def main():
    rng = random.Random(20261209)
    report = {"scope": "Exact source-bound certificates and examples; no universal MAX-CUT solver."}

    # Direct spin sum versus exact Hadamard parity transformation, including
    # nonplanar graphs: parity is always valid; Pfaffian closure has extra scope.
    a, b = sp.symbols("a b")
    triangle_direct = 2 * a**3 + 6 * a * b**2
    triangle_parity = (a+b)**3 + (a-b)**3
    check(sp.expand(triangle_direct-triangle_parity) == 0)
    parity_cases = 0
    for n in range(2, 7):
        possible = list(itertools.combinations(range(n), 2))
        for _ in range(4):
            chosen = rng.sample(possible, min(len(possible), 7))
            edges = [(i, j, rng.randint(1, 5), rng.randint(1, 5)) for i, j in chosen]
            direct = sum((sp.prod(aa if spin[i] == spin[j] else bb
                         for i, j, aa, bb in edges)
                         for spin in itertools.product((0, 1), repeat=n)), sp.Integer(0))
            even_sum = 0
            for labels in itertools.product((0, 1), repeat=len(edges)):
                if any(sum(t for t, (i, j, _, _) in zip(labels, edges)
                           if v in (i, j)) % 2 for v in range(n)):
                    continue
                even_sum += sp.prod(aa-bb if t else aa+bb
                                  for t, (_, _, aa, bb) in zip(labels, edges))
            transformed = sp.Rational(2) ** (n-len(edges)) * even_sum
            check(direct == transformed)
            parity_cases += 1
    report["ising"] = {"triangle": str(triangle_direct), "exact_parity_cases": parity_cases}

    # Compact Gaussian signatures can have maximal boundary flattening rank.
    ranks = []
    for k in range(1, 5):
        N = 2*k
        A = [[Q(0)] * N for _ in range(N)]
        for i in range(k):
            j = N-1-i
            A[i][j] = i+2
            A[j][i] = -(i+2)
        coeff = gaussian_coefficients(A)
        F = sp.Matrix(2**k, 2**k, lambda x, y: coeff.get(x | (y << k), 0))
        check(F.rank() == 2**k)
        L = sp.ones(1)
        R = sp.ones(1)
        for i in range(k):
            L = sp.kronecker_product(L, sp.Matrix([[1, i+1], [0, 1]]))
            R = sp.kronecker_product(R, sp.Matrix([[1, 0], [i+1, 1]]))
        check((L*F*R.T).rank() == 2**k)
        ranks.append({"pairs": k, "parameters": k, "flattening_rank": 2**k})
    report["gaussian_full_rank"] = ranks

    # Four-leg residual is an exact local admissibility and context certificate.
    residual_count = 0
    for _ in range(40):
        c = Q(rng.choice([-3, -2, -1, 1, 2, 3]))
        A = [[Q(0)] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(i+1, 4):
                A[i][j] = Q(rng.randint(-3, 3), rng.randint(1, 3))
                A[j][i] = -A[i][j]
        G = gaussian_coefficients(A, c)
        for defect in [Q(0), Q(rng.randint(1, 5), rng.randint(1, 5))]:
            F = dict(G)
            F[15] = F.get(15, Q(0)) + defect
            residual = four_leg_gaussian_residual(F)
            check(residual["residual_coefficient"] == defect)
            check(residual["gaussian"] == G)
            context = {mask: Q(rng.randint(-4, 4))
                       for mask in range(16) if mask.bit_count() % 2 == 0}
            full = exterior_mul(F, context).get(15, Q(0))
            reduced = exterior_mul(G, context).get(15, Q(0))
            check(full-reduced == defect * context.get(0, Q(0)))
            residual_count += 1
    breaker = {0: Q(2), 3: Q(-1), 12: Q(-1), 15: Q(1)}
    residual = four_leg_gaussian_residual(breaker)
    check(residual["delta"] == 1 and residual["residual_coefficient"] == Q(1, 2))
    check(exterior_mul(breaker, {0: Q(1)}).get(15) == 1)
    check(exterior_mul(residual["gaussian"], {0: Q(1)}).get(15) == Q(1, 2))
    check(four_leg_gaussian_residual({1: Q(1)})["status"] == "OTHER_PARITY")
    check(four_leg_gaussian_residual({3: Q(1)})["status"] == "OTHER_CHART")
    crossing = {0: Q(1), 5: Q(1), 10: Q(1), 15: Q(1)}
    fermionic_crossing = {0: Q(1), 5: Q(1), 10: Q(1), 15: Q(-1)}
    check(four_leg_gaussian_residual(crossing)["delta"] == 2)
    check(four_leg_gaussian_residual(fermionic_crossing)["status"] == "GAUSSIAN")
    check(gaussian_coefficients([[0,0,1,0],[0,0,0,1],[-1,0,0,0],[0,-1,0,0]]) == fermionic_crossing)
    report["four_leg"] = {"exact_residual_cases": residual_count, "breaker": residual,
                           "ordinary_crossing_delta": 2, "fermionic_crossing_delta": 0}

    # Gaussian elimination through an invertible two-mode interior. Check the
    # entire 16-coefficient boundary, not just the final Pfaffian.
    elimination_cases = 0
    for _ in range(30):
        A = sp.zeros(4)
        for i in range(4):
            for j in range(i+1, 4):
                A[i, j] = rng.randint(-3, 3)
                A[j, i] = -A[i, j]
        B = sp.Matrix(4, 2, lambda i, j: rng.randint(-3, 3))
        d = rng.choice([-3, -2, -1, 1, 2, 3])
        D = sp.Matrix([[0, d], [-d, 0]])
        M = A.row_join(B).col_join((-B.T).row_join(D))
        coefficients = gaussian_coefficients(qmatrix(M))
        boundary = {mask: coefficients.get(mask | 48, Q(0)) for mask in range(16)}
        boundary = {mask: value for mask, value in boundary.items() if value}
        S = A+B*D.inv()*B.T
        expected = gaussian_coefficients(qmatrix(S), d)
        check(boundary == expected)
        check(pfaffian(qmatrix(M)) == Q(d)*pfaffian(qmatrix(S)))
        elimination_cases += 1
    report["gaussian_elimination_cases"] = elimination_cases

    # Source-acquired diagonal slack plus parity: exact structured MAX-CUT.
    fans = []
    for k in [1, 2, 3, 4, 5, 50]:
        n = 2*k+1
        cliques = [((0, 2*j+1, 2*j+2), Q(1)) for j in range(k)]
        source = acquire_clique_slack(n, cliques)
        signs = [1] + [-1, 1] * k
        certificate = verify_cut_certificate(source, signs)
        check(certificate["status"] == "OPTIMAL")
        check(certificate["sdp_dual_upper"] == Q(9*k, 4))
        check(certificate["residual_lower"] == Q(k, 4))
        check(certificate["cut"] == 2*k)
        if k <= 5:
            check(exact_maxcut(n, source["edges"]) == certificate["cut"])
        fans.append({"triangles": k, "vertices": n, "edges": 3*k,
                     "implicit_sign_states": 2**n,
                     "cut": certificate["cut"], "sdp": certificate["sdp_dual_upper"],
                     "parity_lower": certificate["residual_lower"]})
    report["triangle_fans"] = fans

    # An altered source or an unattained bound must not receive OPTIMAL.
    source = acquire_clique_slack(3, [((0, 1, 2), 1)])
    damaged = dict(source)
    damaged["F"] = [[1, 1, 2]]
    check(verify_cut_certificate(damaged, [1, 1, -1])["status"] == "REJECT")
    check(verify_cut_certificate(source, [1, 1, 1])["status"] == "OPEN")
    # Rational and integer-content rewrites must keep their valuation scale.
    scaled = dict(source)
    scaled["F"] = [[Q(2, 3)]*3]
    scaled["weights"] = [Q(9, 16)]
    check(verify_cut_certificate(scaled, [1, 1, -1])["residual_lower"] == Q(1, 4))
    scaled["F"] = [[2]*3]
    scaled["weights"] = [Q(1, 16)]
    check(verify_cut_certificate(scaled, [1, 1, -1])["residual_lower"] == Q(1, 4))

    # Shared signs matter: independent local triangle optima need not compose.
    source_all_triples = acquire_clique_slack(5, [(c, 1) for c in itertools.combinations(range(5), 3)])
    balanced = [1, 1, -1, -1, -1]
    loose = verify_cut_certificate(source_all_triples, balanced)
    check(loose["status"] == "OPEN" and loose["combinatorial_upper"] == 20)
    check(exact_maxcut(5, source_all_triples["edges"]) == 18)
    regrouped = acquire_clique_slack(5, [(tuple(range(5)), 3)])
    check(laplacian(5, regrouped["edges"]) == laplacian(5, source_all_triples["edges"]))
    tight = verify_cut_certificate(regrouped, balanced)
    check(tight["status"] == "OPTIMAL" and tight["cut"] == 18)
    report["coupled_rows"] = {"all_triples": loose, "same_graph_regrouped": tight}

    # The exact exposed SDP face can fail to contain any cut at all.
    triangle_slack = sp.ones(3) / 4
    triangle_gram = sp.eye(3)*sp.Rational(3, 2)-sp.ones(3)/2
    check(triangle_slack*triangle_gram == sp.zeros(3))
    check(triangle_gram.eigenvals() == {0: 1, sp.Rational(3, 2): 2})
    kernel_triangle = sign_kernel_candidates(triangle_slack)
    check(kernel_triangle["signs"] == [])
    square = acquire_clique_slack(4, [((0, 1), 2), ((1, 2), 3), ((2, 3), 5), ((3, 0), 7)])
    square_L = sp.Matrix(laplacian(4, square["edges"]))
    square_S = sp.diag(*square["mu"])-square_L/4
    square_face = sign_kernel_candidates(square_S)
    check(square_face["corank"] == 1)
    check(sorted(square_face["signs"]) == [[-1, 1, -1, 1], [1, -1, 1, -1]])
    square_cert = verify_cut_certificate(square, [1, -1, 1, -1])
    check(square_cert["status"] == "OPTIMAL" and square_cert["cut"] == 17)
    report["optimal_face"] = {"triangle": kernel_triangle, "weighted_square": square_face}

    # Fixed integral objective-lattice rounding is a separate exact closure.
    check(Q(9, 4) < 2+1)
    check(Q(45, 4) >= 10+1)  # five-triangle fan needs more than this scalar test
    report["checks"] = CHECKS
    target = ROOT / "puzzle_interfaces_checks.json"
    target.write_text(json.dumps(stringify(report), indent=2)+"\n")
    print(json.dumps({"passed": CHECKS, "receipt": str(target),
                      "fan_50_cut": 100, "same_graph_regrouped_cut": 18}))


if __name__ == "__main__":
    main()
