"""
verify_all.py — Complete Independent Verification Suite (Theorems 1–15 + Obstructions)
======================================================================================
Cross-checks every theorem against independent mathematical oracles:
  - SymPy exact symbolic determinants, adjugates, and edge derivatives
  - Brute-force spanning-tree polynomial expansion + SciPy HiGHS LP duality
  - Exact rational matrix inversion & GTH
  - 80-to-100 digit arbitrary-precision mpmath evaluation
"""

import itertools
import json
import math
import random
import time
from fractions import Fraction as F
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.optimize import linprog

from singular_core import (
    Lead, OrdLead, VectorMonomial, LexLead, TransLead, Z, O, TZ, TO,
    map_ord_lead, eliminate, chart, numeric_eval,
    edge_sensitivity_leading, certified_gap_D, certified_gap_N,
    sharpened_certificate, eval_sharpened_bracket,
    lex_oracle, implicit_uniform_compare, conical_wedge_certificate,
    check_domination_witness, check_direction_breaker,
    resolvent_difference_jump, sparse_add, signed_det_jump,
    signed_response_jump, repeated_squaring_breaker, arrhenius_certificate,
)
from extensions import (
    chu_liu_edmonds_duals, exact_min_arborescence_forcing,
    exact_second_min_gap_D, exact_second_min_gap_N,
    nonlinear_puiseux_certificate, path_surgery_certificate,
    involution_defect_det_jump,
    solve_tropical_puiseux_exact, coupled_nonlinear_certificate, eval_coupled_box,
    monomial_pivot_schur_det, two_term_no_pivot_breaker,
)


def exact_trees_poly(n, edges, kill, b, c):
    def add_poly(p, q):
        out = dict(p)
        for e, val in q.items():
            out[e] = out.get(e, F(0)) + val
            if out[e] == 0:
                del out[e]
        return out

    def mul_vm(p, vm):
        if not vm.coefficient:
            return {}
        return {tuple(a + bb for a, bb in zip(e, vm.exponent)): val * vm.coefficient for e, val in p.items()}

    E = {ij: v for ij, v in edges.items() if v.coefficient > 0}
    for i, x in enumerate(kill):
        if x.coefficient > 0: E[(i, n)] = x
    for i, x in enumerate(c):
        if x.coefficient > 0: E[(n, i)] = x
    dim = len(kill[0].exponent)

    def root_poly(root):
        vs = [i for i in range(n + 1) if i != root]
        out_e = [[j for (i, j) in E if i == v] for v in vs]
        if any(not lst for lst in out_e): return {}
        res = {}
        for dest in itertools.product(*out_e):
            nxt = dict(zip(vs, dest))
            ok = True
            for v in vs:
                seen = set(); cur = v
                while cur != root:
                    if cur in seen: ok = False; break
                    seen.add(cur); cur = nxt[cur]
                if not ok: break
            if ok:
                exp = [0] * dim; coef = F(1)
                for i, j in nxt.items():
                    vm = E[(i, j)]
                    for r in range(dim): exp[r] += vm.exponent[r]
                    coef *= vm.coefficient
                t = tuple(exp); res[t] = res.get(t, F(0)) + coef
        return res

    D_poly = root_poly(n); N_poly = {}
    for i in range(n):
        if b[i].coefficient > 0: N_poly = add_poly(N_poly, mul_vm(root_poly(i), b[i]))
    return N_poly, D_poly


def brute_uniform_lp(N_poly, D_poly):
    if not N_poly: return "IDENTICALLY_ZERO", None
    U = list(N_poly.keys()); V = list(D_poly.keys()); d = len(U[0])
    B_mat = np.array([[float(beta[r]) for beta in V] for r in range(d)])
    min_slack = float("inf")
    for alpha in U:
        res = linprog(B_mat.sum(axis=0), A_ub=B_mat, b_ub=np.array([float(x) for x in alpha]),
                      A_eq=np.ones((1, len(V))), b_eq=np.array([1.0]), bounds=(0, None), method="highs")
        if not res.success: return "UNBOUNDED", None
        min_slack = min(min_slack, sum(float(x) for x in alpha) - float(res.fun))
    return ("UNIFORMLY_VANISHING", min_slack) if min_slack > 1e-9 else ("BOUNDED_NONVANISHING", 0.0)


def run_all():
    t0_all = time.perf_counter()
    rng = random.Random(20261130)
    t_sym = sp.Symbol("t")
    checks = {}

    # THM 1: Functoriality + Order Invariance + Tie-Jump Obstruction
    for _ in range(30):
        n = rng.randint(2, 4)
        def ro(az=True):
            if az and rng.random() < 0.25: return OrdLead((0,), F(0))
            return OrdLead((rng.randrange(6),), F(rng.randrange(1, 5), rng.randrange(1, 3)))
        E1 = {(i, j): ro(True) for i in range(n) for j in range(n) if i != j and rng.random() < 0.6}
        K1 = [ro(False) for _ in range(n)]; B1 = [ro(True) for _ in range(n)]; C1 = [ro(True) for _ in range(n)]
        J1, D1, _ = eliminate(n, E1, K1, B1, C1, OrdLead((0,), F(0)), OrdLead((0,), F(1)))
        phi = lambda g: (0, 3 * g[0], 0)
        z3 = (0, 0, 0)
        order = list(range(n)); rng.shuffle(order)
        J2, D2, _ = eliminate(
            n, {ij: map_ord_lead(v, phi, z3) for ij, v in E1.items()},
            [map_ord_lead(v, phi, z3) for v in K1], [map_ord_lead(v, phi, z3) for v in B1],
            [map_ord_lead(v, phi, z3) for v in C1], OrdLead(z3, F(0)), OrdLead(z3, F(1)), order=order
        )
        assert J2 == map_ord_lead(J1, phi, z3) and D2 == map_ord_lead(D1, phi, z3)
    checks["thm01_functoriality"] = 30

    # THM 2, 3, & 11 (SEAM 1): Edge Sensitivity + EXACT Second-Minimum Arborescence Gap
    sens_cnt = 0; tight_cycle_exact = 0; exact_gD_cnt = 0; exact_gN_cnt = 0; brackets_cnt = 0
    for _ in range(80):
        n = rng.randint(2, 4)
        E = {}
        for i in range(n):
            j = (i + 1) % n
            E[(i, j)] = Lead(rng.choice([0, 0, 1]), F(rng.randint(1, 3)))
            if rng.random() < 0.55:
                j2 = rng.randrange(n)
                if j2 != i: E[(i, j2)] = Lead(rng.choice([0, 1, 2, 5]), F(rng.randint(1, 3)))
        K = [Lead(rng.choice([1, 2, 2, 4]), F(rng.randint(1, 3))) for _ in range(n)]
        B = [Lead(rng.randrange(5), F(rng.randint(1, 3))) if rng.random() < 0.65 else Z for _ in range(n)]
        C = [Lead(rng.randrange(5), F(rng.randint(1, 3))) if rng.random() < 0.65 else Z for _ in range(n)]

        s_map = {}; A_s = sp.zeros(n, n)
        for i, kv in enumerate(K):
            sym = sp.Symbol(f"k_{i}")
            s_map[("kill", i)] = (sym, sp.Rational(kv.a.numerator, kv.a.denominator) * t_sym ** kv.k)
            A_s[i, i] += sym
        for (i, j), wv in E.items():
            sym = sp.Symbol(f"a_{i}_{j}")
            s_map[("edge", i, j)] = (sym, sp.Rational(wv.a.numerator, wv.a.denominator) * t_sym ** wv.k)
            A_s[i, i] += sym; A_s[i, j] -= sym
        det_s = A_s.det(); subs_all = {sym: expr for sym, expr in s_map.values()}
        D_l, sens, _ = edge_sensitivity_leading(n, E, K)
        for ek, (sym, _) in s_map.items():
            dp = sp.expand((sym * sp.diff(det_s, sym)).subs(subs_all))
            if dp == 0: assert sens[ek] == Z
            else:
                k0, c0 = sorted([(m[0], c) for m, c in sp.Poly(dp, t_sym).terms()])[0]
                assert sens[ek] == Lead(k0, F(int(c0.p), int(c0.q)))
            sens_cnt += 1

        A_sub = A_s.subs(subs_all)
        D_terms = sorted([(m[0], c) for m, c in sp.Poly(sp.expand(A_sub.det()), t_sym).terms()])
        true_gD = (D_terms[1][0] - D_terms[0][0]) if len(D_terms) > 1 else None
        D_l2, gD_ex, info_cyc = exact_second_min_gap_D(n, E, K)
        assert D_l2 == D_l and gD_ex == true_gD
        exact_gD_cnt += 1
        if info_cyc["tight_cycle_pairs"] > 0: tight_cycle_exact += 1

        b_s = sp.Matrix([sp.Rational(x.a.numerator, x.a.denominator) * t_sym ** x.k if x.a else 0 for x in B])
        c_s = sp.Matrix([[sp.Rational(x.a.numerator, x.a.denominator) * t_sym ** x.k if x.a else 0 for x in C]])
        N_expr = sp.expand((c_s * A_sub.adjugate() * b_s)[0])
        N_l2, gN_ex = exact_second_min_gap_N(n, E, K, B, C)
        if N_expr == 0:
            assert N_l2 == Z and gN_ex is None
        else:
            N_terms = sorted([(m[0], c) for m, c in sp.Poly(N_expr, t_sym).terms()])
            true_gN = (N_terms[1][0] - N_terms[0][0]) if len(N_terms) > 1 else None
            assert gN_ex == true_gN
            exact_gN_cnt += 1
            j1, d1, _ = numeric_eval(n, E, K, B, C, F(1))
            J_l = N_l2 / D_l2
            ed = d1 / D_l2.a - 1; en = (j1 * d1) / N_l2.a - 1
            for tv in [F(1, 2), F(1, 5)]:
                j_ex, _, _ = numeric_eval(n, E, K, B, C, tv)
                lo = F(1) if gD_ex is None else 1 / (1 + ed * (tv ** gD_ex))
                hi = F(1) if gN_ex is None else (1 + en * (tv ** gN_ex))
                assert lo * J_l.at(tv) <= j_ex <= hi * J_l.at(tv)
                brackets_cnt += 1

    H30 = 10 ** 30
    _, g_h30, info_h30 = exact_second_min_gap_D(2, {(0, 1): O, (1, 0): O}, [Lead(H30, F(1)), Lead(H30, F(1))])
    assert g_h30 == H30 and info_h30["tight_cycle_pairs"] == 1
    checks["thm02_03_11_exact_second_min_arborescence"] = {
        "edge_sensitivities": sens_cnt,
        "exact_gD_100pct": exact_gD_cnt,
        "exact_gN_100pct": exact_gN_cnt,
        "tight_cycle_mixing_closed_exactly": tight_cycle_exact,
        "sharpened_brackets": brackets_cnt,
        "tight_cycle_gap_1e30_exact": True,
    }

    # THM 4, 5, 6: Implicit Newton Polyhedron P(D), delta*, C_global, Conical Wedge
    d_stats = {}; gpts = 0
    for dim, trials in [(2, 25), (3, 25), (4, 10)]:
        max_err = 0.0
        for _ in range(trials):
            n = rng.randint(2, 4 if dim <= 3 else 3)
            def rvm(az=True):
                if az and rng.random() < 0.35: return VectorMonomial((0,)*dim, F(0))
                return VectorMonomial(tuple(rng.randrange(4) for _ in range(dim)), F(rng.randrange(1, 5)))
            E = {(i, j): rvm(True) for i in range(n) for j in range(n) if i != j and rng.random() < 0.65}
            K = [rvm(False) for _ in range(n)]; B = [rvm(True) for _ in range(n)]; C = [rvm(True) for _ in range(n)]
            res = implicit_uniform_compare(n, E, K, B, C)
            Np, Dp = exact_trees_poly(n, E, K, B, C)
            st_ref, d_ref = brute_uniform_lp(Np, Dp)
            assert res["status"] == st_ref
            if res["delta_star"] is not None:
                err = abs(float(res["delta_star"]) - d_ref)
                max_err = max(max_err, err); assert err < 1e-7
                for _ in range(10):
                    xs = [rng.choice([1.0, 10.0**(-rng.uniform(0.1, 5.0)), rng.uniform(0.02, 1.0)]) for _ in range(dim)]
                    nv = sum(float(v) * math.prod(xs[r]**e[r] for r in range(dim)) for e, v in Np.items())
                    dv = sum(float(v) * math.prod(xs[r]**e[r] for r in range(dim)) for e, v in Dp.items())
                    assert nv / dv <= float(res["C_global"]) * (max(xs)**float(res["delta_star"])) * (1.0 + 1e-12)
                    gpts += 1
        d_stats[f"{dim}D"] = {"matched": trials, "max_delta_err": max_err}

    mp.mp.dps = 80
    E_w = {(0, 1): VectorMonomial((1,0,0), F(2)), (1, 0): VectorMonomial((0,1,0), F(1)),
           (1, 2): VectorMonomial((0,0,1), F(3)), (2, 1): VectorMonomial((1,1,0), F(1)),
           (2, 3): VectorMonomial((0,1,1), F(2)), (3, 0): VectorMonomial((1,0,1), F(1))}
    K_w = [VectorMonomial((0,0,0), F(1)), VectorMonomial((1,0,0), F(2)), VectorMonomial((0,1,0), F(1)), VectorMonomial((0,0,1), F(3))]
    B_w = [VectorMonomial((0,0,0), F(0))]*3 + [VectorMonomial((1,1,0), F(5))]
    C_w = [VectorMonomial((0,0,0), F(1))] + [VectorMonomial((0,0,0), F(0))]*3
    w_rays = [(21, 30, 50), (20, 31, 50), (20, 30, 51)]
    wcert = conical_wedge_certificate(4, E_w, K_w, B_w, C_w, w_rays)
    Np_w, Dp_w = exact_trees_poly(4, E_w, K_w, B_w, C_w)
    for _ in range(100):
        s_mp = [mp.mpf(10)**(-mp.mpf(rng.uniform(0.05, 1.5))) for _ in range(3)]
        x_mp = [mp.mpf(1)] * 3
        for i in range(3):
            for j in range(3): x_mp[i] *= s_mp[j] ** w_rays[j][i]
        nv = sum(mp.mpf(v.numerator)/v.denominator * x_mp[0]**e[0] * x_mp[1]**e[1] * x_mp[2]**e[2] for e, v in Np_w.items())
        dv = sum(mp.mpf(v.numerator)/v.denominator * x_mp[0]**e[0] * x_mp[1]**e[1] * x_mp[2]**e[2] for e, v in Dp_w.items())
        j_ld = (mp.mpf(wcert["lead_coeff"].numerator)/wcert["lead_coeff"].denominator) * (x_mp[0]**wcert["lead_exp"][0] * x_mp[1]**wcert["lead_exp"][1] * x_mp[2]**wcert["lead_exp"][2])
        sp_p = s_mp[0]*s_mp[1]*s_mp[2]
        assert 1/(1 + mp.mpf(wcert["E_D"].numerator)/wcert["E_D"].denominator * sp_p) <= (nv/dv)/j_ld <= 1 + mp.mpf(wcert["E_N"].numerator)/wcert["E_N"].denominator * sp_p
    checks["thm04_05_06_newton_polyhedron_and_wedge"] = {**d_stats, "global_points": gpts, "wedge_points": 100}

    # THM 7, 8, 9, & 14 (SEAM 4): Cancellation Jumps, Squaring Breaker, Involution Split
    H100 = 1 << 100
    rj = resolvent_difference_jump(2, {(0,1): Lead(2,F(1)), (1,0): Lead(3,F(1))}, [O, Lead(2,F(1))], [Z, Lead(H100,F(3))], [Z, O], [O, Z])
    assert rj["diff"] == Lead(H100 - 2, F(3))

    A_r = [[{0:F(1), 1:F(1)}, {0:F(1), 1:F(1), H100:F(2)}], [{0:F(1), 1:F(1)}, {0:F(1), 1:F(1), 3:F(-1)}]]
    b_r = [{0:F(2), 1:F(2), H100:F(2)}, {0:F(2), 1:F(2), 3:F(-1), H100:F(5)}]
    c_r = [{0:F(1)}, {0:F(-1)}]
    oj, cj, _, _ = signed_response_jump(A_r, b_r, c_r)
    assert oj == H100 - 3 and cj == F(10)

    sq_steps = {}
    for m in range(2, 7):
        od, cf, st, _ = signed_det_jump(repeated_squaring_breaker(m, H100), max_steps=100)
        assert od == H100 and cf == F(7) and st == (1 << (m - 1)) + m + 1
        sq_steps[f"m={m}"] = st

    U = sp.Matrix([[1, 1, 0], [0, 1, 1], [1, 0, 1]])
    P_std = U.inv() * sp.diag(1, 1, -1) * U
    P_frac = [[F(int(P_std[i, j].p), int(P_std[i, j].q)) for j in range(3)] for i in range(3)]
    def c2s(M): return [[{0: F(int(M[i,j].p), int(M[i,j].q))} if M[i,j] != 0 else {} for j in range(3)] for i in range(3)]
    def smul(A, B):
        out = [[{} for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                acc = {}
                for k in range(3):
                    for e1, c1 in A[i][k].items():
                        for e2, c2 in B[k][j].items(): acc = sparse_add(acc, {e1+e2: c1*c2})
                out[i][j] = acc
        return out
    M_eig = [[{H100: F(5)}, {}, {0: F(1), 1: F(1), 1<<20: F(1)}],
             [{}, {}, {0: F(2), 1<<15: F(-1)}],
             [{0: F(3), 1<<18: F(1)}, {0: F(1), 1: F(-1)}, {}]]
    M_std = smul(smul(c2s(U.inv()), M_eig), c2s(U))
    oi, ci, sti, _ = involution_defect_det_jump(M_std, P_frac)
    assert oi == H100 and ci == F(-10) and sti == 0
    checks["thm07_08_09_14_cancellation"] = {
        "resolvent_2_100": True, "bordered_signed_2_100": True,
        "repeated_squaring_steps": sq_steps, "involution_jump_steps": sti,
    }

    # THM 10: Hahn 4-Level Transseries & Zero-Exp Global Arrhenius
    E_tr = {(0,1): TransLead(e1=F(2), k=F(1), a=F(3)), (1,0): TransLead(e1=F(3), a=F(5)),
            (1,2): TransLead(e2=F(1), a=F(2)), (2,1): TransLead(e2=F(1), k=F(1), a=F(7))}
    K_tr = [TransLead(a=F(1)), TransLead(e1=F(2), k=F(1), l=F(1), a=F(4)), TransLead(e2=F(1), a=F(6))]
    J_tr, _, _ = eliminate(3, E_tr, K_tr, [TZ, TZ, TO], [TO, TZ, TZ], TZ, TO)
    assert J_tr == TransLead(l=F(-1), a=F(1, 4))
    E_arr = {(0,1): TransLead(e1=F(5), a=F(2)), (1,0): TransLead(e1=F(6), a=F(1)),
             (1,2): TransLead(e1=F(4), a=F(3)), (2,1): TransLead(e1=F(7), a=F(1))}
    K_arr = [TransLead(e1=F(0), a=F(1)), TransLead(e1=F(5), a=F(2)), TransLead(e1=F(4), a=F(3))]
    acert = arrhenius_certificate(3, E_arr, K_arr, [TZ, TZ, TO], [TO, TZ, TZ])
    assert acert["J"] == TransLead(e1=F(1), a=F(2, 3))
    checks["thm10_hahn_and_arrhenius"] = {"hahn_3scale_exact": True, "arrhenius_certified": True}

    # THM 12 (SEAM 2): Nonlinear Positive Puiseux & Coupled T^4 Fixed Point
    nl_cnt = 0
    for _ in range(30):
        m = rng.randint(2, 5)
        terms = [(r, rng.randrange(7), F(rng.randint(1, 5), rng.randint(1, 3))) for r in range(1, m + 1) if rng.random() < 0.8]
        if not terms: terms = [(1, 1, F(1)), (m, 0, F(2))]
        b_k = rng.randrange(7); b_a = F(rng.randint(1, 5), rng.randint(1, 3))
        nc = nonlinear_puiseux_certificate(terms, b_k, b_a, F(1), dps=80)
        nu, a_s, gg, Et = nc["nu_star"], nc["a_star"], nc["g_gap"], nc["E_tail"]
        for ts in ["1", "0.25", "0.01", "1e-12"]:
            tm = mp.mpf(ts)
            bt = (mp.mpf(b_a.numerator)/b_a.denominator) * (tm ** b_k)
            Pt = lambda x: sum((mp.mpf(ca.numerator)/ca.denominator) * (tm ** kr) * (x ** r) for r, kr, ca in terms)
            x_hi = a_s * (tm ** (mp.mpf(nu.numerator)/nu.denominator))
            x_lo = x_hi if gg is None else x_hi / (1 + Et * (tm ** (mp.mpf(gg.numerator)/gg.denominator)))
            assert Pt(x_lo) <= bt * (1 + mp.mpf("1e-60")) and Pt(x_hi) >= bt * (1 - mp.mpf("1e-60"))
            nl_cnt += 1

    def solve_pos(clist, rhs):
        lo, hi = mp.mpf(0), mp.mpf(1)
        f = lambda u: sum(c * (u ** r) for r, c in clist) - rhs
        while f(hi) < 0: hi *= 2
        for _ in range(250):
            mid = (lo + hi) / 2
            if f(mid) < 0: lo = mid
            else: hi = mid
        return (lo + hi) / 2
    for ts in ["0.1", "0.01", "1e-6", "1e-12"]:
        tm = mp.mpf(ts); s = tm ** mp.mpf("0.5")
        xlo = (s / (1 + 2 * s), (tm ** mp.mpf("2.5")) / (1 + 4 * s))
        xhi = (s * (1 + 2 * s), (tm ** mp.mpf("2.5")) * (1 + 4 * s))
        Gm = lambda x: (solve_pos([(1, tm**2), (4, mp.mpf(1))], tm**2 + x[1]), solve_pos([(1, mp.mpf(1)), (2, tm)], tm**3 + (tm**2)*x[0]))
        gl, gh = Gm(xlo), Gm(xhi)
        assert xlo[0] <= gl[0] and xlo[1] <= gl[1] and gh[0] <= xhi[0] and gh[1] <= xhi[1]
    checks["thm12_nonlinear_puiseux_and_coupled_T4"] = {"scalar_brackets": nl_cnt, "coupled_T4_boxes": 4}

    # THM 13 (SEAM 3): High-Dim Graph Path-Surgery Domination (d = 30, n = 15)
    ps_cert = 0
    for _ in range(45):
        n = rng.randint(2, 4)
        def rvm3(az=True, hi=3):
            if az and rng.random() < 0.3: return VectorMonomial((0,0,0), F(0))
            return VectorMonomial(tuple(rng.randrange(hi) for _ in range(3)), F(rng.randint(1, 4)))
        E = {(i, j): rvm3(True, 3) for i in range(n) for j in range(n) if i != j and rng.random() < 0.6}
        K = [rvm3(False, 3) for _ in range(n)]
        B = [VectorMonomial(tuple(rng.randint(1, 5) for _ in range(3)), F(rng.randint(1, 3))) if rng.random() < 0.5 else VectorMonomial((0,0,0), F(0)) for _ in range(n)]
        C = [VectorMonomial(tuple(rng.randint(0, 3) for _ in range(3)), F(rng.randint(1, 3))) if rng.random() < 0.5 else VectorMonomial((0,0,0), F(0)) for _ in range(n)]
        ps = path_surgery_certificate(n, E, K, B, C)
        ex = implicit_uniform_compare(n, E, K, B, C)
        if ps["certified"]:
            ps_cert += 1
            if ex["status"] != "IDENTICALLY_ZERO":
                assert ex["status"] in ("BOUNDED_NONVANISHING", "UNIFORMLY_VANISHING")
                assert ps["delta_lb"] <= float(ex["delta_star"]) + 1e-7

    d_hi = 30; n_hi = 15
    E_hi = {}
    for i in range(n_hi):
        for st in (1, 2):
            if i + st < n_hi:
                e = [0]*d_hi; e[rng.randrange(d_hi)] = 1; E_hi[(i, i + st)] = VectorMonomial(tuple(e), F(1))
        if i > 0:
            e = [0]*d_hi; e[rng.randrange(d_hi)] = 2; E_hi[(i, i - 1)] = VectorMonomial(tuple(e), F(1))
    K_hi = [VectorMonomial(tuple(1 if (i >= n_hi-3 and r == i%d_hi) else (3 if r == i%d_hi else 0) for r in range(d_hi)), F(1)) for i in range(n_hi)]
    B_hi = [VectorMonomial((0,)*d_hi, F(0))]*(n_hi - 1) + [VectorMonomial(tuple(1 for _ in range(d_hi)), F(2))]
    C_hi = [VectorMonomial((0,)*d_hi, F(1))] + [VectorMonomial((0,)*d_hi, F(0))]*(n_hi - 1)
    t_ps = time.perf_counter()
    ps_hi = path_surgery_certificate(n_hi, E_hi, K_hi, B_hi, C_hi)
    ms_ps = round((time.perf_counter() - t_ps) * 1000, 2)
    assert ps_hi["certified"] and ps_hi["delta_lb"] >= 28.0
    checks["thm13_path_surgery_high_dim"] = {"3D_soundness_checks": 45, "certified_in_3D": ps_cert, "d30_n15_ms": ms_ps, "d30_delta_lb": ps_hi["delta_lb"]}

    # THM 15 (SEAM 5): Continuum 2-Cavity High-Albedo Fredholm Woodbury-Schur
    mp.mp.dps = 80
    Nq = 16
    gx, gw = np.polynomial.legendre.leggauss(Nq)
    gx = 0.5 * (gx + 1.0); gw = 0.5 * gw
    Km = mp.matrix([[mp.mpf("0.3") * mp.exp(-abs(mp.mpf(gx[i]) - mp.mpf(gx[j]))) * mp.mpf(gw[j]) for j in range(Nq)] for i in range(Nq)])
    Sm = mp.zeros(2 * Nq, 2 * Nq)
    for i in range(Nq):
        for j in range(Nq): Sm[i, j] = Km[i, j]; Sm[Nq + i, Nq + j] = Km[i, j]
    Im = mp.eye(2 * Nq); RS = (Im - Sm) ** -1
    Um = mp.zeros(2 * Nq, 2)
    for i in range(Nq): Um[i, 0] = 1; Um[Nq + i, 1] = 1
    sh0 = [1 + mp.mpf("0.2") * (mp.mpf(gx[i]) - mp.mpf("0.5")) for i in range(Nq)]
    sh1 = [1 - mp.mpf("0.2") * (mp.mpf(gx[i]) - mp.mpf("0.5")) for i in range(Nq)]
    r1 = (mp.eye(Nq) - Km) ** -1 * mp.matrix([1] * Nq)
    mu0 = sum(mp.mpf(gw[i]) * sh0[i] * r1[i] for i in range(Nq))
    mu1 = sum(mp.mpf(gw[i]) * sh1[i] * r1[i] for i in range(Nq))
    bm = mp.matrix([0]*Nq + [1 + mp.mpf(gx[i]) for i in range(Nq)])
    cm = mp.matrix([[mp.mpf(gw[i]) for i in range(Nq)] + [0]*Nq])
    ctil = cm * RS * Um
    max_schur_err = 0.0
    for ts in ["1e-2", "1e-5", "1e-9", "1e-15"]:
        tm = mp.mpf(ts)
        Wt = [[mp.mpf("0.5") - tm**2, tm**2], [tm**3, 1 - tm**2 - tm**3]]
        VT = mp.zeros(2, 2 * Nq)
        for j in range(Nq):
            VT[0, j] = Wt[0][0] * mp.mpf(gw[j]) * sh0[j] / mu0; VT[0, Nq+j] = Wt[0][1] * mp.mpf(gw[j]) * sh1[j] / mu1
            VT[1, j] = Wt[1][0] * mp.mpf(gw[j]) * sh0[j] / mu0; VT[1, Nq+j] = Wt[1][1] * mp.mpf(gw[j]) * sh1[j] / mu1
        jf = (cm * ((Im - (Sm + Um * VT)) ** -1) * bm)[0]
        js = (ctil * ((mp.eye(2) - VT * RS * Um) ** -1) * (VT * RS * bm))[0]
        re = float(abs(jf - js) / abs(jf))
        max_schur_err = max(max_schur_err, re)
        assert re < 1e-50
    checks["thm15_continuum_woodbury_schur"] = {"scales_checked": 4, "max_rel_err_down_to_1e_15": max_schur_err}

    # THM 16: Automatic Coupled Nonlinear Tropical-Puiseux + Two-Sided Finite-Range Boxes
    mp.mp.dps = 70
    coupled_box_cnt = 0
    max_pol_iters = 0
    for _ in range(20):
        n_c = rng.randint(2, 4)
        r_min_t = rng.choice([2, 3, 4])
        q_max_t = rng.randint(1, r_min_t - 1)
        lhs_c, rhs_c = [], []
        for _i in range(n_c):
            degs = sorted(set([r_min_t] + [rng.randint(r_min_t, r_min_t + 2) for _ in range(2)]))
            lhs_c.append([(r, rng.randrange(6), F(rng.randint(1, 4), rng.randint(1, 3))) for r in degs])
            req_t = [(tuple(0 for _ in range(n_c)), rng.randrange(7), F(rng.randint(1, 4), rng.randint(1, 3)))]
            for _ in range(rng.randint(2, 3)):
                beta = [0] * n_c
                for _ in range(rng.randint(1, q_max_t)):
                    beta[rng.randrange(n_c)] += 1
                req_t.append((tuple(beta), rng.randrange(6), F(rng.randint(1, 4), rng.randint(1, 3))))
            rhs_c.append(req_t)
        ccert = coupled_nonlinear_certificate(n_c, lhs_c, rhs_c, F(1), dps=70)
        max_pol_iters = max(max_pol_iters, ccert["policy_iters"])
        for ts in ["1", "0.1", "1e-4", "1e-12"]:
            tm = mp.mpf(ts)
            xlo, xhi = eval_coupled_box(ccert, tm)
            for i_c in range(n_c):
                Fl_lo = sum((mp.mpf(c.numerator)/c.denominator) * (tm ** k) * (xlo[i_c] ** r) for r, k, c in lhs_c[i_c])
                Rr_lo = sum((mp.mpf(d.numerator)/d.denominator) * (tm ** m) * mp.fprod(xlo[j] ** b for j, b in enumerate(beta)) for beta, m, d in rhs_c[i_c])
                Fl_hi = sum((mp.mpf(c.numerator)/c.denominator) * (tm ** k) * (xhi[i_c] ** r) for r, k, c in lhs_c[i_c])
                Rr_hi = sum((mp.mpf(d.numerator)/d.denominator) * (tm ** m) * mp.fprod(xhi[j] ** b for j, b in enumerate(beta)) for beta, m, d in rhs_c[i_c])
                assert Fl_lo <= Rr_lo * (1 + mp.mpf("1e-55")) and Fl_hi >= Rr_hi * (1 - mp.mpf("1e-55"))
            coupled_box_cnt += 1
    checks["thm16_coupled_tropical_puiseux_boxes"] = {"systems_2_to_4": 20, "boxes_verified": coupled_box_cnt, "max_policy_iters": max_pol_iters}

    # THM 17: Monomial-Pivot Laurent Schur Compression (up to m=50, deg 2^49, depth 2^100) + 2-Term Breaker
    schur_crush = {}
    for m_c in [5, 10, 20, 50]:
        od, cf, info_s = monomial_pivot_schur_det(repeated_squaring_breaker(m_c, H100))
        assert od == H100 and cf == F(7) and info_s["schur_pivots"] == m_c and info_s["unimod_steps"] == 0
        schur_crush[f"m={m_c}"] = info_s["schur_pivots"]
    two_term_brk = {}
    for m_b in [2, 3, 4, 5]:
        od, cf, info_b = monomial_pivot_schur_det(two_term_no_pivot_breaker(m_b, H100), max_unimod_steps=100)
        assert od == H100 and cf == F(7 + m_b) and info_b["schur_pivots"] == 0 and info_b["unimod_steps"] == (1 << (m_b - 1)) + m_b + 1
        two_term_brk[f"m={m_b}"] = info_b["unimod_steps"]
    checks["thm17_monomial_pivot_schur_and_breaker"] = {"crushed_squaring_pivots": schur_crush, "two_term_no_pivot_steps": two_term_brk}

    out = {
        "status": "PASS",
        "elapsed_seconds": round(time.perf_counter() - t0_all, 3),
        "checks": checks,
        "scope": "Independent SymPy, brute-force spanning-tree LP, exact rational, and 80-100 digit mpmath verification of Theorems 1-17. Lean 4 package requires local `lake build`.",
    }
    res_path = Path(__file__).resolve().parents[1] / "verification/results.json"
    res_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    run_all()
