"""
singular_core.py — Exact Algebraic & Geometric Engine for Singular Limits
=========================================================================
Self-contained reference implementation covering:
  Thm 1: Functorial ordered-group leading semifield L(Gamma, Q_{>0}) & GTH exactness
  Thm 2: Strong-Markov subtraction-free edge sensitivity & arborescence marginals
  Thm 3: Exact sub-leading gaps (g_D, g_N) & exponentially sharpened finite-range certificates
  Thm 4: LexLead exact vertex/coefficient oracle & d-D Newton polyhedron reconstruction P(D)
  Thm 5: Normal-fan concavity (exact delta*) & zero-tree-enumeration global constant C_global
  Thm 6: Multivariate conical finite-range wedge certificates (non-monomial approaches)
  Thm 7: Positive resolvent jump across depth 2^100 + finite-range difference certificate
  Thm 8: Two-sided min-spread unimodular valuation jumps for signed sparse responses
  Thm 9: Repeated-squaring exponential breaker (exact 2^(m-1) + m + 1 step lower bound)
  Thm 10: Carrier-agnostic 4-level Hahn transseries GTH & zero-exp global Arrhenius certificates
"""

from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as F
from math import gcd, lcm
from typing import Dict, List, Tuple, Optional, Callable, Any, Sequence


# ==============================================================================
# CHAPTER I: ORDERED VALUED SEMIFIELD L(Gamma, Q_{>0}) & SUBTRACTION-FREE GTH
# ==============================================================================

@dataclass(frozen=True)
class Lead:
    """Univariate positive leading monomial a * t^k (a > 0, k in Z), or exact zero (a = 0)."""
    k: int = 0
    a: F = F(0)

    def __post_init__(self):
        if type(self.k) is not int:
            raise ValueError("integer exponent required")
        a = F(self.a)
        if a < 0:
            raise ValueError("nonnegative leading coefficient required")
        object.__setattr__(self, "a", a)
        if a == 0:
            object.__setattr__(self, "k", 0)

    def __add__(self, o: "Lead") -> "Lead":
        if not self.a:
            return o
        if not o.a:
            return self
        if self.k == o.k:
            return Lead(self.k, self.a + o.a)
        return self if self.k < o.k else o

    def __mul__(self, o: "Lead") -> "Lead":
        if not self.a or not o.a:
            return Z
        return Lead(self.k + o.k, self.a * o.a)

    def __truediv__(self, o: "Lead") -> "Lead":
        if not o.a:
            raise ZeroDivisionError("division by zero germ")
        if not self.a:
            return Z
        return Lead(self.k - o.k, self.a / o.a)

    def at(self, t: F) -> F:
        if not self.a:
            return F(0)
        return self.a * (F(t) ** self.k)


Z = Lead(0, F(0))
O = Lead(0, F(1))


@dataclass(frozen=True)
class OrdLead:
    """Generic leading element in L(Gamma, Q_{>0}) for ANY totally ordered additive group Gamma.
    `g` is a tuple of exact rationals/ints compared lexicographically; `zero_g` is its identity.
    """
    g: tuple
    a: F

    def __post_init__(self):
        a = F(self.a)
        if a < 0:
            raise ValueError("nonnegative coefficient required")
        object.__setattr__(self, "a", a)
        if a == 0:
            object.__setattr__(self, "g", tuple(0 for _ in self.g))

    def __add__(self, o: "OrdLead") -> "OrdLead":
        if not self.a:
            return o
        if not o.a:
            return self
        if self.g == o.g:
            return OrdLead(self.g, self.a + o.a)
        return self if self.g < o.g else o

    def __mul__(self, o: "OrdLead") -> "OrdLead":
        if not self.a or not o.a:
            return OrdLead(tuple(0 for _ in self.g), F(0))
        return OrdLead(tuple(x + y for x, y in zip(self.g, o.g)), self.a * o.a)

    def __truediv__(self, o: "OrdLead") -> "OrdLead":
        if not o.a:
            raise ZeroDivisionError
        if not self.a:
            return OrdLead(tuple(0 for _ in self.g), F(0))
        return OrdLead(tuple(x - y for x, y in zip(self.g, o.g)), self.a / o.a)


def map_ord_lead(x: OrdLead, phi: Callable[[tuple], tuple], zero_target: tuple) -> OrdLead:
    """Functorial pushforward phi_* : L(Gamma_1, Q_{>0}) -> L(Gamma_2, Q_{>0}).
    Full semifield homomorphism iff phi is strictly order-preserving (injective).
    """
    if not x.a:
        return OrdLead(zero_target, F(0))
    return OrdLead(phi(x.g), x.a)


@dataclass(frozen=True)
class VectorMonomial:
    """Multivariate positive monomial coefficient * x^exponent with exponent in Z_{>=0}^d."""
    exponent: tuple
    coefficient: F = F(1)

    def __post_init__(self):
        c = F(self.coefficient)
        if c < 0:
            raise ValueError("nonnegative coefficient required")
        if any(type(e) is not int or e < 0 for e in self.exponent):
            raise ValueError("nonnegative integer exponent vector required")
        object.__setattr__(self, "exponent", tuple(self.exponent))
        object.__setattr__(self, "coefficient", c)


@dataclass(frozen=True)
class LexLead:
    """Lexicographic extreme-vertex semifield over (Q x Z^d, +, <_lex) for ANY w in Q_{>=0}^d.
    Injectivity of v -> (v . w, v) guarantees exact extreme vertices and exact polynomial coefficients.
    """
    v: tuple
    dot: F
    a: F
    w: tuple

    def __add__(self, o: "LexLead") -> "LexLead":
        if not self.a:
            return o
        if not o.a:
            return self
        if self.v == o.v:
            return LexLead(self.v, self.dot, self.a + o.a, self.w)
        return self if (self.dot, self.v) < (o.dot, o.v) else o

    def __mul__(self, o: "LexLead") -> "LexLead":
        if not self.a or not o.a:
            return LexLead((0,) * len(self.w), F(0), F(0), self.w)
        return LexLead(tuple(x + y for x, y in zip(self.v, o.v)), self.dot + o.dot, self.a * o.a, self.w)

    def __truediv__(self, o: "LexLead") -> "LexLead":
        if not o.a:
            raise ZeroDivisionError
        if not self.a:
            return LexLead((0,) * len(self.w), F(0), F(0), self.w)
        return LexLead(tuple(x - y for x, y in zip(self.v, o.v)), self.dot - o.dot, self.a / o.a, self.w)


@dataclass(frozen=True)
class TransLead:
    """4-level positive Hahn transmonomial as t -> 0+:
        a * exp(-e2 * exp(1/t)) * exp(-e1 / t) * t^k * (ln(1/t))^(-l), a > 0.
    Lexicographically smaller (e2, e1, k, l) dominates.
    """
    e2: F = F(0)
    e1: F = F(0)
    k: F = F(0)
    l: F = F(0)
    a: F = F(0)

    def __post_init__(self):
        for attr in ("e2", "e1", "k", "l", "a"):
            object.__setattr__(self, attr, F(getattr(self, attr)))
        if self.a < 0:
            raise ValueError("nonnegative coefficient required")
        if not self.a:
            for attr in ("e2", "e1", "k", "l"):
                object.__setattr__(self, attr, F(0))

    @property
    def rank(self) -> tuple:
        return (self.e2, self.e1, self.k, self.l)

    def __add__(self, o: "TransLead") -> "TransLead":
        if not self.a:
            return o
        if not o.a:
            return self
        if self.rank == o.rank:
            return TransLead(self.e2, self.e1, self.k, self.l, self.a + o.a)
        return self if self.rank < o.rank else o

    def __mul__(self, o: "TransLead") -> "TransLead":
        if not self.a or not o.a:
            return TZ
        return TransLead(self.e2 + o.e2, self.e1 + o.e1, self.k + o.k, self.l + o.l, self.a * o.a)

    def __truediv__(self, o: "TransLead") -> "TransLead":
        if not o.a:
            raise ZeroDivisionError
        if not self.a:
            return TZ
        return TransLead(self.e2 - o.e2, self.e1 - o.e1, self.k - o.k, self.l - o.l, self.a / o.a)


TZ = TransLead()
TO = TransLead(a=F(1))


def eliminate(
    n: int,
    edges: Dict[Tuple[int, int], Any],
    kill: Sequence[Any],
    b: Sequence[Any],
    c: Sequence[Any],
    zero: Any,
    one: Any,
    order: Optional[Sequence[int]] = None,
) -> Tuple[Any, Any, Dict[str, int]]:
    """Subtraction-free GTH Schur elimination over ANY positive semifield carrier.
    Computes exact protected response J = c A^{-1} b and determinant D = det A.
    """
    if type(n) is not int or n < 1:
        raise ValueError("n must be positive int")
    if not (len(kill) == len(b) == len(c) == n):
        raise ValueError("vector shape mismatch")
    ord_list = list(range(n)) if order is None else list(order)
    if sorted(ord_list) != list(range(n)):
        raise ValueError("invalid elimination order")

    out = [{} for _ in range(n)]
    inc = [set() for _ in range(n)]
    for (i, j), v in edges.items():
        if not (0 <= i < n and 0 <= j < n and i != j):
            raise ValueError("invalid edge")
        if v != zero:
            out[i][j] = v
            inc[j].add(i)

    kill_l, b_l, c_l = list(kill), list(b), list(c)
    # Independent structural transience check (every state reaches a nonzero kill)
    reach = {i for i, kv in enumerate(kill_l) if kv != zero}
    todo = list(reach)
    while todo:
        u = todo.pop()
        for prev in inc[u]:
            if prev not in reach:
                reach.add(prev)
                todo.append(prev)
    if len(reach) != n:
        raise ValueError("non-killed closed class")

    J = zero
    D = one
    updates = 0
    peak = sum(map(len, out))
    live = peak

    for k in ord_list:
        q = kill_l[k]
        for v in out[k].values():
            q = q + v
        if q == zero:
            raise ValueError("zero pivot")
        D = D * q
        beta = b_l[k] / q
        gamma = c_l[k] / q
        J = J + c_l[k] * beta
        for j, v in out[k].items():
            c_l[j] = c_l[j] + gamma * v
        for i in tuple(inc[k]):
            f = out[i].pop(k) / q
            live -= 1
            kill_l[i] = kill_l[i] + f * kill_l[k]
            b_l[i] = b_l[i] + f * b_l[k]
            for j, v in out[k].items():
                if i == j:
                    continue
                if j not in out[i]:
                    inc[j].add(i)
                    live += 1
                out[i][j] = out[i].get(j, zero) + f * v
                updates += 1
        for j in out[k]:
            inc[j].remove(k)
        live -= len(out[k])
        out[k].clear()
        inc[k].clear()
        peak = max(peak, live)

    return J, D, {"fill_updates": updates, "peak_edges": peak}


def chart(n, edges, kill, b, c, order=None):
    J, D, stats = eliminate(n, edges, kill, b, c, Z, O, order)
    return J, D, J * D, stats


def numeric_eval(n, edges, kill, b, c, t: F = F(1), order=None):
    t = F(t)
    if t <= 0:
        raise ValueError("positive t required")
    return eliminate(
        n,
        {ij: x.at(t) for ij, x in edges.items()},
        [x.at(t) for x in kill],
        [x.at(t) for x in b],
        [x.at(t) for x in c],
        F(0),
        F(1),
        order,
    )


# ==============================================================================
# CHAPTER II: STRONG-MARKOV EDGE SENSITIVITY & SHARPENED SUB-LEADING GAP BOUNDS
# ==============================================================================

def _avoid_target_system(n, edges, kill, target, zero, one):
    """Build exact subtraction-free Laplacian whose solution p_j = P_j(kill before hitting `target`)."""
    edges_mod = {(u, v): w for (u, v), w in edges.items() if u != target}
    kill_mod = list(kill)
    kill_mod[target] = one
    b_mod = [zero if l == target else kill[l] for l in range(n)]
    return edges_mod, kill_mod, b_mod


def edge_sensitivity_leading(n, edges, kill, zero=Z, one=O):
    """Exact subtraction-free leading terms of w_e * dD/dw_e for every kill & transition edge,
    and exact asymptotic random-arborescence inclusion probability L(P(e in T)) = L(w_e * dD/dw_e) / L(D).
    """
    z_vec = [zero] * n
    _, D_lead, _ = eliminate(n, edges, kill, z_vec, z_vec, zero, one)
    sens = {}
    marginals = {}
    for i in range(n):
        ei = [one if l == i else zero for l in range(n)]
        inv_ii, _, _ = eliminate(n, edges, kill, ei, ei, zero, one)
        if kill[i] != zero:
            s_val = D_lead * kill[i] * inv_ii
            sens[("kill", i)] = s_val
            marginals[("kill", i)] = s_val / D_lead
        out_js = [j for (u, j), w in edges.items() if u == i and w != zero]
        if out_js:
            edges_mod, kill_mod, b_mod = _avoid_target_system(n, edges, kill, i, zero, one)
            for j in out_js:
                ej = [one if l == j else zero for l in range(n)]
                p_avoid, _, _ = eliminate(n, edges_mod, kill_mod, b_mod, ej, zero, one)
                s_val = D_lead * edges[(i, j)] * inv_ii * p_avoid
                sens[("edge", i, j)] = s_val
                marginals[("edge", i, j)] = s_val / D_lead
    return D_lead, sens, marginals


def certified_gap_D(n, edges, kill):
    """Compute provably sound sub-leading gap g_D <= alpha_1 - alpha_0 (exact when D_tight(1) == d_0,
    or None if D(t) is a pure single monomial).
    Returns (D_lead, g_D, is_exact).
    """
    D_lead, sens, _ = edge_sensitivity_leading(n, edges, kill, Z, O)
    E_tight = {
        (i, j): w
        for (i, j), w in edges.items()
        if ("edge", i, j) in sens and sens[("edge", i, j)].a > 0 and sens[("edge", i, j)].k == D_lead.k
    }
    K_tight = [
        kill[i] if ("kill", i) in sens and sens[("kill", i)].a > 0 and sens[("kill", i)].k == D_lead.k else Z
        for i in range(n)
    ]
    _, d_tight_1, _ = eliminate(
        n,
        {ij: w.a for ij, w in E_tight.items()},
        [k.a for k in K_tight],
        [F(0)] * n,
        [F(0)] * n,
        F(0),
        F(1),
    )
    non_tight_gaps = [s.k - D_lead.k for s in sens.values() if s.a > 0 and s.k > D_lead.k]
    ext_gap = min(non_tight_gaps) if non_tight_gaps else None

    if d_tight_1 == D_lead.a:
        return D_lead, ext_gap, True

    g_tight = 0
    for i in range(n):
        exps = []
        if K_tight[i].a > 0:
            exps.append(K_tight[i].k)
        for (u, j), w in E_tight.items():
            if u == i and w.a > 0:
                exps.append(w.k)
        if len(exps) >= 2:
            e0 = exps[0]
            for e in exps[1:]:
                g_tight = gcd(g_tight, abs(e - e0))
    if g_tight < 1:
        raise AssertionError("internal mixing requires distinct tight outgoing exponents")
    g_bound = g_tight if ext_gap is None else min(g_tight, ext_gap)
    return D_lead, g_bound, False


def _tau_i_system(n, edges, kill, c, root_i):
    """Exact n-state Laplacian on {0..n}\\{root_i} with sink=root_i whose determinant equals tau_{root_i}(t)."""
    nodes = [v for v in range(n + 1) if v != root_i]
    idx = {v: p for p, v in enumerate(nodes)}
    E_new = {}
    K_new = [Z] * n

    def add_e(u, v, w):
        if w.a == 0 or u == root_i:
            return
        iu = idx[u]
        if v == root_i:
            K_new[iu] = K_new[iu] + w
        else:
            iv = idx[v]
            E_new[(iu, iv)] = E_new.get((iu, iv), Z) + w

    for (u, v), w in edges.items():
        add_e(u, v, w)
    for u, w in enumerate(kill):
        add_e(u, n, w)
    for v, w in enumerate(c):
        add_e(n, v, w)
    return E_new, K_new


def certified_gap_N(n, edges, kill, b, c):
    """Provably sound sub-leading gap g_N <= beta_1 - beta_0 for N(t) = sum_i b_i tau_i(t)."""
    _, _, N_lead, _ = chart(n, edges, kill, b, c)
    if not N_lead.a:
        return N_lead, None, True
    gaps = []
    all_exact = True
    for i in range(n):
        if not b[i].a:
            continue
        Ei, Ki = _tau_i_system(n, edges, kill, c, i)
        try:
            tau_lead, g_i, ex_i = certified_gap_D(n, Ei, Ki)
        except ValueError:
            continue
        term_lead = b[i] * tau_lead
        if term_lead.k > N_lead.k:
            gaps.append(term_lead.k - N_lead.k)
        else:
            if g_i is not None:
                gaps.append(g_i)
            if not ex_i:
                all_exact = False
    return N_lead, (min(gaps) if gaps else None), all_exact


def sharpened_certificate(n, edges, kill, b, c, anchor: F = F(1)):
    """Compute exact leading term J_lead, anchor tails (E_D, E_N), and certified sub-leading gaps (g_D, g_N).
    Certifies for all 0 < t <= anchor:
      1 / (1 + E_D * (t/anchor)^g_D) <= J(t) / J_lead(t) <= 1 + E_N * (t/anchor)^g_N.
    """
    anchor = F(anchor)
    if not (0 < anchor <= 1):
        raise ValueError("anchor must lie in (0, 1]")
    J_l, D_l, N_l, _ = chart(n, edges, kill, b, c)
    if not J_l.a:
        return {"J": Z, "E_D": F(0), "E_N": F(0), "g_D": None, "g_N": None, "anchor": anchor}
    j0, d0, _ = numeric_eval(n, edges, kill, b, c, anchor)
    ed = d0 / D_l.at(anchor) - 1
    en = (j0 * d0) / N_l.at(anchor) - 1
    if ed < 0 or en < 0:
        raise AssertionError("positive polynomial invariant violated")
    _, g_D, ex_D = certified_gap_D(n, edges, kill)
    _, g_N, ex_N = certified_gap_N(n, edges, kill, b, c)
    return {
        "J": J_l,
        "E_D": ed,
        "E_N": en,
        "g_D": g_D,
        "g_N": g_N,
        "g_D_exact": ex_D,
        "g_N_exact": ex_N,
        "anchor": anchor,
    }


def eval_sharpened_bracket(cert: dict, t: F) -> Tuple[F, F]:
    t = F(t)
    anchor = cert["anchor"]
    if not (0 < t <= anchor):
        raise ValueError("t outside (0, anchor]")
    J_l = cert["J"]
    if not J_l.a:
        return F(0), F(0)
    s = t / anchor
    lo = F(1) if cert["g_D"] is None else 1 / (1 + cert["E_D"] * (s ** cert["g_D"]))
    hi = F(1) if cert["g_N"] is None else (1 + cert["E_N"] * (s ** cert["g_N"]))
    base_val = J_l.at(t)
    return lo * base_val, hi * base_val


# ==============================================================================
# CHAPTER III: EXACT d-D NEWTON POLYHEDRON RECONSTRUCTION, DELTA*, C_GLOBAL, WEDGE
# ==============================================================================

def _normalize_int_vec(v) -> tuple:
    if all(x == 0 for x in v):
        return tuple(0 for _ in v)
    if any(isinstance(x, F) for x in v):
        L = 1
        for x in v:
            L = lcm(L, F(x).denominator)
        iv = [int(F(x) * L) for x in v]
    else:
        iv = [int(x) for x in v]
    g = 0
    for x in iv:
        g = gcd(g, abs(x))
    return tuple(x // g for x in iv)


def dd_extreme_rays(dim: int, inequalities: Sequence[tuple]) -> Tuple[List[tuple], List[tuple]]:
    """Exact arbitrary-precision integer Double Description (Motzkin-Burger) for {z : a . z >= 0}."""
    ineqs = [_normalize_int_vec(a) for a in inequalities]
    ineqs = [a for a in ineqs if any(a)]
    seen = set()
    uniq = []
    for a in ineqs:
        if a not in seen:
            seen.add(a)
            uniq.append(a)

    lin = [tuple(1 if i == j else 0 for j in range(dim)) for i in range(dim)]
    rays: List[tuple] = []
    zsets: List[int] = []

    for idx, a in enumerate(uniq):
        bit = 1 << idx
        piv = None
        for i, l in enumerate(lin):
            d = sum(x * y for x, y in zip(a, l))
            if d != 0:
                piv = (i, l, d)
                break
        if piv is not None:
            pi, pl, pd = piv
            lin.pop(pi)
            new_lin = []
            for l in lin:
                dl = sum(x * y for x, y in zip(a, l))
                if dl == 0:
                    new_lin.append(l)
                else:
                    new_lin.append(_normalize_int_vec(tuple(pd * x - dl * y for x, y in zip(l, pl))))
            lin = new_lin
            new_rays, new_zsets = [], []
            for r, zs in zip(rays, zsets):
                dr = sum(x * y for x, y in zip(a, r))
                if dr == 0:
                    new_rays.append(r)
                    new_zsets.append(zs | bit)
                else:
                    nr = _normalize_int_vec(
                        tuple((pd * x - dr * y) if pd > 0 else ((-pd) * x + dr * y) for x, y in zip(r, pl))
                    )
                    new_rays.append(nr)
                    new_zsets.append(zs | bit)
            new_rays.append(_normalize_int_vec(pl if pd > 0 else tuple(-x for x in pl)))
            new_zsets.append((1 << idx) - 1)
            rays, zsets = new_rays, new_zsets
            continue

        pos, neg, zer = [], [], []
        for i, r in enumerate(rays):
            d = sum(x * y for x, y in zip(a, r))
            if d > 0:
                pos.append((i, r, d, zsets[i]))
            elif d < 0:
                neg.append((i, r, d, zsets[i]))
            else:
                zer.append((i, r, 0, zsets[i] | bit))
        if not neg:
            for i, _, _, zs in zer:
                zsets[i] = zs
            continue

        new_rays = [r for _, r, _, _ in pos] + [r for _, r, _, _ in zer]
        new_zsets = [zs for _, _, _, zs in pos] + [zs for _, _, _, zs in zer]
        all_old = zsets
        eff_dim = dim - len(lin)
        for ip, rp, dp, zsp in pos:
            for ineg, rn, dn, zsn in neg:
                common = zsp & zsn
                if common.bit_count() < eff_dim - 2:
                    continue
                adj = True
                for k, zsk in enumerate(all_old):
                    if k != ip and k != ineg and (zsk & common) == common:
                        adj = False
                        break
                if adj:
                    new_rays.append(_normalize_int_vec(tuple((-dn) * x + dp * y for x, y in zip(rp, rn))))
                    new_zsets.append(common | bit)
        rays, zsets = new_rays, new_zsets
    return rays, lin


def polyhedron_facets_plus_orthant(S: Sequence[tuple], d: int) -> List[Tuple[tuple, int]]:
    """Exact irredundant facets (w_F, c_F) of conv(S) + R_+^d."""
    ineqs = [tuple(1 if j == i else 0 for j in range(d + 1)) for i in range(d)]
    for s in S:
        ineqs.append(tuple(int(x) for x in s) + (-1,))
    rays, lin = dd_extreme_rays(d + 1, ineqs)
    if lin:
        raise AssertionError("dual cone must be pointed")
    facets = []
    for r in rays:
        w = r[:d]
        if any(w):
            g = 0
            for x in w:
                g = gcd(g, abs(x))
            w_p = tuple(x // g for x in w)
            c_p = min(sum(wi * si for wi, si in zip(w_p, s)) for s in S)
            facets.append((w_p, c_p))
    return facets


def slice_vertices(beta: tuple, S: Sequence[tuple], d: int) -> List[tuple]:
    """Exact rational vertices of K_beta = C_beta cap {w >= 1}."""
    ineqs = [tuple(1 if j == d else 0 for j in range(d + 1))]
    for i in range(d):
        v = [0] * (d + 1)
        v[i] = 1
        v[d] = -1
        ineqs.append(tuple(v))
    for s in S:
        if s == beta:
            continue
        ineqs.append(tuple(int(si - bi) for si, bi in zip(s, beta)) + (0,))
    rays, lin = dd_extreme_rays(d + 1, ineqs)
    if lin:
        raise AssertionError("slice cone must be pointed")
    return [tuple(F(r[i], r[d]) for i in range(d)) for r in rays if r[d] > 0]


def lex_oracle(n, edges, kill, b, c, w):
    """Exact GTH LexLead oracle for ANY w in Q_{>=0}^d.
    Returns (alpha*, n_{alpha*}, beta*, d_{beta*}).
    """
    w_t = tuple(F(x) for x in w)
    d = len(w_t)
    zero = LexLead((0,) * d, F(0), F(0), w_t)
    one = LexLead((0,) * d, F(0), F(1), w_t)

    def cv(vm: VectorMonomial) -> LexLead:
        if not vm.coefficient:
            return zero
        return LexLead(vm.exponent, sum((F(vi) * wi for vi, wi in zip(vm.exponent, w_t)), F(0)), vm.coefficient, w_t)

    J, D, _ = eliminate(
        n,
        {ij: cv(x) for ij, x in edges.items()},
        [cv(x) for x in kill],
        [cv(x) for x in b],
        [cv(x) for x in c],
        zero,
        one,
    )
    N = J * D
    return (None if not N.a else N.v), N.a, D.v, D.a


def reconstruct_newton_polyhedron_D(n, edges, kill, d: int):
    """Exact beneath-beyond reconstruction of P(D) = conv(V) + R_+^d using ONLY GTH LexLead calls."""
    z_vm = VectorMonomial((0,) * d, F(0))
    dummy = [z_vm] * n
    verts: Dict[tuple, F] = {}
    calls = 0
    seeds = [tuple(1 for _ in range(d))] + [tuple(1 if j == i else 0 for j in range(d)) for i in range(d)]
    for w in seeds:
        _, _, bv, bc = lex_oracle(n, edges, kill, dummy, dummy, w)
        calls += 1
        verts[bv] = bc

    certified_normals = set()
    while True:
        S = sorted(verts.keys())
        facets = polyhedron_facets_plus_orthant(S, d)
        found_new = False
        for wF, cF in facets:
            if wF in certified_normals:
                continue
            _, _, bv, bc = lex_oracle(n, edges, kill, dummy, dummy, wF)
            calls += 1
            if sum(wi * bi for wi, bi in zip(wF, bv)) < cF:
                verts[bv] = bc
                found_new = True
                break
            else:
                if bv not in verts:
                    verts[bv] = bc
                certified_normals.add(wF)
        if not found_new:
            return verts, facets, calls


def implicit_uniform_compare(n, edges, kill, b, c) -> dict:
    """Exact d-dimensional implicit uniform boundedness/vanishing classifier, exact optimal delta*,
    exact global constant C_global, and exact diverging ray witness — ZERO tree enumeration!
    """
    d = len(kill[0].exponent)
    av0, _, _, _ = lex_oracle(n, edges, kill, b, c, (1,) * d)
    if av0 is None:
        return {"status": "IDENTICALLY_ZERO", "delta_star": None, "C_global": F(0), "oracle_calls": 1}

    D_verts, D_facets, d_calls = reconstruct_newton_polyhedron_D(n, edges, kill, d)
    n_calls = 1
    for wF, cF in D_facets:
        av, _, bv, _ = lex_oracle(n, edges, kill, b, c, wF)
        n_calls += 1
        if sum(wi * ai for wi, ai in zip(wF, av)) < sum(wi * bi for wi, bi in zip(wF, bv)):
            eps = F(1, 2)
            while True:
                w_brk = tuple(F(wi) if wi > 0 else eps for wi in wF)
                av_b, _, bv_b, _ = lex_oracle(n, edges, kill, b, c, w_brk)
                n_calls += 1
                if sum(wi * ai for wi, ai in zip(w_brk, av_b)) < sum(wi * bi for wi, bi in zip(w_brk, bv_b)):
                    return {
                        "status": "UNBOUNDED",
                        "delta_star": None,
                        "breaker_ray": w_brk,
                        "D_verts": D_verts,
                        "D_facets": D_facets,
                        "oracle_calls": d_calls + n_calls,
                    }
                eps /= 4

    S = sorted(D_verts.keys())
    tested = set()
    delta_star = None
    attaining_w = None
    for beta in S:
        for wv in slice_vertices(beta, S, d):
            if wv in tested:
                continue
            tested.add(wv)
            av, _, bv, _ = lex_oracle(n, edges, kill, b, c, wv)
            n_calls += 1
            gap = sum(wi * (ai - bi) for wi, ai, bi in zip(wv, av, bv))
            if delta_star is None or gap < delta_star:
                delta_star = gap
                attaining_w = wv

    j1, d1, _ = eliminate(
        n,
        {ij: x.coefficient for ij, x in edges.items()},
        [x.coefficient for x in kill],
        [x.coefficient for x in b],
        [x.coefficient for x in c],
        F(0),
        F(1),
    )
    N_at_1 = j1 * d1
    C_global = N_at_1 / min(D_verts.values())
    return {
        "status": "UNIFORMLY_VANISHING" if delta_star > 0 else "BOUNDED_NONVANISHING",
        "delta_star": delta_star,
        "attaining_w": attaining_w,
        "C_global": C_global,
        "N_at_1": N_at_1,
        "D_at_1": d1,
        "D_verts": D_verts,
        "D_facets": D_facets,
        "oracle_calls": d_calls + n_calls,
    }


def conical_wedge_certificate(n, edges, kill, b, c, interior_rays: Sequence[tuple]) -> dict:
    """Certify a two-sided finite-range multivariate wedge bracket across all non-monomial curves
    x_i = prod_j s_j^{r_{j,i}} (s_j in (0, 1]) provided all interior_rays share the same unique
    leading vertices (alpha*, beta*) of N and D (checked strictly via GTH directional uniqueness!).
    """
    if not interior_rays:
        raise ValueError("at least one interior integer ray required")
    d = len(kill[0].exponent)
    ref_alpha = ref_beta = ref_na = ref_db = None

    for r in interior_rays:
        if len(r) != d or any(type(x) is not int or x <= 0 for x in r):
            raise ValueError("strictly positive integer rays required")
        # Check strict uniqueness of leading exponent by comparing LexLead(r) vs scalar Lead(v . r)!
        # If scalar Lead coefficient == LexLead single-vertex coefficient, then NO OTHER exponent ties along r!
        av, na, bv, db = lex_oracle(n, edges, kill, b, c, r)
        if av is None:
            raise ValueError("N is identically zero")
        def cv_scalar(vm):
            if not vm.coefficient:
                return Z
            return Lead(sum(vi * ri for vi, ri in zip(vm.exponent, r)), vm.coefficient)
        _, Ds, Ns, _ = chart(
            n,
            {ij: cv_scalar(x) for ij, x in edges.items()},
            [cv_scalar(x) for x in kill],
            [cv_scalar(x) for x in b],
            [cv_scalar(x) for x in c],
        )
        if Ds.a != db or Ns.a != na:
            raise ValueError(f"ray {r} lies on a tie boundary (not strictly interior to C_{{alpha,beta}})")
        if ref_alpha is None:
            ref_alpha, ref_beta, ref_na, ref_db = av, bv, na, db
        elif (av, bv) != (ref_alpha, ref_beta):
            raise ValueError("rays do not belong to the same joint open cone C_{alpha,beta}")

    j1, d1, _ = eliminate(
        n,
        {ij: x.coefficient for ij, x in edges.items()},
        [x.coefficient for x in kill],
        [x.coefficient for x in b],
        [x.coefficient for x in c],
        F(0),
        F(1),
    )
    ED = d1 / ref_db - 1
    EN = (j1 * d1) / ref_na - 1
    if ED < 0 or EN < 0:
        raise AssertionError("positivity invariant violated")
    return {
        "alpha": ref_alpha,
        "beta": ref_beta,
        "lead_exp": tuple(a - bb for a, bb in zip(ref_alpha, ref_beta)),
        "lead_coeff": ref_na / ref_db,
        "E_D": ED,
        "E_N": EN,
        "rays": tuple(tuple(r) for r in interior_rays),
    }


def check_domination_witness(alpha, support, weights):
    """Independent exact rational checker for convex domination alpha >= sum w_i v_i."""
    if len(support) != len(weights) or not support:
        raise ValueError("shape")
    ws = [F(w) for w in weights]
    al = tuple(F(a) for a in alpha)
    if any(w < 0 for w in ws) or sum(ws) != 1:
        raise ValueError("not convex")
    if any(len(v) != len(al) for v in support):
        raise ValueError("dimension")
    slack = tuple(al[i] - sum(w * F(v[i]) for w, v in zip(ws, support)) for i in range(len(al)))
    if any(s < 0 for s in slack):
        raise ValueError("no domination")
    return slack


def check_direction_breaker(alpha, support, direction, strict=True):
    """Independent exact rational checker for a separating ray w > 0."""
    if not support or any(len(v) != len(alpha) for v in [*support, direction]):
        raise ValueError("shape")
    d = [F(x) for x in direction]
    if any(x <= 0 for x in d):
        raise ValueError("positive direction required")
    dot = lambda v: sum(F(x) * y for x, y in zip(v, d))
    delta = dot(alpha) - min(dot(v) for v in support)
    if (delta >= 0) if strict else (delta > 0):
        raise ValueError("not a breaker")
    return delta


# ==============================================================================
# CHAPTER IV: CALCULUS OF CANCELLATION DEPTH & REPEATED-SQUARING BREAKER
# ==============================================================================

def resolvent_difference_jump(n, edges, kill1, dkill, b, c, anchor: F = F(1)):
    """Exact subtraction-free leading jump + finite-range certificate for J1(t) - J2(t)
    where kill2[i] = kill1[i] + dkill[i] (all nonnegative monomials, arbitrary depth H = 2^100!).
    """
    anchor = F(anchor)
    kill2 = [k1 + dk for k1, dk in zip(kill1, dkill)]
    e_vecs = [[O if j == i else Z for j in range(n)] for i in range(n)]
    _, D1_l, _, _ = chart(n, edges, kill1, b, c)
    _, D2_l, _, _ = chart(n, edges, kill2, b, c)
    D_prod_l = D1_l * D2_l

    diff_l = Z
    N_sum_l = Z
    for i in range(n):
        if not dkill[i].a:
            continue
        ui_l, _, Nui_l, _ = chart(n, edges, kill1, e_vecs[i], c)
        xi_l, _, Nxi_l, _ = chart(n, edges, kill2, b, e_vecs[i])
        diff_l = diff_l + (ui_l * dkill[i] * xi_l)
        N_sum_l = N_sum_l + (Nui_l * dkill[i] * Nxi_l)

    if not diff_l.a:
        return {"diff": Z, "E_D": F(0), "E_N": F(0), "anchor": anchor}

    # Exact single anchor at t = anchor (at anchor = 1, 1^(2^100) == 1!)
    k1_n = [x.at(anchor) for x in kill1]
    dk_n = [x.at(anchor) for x in dkill]
    k2_n = [x + y for x, y in zip(k1_n, dk_n)]
    E_n = {ij: x.at(anchor) for ij, x in edges.items()}
    b_n = [x.at(anchor) for x in b]
    c_n = [x.at(anchor) for x in c]
    e_n = [[F(1) if j == i else F(0) for j in range(n)] for i in range(n)]

    _, d1_0, _ = eliminate(n, E_n, k1_n, b_n, c_n, F(0), F(1))
    _, d2_0, _ = eliminate(n, E_n, k2_n, b_n, c_n, F(0), F(1))
    d_prod_0 = d1_0 * d2_0

    n_sum_0 = F(0)
    for i in range(n):
        if dk_n[i] == 0:
            continue
        u_i0, _, _ = eliminate(n, E_n, k1_n, e_n[i], c_n, F(0), F(1))
        x_i0, _, _ = eliminate(n, E_n, k2_n, b_n, e_n[i], F(0), F(1))
        n_sum_0 += (u_i0 * d1_0) * dk_n[i] * (x_i0 * d2_0)

    ed = d_prod_0 / D_prod_l.at(anchor) - 1
    en = n_sum_0 / N_sum_l.at(anchor) - 1
    if ed < 0 or en < 0:
        raise AssertionError("positive polynomial invariant violated")
    return {"diff": diff_l, "E_D": ed, "E_N": en, "anchor": anchor}


def sparse_add(p: dict, q: dict, scale: F = F(1), shift: int = 0) -> dict:
    out = dict(p)
    for e, c in q.items():
        ne = e + shift
        v = out.get(ne, F(0)) + scale * c
        if v == 0:
            out.pop(ne, None)
        else:
            out[ne] = v
    return out


def _sparse_val(p: dict) -> Optional[int]:
    return None if not p else min(p.keys())


def _min_weight_matching_dual(n: int, W: List[List[Optional[int]]]):
    """Exact big-integer Hungarian algorithm returning dual potentials p_i + q_j <= W_ij."""
    u = [0] * (n + 1)
    v = [0] * (n + 1)
    p = [0] * (n + 1)
    way = [0] * (n + 1)
    fv = [abs(W[i][j]) for i in range(n) for j in range(n) if W[i][j] is not None]
    BIG = (sum(fv) + 1) * (n + 5) if fv else 100
    C = [[BIG if W[i][j] is None else W[i][j] for j in range(n)] for i in range(n)]
    for i in range(1, n + 1):
        p[0] = i
        j0 = 0
        minv = [None] * (n + 1)
        used = [False] * (n + 1)
        while True:
            used[j0] = True
            i0 = p[j0]
            delta = None
            j1 = 0
            for j in range(1, n + 1):
                if not used[j]:
                    cur = C[i0 - 1][j - 1] - u[i0] - v[j]
                    if minv[j] is None or cur < minv[j]:
                        minv[j] = cur
                        way[j] = j0
                    if delta is None or minv[j] < delta:
                        delta = minv[j]
                        j1 = j
            for j in range(n + 1):
                if used[j]:
                    u[p[j]] += delta
                    v[j] -= delta
                else:
                    minv[j] -= delta
            j0 = j1
            if p[j0] == 0:
                break
        while True:
            j1 = way[j0]
            p[j0] = p[j1]
            j0 = j1
            if j0 == 0:
                break
    for j in range(1, n + 1):
        if W[p[j] - 1][j - 1] is None:
            return None
    return [u[i + 1] for i in range(n)], [v[j + 1] for j in range(n)]


def _rational_det_and_kernels(M: List[List[F]]):
    """Pure-stdlib exact rational Gaussian elimination returning (det, left_null_basis, right_null_basis)."""
    n = len(M)

    def rref_and_det(mat):
        A = [list(row) for row in mat]
        det = F(1)
        piv_cols = []
        row_idx = 0
        for col in range(n):
            piv = None
            for r in range(row_idx, n):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                continue
            if piv != row_idx:
                A[row_idx], A[piv] = A[piv], A[row_idx]
                det = -det
            val = A[row_idx][col]
            det *= val
            A[row_idx] = [x / val for x in A[row_idx]]
            for r in range(n):
                if r != row_idx and A[r][col] != 0:
                    fac = A[r][col]
                    A[r] = [A[r][c] - fac * A[row_idx][c] for c in range(n)]
            piv_cols.append(col)
            row_idx += 1
        if len(piv_cols) < n:
            det = F(0)
        free_cols = [c for c in range(n) if c not in piv_cols]
        basis = []
        for fc in free_cols:
            vec = [F(0)] * n
            vec[fc] = F(1)
            for r, pc in enumerate(piv_cols):
                vec[pc] = -A[r][fc]
            basis.append(vec)
        return det, basis

    det, right_ns = rref_and_det(M)
    if det != 0:
        return det, [], []
    MT = [[M[i][j] for i in range(n)] for j in range(n)]
    _, left_ns = rref_and_det(MT)
    return F(0), left_ns, right_ns


def signed_det_jump(A_sparse: List[List[dict]], max_steps: int = 200):
    """Two-sided min-spread unimodular combinatorial relaxation over Q[t, t^{-1}].
    Returns (ord_t, lead_coeff, steps, orders_jumped) or (None, 0, steps, 0) if singular.
    """
    n = len(A_sparse)
    A = [[dict(A_sparse[i][j]) for j in range(n)] for i in range(n)]
    init_trop = None
    for step in range(max_steps):
        W = [[_sparse_val(A[i][j]) for j in range(n)] for i in range(n)]
        duals = _min_weight_matching_dual(n, W)
        if duals is None:
            return None, F(0), step, 0
        p, q = duals
        trop_ord = sum(p) + sum(q)
        if init_trop is None:
            init_trop = trop_ord
        M0 = [[A[i][j].get(p[i] + q[j], F(0)) for j in range(n)] for i in range(n)]
        det0, left_ns, right_ns = _rational_det_and_kernels(M0)
        if det0 != 0:
            return trop_ord, det0, step, trop_ord - init_trop

        best = None
        for side, ns, pot in [("row", left_ns, p), ("col", right_ns, q)]:
            for u in ns:
                supp = [i for i in range(n) if u[i] != 0]
                spread = max(pot[i] for i in supp) - min(pot[i] for i in supp)
                piv = max(supp, key=lambda i: pot[i])
                cand = (spread, len(supp), side, u, supp, piv)
                if best is None or cand[:2] < best[:2]:
                    best = cand

        _, _, side, u, supp, r = best
        ur = u[r]
        if side == "row":
            for i in supp:
                if i == r:
                    continue
                sc = u[i] / ur
                sh = p[r] - p[i]
                for j in range(n):
                    A[r][j] = sparse_add(A[r][j], A[i][j], sc, sh)
        else:
            for j in supp:
                if j == r:
                    continue
                sc = u[j] / ur
                sh = q[r] - q[j]
                for i in range(n):
                    A[i][r] = sparse_add(A[i][r], A[i][j], sc, sh)
    raise RuntimeError("max_steps exceeded")


def signed_response_jump(A_sparse, b_sparse, c_sparse, max_steps: int = 200):
    """Exact leading term of arbitrary signed J(t) = c(t) A(t)^{-1} b(t) via bordered Schur determinant."""
    n = len(A_sparse)
    ord_D, coef_D, st_D, jump_D = signed_det_jump(A_sparse, max_steps)
    if ord_D is None:
        raise ValueError("matrix A(t) is singular")
    Bmat = [[dict(A_sparse[i][j]) for j in range(n)] + [dict(b_sparse[i])] for i in range(n)]
    Bmat.append([dict(c_sparse[j]) for j in range(n)] + [{}])
    ord_N, coef_N, st_N, jump_N = signed_det_jump(Bmat, max_steps)
    if ord_N is None:
        return None, F(0), (st_D, st_N), (jump_D, jump_N)
    return ord_N - ord_D, -coef_N / coef_D, (st_D, st_N), (jump_D, jump_N)


def repeated_squaring_breaker(m: int, H: int = 1 << 100) -> List[List[dict]]:
    """Construct the (m+1)x(m+1) sparse 2-term/entry matrix with exact det = 7 t^H (1 - t^(2^(m-1)))
    that forces exactly 2^(m-1) + m + 1 local unimodular steps.
    """
    sz = m + 1
    deg_prod = 1 << (m - 1)
    M = [[{} for _ in range(sz)] for _ in range(sz)]
    M[0][0] = {0: F(1), 1: F(-1)}
    M[0][1] = {0: F(-1)}
    for i in range(1, m):
        M[i][i] = {0: F(1), 1 << (i - 1): F(1)}
        M[i][i + 1] = {0: F(-1)}
    M[m][0] = {0: F(1), deg_prod: F(-1)}
    M[m][m] = {0: F(-1), H: F(7)}
    return M


# ==============================================================================
# CHAPTER V: ZERO-EXPONENTIAL GLOBAL ARRHENIUS CERTIFICATES OVER (0, inf)
# ==============================================================================

def arrhenius_certificate(n, edges, kill, b, c) -> dict:
    """Global zero-exponential certificate over ALL t in (0, inf) for pure Arrhenius systems
    where inputs are TransLead(e1=E_ij, a=c_ij) with E_ij in Z_{>=0}, e2=k=l=0.
    Anchors at u = exp(-1/t) = 1 (t -> inf), evaluating ZERO exponentials!
    """
    for arr in (list(edges.values()), kill, b, c):
        for x in arr:
            if not isinstance(x, TransLead) or x.e2 != 0 or x.k != 0 or x.l != 0 or x.e1 < 0 or x.e1.denominator != 1:
                raise ValueError("pure integer-barrier Arrhenius TransLead inputs required")
    J_l, D_l, _ = eliminate(n, edges, kill, b, c, TZ, TO)
    N_l = J_l * D_l
    if not J_l.a:
        return {"J": TZ, "E_D": F(0), "E_N": F(0), "g_D": None, "g_N": None}
    j1, d1, _ = eliminate(
        n,
        {ij: v.a for ij, v in edges.items()},
        [x.a for x in kill],
        [x.a for x in b],
        [x.a for x in c],
        F(0),
        F(1),
    )
    ED = d1 / D_l.a - 1
    EN = (j1 * d1) / N_l.a - 1
    if ED < 0 or EN < 0:
        raise AssertionError("positive polynomial invariant violated")
    # Reuse Theorem 3 via integer barrier isomorphism e1 <-> k!
    E_int = {ij: Lead(int(v.e1), v.a) for ij, v in edges.items()}
    K_int = [Lead(int(x.e1), x.a) for x in kill]
    B_int = [Lead(int(x.e1), x.a) for x in b]
    C_int = [Lead(int(x.e1), x.a) for x in c]
    _, g_D, ex_D = certified_gap_D(n, E_int, K_int)
    _, g_N, ex_N = certified_gap_N(n, E_int, K_int, B_int, C_int)
    return {
        "J": J_l,
        "E_D": ED,
        "E_N": EN,
        "g_D": g_D,
        "g_N": g_N,
        "g_D_exact": ex_D,
        "g_N_exact": ex_N,
    }
