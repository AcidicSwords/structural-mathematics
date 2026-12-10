"""Exact factoring/interface experiments. Python standard library only.

No routine receives a prime factorization as input. Tiny-prime enumeration is
used only by independent verification of the conditional algebraic theorems.
"""

from collections import deque
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path
import json
import random


def rowmul(v, A, N):
    return [sum(v[k] * A[k][j] for k in range(len(v))) % N
            for j in range(len(v))]


def matmul(A, B, N):
    return [[sum(x * y for x, y in zip(row, col)) % N
             for col in zip(*B)] for row in A]


def acquire_or_factor(N, operators, observers):
    """Unit-pivot closure. Input is explicit matrices and observation rows.

    Output is either a proper factor with a literal residual certificate, or
    C,S,B_j,observer coefficients satisfying all required intertwining laws.
    Queue labels retain the source observer and actual operator word.
    """
    d = len(operators[0]) if operators else len(observers[0])
    basis, pivots, accepted = [], [], []
    queue = deque((list(q), i, []) for i, q in enumerate(observers))
    inspected = 0
    while queue:
        raw, source, word = queue.popleft()
        raw = [x % N for x in raw]
        rem = raw[:]
        coeff = []
        for row, pivot in zip(basis, pivots):
            c = rem[pivot]
            coeff.append(c)
            rem = [(x - c * y) % N for x, y in zip(rem, row)]
        inspected += 1
        pivot = next((j for j, x in enumerate(rem) if x), None)
        if pivot is None:
            continue
        g = gcd(rem[pivot], N)
        if g > 1:
            assert 1 < g < N
            return {"kind": "factor", "factor": g, "cofactor": N // g,
                    "residual": rem, "pivot": pivot,
                    "pivot_value": rem[pivot], "basis_before": basis,
                    "reduction_coefficients": coeff, "raw_row": raw,
                    "source_observer": source, "word": word,
                    "inspected": inspected}
        new = [(x * pow(rem[pivot], -1, N)) % N for x in rem]
        for i, old in enumerate(basis):
            c = old[pivot]
            basis[i] = [(x - c * y) % N for x, y in zip(old, new)]
        pos = sum(p < pivot for p in pivots)
        basis.insert(pos, new)
        pivots.insert(pos, pivot)
        accepted.append({"source_observer": source, "word": word,
                         "raw_row": raw})
        for j, A in enumerate(operators):
            queue.append((rowmul(raw, A, N), source, word + [j]))
    r = len(basis)
    S = [[int(i == pivots[j]) for j in range(r)] for i in range(d)]
    reduced = []
    for A in operators:
        CA = [rowmul(row, A, N) for row in basis]
        reduced.append([[row[p] for p in pivots] for row in CA])
    qcoef = [[q[p] % N for p in pivots] for q in observers]
    return {"kind": "interface", "rank": r, "C": basis, "S": S,
            "operators": reduced, "observer_coefficients": qcoef,
            "pivots": pivots, "accepted_words": accepted,
            "inspected": inspected}


def check_result(N, A, Q, result):
    if result["kind"] == "factor":
        g = result["factor"]
        assert 1 < g < N and N % g == 0
        row = [x % N for x in Q[result["source_observer"]]]
        for j in result["word"]:
            row = rowmul(row, A[j], N)
        assert row == result["raw_row"]
        for c, b in zip(result["reduction_coefficients"],
                        result["basis_before"]):
            row = [(x - c*y) % N for x, y in zip(row, b)]
        assert row == result["residual"]
        assert gcd(row[result["pivot"]], N) == g
    else:
        C, S, r = result["C"], result["S"], result["rank"]
        if r:
            assert matmul(C, S, N) == [[int(i == j) for j in range(r)]
                                      for i in range(r)]
            for op, bar in zip(A, result["operators"]):
                assert matmul(C, op, N) == matmul(bar, C, N)
            assert matmul(result["observer_coefficients"], C, N) == [
                [x % N for x in row] for row in Q]
        else:
            assert all(x % N == 0 for row in Q for x in row)


def torusmul(x, y, D, N):
    a, b = x
    c, d = y
    return ((a*c+D*b*d) % N, (a*d+b*c) % N)


def toruspower(x, exponent, D, N):
    out, steps = (1, 0), 0
    while exponent:
        if exponent & 1:
            out = torusmul(out, x, D, N)
            steps += 1
        x = torusmul(x, x, D, N)
        steps += 1
        exponent >>= 1
    return out, steps


def lucas_trace(P, k, N):
    """Return V_k(P) by a binary pair ladder, using no eigenvalues."""
    x, y = 2 % N, P % N
    for bit in bin(k)[2:]:
        even = (x*x-2) % N
        odd = (x*y-P) % N
        next_even = (y*y-2) % N
        if bit == '0':
            x, y = even, odd
        else:
            x, y = odd, next_even
    return x


def prime_divisors(N):
    out, p = [], 2
    while p*p <= N:
        if N % p == 0:
            out.append(p)
            while N % p == 0:
                N //= p
        p += 1
    if N > 1:
        out.append(N)
    return out


def rank_mod(rows, p):
    if not rows:
        return 0
    M = [[v % p for v in row] for row in rows]
    r = 0
    for c in range(len(M[0])):
        k = next((i for i in range(r, len(M)) if M[i][c]), None)
        if k is None:
            continue
        M[r], M[k] = M[k], M[r]
        scale = pow(M[r][c], -1, p)
        M[r] = [x * scale % p for x in M[r]]
        for i in range(len(M)):
            if i != r:
                scale = M[i][c]
                M[i] = [(x-scale*y) % p for x,y in zip(M[i], M[r])]
        r += 1
        if r == len(M):
            break
    return r


def observer_rank(A, Q, p):
    rows = [q[:] for q in Q]
    while True:
        r = rank_mod(rows, p)
        more = [rowmul(q, a, p) for q in rows for a in A]
        if rank_mod(rows + more, p) == r:
            return r
        rows += more


def order_torus(x, p, D):
    y = (1, 0)
    bound = p - (1 if pow(D % p, (p-1)//2, p) == 1 else -1)
    for k in range(1, bound+1):
        y = torusmul(y, x, D, p)
        if y == (1, 0):
            return k
    raise AssertionError("Lagrange bound failed")


def valuations(a, p):
    assert a != 0
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def main():
    receipt = {"description": "Exact modular certificates, no floating point"}
    examples = []
    for N, M in [(253,60), (391,4), (77,60), (8051,60), (121,12)]:
        (a,b), steps = toruspower((3,2),M,2,N)
        U = [[a,2*b % N],[b,a]]
        result = acquire_or_factor(N,[U],[[1,0]])
        check_result(N,[U],[[1,0]],result)
        trace = lucas_trace(6,M,N)
        assert trace == 2*a % N
        examples.append({"N":N,"exponent":M,"a":a,"b":b,
                         "trace":trace,"torus_multiplications":steps,
                         "trace_plus_identity_gcd":gcd(trace-2,N),
                         "trace_minus_identity_gcd":gcd(trace+2,N),
                         "coordinate_gcd":gcd(b,N),"acquisition":result,
                         "independent_local_orders":{
                             str(p):order_torus((3,2),p,2)
                             for p in prime_divisors(N)}})
    receipt["pell_examples"] = examples

    # Source acquisition without a pre-supplied norm-one point. Cayley seeds
    # are uniform on each local torus minus its identity, conditional on the
    # denominator being a unit. Verify the exact probability formula by full
    # enumeration of two tiny composite examples.
    cayley = []
    for N in [253,8051]:
        M, D = 60, 2
        counters = {"denominator_factor":0,"unit_denominator":0,
                    "proper_return_factor":0,"return_gcd_one":0,
                    "return_gcd_N":0,"denominator_gcd_N":0}
        for t in range(N):
            denominator = (t*t-D) % N
            g = gcd(denominator,N)
            if g > 1:
                counters["denominator_factor" if g < N
                         else "denominator_gcd_N"] += 1
                continue
            counters["unit_denominator"] += 1
            inv = pow(denominator,-1,N)
            u = ((t*t+D)*inv % N, 2*t*inv % N)
            assert (u[0]*u[0]-D*u[1]*u[1]) % N == 1
            (a,b),_ = toruspower(u,M,D,N)
            g = gcd(2*a-2,N)
            counters["return_gcd_one" if g == 1 else
                     "return_gcd_N" if g == N else
                     "proper_return_factor"] += 1
        ps = prime_divisors(N)
        ms = [p-(1 if pow(D,(p-1)//2,p) == 1 else -1) for p in ps]
        from fractions import Fraction
        alpha = [Fraction(gcd(M,m)-1,m-1) for m in ms]
        all_return = all_nonreturn = Fraction(1)
        for a in alpha:
            all_return *= a
            all_nonreturn *= 1-a
        success = 1-all_return-all_nonreturn
        assert Fraction(counters["proper_return_factor"],
                        counters["unit_denominator"]) == success
        cayley.append({"N":N,"exponent":M,"counts":counters,
                       "local_torus_orders":ms,
                       "conditional_return_probabilities":[str(a) for a in alpha],
                       "conditional_proper_factor_probability":str(success)})
    receipt["cayley_source_acquisition"] = cayley

    original = acquire_or_factor(253, [[[3,4],[2,3]]], [[1,0]])
    check_result(253, [[[3,4],[2,3]]], [[1,0]], original)
    assert original["kind"] == "interface" and original["rank"] == 2
    receipt["unpowered_pell_interface"] = original

    # The literal stacked commutator interface: a centralizer defect is a
    # factor certificate over Z/N and a coercivity witness over the reals.
    N, a, b, D = 253, 166, 55, 2
    B, S = [[a,D*b % N],[b,a]], [[1,1],[0,1]]
    traceless_basis = [[[1,0],[0,-1]], [[0,1],[0,0]], [[0,0],[1,0]]]
    columns = []
    for X in traceless_basis:
        col = []
        for op in [B,S]:
            left, right = matmul(op,X,N), matmul(X,op,N)
            col += [(left[i][j]-right[i][j]) % N for i in range(2) for j in range(2)]
        columns.append(col)
    stacked = [list(row) for row in zip(*columns)]
    cr = acquire_or_factor(N,[],stacked)
    check_result(N,[],stacked,cr)
    assert cr["kind"] == "factor" and cr["factor"] == 11
    assert rank_mod(stacked,11) == 2 and rank_mod(stacked,23) == 3
    receipt["commutator_interface"] = {"stacked_rows":stacked,
        "rank_mod_11":2,"rank_mod_23":3,"acquisition":cr}

    # Polynomial identity underlying the real coercivity argument.
    for D in [-3,-1,0,1,2,5]:
        for b in [-4,-1,0,1,3]:
            for x,y,z in [(-2,3,1),(1,0,1),(0,2,-1),(0,0,0)]:
                X = [[x,y],[z,-x]]
                B = [[7,D*b],[b,7]]
                S = [[1,1],[0,1]]
                sq = 0
                for op in [B,S]:
                    left = [[sum(op[i][k]*X[k][j] for k in range(2))
                             for j in range(2)] for i in range(2)]
                    right = [[sum(X[i][k]*op[k][j] for k in range(2))
                              for j in range(2)] for i in range(2)]
                    sq += sum((left[i][j]-right[i][j])**2
                              for i in range(2) for j in range(2))
                formula = 4*(1+b*b*(D*D+1))*x*x+2*z*z+2*b*b*(D*z-y)**2
                assert sq == formula
                denom = 1+(D*D+1)*b*b
                assert sq*denom >= 2*b*b*(2*x*x+y*y+z*z)
    receipt["real_commutator_identity_checks"] = 6*5*4

    rng = random.Random(20261209)
    sampled, factor_count, interface_count, unequal_rank_count = 0,0,0,0
    for N in [15,21,35,77,121,143,253]:
        for d in [1,2,3,4]:
            for _ in range(15):
                A = [[[rng.randrange(N) for _ in range(d)] for _ in range(d)]
                     for _ in range(2)]
                Q = [[rng.randrange(N) for _ in range(d)]]
                result = acquire_or_factor(N,A,Q)
                check_result(N,A,Q,result)
                ranks = [observer_rank(A,Q,p) for p in prime_divisors(N)]
                if len(set(ranks)) > 1:
                    unequal_rank_count += 1
                    assert result["kind"] == "factor"
                if result["kind"] == "interface":
                    interface_count += 1
                    assert all(r == result["rank"] for r in ranks)
                else:
                    factor_count += 1
                sampled += 1
    receipt["seeded_matrix_checks"] = {"cases":sampled,
        "proper_factor_cases":factor_count,"closed_interface_cases":interface_count,
        "unequal_local_rank_cases":unequal_rank_count}

    # Exhaustively compare torus trace/rank conditions over small odd fields.
    torus_checks = 0
    for p in [3,5,7,11,13,17,19,23,29,31]:
        for D in range(1,p):
            order = p - (1 if pow(D,(p-1)//2,p) == 1 else -1)
            for a in range(p):
                for b in range(p):
                    if (a*a-D*b*b) % p != 1:
                        continue
                    powered,_ = toruspower((a,b),order,D,p)
                    assert powered == (1,0)
                    assert ((2*a-2) % p == 0) == ((a,b) == (1,0))
                    assert ((2*a+2) % p == 0) == ((a,b) == (p-1,0))
                    assert (b == 0) == (a in [1,p-1])
                    torus_checks += 1
    receipt["exhaustive_torus_checks"] = torus_checks

    # Exact integer coefficient valuations, rather than reduced residues.
    a,b = 1,0
    for _ in range(12):
        a,b = 3*a+4*b,2*a+3*b
    assert valuations(a-1,11) == 2*valuations(b,11)
    receipt["prime_power_precision"] = {"a_12":a,"b_12":b,
        "v_11_a_minus_1":valuations(a-1,11),"v_11_b":valuations(b,11),
        "gcd_trace_minus_2_121":gcd(2*a-2,121),"gcd_b_121":gcd(b,121)}

    # A nontrivial CRT idempotent acquired from the actual Pell factor.
    N,d = 253,11
    cofactor = N//d
    e = cofactor*pow(cofactor,-1,d) % N
    assert (e*e-e) % N == 0 and e % d == 1 and e % cofactor == 0
    receipt["idempotent"] = {"N":N,"e":e,"e_squared_mod_N":e*e%N,
                              "gcd_e":gcd(e,N),"gcd_e_minus_1":gcd(e-1,N)}

    # A scalar product may merge complementary factor certificates.
    assert gcd(7*11,77) == 77 and gcd(7,77) == 7 and gcd(11,77) == 11
    receipt["batch_saturation_counterexample"] = {
        "N":77,"leaves":[7,11],"product_gcd":77,"leaf_gcds":[7,11]}

    # Naive composite power is not generally Frobenius; Carmichael identity
    # shows that even a special positive case need not separate CRT factors.
    assert pow(2,15,15) == 8 and (pow(1,15,15)+pow(1,15,15)) % 15 == 2
    assert all(pow(x,561,561) == x for x in range(561))
    receipt["composite_frobenius_checks"] = {
        "N15_nonadditivity": {"power_of_sum":8,"sum_of_powers":2},
        "N561_power_map_is_identity_for_all_residues":True}

    receipt["script_sha256"] = sha256(Path(__file__).read_bytes()).hexdigest()
    target = Path(__file__).with_suffix('.json')
    target.write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({"output":str(target),"matrix_cases":sampled,
                      "torus_points_checked":torus_checks,
                      "pell_examples":len(examples),"all_checks_passed":True}))


if __name__ == '__main__':
    main()
