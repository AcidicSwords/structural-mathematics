"""Affine quotient acquisition, exponential-guard breaker and unified replay."""
from itertools import product
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from guarded_boundary import acquire, compile_cnf
from affine_boundary import (AffineCertificate, decide, enrich, project_affine,
                             solve_affine, verify_affine, verify_decision)


def parity_chain(n, start, parity):
    clauses = []
    p = 1
    for q in range(2, n+1):
        r = start+q-2
        for a, b, c in product((0, 1), repeat=3):
            if c != (a ^ b):
                clauses.append(tuple(-x if v else x for x, v in zip((p,q,r),(a,b,c))))
        p = r
    clauses.append((p if parity else -p,))
    return tuple(clauses)


def run():
    # A single parity equation replaces 2**(n-1) minimal original-literal guards.
    n = 20
    f = parity_chain(n, n+1, 0)
    source = compile_cnf(2*n-1, f)
    conflict, projected, exact = project_affine(source, range(1, n+1))
    assert conflict is None and exact and len(projected) == 1
    cert = projected[0]
    assert (cert.mask, cert.rhs) == ((1 << n)-1, 0)
    assert verify_affine(source, cert)
    result = decide(source.n, f, budget=0)
    assert result[0:2] == ("SAT", "affine") and verify_decision(source.n, f, result)
    # Opposite parities with separate auxiliary variables, no supplied grouping.
    g = f + parity_chain(n, 2*n, 1)
    source = compile_cnf(3*n-2, g)
    result = decide(source.n, g, budget=0)
    assert result[0:2] == ("UNSAT", "affine") and verify_decision(source.n, g, result)
    try:
        verify_affine(source, AffineCertificate(0, 1, 0))
    except ValueError:
        pass
    else:
        raise AssertionError("false affine certificate accepted")
    # A single disjunction has non-affine local support: do not call its hull SAT.
    f = ((1, 2),)
    source = compile_cnf(2, f)
    assert solve_affine(source)[0] == "UNKNOWN"
    result = decide(2, f)
    assert result[0:2] == ("SAT", "guarded") and verify_decision(2, f, result)
    # An affine-invisible UNSAT source must cross to guarded learning.
    # Four clauses on two variables would be grouped and detected immediately;
    # use independent scopes for each implication of an inconsistent 2-SAT cycle.
    f = ((1, 2), (-1, 3), (-2, 3), (-3, 4), (-3, -4))
    source = compile_cnf(4, f)
    assert solve_affine(source)[0] == "UNKNOWN"
    result = decide(4, f)
    assert result[0:2] == ("UNSAT", "guarded") and verify_decision(4, f, result)
    # Neither the root LP nor the affine relaxation alone refutes this source.
    # Cancellation x xor a xor b = 0, a xor b = 0 forces x = 0; the
    # non-affine OR requires x = 1 after y,z are false. Transfer the new
    # unit equation into the LP, and reject without any guarded iterations.
    f = tuple(tuple(-x if v else x for x,v in zip((1,2,3), a))
              for a in product((0,1), repeat=3) if sum(a) % 2)
    f += ((2,-3), (-2,3), (-4,), (-5,), (1,4,5))
    source = compile_cnf(5, f)
    assert solve_affine(source)[0] == "UNKNOWN" and acquire(source) is None
    enriched = enrich(source)
    assert (-1,) in enriched.clauses and acquire(enriched) is not None
    result = decide(5, f, budget=0)
    assert result[0:2] == ("UNSAT", "guarded") and verify_decision(5, f, result)
    # Independent complete oracle over all 256 subsets of the 2-variable palette.
    base = ((1,), (-1,), (2,), (-2,), (1, 2), (1, -2), (-1, 2), (-1, -2))
    for mask in range(256):
        f = tuple(c for i,c in enumerate(base) if mask >> i & 1)
        expected = any(all(any(a[abs(l)-1] == int(l > 0) for l in c) for c in f)
                       for a in product((0,1), repeat=2))
        result = decide(2, f)
        assert (result[0] == "SAT") == expected and verify_decision(2, f, result)
    print("affine boundary: source projection, 20-bit parity, unified replay passed")


if __name__ == "__main__":
    run()
