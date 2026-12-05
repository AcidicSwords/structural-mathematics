"""Independent small truth-table oracle and signed-register edge cases."""
import itertools
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from guarded_boundary import (Certificate, acquire, acquire_palette, acquire_resolution, compile_cnf,
                              compile_or_clause, learned_clause, replay, verify)


def sat(clauses, a):
    return all(any(a[abs(l)-1] == (l > 0) for l in c) for c in clauses)


def check_certificate(source, cert):
    costs, C = verify(source, cert)
    assert C < 0 and min(costs, default=0) >= 0
    clause = learned_clause(source, cert)
    for a in itertools.product((0, 1), repeat=source.n):
        if sat(source.clauses, a):
            assert sat((clause,), a)


def run():
    # Feasible root, but a condition forces a contradiction by sharing y.
    source = compile_cnf(3, ((1, 2), (1, -2)))
    assert acquire(source) is None
    cert = acquire(source, (-1, 3))
    assert cert is not None and cert.guard == (-1,)
    check_certificate(source, cert)
    # No single assumption suffices, but a joint source-derived guard does.
    source = compile_cnf(3, ((1, 2, 3), (1, 2, -3)))
    assert acquire(source) is None
    assert all(acquire(source, (l,)) is None for l in (-1, -2, 3, -3))
    cert = acquire(source, (-1, -2))
    assert cert is not None and set(cert.guard) == {-1, -2}
    check_certificate(source, cert)
    # Certificate mutation must not be admitted.
    for bad in (Certificate(cert.guard, (0,)*len(cert.y), cert.z),
                Certificate(cert.guard, tuple(-x for x in cert.y),
                            tuple(-x for x in cert.z)),
                Certificate(cert.guard, cert.y, (0,)*len(cert.z))):
        try:
            verify(source, bad)
        except ValueError:
            pass
        else:
            raise AssertionError("mutated certificate admitted")
    # Arbitrarily wide clause is represented by a linear-size gate chain.
    n, cnf = compile_or_clause((1, -2, 3, 4), 4)
    for a in itertools.product((0, 1), repeat=4):
        ext = [b for b in itertools.product((0, 1), repeat=n-4) if sat(cnf, a+b)]
        assert len(ext) == int(sat(((1, -2, 3, 4),), a))
    # LP infeasibility at the root after conditional cuts (the 2-SAT XOR cycle
    # is locally fractionally feasible before the failed-literal exclusion).
    clauses = ((1, 2), (-1, -2), (2, 3), (-2, -3), (3, 1), (-3, -1))
    source = compile_cnf(3, clauses)
    assert acquire(source) is None
    _, receipts, rejected = acquire_palette(3, clauses, ((1,), (-1,)))
    assert rejected
    for bound_source, receipt in receipts:
        check_certificate(bound_source, receipt)
    # An incomplete palette is not an UNSAT decision.
    _, receipts, rejected = acquire_palette(3, clauses, ())
    assert not receipts and not rejected
    # Complete acquisition from source-pair compositions; no guard palette.
    assert acquire_resolution(3, clauses, budget=0)[0] == "UNKNOWN"
    status, receipts, witness = acquire_resolution(3, clauses)
    assert status == "UNSAT" and witness is None
    assert replay(3, clauses, receipts)
    try:
        replay(3, clauses + ((1,),), receipts)
    except ValueError:
        pass
    else:
        raise AssertionError("foreign source admitted")
    for s, c in receipts:
        check_certificate(s, c)
    assert acquire_resolution(2, ((1, 2), (1, -2)))[0] == "SAT"
    # Exhaustive 2-variable formula family (including all four 2-clauses).
    base = ((1,), (-1,), (2,), (-2,), (1, 2), (1, -2), (-1, 2), (-1, -2))
    for mask in range(256):
        f = tuple(c for i, c in enumerate(base) if (mask >> i) & 1)
        status, receipts, witness = acquire_resolution(2, f)
        expected = any(sat(f, a) for a in itertools.product((0, 1), repeat=2))
        assert (status == "SAT") == expected
        assert replay(2, f, receipts) == (not expected)
        if expected:
            assert sat(f, witness)
        for s, c in receipts:
            check_certificate(s, c)
    # Empty clause, empty source, and direct contradictory units.
    assert acquire(compile_cnf(0, ())) is None
    for s in (compile_cnf(0, ((),)), compile_cnf(1, ((1,), (-1,)))):
        c = acquire(s)
        assert c is not None and c.guard == ()
        check_certificate(s, c)
    # Parity breaker: an O(n) 3-CNF has exponentially many minimal guards
    # on its input coordinates. The circuit itself is a compact alternative.
    n = 4
    parity = []
    p = 1
    for q in range(2, n+1):
        r = n+q-1
        for a, b, c in itertools.product((0, 1), repeat=3):
            if c != (a ^ b):
                parity.append(tuple(-x if v else x for x, v in zip((p,q,r),(a,b,c))))
        p = r
    parity.append((-p,))
    source = compile_cnf(2*n-1, parity)
    a = (1, 0, 0, 0)
    g = tuple(i if v else -i for i, v in enumerate(a, 1))
    c = acquire(source, g)
    assert c is not None and set(c.guard) == set(g)
    check_certificate(source, c)
    for l in g:
        assert acquire(source, tuple(x for x in g if x != l)) is None
    # Signed register: after a wrong active row is pinned, its low bit
    # contradicts the exact identity; peeling preserves a negative total.
    for C in range(-40, 0):
        for width in range(1, 9):
            d = C
            for _ in range(width):
                r = d % 2
                assert all(1-r+2*t != d for t in range(-50, 51))
                d = (d-r)//2
                assert d < 0
    print("guarded boundary: exact certificates, rejection, circuit and signed checks passed")


if __name__ == "__main__":
    run()
