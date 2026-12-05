"""Independent truth-table checks for the exact nonlinear elimination rules."""
from dataclasses import replace
from itertools import product
from pathlib import Path
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from nonlinear_boundary import (Basis, ONE, compile_source, decide, functional_pivot,
                                intersection, mul, project, replay, satisfies, value)


def zeros(rows, bits):
    return not any(value(p, bits) for p in rows)


def gate(scope, allowed):
    return tuple(tuple(-x if v else x for x,v in zip(scope,a))
                 for a in product((0,1), repeat=len(scope)) if not allowed(*a))


def duplicate_and_parity(k):
    """Two distinct feature chains describe opposite parities of the same ANDs."""
    n = 4*k
    clauses = []
    for i in range(k):
        x,y,a,b = 4*i+1,4*i+2,4*i+3,4*i+4
        for z in (a,b):
            clauses.extend(gate((x,y,z), lambda x,y,z: z == (x & y)))
    for side in (3,4):
        p = side
        for i in range(1,k):
            q = 4*i+side
            n += 1
            clauses.extend(gate((p,q,n), lambda p,q,r: r == (p ^ q)))
            p = n
        clauses.append((p if side == 4 else -p,))
    return n, tuple(clauses)


def run():
    rng = random.Random(1205)
    comparisons = 0
    for n in range(1,6):
        for _ in range(60):
            # General Boolean polynomial systems, not just CNF.
            rows = Basis(frozenset(m for m in range(1<<n) if rng.randrange(5)==0)
                         for _ in range(rng.randrange(1,7))).rows()
            i = rng.randrange(n)
            bit = 1<<i
            for mode in (True,False):
                projected, _ = project(rows,bit,use_functional=mode)
                for a in range(1<<n):
                    if a & bit:
                        continue
                    assert zeros(projected,a) == (zeros(rows,a) or zeros(rows,a|bit))
                    comparisons += 1
    # Strict shared-span reduction: x is irrelevant to 30 independent equations.
    shared = tuple(frozenset((1<<i,)) for i in range(1,31))
    rows = shared + (frozenset((1,2,4)),)
    projected, info = project(rows,1,use_functional=False)
    assert info[0] == 'shared' and info[1] >= 30
    assert info[2]*info[3] <= 1
    assert all(not Basis(projected).reduce(p) for p in shared)
    # A functional pivot is acquired from a combination, not a supplied gate.
    # x+x*y+y*z=0 and x*y=0 force x=y*z.
    rows = (frozenset((1,3,6)),frozenset((3,)))
    assert functional_pivot(rows,1) == frozenset((6,))
    # Local nonlinear identity exposes duplicate feature cancellation.
    n,f = duplicate_and_parity(20)
    rows, raw = compile_source(n,f)
    assert not Basis(rows).reduce(ONE)
    result = decide(n,f,max_steps=0)
    assert result.result == 'UNSAT' and not result.order and replay(n,f,result)
    assert not replay(n,(),result)
    # Quadratic AND relation has no nonzero affine identity.
    allowed = tuple((a,b,a&b) for a,b in product((0,1), repeat=2))
    assert all(len({sum(v for j,v in enumerate(a) if mask>>j&1)%2 for a in allowed})==2
               for mask in range(1,8))
    # Exhaustive two-variable source palette and seeded arbitrary 3-CNF.
    base = ((1,),(-1,),(2,),(-2,),(1,2),(1,-2),(-1,2),(-1,-2))
    checked = 0
    for n,f in [(2,tuple(c for j,c in enumerate(base) if m>>j&1)) for m in range(256)]+[
        (n,tuple(tuple(rng.choice((-1,1))*x for x in rng.sample(range(1,n+1),rng.randrange(0,min(n,3)+1)))
                 for _ in range(rng.randrange(0,13)))) for n in range(1,7) for _ in range(60)]:
        rows,_ = compile_source(n,f)
        for a in range(1<<n):
            assert zeros(rows,a)==satisfies(f,a)
        expected = any(satisfies(f,a) for a in range(1<<n))
        for order in (tuple(range(n)),tuple(reversed(range(n))),None):
            result = decide(n,f,order)
            assert (result.result=='SAT')==expected and replay(n,f,result)
            assert not replay(n,f,replace(result,peak_terms=result.peak_terms+1))
            checked += 1
    assert decide(2,((1,2),),max_steps=0).result=='UNKNOWN'
    assert decide(0,()).result=='SAT' and decide(0,((),)).result=='UNSAT'
    print(f'nonlinear projection: {comparisons} exact comparisons, {checked} source decisions; '
          f'20-feature contradiction uses {raw} local rows and zero variable eliminations')


if __name__ == '__main__':
    run()
