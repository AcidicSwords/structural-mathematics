"""Independent literal checks of source-acquired internal incidences."""
from itertools import combinations,product
from random import Random
from joint_core import ID,norm,relations,values,Search,decide
from incidence_acquisition import causal_solve,transposed_solve,Grammar,linear_projection,Z
from coupled_system import resultant,equation,transpose
from fork_equations import ev
from test_joint_core import brute


def literal(a,b,L):
    out={a+b,a*b,a-b,b-a}
    if a%b==0:out.add(a//b)
    if b%a==0:out.add(b//a)
    return {x for x in out if 1<=x<=L}


def reached(B,V,L):
    R=set(B)
    while True:
        S=R|{v for a,b in product(R,repeat=2) for v in literal(a,b,L) if v in V}
        if R==S:return R
        R=S


def compare_charts():
    rng=Random(1206);checks=solutions=projections=pruned=0
    for _ in range(240):
        L=rng.randint(4,24)
        B=set(rng.sample(range(1,L+1),rng.randint(1,min(3,L))))
        T=set(rng.sample(range(1,L+1),rng.randint(1,min(3,L))))-B
        F=set(rng.sample(sorted(set(range(1,L+1))-B-T),min(rng.randrange(2),L-len(B|T))))
        C=tuple(sorted({ID,*[rng.choice(relations(rng.randint(1,L))) for _ in range(rng.randrange(2))]}))
        D=tuple(sorted({ID,*[rng.choice(relations(rng.randint(1,L))) for _ in range(rng.randrange(2))]}))
        K=B|T|F;want=set()
        for x,y in product(range(1,L+1),repeat=2):
            H,W=values(C,x,L),values(D,y,L)
            if H is None or W is None or H&K or W&(K|H):continue
            V=K|H|W
            if V<=reached(B,V,L):want.add((x,y))
        # Projection limits merely relax clauses. Even zero projected
        # equations must yield the same actual attained placements.
        cap=rng.choice((0,32,512))
        got,stats=causal_solve(B,T,F,L,C,D,projection_cap=cap,all_placements=True)
        assert set(got)==want,(B,T,F,L,C,D,got,want,stats)
        transposed,st=transposed_solve(B,T,F,L,C,D,all_placements=True)
        assert set(transposed)==want,(B,T,F,L,C,D,transposed,want,st)
        # Independent arithmetic replay of BOTH acquired traces, including
        # the selected internal first-entry gate and differential closure.
        for solutions0 in (got,transposed):
            for (x,y),g in solutions0.items():
                live=set(B)
                for v,(op,a,b) in g.items():
                    assert a in live and b in live and v not in live
                    if op=='+':z=a+b
                    elif op=='-':z=a-b
                    elif op=='*':z=a*b
                    elif op=='/' and a%b==0:z=a//b
                    else:raise AssertionError('invalid arithmetic')
                    assert v==z and 1<=v<=L;live.add(v)
                assert K|values(C,x,L)|values(D,y,L)<=live
        checks+=1;solutions+=len(want);projections+=stats['resultants'];pruned+=stats['projected_away']
    print('PASS',checks,'independent charts, two acquisition orders;',solutions,'attained placements;',projections,'projections;',pruned,'projected-away root/curve incidences',flush=True)


def compare_projection():
    rng=Random(8);checks=0
    for _ in range(1000):
        p=tuple(tuple(rng.randint(-5,5) for _ in range(rng.randint(1,4))) for j in range(2))
        from coupled_system import trim
        from fork_equations import poly
        p=trim(tuple(poly(c) for c in p))
        q=trim(tuple(poly(rng.randint(-5,5) for _ in range(rng.randint(1,4))) for j in range(rng.randint(2,4))))
        if len(p)!=2 or len(q)<2:continue
        r=linear_projection(p,q);s=resultant(p,q)
        assert r==s,(p,q,r,s)
        checks+=1
    print('PASS',checks,'linear-resultant determinant comparisons',flush=True)


def compare_global():
    rng=Random(531);count=automatic=0
    for _ in range(300):
        L=rng.randint(6,16);B=rng.sample(range(1,L+1),rng.randint(1,3));T=rng.sample(range(1,L+1),rng.randint(1,4));h=rng.randrange(4)
        want=brute(B,T,L,h)
        status,g,s=decide(B,T,L,h,seconds=5,states=200000,work=5000000)
        assert status==('NO' if want is None else 'YES'),(B,T,L,h,status,want,s)
        if g is not None:assert len(g)==want
        automatic+=s['incidence_calls'];count+=1
    print('PASS',count,'unrestricted helper-budget comparisons;',automatic,'automatically acquired two-root charts',flush=True)

def source_acquired():
    # No chart, helper values, or preferred integers supplied to Search.
    B={12,14};T={338688,4064256,5531904,340};L=10**9
    s=Search(B,T,L,3,seconds=20,states=300000,work=10000000);g=s.solve()
    assert g is not None and len(g)==7 and s.incidence_witnesses
    rec=s.incidence_receipt
    assert rec['binary_entries']==1 and rec['entry_write']==(28224,('*',144,196)),rec
    assert g[28224]==('*',144,196)
    assert rec['entry_equation']==((0,340,-1),(-1,))
    assert decide(B,T,L,2,seconds=20,internal=False)[0]=='NO'
    print('PASS source-only optimum 7, acquired quadratic binary entry',rec,flush=True)


def scored_boundary():
    # Numerical source from the retained scored_0649 boundary, not a
    # generated example or the complete puzzle's 32-target receiver.
    B={6,29};T={1,2,3,5,8,15,17,32,34,52,59,75,116,232,354,357,378,884,1238,3332,3364,7065,8303,22639,22656};L=128402229799
    from time import monotonic
    results=[]
    for mode in (True,False):
        t=monotonic();status,g,s=decide(B,T,L,2,seconds=60,states=300000,work=10000000,internal=mode)
        assert status=='NO' and g is None,(status,s)
        results.append((mode,s,monotonic()-t))
    assert results[0][1]['incidence_transposed'] and results[0][1]['incidence_fallbacks']==0
    assert results[0][1]['incidence_replays']+results[0][1]['replays']<results[1][1]['replays']
    print('PASS scored_0649 same unrestricted two-helper exclusion, automatic versus original',results,flush=True)
    from return_tree import exchange
    from implicit_boundary import closure
    _,old,_=closure(B,T,{7,23,64,361},L)
    out,stats=exchange(B,T,L,old,cut_cap=20,helper_cap=2,seconds=30,node_cap=400000,joint=True)
    assert out and len(out[0])==28 and stats['capped']==0,(out,stats)
    live=set(B)
    for v,(op,a,b) in out[0].items():
        assert a in live and b in live and v in literal(a,b,L)
        live.add(v)
    assert T<=live
    print('PASS actual 29-to-28 boundary through integrated return-cut exchange',stats,flush=True)


if __name__=='__main__':
    compare_projection();compare_charts();compare_global();source_acquired();scored_boundary()
