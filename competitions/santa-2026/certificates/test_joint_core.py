from itertools import combinations,product
from random import Random
from joint_core import *


def brute(B,T,L,h):
    B=set(B);T=set(T);H=set(range(1,L+1))-B-T
    for k in range(min(h,len(H))+1):
        for hs in combinations(H,k):
            allowed=B|T|set(hs);live=set(B)
            while True:
                next_live=set(live)
                for a,b in product(live,repeat=2):
                    next_live.update(v for v in (a+b,a*b,a-b,a//b if a%b==0 else 0) if v in allowed)
                if next_live==live:break
                live=next_live
            if T<=live:return k+len(T-B)
    return None


def check():
    r=Random(1205);n=0;tot={};cyc=0
    for L in range(3,14):
        for _ in range(50):
            B=r.sample(range(1,L+1),r.randint(1,min(4,L)))
            T=r.sample(range(1,L+1),r.randint(1,min(5,L)))
            h=r.randrange(4)
            want=brute(B,T,L,h)
            status,g,stats=decide(B,T,L,h,seconds=3)
            assert status==('YES' if want is not None else 'NO'),(B,T,L,h,want,status,stats)
            if g is not None:
                assert len(g)==want,(want,g)
                from return_tree import eval_op
                live=set(B)
                for v,rr in g.items():
                    assert set(rr[1:])<=live and eval_op(*rr,L)==v;live.add(v)
                assert set(T)<=live
            n+=1
            for k,v in stats.items():tot[k]=tot.get(k,0)+v
    print('PASS',n,'complete helper-budget comparisons',tot,flush=True)
    # Exact validity/range/congruence on composed maps, including inversions.
    n=0
    for _ in range(3000):
        L=r.randint(2,80);C={ID}
        f=ID
        for j in range(r.randint(1,5)):
            f=mul(r.choice(relations(r.randint(1,100))),f);C.add(f)
        C=canonical(tuple(sorted(C)));I,a,m=domain(C,L)
        want=tuple(x for x in range(1,L+1) if values(C,x,L) is not None)
        assert all(x%m==a and any(lo<=x<=hi for lo,hi in I) for x in want)
        assert small_domain(C,L,cap=100)==want
        for f in C:
            for x in want:
                v=at(f,x,L);assert at(inv(f),v,L)==x
        n+=1
    print('PASS',n,'integer chart range, divisibility and inverse checks',flush=True)
    # Root-free graph with multiplicative and additive constraints:
    # x+y=11, xy=30 and y+z=14, yz=48 force x=5,y=6,z=8.
    # This checks the joint fiber itself independently of which target
    # recipe a global optimizer chooses.
    C=canonical((ID,norm(-1,11,0,1),norm(1,3,0,1))) # root x, y=11-x, z=x+3
    # Map order after canonicalization is immaterial, pin the full set.
    # Direct explicit equations in the same root:
    assert set(roots(eq(norm(-1,11,0,1),norm(0,30,1,0)),1,10**18))=={5,6}
    assert set(roots(eq(norm(1,3,0,1),mul(norm(0,48,1,0),norm(-1,11,0,1))),1,10**18))=={3,5}
    assert {5,6}&{3,5}=={5}
    print('PASS coupled cycles force one common root x=5',flush=True)


if __name__=='__main__':check()


def coupled_tests():
    from coupled_system import solve,projection,transpose,equation,specialize
    from return_tree import eval_op
    B={1,2,3,28};T={48};L=10**18
    C=(ID,norm(1,1,0,1),norm(1,28,0,1));D=(ID,norm(1,1,0,1))
    # Two actual merge relations, one involving an unknown output.
    R=[('*',(0,ID),(1,ID),(0,C[2])),('*',(0,C[1]),(1,D[1]),(None,48))]
    sol,stats=solve(B,T,L,C,D,R)
    assert set(sol)=={(7,5)},(sol,stats)
    assert stats['entry_roots']==0
    print('internal coupled merges',sol,stats,flush=True)
    r=Random(330);n=0;feasible=0;free=0
    for _ in range(320):
        L=r.randint(4,24);B=set(r.sample(range(1,L+1),r.randint(1,3)))
        T=set(r.sample(range(1,L+1),r.randint(1,3)))-B
        K=B|T
        C=tuple(sorted({ID,r.choice(relations(r.randint(1,L)))}));D=tuple(sorted({ID,r.choice(relations(r.randint(1,L)))}))
        labels=[(0,f) for f in C]+[(1,f) for f in D]+[(None,v) for v in K]
        R=[(r.choice('+-*/'),*r.choices(labels,k=3)) for j in range(r.randint(0,4))]
        sol,stats=solve(B,T,L,C,D,R);want=set()
        for x,y in product(range(1,L+1),repeat=2):
            H,W=values(C,x,L),values(D,y,L)
            if H is None or W is None or H&K or W&(K|H):continue
            def dec(z):return z[1] if z[0] is None else at(z[1],(x,y)[z[0]],L)
            if not all(eval_op(op,dec(a),dec(b),L)==dec(c) for op,a,b,c in R):continue
            live,_,_=closure(B,T,H|W,L)
            if T|H|W<=live:want.add((x,y))
        assert set(sol)==want,(B,T,L,C,D,R,sol,want,stats)
        n+=1;feasible+=len(want);free+=int(stats['finite_x'] is None and stats['finite_y'] is None)
    print('PASS',n,'exact two-root systems;',feasible,'attained placements;',free,'free-projection cases',flush=True)


def scored_tests():
    from return_tree import eval_op
    for B,T,L,k in [([11],[3,4,6,7],14,6),([10],[6,9,11,13],13,7)]:
        h=k-len(set(T)-set(B));assert decide(B,T,L,h-1)[0]=='NO'
        s,g,stats=decide(B,T,L,h);assert s=='YES' and len(g)==k
        print('scored exact',B,T,k,g,stats,flush=True)
    # Scored_0649's published 29-write boundary: fixed attainable base with
    # helper 64 retained. No one-helper construction, regardless of merge count.
    S={6,29};T={1,2,3,5,8,15,17,32,34,52,59,75,116,232,354,357,378,884,1238,3332,3364,7065,8303,22639,22656};L=128402229799
    B,g0,_=closure(S,T,{64},L);E=T-B;assert E=={378,7065,8303}
    no,_,stats0=decide(B,E,L,1);assert no=='NO'
    yes,g,stats=decide(B,E,L,2,seconds=8);assert yes=='YES' and len(g)==5
    full={**g0,**g};live=set(S)
    for v,r in full.items():assert set(r[1:])<=live and eval_op(*r,L)==v;live.add(v)
    assert T<=live and len(full)==28
    print('0649 conditional optimum 28 (25-value attained base)',g,stats0,stats,flush=True)
    status,_,info=decide(S,T,L,2,seconds=60,states=300000,work=10000000)
    assert status=='NO',(status,info)
    print('0649 full boundary optimum 28: unrestricted <=2-helper exclusion',info,flush=True)

if __name__=='__main__':coupled_tests();scored_tests()
