"""Independent enumeration of ternary coefficients and original colourings."""
import sys
from pathlib import Path
from itertools import product
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from color_boundary import graph,from_mask,valid
from color_syndrome import coefficient,lift_nonzero,saturation,lift_saturation,cycle_columns,integrate


def oracle(C,t):
    return [x for x in product((1,2),repeat=len(C)) if all(sum(a*v[j] for a,v in zip(x,C))%3==b for j,b in enumerate(t))]


def run():
    rng=Random(42);checks=lifts=0
    for _ in range(120):
        r=rng.randrange(0,5);C=[tuple(rng.randrange(3) for _ in range(r)) for _ in range(rng.randrange(0,8))]
        for t in list(product(range(3),repeat=r))[:30]:
            W=oracle(C,t);count=len(W)
            for e in (None,1,2,3):
                v,_=coefficient(C,t,e);assert v==(count if e is None else count%3**e);checks+=1
                if v:assert lift_nonzero(C,t,e) in W;lifts+=1
            S=saturation(C,t);Q=oracle(S['projected'],S['projected_target']);assert bool(Q)==bool(W)
            if Q:assert lift_saturation(S,Q[0]) in W
    print('ternary coefficient checks',checks,'actual nonzero lifts',lifts,flush=True)
    checks=0
    for n in range(1,6):
        for m in range(1<<(n*(n-1)//2)):
            a=from_mask(n,m);E,T,C,r=cycle_columns(a)
            want=sum(valid(a,c) for c in product(range(3),repeat=n))
            v,_=coefficient(C,(0,)*r)
            assert v*3**(n-len(T))==want
            if v:assert valid(a,integrate(n,E,T,lift_nonzero(C,(0,)*r)))
            checks+=1
    print('actual graph root-normalized counts',checks,flush=True)
    # Arbitrarily many cycle constraints eliminated by actual pair saturation.
    k=48;a=graph(1+2*k,[(0,2*i+1) for i in range(k)]+[(2*i+1,2*i+2) for i in range(k)]+[(0,2*i+2) for i in range(k)])
    E,T,C,r=cycle_columns(a);S=saturation(C,(0,)*r)
    assert r==k and len(S['basis'])==k and not S['left']
    x=lift_saturation(S,());assert valid(a,integrate(len(a),E,T,x))
    print('actual saturated tension chart',dict(vertices=len(a),rank=r,eliminated=len(S['basis']),remaining=len(S['left'])),flush=True)
    print('all exact tests passed',flush=True)

if __name__=='__main__':run()


def check_modular_cnf():
    from color_syndrome import modular_cnf_graph
    def count(a,P):
        # independent pinned-list counting recursion, dynamically choose
        # the unassigned vertex with the fewest currently allowed colours.
        n=len(a);C=dict(P)
        if any(C[u]==C[v] for u,v in __import__('itertools').combinations(C,2) if a[u]>>v&1):return 0
        def go():
            if len(C)==n:return 1
            opts=[]
            for v in range(n):
                if v in C:continue
                L=set(range(3))-{c for u,c in C.items() if a[u]>>v&1}
                if not L:return 0
                opts.append((len(L),v,L))
            _,v,L=min(opts,key=lambda q:(q[0],q[1]));z=0
            for c in L:C[v]=c;z+=go();del C[v]
            return z
        return go()
    n=3;checks=0
    # All literal polarities and all eight Boolean rows; duplication squares
    # the actual number of completions, not merely its expected residue.
    for signs in product((-1,1),repeat=3):
        c=tuple((i+1)*s for i,s in enumerate(signs));N,E,B=modular_cnf_graph(n,[c]);A=graph(N,E)
        for x in product((0,1),repeat=n):
            pin={0:0,1:1,2:2,**{u:x[i] for i,(u,v) in enumerate(B)},**{v:1-x[i] for i,(u,v) in enumerate(B)}}
            z=count(A,pin);ok=any(x[abs(a)-1]==int(a>0) for a in c)
            assert z%3==int(ok) and bool(z)==ok;checks+=1
    for c in ((1,),(-1,), (1,2),(-1,2), (1,1,-1),()):
        N,E,B=modular_cnf_graph(2,[c]);A=graph(N,E);want=sum(any(x[abs(a)-1]==int(a>0) for a in c) for x in product((0,1),repeat=2))
        assert count(A,{0:0,1:1,2:2})%3==want%3;checks+=1
    for C in ([],[(1,)],[(1,),(-1,)],[(1,2),(-1,-2)],[(1,2,3)]):
        N,E,B=modular_cnf_graph(3,C);A=graph(N,E);want=sum(all(any(x[abs(a)-1]==int(a>0) for a in c) for c in C) for x in product((0,1),repeat=3))
        z=count(A,{0:0,1:1,2:2});assert z%3==want%3 and bool(z)==bool(want)
        assert count(A,{2:2})==2*z;checks+=1
    print('modulo-three CNF gadget comparisons',checks,flush=True)

if __name__=='__main__':check_modular_cnf()
