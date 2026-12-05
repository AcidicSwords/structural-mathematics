"""Independent finite sign, graph-colouring and orbit-count oracles."""
import sys
from pathlib import Path
from itertools import product,combinations
from random import Random
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from color_cycle_receiver import (solve,decide,solve_graph,closure,lift,rref,
    signed_orbit_quotient,symmetry_count,edge_action,triangle_equalities)
from color_syndrome import cycle_columns,integrate
from color_boundary import graph,from_mask,valid

rng=Random(42137)
def support(C,r):
    D=Counter()
    for x in product((1,2),repeat=len(C)):
        D[tuple(sum(a*c[i] for a,c in zip(x,C))%3 for i in range(r))]+=1
    return D

def normalized(n,E):
    # Direct colour enumeration, rooting each connected component.
    par=list(range(n))
    def root(i):
        while par[i]!=i:i=par[i]
        return i
    for i,j in E:par[root(i)]=root(j)
    roots={root(i) for i in range(n)}
    free=[i for i in range(n) if i not in roots];z=[0]*n;c=0
    for x in product(range(3),repeat=len(free)):
        for i,a in zip(free,x):z[i]=a
        c+=all(z[i]!=z[j] for i,j in E)
    return c

cases=fc=dc=0
for _ in range(240):
    r=rng.randrange(5);m=rng.randrange(10);C=tuple(tuple(rng.randrange(3) for _ in range(r)) for _ in range(m));D=support(C,r)
    for t in product(range(3),repeat=r):
        R=solve(C,t,cap=1000);w=D[t];assert R['status']==('SAT' if w else 'UNSAT') and R['count']==w
        P=solve(C,t,precision=1,cap=1000);assert P['status']==R['status'] and P['count']==w%3
        if cases%17==0:
            Z=decide(C,t,search_cap=1000);assert Z['status']==R['status'];dc+=1
        cases+=1
    # Check bijection for the entire original sign fibre, not just count.
    t=tuple(rng.randrange(3) for _ in range(r));R=closure(C,t)
    old={x for x in product((1,2),repeat=m) if tuple(sum(a*c[i] for a,c in zip(x,C))%3 for i in range(r))==t}
    new=set()
    if R is not None:
        A,b,_,H,_=R
        for x in product((1,2),repeat=len(A)):
            if tuple(sum(a*c[i] for a,c in zip(x,A))%3 for i in range(len(b)))!=b:continue
            for h in reversed(H):x=lift(h,x)
            assert x not in new;new.add(x)
    assert new==old;fc+=1
print('signed linear fibres',cases,'full bijections',fc,'hybrid decisions',dc,flush=True)

checks=0;rounds=0;example=None
for n in range(6):
    for m in range(1<<(n*(n-1)//2)):
        a=from_mask(n,m);E,T,C,r=cycle_columns(a);w=normalized(n,E);R=solve_graph(a,cap=100000)
        assert R['count']==w and R['status']==('SAT' if w else 'UNSAT')
        if w:assert valid(a,R['colors'])
        if R.get('rounds',0):rounds+=1;example=(n,E,R['rounds'])
        checks+=1
print('all graphs through five vertices',checks,'further closure cases',rounds,'example',example,flush=True)
# Dense graph, triangle-generated cycle space, no count enumeration.
n=60;E=[(i,j) for i,j in combinations(range(n),2) if i//20!=j//20];a=graph(n,E);R=solve_graph(a,cap=1)
assert R['count']==2 and R['residual_rank']==0 and R['residual_signs']==1 and valid(a,R['colors'])
print('dense tripartite',n,len(E),{k:v for k,v in R.items() if k not in ('colors','witness')},flush=True)
# Triangle-free 4-chromatic graph: no spurious universal small-rank assertion.
import networkx as nx
H=nx.mycielskian(nx.cycle_graph(5));a=graph(len(H),H.edges);E,T,C,r=cycle_columns(a)
R=closure(C,(0,)*r,triangle_equalities(E,len(a)));assert R is not None and len(R[0])==len(E)
D=decide(C,(0,)*r,search_cap=10000);assert D['status']=='UNSAT';print('triangle-free hard fixture',len(E),r,D,flush=True)

# Symmetric block systems with actual signed permutation, arbitrary invariant
# target, not necessarily a graph. Compare all sign solutions and fixed fibres.
checks=fix=0
for _ in range(100):
    r=rng.randrange(1,4);k=rng.choice((3,9));V=[tuple(rng.randrange(3) for _ in range(r)) for _ in range(k)]
    # C is an orbit under signed coordinate permutation, here a simple
    # fixed signed copy of a repeated column. Include arbitrary fixed columns.
    v=V[0];w=tuple(rng.choice((1,2)) for _ in range(k));C=tuple(tuple(a*b%3 for a in v) for b in w)+tuple(V[:2]);p=tuple((i+1)%k for i in range(k))+(k,k+1);s=tuple(w[i]*w[(i+1)%k]%3 for i in range(k))+(1,1);D=support(C,r)
    for t in product(range(3),repeat=r):
        for e in (1,2,3):
            Q,b,L,_=signed_orbit_quotient(C,t,p,s,e);actual=support(Q,r)[t];assert (actual-D[t])%(3**e)==0
            R=symmetry_count(C,t,p,s,e,cap=1000);assert R['residue']==D[t]%3**e
            if R['residue']:
                x=R['witness'];assert tuple(sum(a*c[i] for a,c in zip(x,C))%3 for i in range(r))==t;fix+=1
            checks+=1
print('signed cyclic fibre residues',checks,'nonzero lifts',fix,flush=True)

# Rotate layers in a Cartesian product. Fixed normalized colouring classes
# may rotate their colours too. Compare the compressed count to the formula.
checks=0
for n,E0 in [(1,[]),(2,[(0,1)]),(3,[(0,1),(1,2),(0,2)]),(3,[(0,1),(1,2)]),(4,list(combinations(range(4),2)))]:
    base=normalized(n,E0)
    for k in (3,9,27):
        E=[(i*k+j,h*k+j) for i,h in E0 for j in range(k)]+[(i*k+j,i*k+(j+1)%k) for i in range(n) for j in range(k)]
        a=graph(n*k,E);E,T,C,r=cycle_columns(a);p,s=edge_action(E,tuple(i*k+(j+1)%k for i in range(n) for j in range(k)))
        R=symmetry_count(C,(0,)*r,p,s,cap=10000);assert R['residue']==2*base%3
        if k==3 and n<=3:assert normalized(n*k,E)%3==R['residue']
        if R['residue']:assert valid(a,integrate(n*k,E,T,R['witness']))
        checks+=1
        if n==3 and k==27:print('layer quotient',n*k,len(E),R['fixed_signs'],R['residue'],flush=True)
print('cyclic graph quotients',checks,flush=True)
try:signed_orbit_quotient(((1,),(2,),(1,)),(0,),(1,2,0),(1,1,1));raise AssertionError('false symmetry accepted')
except ValueError:pass
print('all assertions passed',flush=True)

from color_cycle_receiver import four_matching,four_row_basis
checks=0;yes=0
for _ in range(150):
    n=rng.randrange(4,11);occ=[0]*n;rows=[]
    for i in range(rng.randrange(1,6)):
        free=[j for j,a in enumerate(occ) if a<2]
        if len(free)<4:break
        I=rng.sample(free,4);rows.append(tuple((j,rng.choice((1,2))) for j in I))
        for j in I:occ[j]+=1
    C=tuple(tuple(dict(row).get(j,0) for row in rows) for j in range(n));want=support(C,len(rows))[(0,)*len(rows)]
    x=four_matching(n,rows);assert (x is not None)==bool(want)
    if x is not None:assert all(sum(a*x[i] for i,a in row)%3==0 for row in rows)
    q=four_row_basis(C,(0,)*len(rows));
    if q is not None:assert (four_matching(n,q) is not None)==bool(want)
    checks+=1;yes+=bool(want)
print('read-twice exact-four systems',checks,'SAT',yes,flush=True)
# A dense-in-coordinate-space coupled system: 4-regular torus row graph,
# actual coefficient rows shuffled by elementary operations. Use a certified
# basis for the matching solve, then test automatic short-row acquisition.
side=8;G=nx.grid_2d_graph(side,side,periodic=True);V=list(G);E=list(G.edges);rows=[tuple((j,1 if u==v else 2) for j,(u,w) in enumerate(E) if v in (u,w)) for v in V]
C=tuple(tuple(dict(row).get(j,0) for row in rows) for j in range(len(E)));w=four_matching(len(E),rows);assert w is not None
R=closure(C,(0,)*len(V));assert R is not None
A,b,_,_,_=R;Q=four_row_basis(A,b,cap=200000);assert Q is not None
x=four_matching(len(A),Q);assert x is not None and all(sum(c[i]*s for c,s in zip(A,x))%3==b[i] for i in range(len(b)))
print('acquired exact-four torus',len(V),len(E),'residual rank',len(b),'basis rows',len(Q),flush=True)
print('all extended assertions passed',flush=True)
