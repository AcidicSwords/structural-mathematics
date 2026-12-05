"""Independent exact tests for the acquired integral frame, not a solver benchmark."""
from itertools import combinations, product, permutations
from pathlib import Path
from random import Random
from fractions import Fraction as Q
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import networkx as nx
from sympy import Matrix
from color_boundary import graph
from color_winding import chart, difference_lift
from winding_acquisition import crt_base, periods, integer_chart, rounded_separator, actual_cycles, dot
from winding_frame import (recover_frame, is_difference, acquire_tree, difference_solve,
    primitive, primitive_completion, split_chart, BoxSupport, lazy_frame, adaptive_frame, verify_empty)

rng=Random(7351)
def tuplemat(M):return tuple(tuple(map(int,M.row(i))) for i in range(M.rows))
def tree_matrix(h,rng):
    T=nx.from_prufer_sequence([rng.randrange(h+1) for _ in range(h-1)]) if h else nx.empty_graph(1)
    E=list(T.edges);rng.shuffle(E)
    return Matrix(h,h,lambda i,j:int(E[i][1]==j+1)-int(E[i][0]==j+1))
def shear(h,rng):
    U=Matrix.eye(h)
    for _ in range(3*h):
        if h>1:
            i,j=rng.sample(range(h),2);a=rng.choice((-2,-1,1,2));U[:,i]=U[:,i]+a*U[:,j]
    return U

def direct(A):
    # A starts with the identity: exhaust labelled trees and orientations.
    h=len(A[0]);V=range(h+1);edges=list(combinations(V,2))
    for T in combinations(edges,h):
        G=nx.Graph();G.add_nodes_from(V);G.add_edges_from(T)
        if not nx.is_tree(G):continue
        for E in permutations(T):
            for s in product((-1,1),repeat=h):
                U=tuple(tuple(s[i]*(int(E[i][1]==j+1)-int(E[i][0]==j+1)) for j in range(h)) for i in range(h))
                if all(is_difference(tuple(sum(a[i]*U[i][j] for i in range(h)) for j in range(h))) for a in A):return True
    return False

# Direct complete small finite-frame comparison, including signed conflicts.
checks=0;yes=0
for h in (1,2,3):
    C=list(product((-1,0,1),repeat=h));C=[a for a in C if any(a)]
    E=tuplemat(Matrix.eye(h))
    tests=[E+tuple(rng.sample(C,rng.randrange(min(6,len(C))+1))) for _ in range(65)]
    if h==2:tests+= [E+tuple(a for j,a in enumerate(C) if mask>>j&1) for mask in range(1<<len(C))]
    for A in tests:
        R=recover_frame(A,h);want=direct(A);assert (R['status']=='FRAME')==want
        if want:
            U=Matrix(R['U']);assert abs(U.det())==1 and tuplemat(Matrix(A)*U)==R['normals'];yes+=1
        checks+=1
print('complete small frame recognition',checks,'realizable',yes,flush=True)
# Dense exact unimodular input transformations; underlying tree unknown.
checks=0
for h in (2,4,7,12):
    for _ in range(12):
        D=tree_matrix(h,rng);U=shear(h,rng);T=[]
        for i,j in combinations(range(h+1),2):
            if rng.randrange(3):T.append([int(k+1==j)-int(k+1==i) for k in range(h)])
        A=D.col_join(Matrix(T) if T else Matrix(0,h,[]))*U.inv();R=recover_frame(tuplemat(A),h)
        assert R['status']=='FRAME' and abs(Matrix(R['U']).det())==1 and all(is_difference(a) for a in R['normals']);checks+=1
print('sheared hidden tree frames',checks,flush=True)
assert recover_frame(((2,1),(1,2)),2)['reason']=='nonunimodular actual basis'
assert recover_frame(((1,0),(0,1),(1,1),(1,-1)),2)['reason']=='incompatible signed path representation'
# Fano supports (rank-three projective geometry over GF2) are not graphic.
assert acquire_tree(3,[tuple(i for i in range(3) if mask>>i&1) for mask in range(1,8)]) is None

# Primitive normal contraction is a complete integer change of coordinates.
checks=0
for h in range(1,9):
    for _ in range(24):
        a=primitive(tuple(rng.randrange(-30,31) for i in range(h)))
        if not any(a):continue
        U=Matrix(primitive_completion(a));assert abs(U.det())==1 and tuple(Matrix([a])*U)==(1,)+(0,)*(h-1)
        z=Matrix([rng.randrange(-5,6) for _ in a]);w=U.inv()*z;p=dot(a,z);assert w[0]==p
        base,basis=split_chart((0,)*h,tuplemat(6*Matrix.eye(h)),a,int(p))
        assert tuple(base[i]+sum(basis[j][i]*w[j+1] for j in range(h-1)) for i in range(h))==tuple(6*z)
        checks+=1
print('primitive integral contractions',checks,flush=True)

# The source-independent learned-difference solver, with exact NO replay.
A=((1,0),(0,1),(-1,-1));F=recover_frame(A,2);assert F['status']=='FRAME'
R=difference_solve(F,[0,0,-1]);assert R['status']=='UNSAT'
assert tuple(sum(A[j][i] for j in R['cycle']) for i in range(2))==(0,0)


def brute(B):
    return {periods(B,s) for s in product((-1,1),repeat=len(B['edges'])) if tuple(x%3 for x in periods(B,s))==B['target']}

def in_chart(t,b,K):
    if not K:return tuple(t)==tuple(b)
    M=Matrix(len(b),len(K),lambda i,j:K[j][i]);v=Matrix([x-y for x,y in zip(t,b)])
    try:w=M.gauss_jordan_solve(v)[0]
    except ValueError:return False
    return all(x.q==1 for x in w)


def replay(B,b,K,R):
    for st in R.get('steps',()):
        assert st['base']==b and st['basis']==K;S=BoxSupport(B,b,K);a=st['normal']
        assert S.verify(a,st['plus']) and S.verify(tuple(-x for x in a),st['minus'])
        assert st['lower']==-st['minus']['bound']==st['plus']['bound']==st['upper']
        b,K=split_chart(b,K,a,st['lower'])
    if R['status']=='SAT':assert in_chart(R['period'],b,K) and periods(B,R['signs'])==R['period'] and all(s in (-1,1) for s in R['signs'])
    elif R['status']=='UNSAT':
        why=R.get('reason')
        if why=='acquired difference cut':
            S=BoxSupport(B,b,K);cert=R['certificate'];assert all(S.verify(a,p) for a,p in cert)
            assert all(sum(a[i] for a,p in cert)==0 for i in range(len(K))) and sum(p['bound'] for a,p in cert)<0
        elif why=='empty exact integer support interval':
            st=R['certificate'];S=BoxSupport(B,b,K);a=st['normal'];assert S.verify(a,st['plus']) and S.verify(tuple(-x for x in a),st['minus']);assert st['plus']['bound']+st['minus']['bound']<0
        elif why=='empty real chart':assert verify_empty(BoxSupport(B,b,K),R['dual'])
        elif why=='constant cycle cut':
            w=R['normal'];W=R['walk'];assert all(dot(w,v)==0 for v in K) and dot(w,b)>len(W)
        else:assert not K and difference_lift(B,b)['status']!='SAT'

# Arbitrary gain targets, random full-chart unimodular shears; independent sign oracle.
stats={};steps=0;learned=0;max_normals=0
for _ in range(240):
    n=rng.randrange(2,7);E=[e for e in combinations(range(n),2) if rng.randrange(2)][:10];B=chart(graph(n,E));B=chart(graph(n,E),tuple(rng.randrange(3) for _ in B['target']));h=len(B['target']);b=crt_base(B)
    K=tuple(tuple(6*int(i==j) for i in range(h)) for j in range(h))
    if h:
        U=shear(h,rng);K=tuplemat(6*U.T)
    R=adaptive_frame(B,b,K,cap=100);want=brute(B)
    if R['status']=='SAT':assert R['period'] in want
    elif R['status']=='UNSAT':assert not want
    replay(B,b,K,R);stats[R['status']]=stats.get(R['status'],0)+1;steps+=len(R.get('steps',()));learned+=R.get('iterations',0)>1;max_normals=max(max_normals,R.get('total_normals',0))
print('adaptive gain frames',stats,'forced slices',steps,'multi-round',learned,'max normals',max_normals,flush=True)

# Nonempty exact LP slices and actual dual receipts; do not assume all
# arbitrary exact simplex calls succeed, and never accept an unchecked bound.
checks=0;refusals=0
from winding_frame import Refusal
for _ in range(45):
    n=4;E=list(combinations(range(n),2));rng.shuffle(E);E=E[:rng.randrange(4,7)];B=chart(graph(n,E));h=len(B['target']);b=crt_base(B)
    if h<2:continue
    K=tuple(tuple(6*int(i==j) for i in range(h)) for j in range(h));a=tuple(int(i==0) for i in range(h));b,K=split_chart(b,K,a,rng.choice((-1,0,1)));S=BoxSupport(B,b,K)
    T=brute(B);T={t for t in T if in_chart(t,b,K)};R=adaptive_frame(B,b,K,cap=60);replay(B,b,K,R)
    assert R['status']!='SAT' or R['period'] in T
    assert R['status']!='UNSAT' or not T
    checks+=1;refusals+=R['status']=='UNRESOLVED'
print('restricted lattice/LP checks',checks,'refusals',refusals,flush=True)

# Möbius ladder: exact support finds the singleton without enumerating rim
# cycles. Use the acquired square lattice, not a guessed period constraint.
n=10;E=[(i,(i+1)%n) for i in range(n)]+[(i,i+5) for i in range(5)];B=chart(graph(n,E));b,K=integer_chart(B);R=adaptive_frame(B,b,K);replay(B,b,K,R)
assert len(K)==1 and R['status']=='SAT' and R['remaining']==0 and len(R['steps'])==1
print('Mobius exact support slice',R['steps'][0]['minus']['maximum'],R['steps'][0]['plus']['maximum'],'remaining',R['remaining'],flush=True)

# A chain of pentagonal faces. Dual face adjacency is a path; the full
# primitive cycle-normal family is intervals in face periods. No vertex
# kills all cycles, and there are no square equations. No auxiliary tree
# is supplied to the solver. Deliberately shear and translate the chart.
def pentagon_strip(h):
    E=[(i,h+1+i) for i in range(h+1)];N=2*(h+1)
    for i in range(h):E.extend(((i,N+i),(N+i,i+1),(h+1+i,h+2+i)))
    return N+h,E
h=12;n,E=pentagon_strip(h);G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(E)
assert all(not nx.is_forest(G.subgraph(set(G)-{v})) for v in G)
B=chart(graph(n,E));assert len(B['target'])==h and B['homology']==h
U=Matrix.eye(h)
for i in range(1,h):U[i-1,i]=2
K=tuplemat(6*U.T);best=None
for _ in range(8):
    B=chart(graph(n,E),tuple(rng.randrange(3) for _ in range(h)));b=tuple(x+6*rng.randrange(-2,3) for x in crt_base(B));R=lazy_frame(B,b,K,cap=100)
    assert R['status']=='SAT';assert periods(B,R['signs'])==R['period'];assert in_chart(R['period'],b,K)
    if best is None or R['iterations']>best['iterations']:best=R
    if best['iterations']>=3:break
print('pentagon strip',n,'edges',len(E),'rank',h,'initial normals',best['initial'],'learned normals',best['normals'],'rounds',best['iterations'],flush=True)

# A strict failure of the common-network-normal hypothesis, not of SAT:
# the seven unoriented simple-cycle directions of K4 exceed 3*4/2=6.
E=list(combinations(range(4),2));B=chart(graph(4,E));P={e:i for i,e in enumerate(B['edges'])};ch={e:i for i,e in enumerate(B['chords'])};D=nx.DiGraph();D.add_edges_from(E+[(v,u) for u,v in E]);W=set()
for cyc in nx.simple_cycles(D):
    if len(cyc)<3:continue
    a=[0]*3
    for u,v in zip(cyc,cyc[1:]+cyc[:1]):
        i=P[min(u,v),max(u,v)]
        if i in ch:a[ch[i]]+=1 if u<v else -1
    a=tuple(a);W.add(min(a,tuple(-x for x in a)))
assert len(W)==7 and recover_frame(sorted(W),3)['status']=='NO_FRAME'
print('actual K4 cycle-normal obstruction',len(W),'directions',flush=True)
print('all new exact assertions passed',flush=True)
