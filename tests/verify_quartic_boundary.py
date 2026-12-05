"""Independent signed matching oracles for singular quartic boundaries."""
import sys
from pathlib import Path
from itertools import combinations,product
from random import Random
from math import prod
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from quartic_boundary import (eliminate_exterior,projected_value,subset_value,
    cancel_zero_modes,rank_tree_value,three_matching_graph,matrix_from_edges,paired_cnf,exponential)
import networkx as nx
rng=Random(23041)


def oracle(A,d,w,p):
    """Combinatorial recurrence; no Schur or quotient arithmetic.
    Choose an uncovered vertex with fewest options, to avoid irrelevant
    branches on sparse constraint gadgets. Use actual permutation signs.
    """
    n=len(A);blocks={i:(15<<(d+4*j),v) for j,v in enumerate(w) for i in range(d+4*j,d+4*j+4)}
    adj=[sum(1<<j for j,a in enumerate(row) if a) for row in A]
    @lru_cache(None)
    def go(mask):
        if not mask:return 1
        i=-1;best=n+2;todo=mask
        while todo:
            bit=todo&-todo;todo^=bit;j=bit.bit_length()-1
            B,v=blocks.get(j,(0,0));c=(adj[j]&mask).bit_count()+int(bool(v) and mask&B==B)
            if c<best:i=j;best=c
            if best<=1:break
        if not best:return 0
        m=mask^(1<<i);z=0;todo=adj[i]&m
        while todo:
            bit=todo&-todo;todo^=bit;j=bit.bit_length()-1;u,v=sorted((i,j))
            between=((1<<v)-1)^((1<<(u+1))-1)
            s=(-1)**((mask&between).bit_count());z+=s*A[u][v]*go(m^bit)
        B,v=blocks.get(i,(0,0))
        if v and mask&B==B:z+=v*go(mask^B)
        return z if p is None else z%p
    return go((1<<n)-1)


def random_skew(n,p):
    return matrix_from_edges(n,list(combinations(range(n),2)),[rng.randrange(p) for _ in combinations(range(n),2)],p)


def tree(L):
    if len(L)==1:return L[0]
    i=rng.randrange(1,len(L));return tree(L[:i]),tree(L[i:])


checks=singular=reject=cancelchecks=0;defects=set()
for z in range(180):
    p=rng.choice((2,3,5,101));d=2*rng.randrange(0,4);k=rng.randrange(0,4);n=d+4*k
    if n>16:k=2;n=d+4*k
    A=random_skew(n,p);w=[rng.randrange(p) for _ in range(k)]
    if z%3==0:
        for i in range(d):
            for j in range(d):A[i][j]=0
    if z%7==0 and d:
        for i in range(n):A[0][i]=A[i][0]=0
    want=oracle(A,d,w,p);R=eliminate_exterior(A,d,w,p);Q=projected_value(A,d,w,p)
    assert want==subset_value(A,d,w,p)==Q['value']
    assert want==R['factor']*oracle(R['matrix'],R['defect'],w,p)%p
    ids=list(range(d//2+k));rng.shuffle(ids)
    assert rank_tree_value(A,d,w,p,tree(ids) if ids else None)['value']==want
    defect=R['defect'];singular+=int(defect>0);reject+=int(Q['rank_rejection']);defects.add(defect)
    if 2*defect+4*k<=16:
        T,v=cancel_zero_modes(R['matrix'],defect,w,p)
        assert R['factor']*oracle(T,0,v,p)%p==want;cancelchecks+=1
    checks+=1
print('singular Schur',dict(systems=checks,singular_exterior=singular,zero_mode_rejections=reject,cancellation_lifts=cancelchecks,defects=sorted(defects)),flush=True)

p=101;A=matrix_from_edges(8,[(0,1),(2,3),(0,4),(1,5),(2,6),(3,7)],[1]*6,p)
forms=[(1,tuple(tuple(int(i==j) for j in range(8)) for i in range(4)))];P=exponential(A,forms,p)
S={m>>4:c for m,c in P.items() if m&15==15};assert S=={0:2,3:100,12:100,15:1}
assert S[15]*S[0]%p!=S[3]*S[12]%p
print('local renormalization obstruction',S,flush=True)
for k in (1,2,3,4):
    internal=4*k;edges=[(4*i+1,4*(i+1)) for i in range(k-1)]
    occupied={v for e in edges for v in e};ports=[v for v in range(internal) if v not in occupied]
    edges.extend((v,internal+j) for j,v in enumerate(ports));n=internal+len(ports)
    A=matrix_from_edges(n,edges,[1]*len(edges),p)
    F=[(1,tuple(tuple(int(i==j) for j in range(n)) for i in range(4*s,4*s+4))) for s in range(k)]
    E=exponential(A,F,p);mask=(1<<internal)-1;S={m>>internal:c for m,c in E.items() if m&mask==mask}
    assert set(S)=={0,(1<<len(ports))-1} and S[0]==1
    print('tree interaction',k,'boundary_degree',len(ports),'signature_terms',len(S),flush=True)


def covers(n,T):
    return [C for C in combinations(range(len(T)),n) if all(len({T[i][j] for i in C})==n for j in range(3))]

def feasible_patterns(G):
    N=G['vertices'];d=G['exterior'];k=G['blocks'];E=G['edges'];H=nx.Graph();H.add_nodes_from(range(N));H.add_edges_from(E)
    components=[]
    for V in nx.connected_components(H):
        if len(V)>1:assert max(dict(H.subgraph(V).degree()).values())==len(V)-1 and H.subgraph(V).number_of_edges()==len(V)-1
        em={sum(1<<v for v in e):e for e in H.subgraph(V).edges};components.append((sum(1<<v for v in V),em))
    for m in range(1<<k):
        mask=(1<<d)-1
        for j in range(k):
            if m>>j&1:mask|=15<<(d+4*j)
        if all((mask&V)==0 or (mask&V) in em for V,em in components):
            yield m,tuple(sorted(tuple(sorted(em[mask&V])) for V,em in components if mask&V))

systems=patterns=sat=numeric=0
for trial in range(90):
    n=rng.choice((1,2));T=list(product(range(n),repeat=3));rng.shuffle(T);T=T[:rng.randrange(min(len(T),5)+1)]
    C=covers(n,T);G=three_matching_graph(n,T);H=three_matching_graph(n,T,marked=True)
    D=list(feasible_patterns(G));M=list(feasible_patterns(H));assert len(D)==len(C) and len(M)==len(C)+1
    assert [m for m,_ in D]==sorted(((1<<(3*n))-1)|sum(1<<(3*n+j) for j in Q) for Q in C)
    assert all((m==0)==(H['marker'] not in E) for m,E in M)
    patterns+=2*(1<<G['blocks']);sat+=bool(C);systems+=1
    if trial%6==0 or n==1:
        W=[rng.randrange(1,101) for _ in G['edges']];weights=dict(zip(G['edges'],W));want=0
        for m,E in D:
            s=sum(a<c<b<d or c<a<d<b for (a,b),(c,d) in combinations(E,2));want+=(-1)**s*prod(weights[e] for e in E)
        A=matrix_from_edges(G['vertices'],G['edges'],W,101);w=[1]*G['blocks']
        # Independent direct recurrence is fast on these sparse graphs.
        assert oracle(A,2,w,101)==want%101
        B,v=cancel_zero_modes(A,2,w,101);assert oracle(B,0,v,101)==want%101
        if D:
            chosen=set(D[0][1]);A=matrix_from_edges(G['vertices'],G['edges'],[int(e in chosen) for e in G['edges']],101)
            assert oracle(A,2,w,101) in (1,100)
        numeric+=1
print('3DM forced defect',dict(systems=systems,satisfiable=sat,block_patterns=patterns,exact_weight_comparisons=numeric),flush=True)

p=101;k=48;n=4*k;U=[rng.randrange(1,p) for _ in range(n)];V=[rng.randrange(1,p) for _ in range(n)]
A=[[0]*n for _ in range(n)];a=[];b=[];w=[]
for j in range(k):
    B=random_skew(4,p);t=rng.randrange(1,p);w.append(t)
    P=[[(B[i][l]+U[4*j+i]*V[4*j+l]-V[4*j+i]*U[4*j+l])%p for l in range(4)] for i in range(4)]
    a.append(oracle(B,0,[t],p));b.append((oracle(P,0,[t],p)-a[-1])%p)
    for i in range(4):
        for l in range(4):A[4*j+i][4*j+l]=B[i][l]
for i in range(n):
    for j in range(n):A[i][j]=(A[i][j]+U[i]*V[j]-V[i]*U[j])%p
want=(prod(a)+sum(b[i]*prod(a[:i]+a[i+1:]) for i in range(k)))%p
R=rank_tree_value(A,0,w,p,max_width=2);assert R['value']==want and R['width']==2
print('dense low-cut-rank',dict(blocks=k,variables=n,subset_terms=1<<k,**R),flush=True)
try:rank_tree_value(A,0,w,p,max_width=1);raise AssertionError('rank cap accepted')
except RuntimeError:pass
q=12;E=[(i,q+i) for i in range(q)];A=matrix_from_edges(2*q,E,[1]*q,p);R=projected_value(A,q,[7]*3,p,max_variables=0)
assert R['free_dimension']==0 and R['value']==(-1)**(q*(q-1)//2)%p
print('maximal defect',R,flush=True)

systems=fibers=lifts=0;locked=0
for trial in range(100):
    n=rng.randrange(3,8);occ=[0]*n;C=[]
    for j in range(rng.randrange(0,9)):
        V=[v for v in range(n) if occ[v]<4]
        if len(V)<3:break
        V=rng.sample(V,3)
        for v in V:occ[v]+=1
        C.append(tuple((v+1)*rng.choice((-1,1)) for v in V))
    G=paired_cnf(n,C);k=G['blocks'];d=G['exterior'];N=G['vertices'];E=G['edges'];yes=False
    H=nx.Graph();H.add_nodes_from(range(N));H.add_edges_from(E);locked+=k
    for mask in range(1<<k):
        keep=set(range(d));fixed=[]
        for j in range(k):
            i=d+4*j
            if mask>>j&1:fixed.extend(((i,i+1),(i+2,i+3)))
            else:keep.update(range(i,i+4))
        M=nx.max_weight_matching(H.subgraph(keep),maxcardinality=True);fibers+=1
        if 2*len(M)!=len(keep):continue
        S={tuple(sorted(e)) for e in M}|set(fixed);x=[]
        for I in G['copies']:
            val={int(G['indicators'][j] in S) for j in I};assert len(val)<=1;x.append(next(iter(val),0))
        assert all(any(x[abs(a)-1]==int(a>0) for a in c) for c in C);yes=True;lifts+=1
    want=any(all(any(x[abs(a)-1]==int(a>0) for a in c) for c in C) for x in product((0,1),repeat=n))
    assert yes==want;systems+=1
print('paired CNF',dict(systems=systems,lock_blocks=locked,pair_choices=fibers,witness_lifts=lifts),flush=True)
print('all assertions passed',flush=True)
# Exact integer positive embedding, including zero, nontrivial counts and
# signed input weights. Direct signed recursion is independent of doubling.
from quartic_boundary import positive_three_matching
cases=positive=0
for _ in range(50):
    n=rng.choice((1,2));T=list(product(range(n),repeat=3));rng.shuffle(T);T=T[:rng.randrange(min(5,len(T))+1)]
    C=covers(n,T);W=[rng.randrange(-3,5) for _ in T]
    A,w=positive_three_matching(n,T,W);want=sum(prod(W[j] for j in S) for S in C)
    assert oracle(A,0,w,None)==want
    A,w=positive_three_matching(n,T);assert oracle(A,0,w,None)==len(C)
    assert all(a in (-1,0,1) for row in A for a in row)
    cases+=2;positive+=bool(C)
# Direct permanent projection: triples (i,j,i) encode permutations.
from itertools import permutations
for n in (1,2,3):
    T=[(i,j,i) for i in range(n) for j in range(n)];X=[[rng.randrange(-4,6) for j in range(n)] for i in range(n)]
    A,w=positive_three_matching(n,T,[X[i][j] for i,j,_ in T])
    assert oracle(A,0,w,None)==sum(prod(X[i][j] for i,j in enumerate(P)) for P in permutations(range(n)))
print('positive integer embedding',dict(exact_integer_evaluations=cases,positive_instances=positive,permanent_projections=3),flush=True)
print('all extended assertions passed',flush=True)
