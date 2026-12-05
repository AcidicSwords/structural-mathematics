"""Independent finite allocation, perfect-matching fibers and syndrome tests."""
import sys
from pathlib import Path
from itertools import product, combinations
from random import Random
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from capacity_boundary import (flow_boundary,verify_flow,compile_matching,matching_witness,
    constraint_ok,syndrome_glue,clause_syndromes,solve_clause_syndromes,Basis,balanced_tree)
rng=Random(151819)

flow_cases=cuts=lifts=0
for _ in range(100):
    n=rng.randrange(1,7);E=[tuple(rng.sample(range(n),2)) for _ in range(rng.randrange(8))] if n>1 else []
    k=[rng.randrange(5) for _ in range(n)];b=rng.randrange(0,5)
    exterior=[tuple(rng.choice((-1,1))*rng.randrange(1,b+1) for _ in range(rng.randrange(4))) if b else () for _ in range(n)]
    records=[]
    for y in product((0,1),repeat=b):
        s=[sum(y[abs(a)-1]==int(a>0) for a in L) for L in exterior];d=[max(0,a-c) for a,c in zip(k,s)]
        best=sum(d)
        for z in product((0,1),repeat=len(E)):
            h=[0]*n
            for e,i in zip(E,z):h[e[i]]+=1
            best=min(best,sum(max(0,a-c) for a,c in zip(d,h)))
        raw=max(sum(k[v]-s[v] for v in S)-sum(any(v in S for v in e) for e in E) for q in range(n+1) for S in combinations(range(n),q))
        R=flow_boundary(n,E,k,s);assert verify_flow(n,E,k,s,R)
        assert R['deficiency']==best==raw;assert (R['status']=='SAT')==(best==0)
        if best:cuts+=1
        else:lifts+=1
        records.append((s,R));flow_cases+=1
    # Every emitted cut must be sound on every feasible exterior assignment.
    for s,R in records:
        if R['status']=='CUT':
            for t,Q in records:
                if Q['status']=='SAT':assert sum(t[v] for v in R['cut'])>=R['rhs']
print('capacity',dict(systems=100,exterior_fibers=flow_cases,cuts=cuts,witnesses=lifts),flush=True)
R=flow_boundary(2,[(0,1)],(1,1),(0,0));assert R['deficiency']==1
assert not verify_flow(2,[(0,1)],(1,1),(0,0),dict(R,rhs=R['rhs']+1))

# Force each indicator edge to agree with the specified bit assignment.
# Compare exact entire fiber, not only a solver's yes/no result.
matching_cases=matching_fibers=matching_yes=0
for _ in range(180):
    n=rng.randrange(0,7);C=[[] for _ in range(rng.randrange(1,7))]
    for v in range(1,n+1):
        for _ in range(rng.randrange(3)):rng.choice(C).append(rng.choice((-1,1))*v)
    T=[]
    for L in C:
        a,b=sorted((rng.randrange(len(L)+2),rng.randrange(len(L)+2)))
        T.append((tuple(L),a,b,rng.choice((None,None,0,1))))
    compiled=compile_matching(n,T);w=matching_witness(compiled)
    yes=False
    for x in product((0,1),repeat=n):
        actual=constraint_ok(T,x);yes|=actual
        got=False
        if compiled is not None:
            G,ind=compiled;H=G.copy()
            # Required edges are pairwise vertex-disjoint across bits.
            for b,(e,a) in zip(x,ind):
                if b^a:H.remove_nodes_from(e)
                else:H.remove_edge(*e)
            got=2*len(nx.max_weight_matching(H,maxcardinality=True))==len(H)
        assert got==actual;matching_fibers+=1
    assert (w is not None)==yes
    if yes:assert constraint_ok(T,w);matching_yes+=1
    matching_cases+=1
# A mixed parity/threshold network not eliminable as independent subsystems.
T=[((1,2,3),1,3,None),((-1,4),1,1,1),((-2,-4),0,2,0),((-3,),0,1,None)]
w=matching_witness(compile_matching(4,T));assert w is not None and constraint_ok(T,w)
print('degree-two matching',dict(systems=matching_cases,fibers=matching_fibers,satisfiable=matching_yes,mixed_fixture=w),flush=True)

# Arbitrary local sets, repeats and target; exact counts and actual payloads.
checks=affine_reject=0
for _ in range(220):
    r=rng.randrange(0,8);n=rng.randrange(1,6);T=[[(rng.randrange(1<<r),(i,j)) for j in range(rng.randrange(1,6))] for i in range(n)]
    t=rng.randrange(1<<r);order=list(range(n));rng.shuffle(order);tree=balanced_tree(order)
    from functools import reduce
    from operator import xor
    want=sum(reduce(xor,(v for v,_ in x),0)==t for x in product(*T))
    R=syndrome_glue(T,t,tree);assert R['count']==want and (R['status']=='SAT')==bool(want)
    if want:
        assert reduce(xor,(T[i][j][0] for i,j in R['witness']),0)==t
    affine_reject+=int(R.get('affine_rejection',False));checks+=1
assert syndrome_glue([[(0,None),(1,None)],[(0,None),(1,None)]],0,cap=1)['status']=='UNRESOLVED'
# Same span, different attainable set, all scalar marginals full.
assert syndrome_glue([[(0,0),(1,1),(2,2)]],3)['status']=='UNSAT'
print('target gluing',dict(systems=checks,affine_rejections=affine_reject),flush=True)

# SAT count and witness, including repeated literals and unused variables.
checks=0
for _ in range(200):
    n=rng.randrange(1,8);C=[tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for _ in range(rng.randrange(0,4))) for _ in range(rng.randrange(7))]
    def sat(x):return all(any(x[abs(a)-1]==int(a>0) for a in c) for c in C)
    want=sum(map(sat,product((0,1),repeat=n)));R=solve_clause_syndromes(n,C)
    assert R['count']==want and (R['status']=='SAT')==bool(want)
    if want:assert sat(R['witness'])
    checks+=1
print('CNF syndrome',checks,flush=True)
# Sharp separator dimension law when each clause has distinct variables,
# length >=2, and no special affine local constraints.
width_checks=0
for _ in range(100):
    n=6;C=[tuple(rng.choice((-1,1))*(i+1) for i in rng.sample(range(n),3)) for _ in range(6)]
    T,U,occ,r=clause_syndromes(n,C)
    local=[Basis(v^L[0][0] for v,_ in L) for L in T]
    for mask in range(1<<len(C)):
        A=Basis();B=Basis()
        for i,L in enumerate(local):
            if mask>>i&1:A=A.join(L)
            else:B=B.join(L)
        expected=sum(any(mask>>i&1 for i,_ in L) and any(not(mask>>i&1) for i,_ in L) for L in occ)
        assert len(A)+len(B)-len(A.join(B))==expected;width_checks+=1
print('separator identity',width_checks,flush=True)
# No enumeration of a 2^192 global syndrome carrier. Independent recurrence
# counts the 96-variable cyclic triple CNF by conditioning two boundary bits.
n=96;C=[]
for i in range(n):C.append(tuple(rng.choice((-1,1))*((i+j)%n+1) for j in range(3)))
def local(i,x):return any(b==int(a>0) for a,b in zip(C[i],x))
count=0
for a,b in product((0,1),repeat=2):
    D={(a,b):1}
    for i in range(n-2):
        N={}
        for (u,v),c in D.items():
            for w in (0,1):
                if local(i,(u,v,w)):N[v,w]=N.get((v,w),0)+c
        D=N
    count+=sum(c for (u,v),c in D.items() if local(n-2,(u,v,a)) and local(n-1,(v,a,b)))
R=solve_clause_syndromes(n,C);assert R['count']==count and R['syndrome_rank']==2*n and R['width']<=4
print('96-variable cyclic triple', {k:v for k,v in R.items() if k!='witness'},flush=True)
# Exact Fourier nonzero law for every 7-of-8 cube local table.
for bad in range(8):
    for c in range(8):assert sum((-1)**((c&x).bit_count()%2) for x in range(8) if x!=bad)==(8 if c==0 else 0)-(-1)**((c&bad).bit_count()%2)
# SAT and UNSAT instances of identical full affine syndrome rank and all
# Fourier coefficients nonzero. 8 distinct forbidden patterns on 3 bits.
unsat=[tuple(i+1 if not(b>>i&1) else -(i+1) for i in range(3)) for b in range(8)]
sat=unsat[:-1]+[unsat[0]]
for C,want in ((unsat,0),(sat,1)):
    T,U,occ,r=clause_syndromes(3,C);R=solve_clause_syndromes(3,C)
    assert R['count']==want and R['syndrome_rank']==r==21 and all(len(L)==7 and len(Basis(v^L[0][0] for v,_ in L))==3 for L in T)
print('full-rank Fourier barrier',dict(syndrome_rank=21,local_terms=7,clauses=8),flush=True)
print('all assertions passed',flush=True)

# Eliminate symbolic affine blocks, with actual parameter lift and exact kernel
# multiplicity; compare every small case to direct independent enumeration.
from capacity_boundary import affine_syndrome_glue,xor_all,target_pfaffian,labelled_matching_witness
checks=0
for _ in range(120):
    r=rng.randrange(0,7);T=[[(rng.randrange(1<<r),(i,j)) for j in range(rng.randrange(1,5))] for i in range(rng.randrange(4))]
    B=[(rng.randrange(1<<r),tuple(rng.randrange(1<<r) for _ in range(rng.randrange(4)))) for _ in range(rng.randrange(4))]
    t=rng.randrange(1<<r);A=[]
    for b,g in B:A.append([b^xor_all(v for v,i in zip(g,z) if i) for z in product((0,1),repeat=len(g))])
    want=sum(xor_all((*[v for v,_ in a],*b))==t for a in product(*T) for b in product(*A))
    R=affine_syndrome_glue(T,B,t);assert R['count']==want
    if want:
        a=xor_all(T[i][j][0] for i,j in R['witness']);b=xor_all(b^xor_all(v for v,c in zip(g,z) if c) for (b,g),z in zip(B,R['affine_choices']));assert a^b==t
    checks+=1
R=affine_syndrome_glue([[(0,0),(1<<128,1)]],[(0,tuple(1<<i for i in range(128))), (0,(1,))],(1<<127)|(1<<128));assert R['count']==2 and R['witness']==(1,) and R['eliminated_affine_rank']==128
print('affine quotient',dict(random_cases=checks,symbolic_eliminated_rank=128),flush=True)
# Independently expand the signed Pfaffian by its defining recursion.
def match_terms(V,E):
    if not V:yield (),1;return
    a=V[0]
    for j,b in enumerate(V[1:],1):
        if (a,b) in E:
            for M,s in match_terms(V[1:j]+V[j+1:],E):yield (E[(a,b)],)+M,s*((-1)**(j+1))
from math import prod
checks=witnesses=zero=0
for _ in range(100):
    n=rng.choice((0,2,4,6));E=[e for e in combinations(range(n),2) if rng.randrange(3)]
    L=[rng.randrange(8) for _ in E];W=[rng.randrange(11) for _ in E];p=101
    M=list(match_terms(list(range(n)),{e:i for i,e in enumerate(E)}))
    for t in range(8):
        actual=[(m,s) for m,s in M if xor_all(L[i] for i in m)==t]
        want=sum(s*prod(W[i] for i in m) for m,s in actual)%p
        got,r=target_pfaffian(n,E,L,t,W,p);assert (got or 0)==want
        R=labelled_matching_witness(n,E,L,t,W,p)
        if want:
            assert R['status']=='SAT';m=R['edges'];assert xor_all(L[i] for i in m)==t and sorted(v for i in m for v in E[i])==list(range(n));witnesses+=1
        elif R['status']=='UNSAT':assert not actual
        else:assert R['status']=='UNRESOLVED';zero+=1
        checks+=1
print('labelled matching',dict(target_coefficients=checks,nonzero_witnesses=witnesses,unresolved_zero_evaluations=zero),flush=True)
# Gauge of the complete graph: ambient rank up to n, but every perfect matching
# has the same syndrome, so exactly one character is needed.
n=8;E=list(combinations(range(n),2));L=[(1<<a)^(1<<b) for a,b in E]
z,r=target_pfaffian(n,E,L,(1<<n)-1,[1]*len(E),101);assert r==0 and z==1
assert target_pfaffian(n,E,L,0,[1]*len(E),101)[0] is None
print('vertex gauge',dict(ambient_coordinates=n,character_rank=r),flush=True)
print('all additional assertions passed',flush=True)

# Exact sign transport on one fixed source topology.
from capacity_boundary import polarity_free,universal_cnf,labelled_clause_compiler,affine_window
checks=0
for _ in range(100):
    n=5;C=[tuple(rng.choice((-1,1))*(i+1) for i in rng.sample(range(n),3)) for _ in range(6)]
    T,L,occ,r,t=polarity_free(n,C);A=syndrome_glue(T,t);B=solve_clause_syndromes(n,C)
    assert A['count']*(1<<sum(not O for O in occ))==B['count'];checks+=1
print('polarity transport',checks,flush=True)
# Universal fixed topology: all eight possible clauses on three bits; all
# flags, scopes, auxiliary counts and syndrome carrier are fixed by n.
all3=[tuple(i+1 if b>>i&1 else -i-1 for i in range(3)) for b in range(8)]
checks=0;scopes=None;largest=0
for active in [[],all3,all3[:-1],*[list(c for c in all3 if rng.randrange(2)) for _ in range(9)]]:
    n,C,tree,k=universal_cnf(3,active);S=tuple(tuple(map(abs,c)) for c in C)
    if scopes is None:scopes=S
    assert S==scopes
    T,L,occ,r,t=polarity_free(n,C);R=syndrome_glue(T,t,tree)
    want=sum(all(any(x[abs(a)-1]==int(a>0) for a in c) for c in active) for x in product((0,1),repeat=3))
    assert R['count']==want*(1<<k);checks+=1
    largest=max(largest,R.get('width',0))
print('universal fixed source',dict(cases=checks,variables=n,clauses=len(C),syndrome_rank=r,free_pad_bits=k,max_width=largest),flush=True)
# Entire matching reduction: enforce every clone fiber and compare the
# required syndrome to equality of the original bits (no parity relaxation).
checks=0
for _ in range(30):
    n=3;C=[tuple(rng.choice((-1,1))*(i+1) for i in rng.sample(range(n),2)) for _ in range(2)]
    G,ind,E,L,t,r=labelled_clause_compiler(n,C);emap=dict(zip(E,L));clones=[abs(a) for c in C for a in c]
    for x in product((0,1),repeat=len(clones)):
        H=G.copy();fixed=[]
        for b,(e,a) in zip(x,ind):
            if b^a:H.remove_nodes_from(e);fixed.append(e)
            else:H.remove_edge(*e)
        M=[tuple(sorted(e)) for e in nx.max_weight_matching(H,maxcardinality=True)]
        yes=all(any(b==int(a>0) for a,b in zip(c,x[2*j:2*j+2])) for j,c in enumerate(C))
        assert (2*len(M)==len(H))==yes
        if yes:
            actual=xor_all(emap[e] for e in M+fixed)==t
            assert actual==all(x[i]==x[j] for i,j in combinations(range(len(x)),2) if clones[i]==clones[j])
        checks+=1
print('clause matching reduction',checks,flush=True)
# Exact receiver-relative affine coverage: independent exhaustive windows.
checks=covered=empty=0
for _ in range(180):
    r=rng.randrange(1,7);a,b,t=(rng.randrange(1<<r) for _ in range(3))
    U=tuple(rng.randrange(1<<r) for _ in range(rng.randrange(5)));V=tuple(rng.randrange(1<<r) for _ in range(rng.randrange(5)))
    W=tuple(xor_all(v for v,i in zip(U,z) if i) for z in [tuple(rng.randrange(2) for _ in U) for _ in range(rng.randrange(4))]);c=a^xor_all(v for v in U if rng.randrange(2))
    def coset(a,U):return {a^xor_all(v for v,i in zip(U,z) if i) for z in product((0,1),repeat=len(U))}
    A=coset(a,U);B=coset(b,V);D=coset(c,W);X=A&{t^v for v in B}
    R=affine_window((a,U),(b,V),(c,W),t)
    expect='EMPTY' if not X else 'COVERED' if X<=D else 'UNRESOLVED';assert R['status']==expect
    if expect=='UNRESOLVED':assert R['outside_inner'] in X-D
    elif expect=='COVERED':assert coset(R['representative'],R['directions'])==X;covered+=1
    else:empty+=1
    checks+=1
print('affine receiver window',dict(cases=checks,covered=covered,empty=empty),flush=True)
print('complete suite passed',flush=True)

# Signed subgroup expansion against an independent positive convolution.
from capacity_boundary import span_target
checks=0
for _ in range(150):
    r=rng.randrange(1,8);U=[tuple(rng.randrange(1<<r) for _ in range(rng.randrange(1,5))) for _ in range(rng.randrange(1,7))];t=rng.randrange(1<<r)
    D={0:1}
    for L in U:
        S={xor_all(v for v,b in zip(L,x) if b) for x in product((0,1),repeat=len(L))}-{0};N={}
        for a,c in D.items():
            for b in S:N[a^b]=N.get(a^b,0)+c
        D=N
    for m in (None,4,16,7):
        R=span_target(U,t,m);want=D.get(t,0);assert R['status']=='EXACT' and R['coefficient']==(want if m is None else want%m);checks+=1
# Two subspace keys suffice for a huge local support. Independent closed form
# from the trivial and nontrivial characters of the nonzero-vector filter.
r=128;k=9;U=tuple(1<<i for i in range(r));N=1<<r
R=span_target([U]*k,1);assert R['coefficient']==((N-1)**k-(-1)**k)//N and R['peak']==2
assert span_target([U]*k,0)['coefficient']==((N-1)**k+(N-1)*(-1)**k)//N
print('span expansion',dict(comparisons=checks,large_rank=r,factors=k,subspace_peak=R['peak'],transfers=R['transfers']),flush=True)
print('final suite passed',flush=True)
