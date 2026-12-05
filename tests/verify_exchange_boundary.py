"""Exact independent permutation and path checks of JP exchange calculus."""
import sys,time
from pathlib import Path
from itertools import product,permutations,combinations
from random import Random
from sympy import Matrix,Rational
from sympy.matrices.normalforms import hermite_normal_form
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from exchange_boundary import *
rng=Random(52627)

def matchings(n,E):
    # Independent exact DFS of ordinary matching choices. Unlike the old
    # n! permutation loop it does not visit impossible sparse prefixes.
    adj=[[] for _ in range(n)]
    for i,(u,v,c) in enumerate(E):adj[u].append((v,i))
    order=sorted(range(n),key=lambda u:len(adj[u]));out=[];M=[None]*n
    def go(j,used):
        if j==n:out.append(tuple(M));return
        u=order[j]
        for v,i in adj[u]:
            if not used>>v&1:M[u]=i;go(j+1,used|(1<<v))
    go(0,0);return out

def span(xs):
    B={}
    for x in xs:binary_insert(B,x,0)
    return B

checks=faces=lattices=affines=members=peels=decisions=0;outcomes={}
for trial in range(250):
    n=rng.randrange(1,5);E=[e for e in product(range(n),repeat=3) if rng.random()<(.23 if n>1 else .7)];Ms=matchings(n,E)
    R=reduce_3dm(n,E);yes=any(counts(n,E,M)==(1,)*n for M in Ms)
    if R['status']=='SAT':assert yes and counts(n,E,R['witness'])==(1,)*n
    if R['status']=='UNSAT':assert not yes
    outcomes[R['status']]=outcomes.get(R['status'],0)+1
    checks+=1;peels+=len(R['rounds'])
    if not Ms:continue
    M=optimum(n,E,[0]*len(E));w=[rng.randrange(-4,5) for _ in E];N=optimum(n,E,w);P=optimal_face(n,E,w,N);v=max(sum(w[i] for i in a) for a in Ms)
    assert verify_face(n,E,w,P) and P['value']==v
    assert set(P['support'])=={i for a in Ms if sum(w[j] for j in a)==v for i in a};faces+=1
    C=integer_exchange(n,E,M);base=counts(n,E,M);D=[tuple(a-b for a,b in zip(counts(n,E,T),base)) for T in Ms]
    H=hermite_normal_form(Matrix(n,len(D),lambda i,j:D[j][i]));assert C['basis']==H;lattices+=1
    for _ in range(4):
        t=tuple(rng.randrange(-3,4) for _ in range(n));T=lattice_test(H,t)
        if T['member']:assert H*Matrix(T['coordinates'])==Matrix(t) if H.cols else not any(t)
        else:
            f=T['form'];q=T['modulus'];vals=[sum(a*b for a,b in zip(f,c)) for c in D];z=sum(a*b for a,b in zip(f,t));assert all(x==0 if q is None else x%q==0 for x in vals) and (z!=0 if q is None else z%q!=0)
        members+=1
    r=5;L=[rng.randrange(1<<r) for _ in E];S={xor(L[i] for i in a) for a in Ms};base=xor(L[i] for i in M);H=span(x^base for x in S)
    for t in (rng.randrange(1<<r),next(iter(S))):
        A=affine_exchange(n,E,M,L,t);assert A['outer_rank']==len(H)
        if A['status']=='SAT':assert t in S and xor(L[i] for i in A['witness'])==t
        elif A['status']=='UNSAT':assert t not in S and binary_coordinates(H,t^base) is None
        if A['saturated']:assert len(S)==1<<len(H)
        affines+=1
    # Check every face reduction preserves the entire set of target matchings.
    if R['status']=='OPEN':assert all(set(M)<=set(R['active']) for M in Ms if counts(n,E,M)==(1,)*n)
print('matching',dict(systems=checks,optimal_faces=faces,integral_lattices=lattices,lattice_certificates=members,affine_targets=affines,peeling_rounds=peels,outcomes=outcomes),flush=True)

# Fractional and F2-affine feasible, but exact mod-three obstruction.
E=[(0,0,0),(1,1,0),(2,2,1),(0,1,1),(1,0,2),(0,2,2),(2,0,2)]
M=matchings(3,E);S={counts(3,E,a) for a in M};assert S=={(2,1,0),(0,2,1),(1,0,2)}
assert tuple(sum(s[i] for s in S) for i in range(3))==(3,3,3)
R=reduce_3dm(3,E);assert R['status']=='UNSAT' and R['lattice']['modulus']==3
print('mod-three obstruction',R['lattice'],flush=True)
# Full lattice + fractional relative interior + no rainbow.
E=[(0,0,1),(0,1,2),(0,2,0),(1,1,0),(1,2,2),(2,0,1),(2,0,2),(2,2,1)]
M=matchings(3,E);S={counts(3,E,a) for a in M};assert len(S)==5 and (1,1,1) not in S
assert set(i for a in M for i in a)==set(range(len(E)))
C=[(0,0,3),(1,2,0),(2,0,1)];w=Matrix(C).T.inv()*Matrix([1,1,1]);assert list(w)==[Rational(1,4),Rational(1,2),Rational(1,4)]
R=reduce_3dm(3,E);assert R['status']=='OPEN' and R['lattice']['member'] and R['affine']['status']=='OPEN'
H=moment_product([[(sum((c%2)<<i for i,c in enumerate(counts(3,E,a))),a) for a in M]],3,2,7);assert H['status']=='UNSAT'
print('integral hole',dict(count_vectors=sorted(S),barycentric=list(w),degree_two_separator=H['separator']),flush=True)
# Chain of 2x2 components, exponential ordinary choices but cascading faces.
k=16;n=2*k+1;E=[]
for i in range(k):
    u=2*i;d=k+1+i
    E.extend([(u,u,i),(u+1,u+1,d),(u,u+1,i+1),(u+1,u,d)])
E.append((2*k,2*k,k));R=reduce_3dm(n,E)
assert R['status']=='SAT' and len(R['rounds'])>=2
print('cascading faces',dict(variables=n,ordinary_matchings=1<<k,rounds=len(R['rounds']),matching_calls=R['calls'],remaining=len(R['remaining'])),flush=True)
# One strongly connected dense graph, many independent actual cycles.
k=40;n=2*k;E=[(i,j,0) for i in range(n) for j in range(n)];M=tuple(i*n+i for i in range(n));L=[0]*len(E)
for i in range(k):L[(2*i)*n+(2*i+1)]=1<<i
A=affine_exchange(n,E,M,L,(1<<k)-1);assert A['status']=='SAT' and A['saturated'] and A['outer_rank']==k
print('dense affine saturation',dict(vertices=2*n,edges=len(E),rank=k,attained_labels=1<<k,cycle_witnesses=len(A['inner_cycles'])),flush=True)
# Moment products: independent complete support vs acquired span.
checks=0;stats={}
for _ in range(180):
    r=rng.randrange(1,8);d=rng.randrange(r+1);T=[[(rng.randrange(1<<r),(i,j)) for j in range(rng.randrange(1,5))] for i in range(rng.randrange(1,6))];t=rng.randrange(1<<r)
    S={xor(x for x,_ in a) for a in product(*T)};m=moment_masks(r,d);H=span(feature(x,m) for x in S);R=moment_product(T,r,d,t)
    assert R['rank']==len(H) and len(span(feature(x,m) for x,_ in R['basis']))==len(H)
    if R['status']=='UNSAT':assert t not in S and all(not sum(x&z==z for z in R['separator'])%2 for x in S) and sum(t&z==z for z in R['separator'])%2
    elif R['status']=='SAT':assert t in S and xor(T[i][j][0] for i,j in R['witness'])==t
    elif d==r:raise AssertionError('full-degree unresolved')
    stats[R['status']]=stats.get(R['status'],0)+1;checks+=1
print('moment products',dict(systems=checks,outcomes=stats),flush=True)
# Low-degree certificates over all q=1 paths; independent small full cube.
for h in range(1,6):
    n,E,s,t=quadratic_path(h);r=2*h;R=path_moments(n,E,s,t,r,2,0)
    assert R['status']=='UNSAT'
    for x in range(1<<r):
        q=sum(((x>>(2*i))&1)*((x>>(2*i+1))&1) for i in range(h))%2
        if q:assert not sum(x&z==z for z in R['separator'])%2
    if h>=2:
        # All rank-one linear projections fail for this target.
        assert path_moments(n,E,s,t,r,1,0)['status']=='OPEN'
# Larger nonlinear boundary, degree 2 certificate without full support.
h=12;n,E,s,t=quadratic_path(h);R=path_moments(n,E,s,t,2*h,2,0);assert R['status']=='UNSAT'
print('quadratic path boundary',dict(pairs=h,vertices=n,arcs=len(E),support=(1<<(2*h-1))-(1<<(h-1)),features=R['features'],rank=R['rank'],peak=R['peak'],tests=R['tests'],separator=R['separator']),flush=True)
# Proof that on a d+1 cube the full set is the minimum relation: every
# proper subset of size <2^(d+1) is independent in degree d.
for d in range(0,5):
    r=d+1;m=moment_masks(r,d);assert len(span(feature(x,m) for x in range(1<<r)))==(1<<r)-1
    assert len(span(feature(x,m) for x in range(1,1<<r)))==(1<<r)-1
print('minimum relation checks',5,flush=True)
print('all assertions passed',flush=True)
# Complete component pipeline: reproduce prior 250 fixtures with exact
# local supports and source witnesses. Verify independent random labels.
rng2=Random(52627);stats={};comp=0;moment_no=0
for trial in range(250):
    n=rng2.randrange(1,5);E=[e for e in product(range(n),repeat=3) if rng2.random()<(.23 if n>1 else .7)]
    Ms=matchings(n,E);yes=any(counts(n,E,M)==(1,)*n for M in Ms)
    R=solve_3dm_frontier(n,E);assert R['status']==('SAT' if yes else 'UNSAT')
    if yes:assert counts(n,E,R['witness'])==(1,)*n
    comp+=int('component' in R);moment_no+=int(R.get('component',{}).get('reason')=='moment separator')
    if Ms:
        # consume exactly the same RNG draws as first loop
        w=[rng2.randrange(-4,5) for _ in E]
        for _ in range(4):t=tuple(rng2.randrange(-3,4) for _ in range(n))
        L=[rng2.randrange(32) for _ in E];t=rng2.randrange(32)
print('complete 3DM frontier',dict(systems=250,component_calls=comp,moment_rejections=moment_no),flush=True)
# Interacting labels on multiple independent components, relative affine
# quotient and actual lift checked against all global matchings.
checks=0
for _ in range(160):
    n=rng.randrange(1,5);E=[e for e in product(range(n),repeat=3) if rng.randrange(4)==0];Ms=matchings(n,E)
    if not Ms:continue
    M=optimum(n,E,[0]*len(E));L=[rng.randrange(32) for _ in E];t=rng.randrange(32);S={xor(L[i] for i in a) for a in Ms}
    R=component_decision(n,E,M,L,t,degree=2);assert R['status']==('SAT' if t in S else 'UNSAT')
    if t in S:assert xor(L[i] for i in R['witness'])==t
    checks+=1
print('component quotient',checks,flush=True)
# True entropy reduction: 40 affine exchanges plus one 3-way non-affine
# component. Global support 3*2^40 but target forbidden by a quadratic.
k=40;n=2*k+3;E=[];L=[]
for j in range(k):
    u=2*j;E.extend([(u,u,0),(u+1,u+1,0),(u,u+1,0),(u+1,u,0)]);L.extend((0,0,1<<j,0))
u=2*k
for a,b,z in [(0,0,0),(1,1,0),(2,2,0),(0,1,1<<k),(1,0,0),(0,2,1<<(k+1)),(2,0,0)]:E.append((u+a,u+b,0));L.append(z)
M=tuple(next(i for i,(a,b,_) in enumerate(E) if a==b==j) for j in range(n));t=(1<<(k+2))-1
R=component_decision(n,E,M,L,t,degree=2,join_cap=None);assert R['status']=='UNSAT' and R['affine_rank']==k and R['residual_rank']==2
Q=component_decision(n,E,M,L,t^(1<<(k+1)),degree=2,join_cap=None);assert Q['status']=='SAT' and xor(L[i] for i in Q['witness'])==t^(1<<(k+1))
print('nonlinear after affine quotient',dict(support=3*(1<<k),**R),flush=True)
print('all extended assertions passed',flush=True)
# High-degree obstruction survives fractional/lattice and extremal colors.
# Independent enumeration of ordinary matchings for small instances.
for h in range(2,6):
    n,E=nonempty_exchange_family(h);Ms=matchings(n,E);assert len(Ms)==3**h-1
    S={counts(n,E,M) for M in Ms};assert len(S)==3**h-1 and (1,)*n not in S
    assert all(tuple(2-a for a in x) in S for x in S)
    L=[1<<z for _,_,z in E];Q={xor(L[i] for i in M) for M in Ms};assert len(Q)==2**h-1
    R=reduce_3dm(n,E);assert R['status']=='OPEN' and R['remaining']==tuple(range(2*h)) and R['lattice']['member']
    # Restriction to the independent pair-toggle coordinates gives all
    # nonzero words. Compare exact degree h-1 and h feature spans there.
    Q={sum((1<<j) for j in range(h) if not s>>(2*j)&1) for s in Q};assert Q==set(range(1,1<<h))
    assert moment_product([[(x,x) for x in Q]],h,h-1,0)['status']=='OPEN'
    assert moment_product([[(x,x) for x in Q]],h,h,0)['status']=='UNSAT'
    R=conditional_hall(n,E);assert R['status']=='UNSAT'
    for T in R['trace']:
        I=T['active'];F=[E[i] for i in I]
        for e,S in T['deletions']:assert verify_forced_hall(n,F,I.index(e),S)
h=24;n,E=nonempty_exchange_family(h);R=conditional_hall(n,E);assert R['status']=='UNSAT'
print('high-degree 3DM bypass',dict(pairs=h,variables=n,triples=len(E),ordinary_matchings=3**h-1,parity_support=2**h-1,minimum_degree=h,hall_calls=R['calls'],deletion_rounds=len(R['trace'])),flush=True)
# A Latin square without a transversal: every proper linear projection
# passes, full integral lattice, and all one-triple conditional reducers open.
L=[(4,3,5,1,0,2),(0,5,3,2,4,1),(1,4,2,0,3,5),(5,1,4,3,2,0),(2,0,1,4,5,3),(3,2,0,5,1,4)];n=6;E=[(i,j,L[i][j]) for i in range(n) for j in range(n)];Ms=matchings(n,E)
assert all(set(row)==set(range(n)) for row in L) and all(set(col)==set(range(n)) for col in zip(*L))
assert len(Ms)==720 and all(counts(n,E,M)!=(1,)*n for M in Ms)
R=reduce_3dm(n,E);assert R['status']=='OPEN' and R['lattice']['member']
assert conditional_hall(n,E)['status']=='OPEN'
S={xor(1<<E[i][2] for i in M) for M in Ms};assert S=={s for s in range(64) if not s.bit_count()%2}-{63}
for a,b,c in E:
    F=[(u-int(u>a),v-int(v>b),z-int(z>c)) for u,v,z in E if u!=a and v!=b and z!=c];R=reduce_3dm(n-1,F);assert R['status']=='OPEN'
assert moment_product([[(s,s) for s in S]],6,4,63)['status']=='OPEN' and moment_product([[(s,s) for s in S]],6,5,63)['status']=='UNSAT'
print('Latin square obstruction',dict(permutations=len(Ms),parity_labels=len(S),single_triple_conditionings=len(E),minimum_degree=5),flush=True)
# Arbitrary graph moments: independent enumeration of weighted matchings.
F=BinaryField(8);checks=0;singular=0
for _ in range(80):
    n=rng.randrange(1,5);E=[e for e in product(range(n),repeat=3) if rng.randrange(4)==0];L=[rng.randrange(16) for _ in E];W=[rng.randrange(F.q) for _ in E];R=MomentRing(4,rng.randrange(4),F);D={}
    for M in matchings(n,E):
        z=1;s=xor(L[i] for i in M)
        for i in M:z=F.mul(z,W[i])
        D=R.add(D,R.scale(R.phi(s),z))
    A=matching_moments(n,E,L,W,R);assert A==D;checks+=1
    singular+=int(not A.get(0,0))
print('determinant moment evaluations',dict(systems=checks,singular_scalar_base=singular),flush=True)
# Deterministically chosen seed, random evaluation is explicitly probabilistic.
# The coefficient table above independently verifies the absent targets.
E=[(0,0,1),(0,1,2),(0,2,0),(1,1,0),(1,2,2),(2,0,1),(2,0,2),(2,2,1)]
R=acquire_target_moments(3,E,[1<<z for _,_,z in E],3,2,7,Random(17),field_degree=8,trials=3)
assert R['status']=='PIT_ZERO' and all(not sum(xor(1<<E[i][2] for i in M)&a==a for a in R['separator'])%2 for M in matchings(3,E))
print('actual target-moment acquisition',dict(queries=R['queries'],evaluations=R['evaluations'],rank=R['rank'],features=R['features'],separator=R['separator'],status=R['status']),flush=True)
print('final suite passed',flush=True)
# Actual bounded-depth proof tree, no enumeration of full transversals.
L=[(4,3,5,1,0,2),(0,5,3,2,4,1),(1,4,2,0,3,5),(5,1,4,3,2,0),(2,0,1,4,5,3),(3,2,0,5,1,4)];E=[(i,j,L[i][j]) for i in range(6) for j in range(6)]
R=conditioned_proof(6,E,1);assert R['status']=='OPEN'
Q=conditioned_proof(6,E,2);assert Q['status']=='UNSAT'
print('conditional proof closure',dict(depth_one_nodes=R['nodes'],depth_two_nodes=Q['nodes'],status=Q['status']),flush=True)
# Additional actual lift and sound failure checks for the bounded tree.
checks=0
for _ in range(50):
    n=rng.randrange(1,5);E=[e for e in product(range(n),repeat=3) if rng.randrange(4)==0];yes=any(counts(n,E,M)==(1,)*n for M in matchings(n,E));R=conditioned_proof(n,E,2)
    if R['status']=='SAT':assert yes and counts(n,E,R['witness'])==(1,)*n
    if R['status']=='UNSAT':assert not yes
    checks+=1
print('conditioned random',checks,flush=True)
print('complete exchange suite passed',flush=True)
