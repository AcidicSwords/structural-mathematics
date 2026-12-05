"""Independent exact-cover/colour and integer row-lattice oracles for OG.29-34."""
from itertools import combinations,product
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from sympy import Matrix
from color_boundary import graph,from_mask,valid
from color_winding import chart,difference_lift
from winding_acquisition import integer_chart,periods
from winding_core import (mat,tuples,core_chart,defect,minimal_defect,signed_solve,is_signed_row,
    certified_lp,verify_lp,lazy_core,partial_signed_extension,Refusal)
from collections import Counter
rng=Random(293032)

def unit(i,n):return tuple(int(i==j) for j in range(n))
def neg(a):return tuple(-x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
# Independent gcd-of-maximal-minors test, not Smith decomposition.
checks=holes=0
for n in range(1,7):
    for _ in range(40):
        k=rng.randrange(1,n+1);A=[]
        while len(A)<k:
            a=tuple(rng.randrange(-4,5) for _ in range(n))
            if mat(A+[a],n).rank()>len(A):A.append(a)
        M=mat(A,n);g=gcd(*(int(M[:,list(J)].det()) for J in combinations(range(n),k)))
        R=defect(A,n);assert (R is None)==(g==1);checks+=1
        U,d=core_chart(A,n);assert d==k and abs(U.det())==1 and M*U[:,k:]==Matrix.zeros(k,n-k)
        if R is not None:
            a,c,v=R['divisor'],R['coefficients'],R['missing']
            assert a>1 and any(x%a for x in c) and tuple(a*x for x in v)==tuple(sum(x*b[j] for x,b in zip(c,A)) for j in range(n))
            I,D=minimal_defect(A,n);T=[A[i] for i in I];holes+=1
            for i in range(len(I)):
                B=mat(T[:i]+T[i+1:],n);s=B.rows
                assert gcd(*(int(B[:,list(J)].det()) for J in combinations(range(n),s)))==1
print('integer row defect',checks,'nonsaturated',holes,flush=True)

# Exact signed inequality decisions, bounded by supplied unit rows; brute
# integer enumeration is independent of signed shortest paths and 2SAT.
checks=yes=parity=0
for n in range(1,6):
    R=[a for a in product((-1,0,1),repeat=n) if any(a) and is_signed_row(a)]
    for _ in range(110):
        A=[unit(i,n) for i in range(n)]+[neg(unit(i,n)) for i in range(n)];b=[2]*(2*n)
        for _ in range(rng.randrange(1,15)):A.append(rng.choice(R));b.append(rng.randrange(-3,4))
        want=next((z for z in product(range(-2,3),repeat=n) if all(dot(a,z)<=c for a,c in zip(A,b))),None)
        got=signed_solve(A,b,n);assert (got['status']=='POINT')==(want is not None)
        if want is not None:assert all(dot(a,got['point'])<=c for a,c in zip(A,b));yes+=1
        else:parity+=got['reason']=='nearest-rounding 2SAT'
        checks+=1
assert signed_solve([(1,1),(1,-1),(-1,1),(-1,-1)],[1,0,0,-1],2)['reason']=='nearest-rounding 2SAT'
print('signed exact feasibility',checks,'SAT',yes,'rounding conflicts',parity,flush=True)

# Full parity-sector extended LP: fix actual integer core values, verify
# against independent enumeration of the signed tail, no integer tail variables.
checks=0
for _ in range(90):
    d=rng.randrange(0,3);n=rng.randrange(1,4);h=d+n
    T=[a for a in product((-1,0,1),repeat=n) if any(a) and is_signed_row(a)]
    A=[(0,)*d+unit(i,n) for i in range(n)]+[(0,)*d+neg(unit(i,n)) for i in range(n)];b=[2]*(2*n)
    for _ in range(rng.randrange(1,8)):
        A.append(tuple(rng.randrange(-2,3) for _ in range(d))+rng.choice(T));b.append(rng.randrange(-3,4))
    x=tuple(rng.randrange(-3,4) for _ in range(d));r=tuple(a%2 for a in x);k=tuple(a//2 for a in x)
    want=any(all(dot(a,x+y)<=c for a,c in zip(A,b)) for y in product(range(-2,3),repeat=n))
    E=partial_signed_extension(A,b,d,h,r);N=E['variables']
    rows=[tuple(dict(a).get(j,0) for j in range(N)) for a,c in E['rows']];rhs=[c for a,c in E['rows']]
    for i,v in enumerate(k):rows.extend([unit(i,N),neg(unit(i,N))]);rhs.extend([v,-v])
    P=certified_lp(rows,rhs,N,(0,)*N);assert verify_lp(rows,rhs,(0,)*N,P)
    assert (P['status']=='OPT')==want;checks+=1
print('conditional signed parity projection',checks,flush=True)

# Whole native graph/gain comparisons. Direct colour assignment evaluation
# is independent of the winding representation and acquired core.
def direct(B):
    E=B['edges'];g={e:B['target'][i] for i,e in enumerate(B['chords'])}
    roots=set(B['roots']);free=[i for i in range(B['n']) if i not in roots]
    for x in product(range(3),repeat=len(free)):
        p=[0]*B['n']
        for i,a in zip(free,x):p[i]=a
        if all((p[v]-p[u]+g.get(j,0))%3!=0 for j,(u,v) in enumerate(E)):return True
    return False
checks=Counter();more=Counter();cuts=core=0
inputs=[from_mask(n,m) for n in range(1,5) for m in range(1<<(n*(n-1)//2))]
for n in (5,6,7):
    E=list(combinations(range(n),2))
    inputs.extend(graph(n,[e for e in E if rng.randrange(2)]) for _ in range(35))
for i,G in enumerate(inputs):
    B=chart(G);want=direct(B);C=integer_chart(B)
    P=lazy_core(B,*C,cut_cap=100,integer_cap=8,lp_cap=300) if C is not None else dict(status='UNSAT')
    checks[P['status']]+=1;cuts+=P.get('cuts',0);core+=P.get('core_steps',0)
    if P['status']!='UNRESOLVED':assert (P['status']=='SAT')==want,(G,P,want)
    if P['status']=='SAT':assert periods(B,P['signs'])==P['period'] and all(t%3==0 for t in P['period'])
    if i%3==0:
        t=tuple(rng.randrange(3) for _ in B['target']);B=chart(G,t);want=direct(B);C=integer_chart(B)
        P=lazy_core(B,*C,cut_cap=100,integer_cap=8,lp_cap=300) if C is not None else dict(status='UNSAT')
        more[P['status']]+=1
        if P['status']!='UNRESOLVED':assert (P['status']=='SAT')==want
print('native graph decisions',len(inputs),dict(checks),'actual new cuts',cuts,'actual core steps',core,flush=True)
print('native gain decisions',sum(more.values()),dict(more),flush=True)

# A connected bouquet of actual simple cycles with a supplied COUPLED
# lattice chart. Hide a rank-one or rank-two defect by a unimodular shear.
# Each cycle's rounded interval is forced by length, gain and CRT offset.
def bouquet(lengths,targets):
    E=[];n=1
    for L in lengths:
        P=[0]+list(range(n,n+L-1))+[0];n+=L-1;E.extend(zip(P,P[1:]))
    G=graph(n,E);B=chart(G)
    # Chart cycle order is by actual chords, same order here.
    assert tuple(B['length'])==tuple(lengths)
    return chart(G,targets)
for h in (4,12,24):
    A=[tuple(2*x for x in unit(0,h))];L=[7];base=[-11] # 1 <= 2 z0 <= 3
    for i in range(1,h):
        A.append(unit(i,h));L.append(9);base.append(3)
        A.append(tuple(int(j==i)-int(j==0) for j in range(h)));L.append(9);base.append(3)
    S=Matrix.eye(h)
    for i in range(1,h):S[0,i]=1 # hidden rank-one defect direction (1,...,1)
    A=mat(A,h)*S;K=tuple(tuple(6*int(A[i,j]) for i in range(A.rows)) for j in range(h))
    B=bouquet(L,tuple(x%3 for x in base));R=lazy_core(B,tuple(base),K,use_signed=True,integer_cap=1)
    assert R['status']=='SAT',R
    assert R['integer_rank']==1 and R['core_steps']==1 and R['core_branches']==0
    assert R['history'][0]['defect']['divisor']==2
    print('hidden conditional core',dict(dimension=h,integer_rank=R['integer_rank'],core_steps=R['core_steps'],branches=R['core_branches'],lp_calls=R['lp_calls']),flush=True)
# Rank-two minimal defect with a primitive row family and hidden rank-one
# valid structural core. Greedy contraction is a factor-two rank certificate.
h=8;A=[unit(0,h),tuple(int(j==0)+2*int(j==1) for j in range(h))];L=[3,7];base=[1,-11]
for j in range(2,h):A.append(unit(j,h));L.append(9);base.append(3)
S=Matrix.eye(h)
for j in range(2,h):S[1,j]=1
A=mat(A,h)*S;K=tuple(tuple(6*int(A[i,j]) for i in range(A.rows)) for j in range(h));B=bouquet(L,tuple(x%3 for x in base))
R=lazy_core(B,tuple(base),K,integer_cap=2);assert R['status']=='SAT' and R['integer_rank']==2 and R['core_steps']==1,R
print('minimal rank-two defect',dict(dimension=h,rank=R['integer_rank'],branches=R['core_branches']),flush=True)
R=lazy_core(B,tuple(base),K,integer_cap=1);assert R['status']=='UNRESOLVED'

# Also test the complete CRT carrier without imposing the square equations
# first: this exercises actual rounded-cycle acquisition, not just the
# preprocessed lattice. The gain fixture needs a genuine coupled step.
checks=Counter();cuts=steps=0
rng=Random(55)
for n in (4,5,6):
    E=list(combinations(range(n),2))
    for i in range(24):
        G=graph(n,[e for e in E if rng.random()<.55]);B=chart(G)
        if i%2:B=chart(G,tuple(rng.randrange(3) for _ in B['target']))
        want=direct(B);R=lazy_core(B,cut_cap=100,integer_cap=8,lp_cap=300)
        if R['status']!='UNRESOLVED':assert (R['status']=='SAT')==want
        checks[R['status']]+=1;cuts+=R.get('cuts',0);steps+=R.get('core_steps',0)
E=((0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4))
B=chart(graph(5,E),(1,2,0,2,0));assert not direct(B)
R=lazy_core(B,integer_cap=5);assert R['status']=='UNSAT' and R['cuts']>0 and R['core_steps']>0,R
print('full CRT without square preprocessing',sum(checks.values()),dict(checks),'new cuts',cuts,'core steps',steps,flush=True)
print('actual gain obstruction', {k:R[k] for k in ('integer_rank','core_steps','cuts','lp_calls','core_branches')},flush=True)
# Odd-cycle signed sums are not unimodular but admit an exact parity solve.
for n in (5,6,31,32,101,102):
    A=[tuple(int(j in (i,(i+1)%n)) for j in range(n)) for i in range(n)];b=[1]*n
    R=signed_solve(A+list(map(neg,A)),b+[-1]*n,n);assert (R['status']=='POINT')==(n%2==0)
    if n%2:assert R['reason']=='nearest-rounding 2SAT'
    else:assert all(dot(a,R['point'])==1 for a in A)
print('signed odd/even ring certificates',6,flush=True)
from winding_core import active_cycle_basis,crt_base,verify_core_no,core_relaxation
B=chart(graph(5,((0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4))),(1,2,0,2,0))
R=lazy_core(B,integer_cap=5);h=len(B['target']);base=crt_base(B);K=tuple(tuple(6*int(i==j) for i in range(h)) for j in range(h));D=R['history'][0]
T=active_cycle_basis(B,base,K,D['point'],Matrix(D['previous_transform']),D['previous_rank'])
assert T['status']=='VERTEX' and len(T['rows'])==h and defect(T['projected'],h)
print('actual separator-only active vertex',h,'independent cycles',len(T['rows']),'queries',T['calls'],flush=True)
# Reject a supplied interior point as NOT_VERTEX, with a feasible segment.
B=bouquet([9],(0,));C=active_cycle_basis(B,(3,),((6,),),(Q(0),),Matrix.eye(1),0);assert C['status']=='NOT_VERTEX'
A=((2,),(-2,));b=(1,-1);R=core_relaxation(A,b,1,1);assert R['status']=='EMPTY' and verify_core_no(A,b,1,1,R)
A=((2,0),(-2,0),(0,1),(0,-1));b=(1,-1,2,2);R=core_relaxation(A,b,2,2);assert R['status']=='EMPTY' and verify_core_no(A,b,2,2,R)
R['certificate'].pop((0,));assert not verify_core_no(A,b,2,2,R)
print('exact interval and split-tree replay, missing leaf rejected',flush=True)
from winding_core import signed_equality_projection,lift_signed_equalities,equality_core_lattice,snf_rows
# Conditional exact equality projection on a complete small integer grid.
checks=0;rng=Random(5423)
for _ in range(100):
    d=rng.randrange(0,3);n=rng.randrange(1,4);h=d+n;T=[a for a in product((-1,0,1),repeat=n) if is_signed_row(a)]
    A=[tuple(rng.randrange(-1,2) for _ in range(d))+rng.choice(T) for _ in range(rng.randrange(0,7))];b=[rng.randrange(-2,3) for _ in A]
    C=signed_equality_projection(A,b,d,h);L=equality_core_lattice(C)
    for x in product(range(-2,3),repeat=d):
        got=lift_signed_equalities(C,x)
        # Independent integer consistency of the original fixed-core
        # tail matrix, without signed transport or projected congruences.
        if A:
            D,P,U=snf_rows([a[d:] for a in A],n)
            rhs=P*Matrix(len(b),1,[c-dot(a[:d],x) for a,c in zip(A,b)])
            rank=sum(D[i,i]!=0 for i in range(min(len(A),n)))
            want=all(int(rhs[i])%int(D[i,i])==0 for i in range(rank)) and all(rhs[i]==0 for i in range(rank,len(b)))
        else:want=True
        assert (got is not None)==want
        if L is None:inside=False
        else:
            p,K=L;delta=Matrix(d,1,[v-w for v,w in zip(x,p)])
            try:
                sol=mat(K,d).T.gauss_jordan_solve(delta)[0];inside=all(v.q==1 for v in sol)
            except ValueError:inside=False
        assert inside==want
        checks+=1
# A large odd ring transmits only a single parity condition x even.
n=101;A=[(-1,)+tuple(int(j in (i,(i+1)%n)) for j in range(n)) for i in range(n)];C=signed_equality_projection(A,[0]*n,1,n+1);L=equality_core_lattice(C)
assert L[0]==(0,) and L[1] in (((2,),),((-2,),))
assert lift_signed_equalities(C,(3,)) is None and lift_signed_equalities(C,(8,))==(4,)*n
print('symbolic signed equality fibres',checks,'odd ring tails eliminated',n,'core lattice',L,flush=True)

# Independently generated known-good quotient families; verify the actual
# rank drop toward the hidden core without supplying it to defect contraction.
checks=steps=0;rng=Random(55193)
for _ in range(40):
    h=5;d=rng.choice((1,2));q=h-d
    A=[unit(i,h) for i in range(h)]
    for i in range(d):A.append(tuple(2*x for x in unit(i,h)))
    for i in range(q-1):A.append(tuple(rng.randrange(-2,3) for _ in range(d))+tuple(int(j==i)-int(j==i+1) for j in range(q)))
    U0=Matrix.eye(h)
    for i in range(6):
        a,b=rng.sample(range(h),2);U0[:,a]=U0[:,a]+rng.choice((-1,1))*U0[:,b]
    W=mat([unit(i,h) for i in range(d)],h)*U0
    A=tuples(mat(A,h)*U0);C=[];rank=0;count=0;remaining=d
    while True:
        U,k=core_chart(C,h);assert k==rank
        T=tuples(mat(A,h)*U[:,k:]);tail=h-k
        bad=next((I for I in combinations(range(len(T)),tail) if abs(mat([T[i] for i in I],tail).det())>1),None) if tail else None
        if bad is None:break
        J,cert=minimal_defect([T[i] for i in bad],tail);C.extend(A[bad[j]] for j in J)
        U1,k1=core_chart(C,h);assert k1==k+len(J)
        rem=(W*U1[:,k1:]).rank();assert rem<remaining;remaining=rem;rank=k1;count+=1
    assert count<=d;checks+=1;steps+=count
print('hidden valid-core rank drops',checks,'strict enlargements',steps,flush=True)
from winding_core import fractional_vertex_cut,verify_fractional_cut,digit_cut_solve,verify_source_row
rng=Random(3499);checks=0
for h in (2,3,4):
    for _ in range(40):
        while True:
            A=tuple(tuple(rng.randrange(-3,4) for _ in range(h)) for _ in range(h));M=mat(A,h)
            if abs(M.det())>1:break
        b=tuple(rng.randrange(-3,4) for _ in range(h));x=tuple(map(Q,M.inv()*Matrix(h,1,b)))
        if all(v.denominator==1 for v in x):continue
        R=fractional_vertex_cut(A,b,x);assert verify_fractional_cut(A,b,R)
        assert all(dot(R['normal'],z)<=R['bound'] for z in product(range(-2,3),repeat=h) if all(dot(a,z)<=c for a,c in zip(A,b)))
        checks+=1
print('actual Smith digit cuts',checks,flush=True)
B=chart(graph(5,((0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4))),(1,2,0,2,0))
R=digit_cut_solve(B);assert R['status']=='UNSAT' and R['digits']==1
h=len(B['target']);base=crt_base(B);K=tuple(tuple(6*int(i==j) for i in range(h)) for j in range(h));A=[];b=[]
for i,L in enumerate(B['length']):
    for s in (-1,1):A.append(tuple(s*v[i]//6 for v in K));b.append((L-s*base[i])//6)
for kind,D in R['log']:
    if kind=='source':
        assert verify_source_row(B,base,K,D);A.append(D[0]);b.append(D[1])
    else:
        assert verify_fractional_cut(A,b,D);A.append(D['normal']);b.append(D['bound'])
assert tuple(A)==R['rows'] and tuple(b)==R['rhs'] and verify_lp(A,b,(0,)*h,R['certificate'])
print('actual gain solved by arithmetic only', {k:R[k] for k in ('status','cycles','digits','lp_calls')},flush=True)
# Explicit conditional high-dimensional rank-one chart: one missing digit
# changes the relaxed half endpoint into an actual integer fibre.
h=24;A=[tuple(2*x for x in unit(0,h))];L=[7];base=[-11]
for i in range(1,h):
    A.extend((unit(i,h),tuple(int(j==i)-int(j==0) for j in range(h))));L.extend((9,9));base.extend((3,3))
B=bouquet(L,tuple(x%3 for x in base));K=tuple(tuple(6*a[j] for a in A) for j in range(h));R=digit_cut_solve(B,tuple(base),K,digit_cap=10)
assert R['status']=='SAT' and R['digits']>=1
print('24-dimensional conditional digit route', {k:R[k] for k in ('status','cycles','digits','lp_calls')},flush=True)

# Retained certificate-admission breakers from the independent audit. These
# are invalid receipts that the earlier arithmetic-only checker accepted;
# they do not refute the generated exact cuts or the underlying CG theorem.
from winding_core import cut_from_walk,simple_walks,rounded_separator
bad={'normal':(Q(1,2),),'bound':0,'indices':(0,),'divisor':2,'remainders':(1,),'point':(1,)}
assert dot((1,),(1,))<=1 and dot(bad['normal'],(1,))>bad['bound']
assert not verify_fractional_cut(((1,),),(1,),bad) # integral normal is essential
bad={'normal':(1,),'bound':-1,'indices':(0,),'divisor':2,'remainders':(1,),'point':(0,)}
assert dot((2,1),(0,-1))<=-1 and dot(bad['normal'],(0,-1))>bad['bound']
assert not verify_fractional_cut(((2,1),),(-1,),bad) # no truncated coordinates
bad={'status':'OPT','point':(1.0,),'value':1.0,'dual':(1.0/(2**54+1),)}
assert (2**54+1)>2**54
assert not verify_lp(((2**54+1,),),(2**54,),(1,),bad) # float rounding hid violation
A=((2,),);b=(1,);good=fractional_vertex_cut(A,b,(Q(1,2),))
assert verify_fractional_cut(A,b,good)
for key,value in (('point',(0.5,)),('point',()),('indices',(-1,)),('indices',(0.0,)),
                  ('divisor',2.0),('remainders',(1.0,)),('normal',(1.0,)),('bound',0.0)):
    assert not verify_fractional_cut(A,b,dict(good,**{key:value}))
for bad in ({},{'status':'EMPTY','dual':(Q(-1),)},
            {'status':'UNKNOWN','dual':(Q(1,2),),'point':(Q(1,2),),'value':Q(1,2)}):
    assert not verify_lp(A,b,(1,),bad)
assert not verify_lp(A,(),(1,),{'status':'EMPTY','dual':(Q(1),)})
B=bouquet([3],(0,));base=crt_base(B);K=((6,),)
W=next(simple_walks(rounded_separator(B,(9,))['walk']));rec=(*cut_from_walk(B,base,K,W),W)
assert verify_source_row(B,base,K,rec)
badW=list(W);u,v,w,r,e,s=badW[0];badW[0]=(u,v,w,r,e-len(B['edges']),s)
badW=tuple(badW);badrec=(*cut_from_walk(B,base,K,badW),badW)
assert not verify_source_row(B,base,K,badrec) # Python negative indices cannot alias edges
assert not verify_source_row(B,base,K,((),rec[1],rec[2],W))
C=signed_equality_projection([],[],0,1)
assert lift_signed_equalities(C,(),{0:3})==(3,)
for free in ({0:Q(1,2)},{0:3.0},{1:3}):
    try:lift_signed_equalities(C,(),free)
    except ValueError:pass
    else:raise AssertionError('nonintegral or unbound free root admitted')
for invoke in (lambda:signed_solve(((1,),),(Q(1,2),),1),
               lambda:partial_signed_extension(((1,),),(1.0,),0,1,()),
               lambda:signed_equality_projection(((1,),),(0.5,),0,1),
               lambda:certified_lp(((1,),),(1.0,),1,(1,))):
    try:invoke()
    except ValueError:pass
    else:raise AssertionError('inexact or nonintegral carrier admitted')
try:certified_lp(((10**400,),), (1,), 1, (1,))
except Refusal:pass
else:raise AssertionError('overflowing LP proposal did not refuse')
assert signed_solve([],[],0)['point']==()
assert signed_solve([()],[-1],0)['status']=='UNSAT'
assert equality_core_lattice(signed_equality_projection([()],[0],0,0))==((),())
assert equality_core_lattice(signed_equality_projection([()],[1],0,0)) is None
assert partial_signed_extension([],[],0,0,())['variables']==0
B=chart(graph(5,((0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4))),(1,2,0,2,0))
for cap in (0,1,2,3):
    R=lazy_core(B,lp_cap=cap,use_signed=False)
    assert R['status']=='UNRESOLVED' and R['reason']=='core LP budget' and R['lp_calls']==cap,R
print('adversarial receipt carriers, zero dimensions and total LP budgets passed',flush=True)
print('all completed exact core assertions passed',flush=True)
