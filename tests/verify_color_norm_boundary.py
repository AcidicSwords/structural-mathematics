"""Independent finite evaluations for field norm and attained-line projection."""
from itertools import product
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from color_affine_boundary import Form,Guard
from color_norm_boundary import (Tower,addv,scalev,mulmon,add,mul,evaluate,fibre_norm,
    pack_rows,compress,saturation,quotient_line,solve_polynomials,guard_rows,solve_guards,UNIT)
rng=Random(1001112)
checks=0
for d in (1,2,4):
    E=Tower(d);V=list(product(range(3),repeat=d))
    for a in V:
        for b in V:
            c=E.mul(a,b);assert any(c)==(any(a) and any(b));assert c==E.mul(b,a);checks+=1
        assert E.mul(a,E.one)==a
        # Frobenius order equals the extension degree.
        z=a
        for _ in range(d):z=E.cube(z)
        assert z==a
for d in (8,16):
    E=Tower(d)
    for _ in range(70):
        a,b,c=(tuple(rng.randrange(3) for _ in range(d)) for _ in range(3))
        assert E.mul(E.mul(a,b),c)==E.mul(a,E.mul(b,c))
        assert E.mul(a,addv(b,c))==addv(E.mul(a,b),E.mul(a,c))
        assert E.cube(addv(a,b))==addv(E.cube(a),E.cube(b));checks+=1
print('deterministic field tower',checks,flush=True)

# Random full coefficient polynomials, norm by independent direct fibre
# evaluation. No support substitution or norm identity in the oracle.
checks=0
for _ in range(180):
    n=rng.randrange(1,5);d=rng.choice((1,2,4));E=Tower(d)
    M=list(product(range(3),repeat=n));rng.shuffle(M);P={}
    for ex in M[:rng.randrange(min(len(M),12)+1)]:
        c=tuple(rng.randrange(3) for _ in range(d))
        if any(c):P[sum(1<<i for i,a in enumerate(ex) if a==1),sum(1<<i for i,a in enumerate(ex) if a==2)]=c
    i=rng.randrange(n);Q=fibre_norm(P,i,E)
    assert all(not ((a|b)>>i&1) for a,b in Q)
    for x in product(range(3),repeat=n-1):
        z=dict(zip([j for j in range(n) if j!=i],x));v=[]
        for a in range(3):v.append(evaluate(P,z|{i:a},d))
        w=E.mul(E.mul(v[0],v[1]),v[2]);assert evaluate(Q,z,d)==w
        checks+=1
print('three-fibre norm comparisons',checks,flush=True)

# Compare original guard decisions, both pure norm and hybrid contraction.
checks=0;hybrid=0
for _ in range(220):
    n=rng.randrange(1,5);G=[]
    for j in range(rng.randrange(0,7)):
        atoms=[]
        for k in range(rng.randrange(1,4)):
            f=Form([(i,rng.randrange(3)) for i in range(-1,n)])
            atoms.append((f,rng.choice((True,False))))
        G.append(Guard(atoms))
    want=any(all(not g.eval(dict(enumerate(x))) for g in G) for x in product(range(3),repeat=n))
    rows=guard_rows(G,n)
    for x in product(range(3),repeat=n):
        z=dict(enumerate(x));assert all(not any(evaluate(P,z,1)) for P in rows)==all(not g.eval(z) for g in G)
    for use in (False,True):
        R=solve_guards(G,n,use_saturation=use)
        assert (R['status']=='SAT')==want and R['status']!='UNKNOWN'
        assert R['peak_dimension']<=R['dimension_bound']
        if use:hybrid+=R['line_steps']>0
        checks+=1
print('mixed guard decisions',checks,'hybrid contractions',hybrid,flush=True)

# Triangular nonlinear system, dense actual coefficient coupling. Every
# successive quotient exposes another pair; no supplied elimination order.
k=64;n=2*k;rows=[]
for i in range(k):
    P={(0,1<<(2*i)):(1,),(0,1<<(2*i+1)):(1,),UNIT:(rng.choice((1,2)),)}
    for j in range(i+1,k):
        P[(1<<(2*j))|(1<<(2*j+1)),0]=(rng.choice((1,2)),)
        if j+1<k:P[1<<(2*j+1),1<<(2*(j+1))]=(rng.choice((1,2)),)
    rows.append(P)
R=solve_polynomials(rows,n,cap=4096)
assert R['status']=='SAT' and R['pair_steps']==k and R['norms']==0
assert all(not any(evaluate(P,R['witness'],1)) for P in rows)
print('nonlinear quotient cascade',dict(variables=n,equations=k,**{a:b for a,b in R.items() if a!='witness'}),flush=True)
# Nontrivial impossible target survives line saturation.
R=solve_polynomials(rows+[{UNIT:(1,)}],n,cap=4096)
assert R['status']=='UNSAT' and R['pair_steps']==k and R['norms']==0
# Exact budget refusal: retain the distinction from an unsatisfiable source.
assert solve_polynomials(rows,n,cap=1)['status']=='UNKNOWN'
print('constant contradiction and budget refusal passed',flush=True)
print('all norm-boundary assertions passed',flush=True)

# Every nonsingular binary quadratic form, every linear perturbation and
# every target. Independent integer counts, not the determinant formula.
from color_norm_boundary import count_mod3,quadratic_pair
checks=0
for a,b,c,d,e,t in product(range(3),repeat=6):
    det=(a*c-b*b)%3
    if not det:continue
    N=sum((a*x*x+b*x*y+c*y*y+d*x+e*y-t)%3==0 for x,y in product(range(3),repeat=2))
    assert N>0 and N%3==det;checks+=1
print('quadratic determinant fibres',checks,flush=True)
# All small guard systems, including freely unused coordinates and residues
# zero despite existence. Compare independent exhaustive ordinary counts.
checks=0
for _ in range(180):
    n=rng.randrange(0,5);rows=[]
    for j in range(rng.randrange(0,6)):
        P={}
        for k in range(rng.randrange(0,8)):
            ex=tuple(rng.randrange(3) for i in range(n));m=(sum(1<<i for i,a in enumerate(ex) if a==1),sum(1<<i for i,a in enumerate(ex) if a==2))
            v=rng.randrange(3)
            if v:P[m]=(v,)
        rows.append(P)
    want=sum(all(not any(evaluate(P,dict(enumerate(x)),1)) for P in rows) for x in product(range(3),repeat=n))
    R=count_mod3(rows,n,enumeration_cap=81);assert R['status']=='EXACT' and R['residue']==want%3;checks+=1
print('modular polynomial count comparisons',checks,flush=True)
# Conditional nonlinear pair cascade. The private pair has a genuine
# x*y term and higher-degree linear terms involving future variables.
# Neither variable is globally isolated, yet its line is acquired exactly.
k=48;n=2*k;rows=[];wanted=1
for i in range(k):
    x,y=1<<(2*i),1<<(2*i+1);a,b,c=(1,1,2) if i%2 else (0,1,0);wanted=wanted*(a*c-b*b)%3
    P={(0,x):(a,),(x|y,0):(b,),(0,y):(c,),UNIT:(rng.randrange(3),)}
    for j in range(i+1,k):
        z,w=1<<(2*j),1<<(2*j+1)
        P[x|z,w]=(rng.choice((1,2)),);P[y|w,z]=(rng.choice((1,2)),)
    rows.append({m:v for m,v in P.items() if v!=(0,)})
R=solve_polynomials(rows,n,cap=8192);assert R['status']=='SAT' and R['pair_steps']==k and R['norms']==0
assert all(not any(evaluate(P,R['witness'],1)) for P in rows)
N=count_mod3(rows,n,cap=8192,enumeration_cap=0);assert N['status']=='EXACT' and N['residue']==wanted and N['pairs']==k
print('conditional quadratic cascade',dict(variables=n,equations=k,**N,decision_support=R['peak_support']),flush=True)
# Pair with rank one cannot be falsely admitted by the determinant rule.
P=[{(0,1):(1,),(1|2,0):(1,),(0,2):(1,),UNIT:(1,)}]
R=count_mod3(P,2,enumeration_cap=0);assert R['status']=='UNKNOWN'
assert solve_polynomials(P,2)['status']=='UNSAT'
print('all quadratic additions passed',flush=True)

from color_norm_boundary import acquire_bilinear,solve_bilinear,lift_bilinear,complete_diagonal,linear_solve
# Arbitrary dense diagonal-completion cases over F3, including all 3x3
# matrices (independent determinant-free rank/solve witness check).
checks=0
for k in (1,2,3):
    for flat in product(range(3),repeat=k*k):
        B=[flat[i*k:(i+1)*k] for i in range(k)];x=complete_diagonal(B)
        C=[[ (B[i][j]+(x[i] if i==j else 0))%3 for j in range(k)] for i in range(k)]
        for j in range(k):
            b=[int(i==j) for i in range(k)];z=linear_solve(C,b)
            assert all(sum(v*t for v,t in zip(r,z))%3==u for r,u in zip(C,b))
        checks+=1
print('diagonal completions',checks,flush=True)
checks=0
for _ in range(60):
    k=rng.randrange(1,4);n=2*k;rows=[]
    for i in range(k):
        P={(3<<(2*i),0):(1,),UNIT:(rng.randrange(3),)}
        for j in range(n):P[(1<<j,0)]=(rng.randrange(3),)
        rows.append({m:v for m,v in P.items() if any(v)})
    want=sum(all(not any(evaluate(P,dict(enumerate(x)),1)) for P in rows) for x in product(range(3),repeat=n))
    R=solve_bilinear(rows,n);assert want>0 and want%3==pow(2,k,3) and R['status']=='SAT'
    checks+=1
print('coupled bilinear counts and lifts',checks,flush=True)
k=80;n=2*k;rows=[]
for i in range(k):
    P={(3<<(2*i),0):(1,),UNIT:(rng.randrange(3),)}
    for j in range(n):P[(1<<j,0)]=(rng.choice((1,2)),)
    rows.append({m:v for m,v in P.items() if any(v)})
P,d=pack_rows(rows,n);assert saturation(P,range(n),d) is None
R=solve_bilinear(rows,n,cap=1);assert R['status']=='SAT' and R['bilinear_pairs']==k and R['residual_variables']==0
assert all(not any(evaluate(P,R['witness'],1)) for P in rows)
print('dense bilinear block',dict(equations=k,variables=n,mod3_count=pow(2,k,3),**{i:v for i,v in R.items() if i!='witness'}),flush=True)
print('all coupled-block assertions passed',flush=True)
# The generic solver itself recognizes the whole coupled block, and the
# counting route never enumerates assignments for this example.
S=solve_polynomials(rows,n,cap=1024);assert S['status']=='SAT' and S['bilinear_pairs']==k and S['norms']==0
N=count_mod3(rows,n,enumeration_cap=0);assert N['status']=='EXACT' and N['bilinear_pairs']==k and N['residue']==pow(2,k,3)
# Partial block with arbitrary nonlinear exterior-dependent linear terms;
# compare all exterior fibres to the projected response, including a
# genuine remaining contradiction in an independent receiver direction.
for y in range(3):
    P=[{(3,0):(1,),(1,4):(1,),(6,0):(1,),(0,4):(2,)},{(4,0):(1,),UNIT:(2,)}]
    V,d=pack_rows(P,3);Q=acquire_bilinear(V,(0,1),d);assert Q is not None
    want=sum(all(not any(evaluate(f,{0:a,1:b,2:y},1)) for f in P) for a,b in product(range(3),repeat=2))
    assert bool(want)==(not any(evaluate(Q['quotient'],{2:y},d)))
    if want:
        w={2:y}|lift_bilinear(Q,{2:y});assert not any(evaluate(V,w,d));assert want%3==2
print('automatic coupled projection and partial exterior checks passed',flush=True)
# Nonlinear control-only RHS: the old total-degree-two grammar cannot
# admit these systems. Independent counts still give (-1)^k modulo 3.
checks=0
for _ in range(35):
    k=rng.randrange(1,4);n=2*k;rows=[]
    for i in range(k):
        P={(3<<(2*i),0):(1,),UNIT:(rng.randrange(3),)}
        for j in range(n):P[(1<<j,0)]=(rng.randrange(3),)
        for j in range(k):
            ex=tuple(rng.randrange(3) for _ in range(k))
            P[sum(1<<(2*l) for l,a in enumerate(ex) if a==1),sum(1<<(2*l) for l,a in enumerate(ex) if a==2)]=(rng.randrange(3),)
        rows.append({m:v for m,v in P.items() if any(v)})
    want=sum(all(not any(evaluate(P,dict(enumerate(x)),1)) for P in rows) for x in product(range(3),repeat=n))
    R=solve_bilinear(rows,n);assert R['status']=='SAT' and want%3==pow(2,k,3);checks+=1
print('nonlinear control count comparisons',checks,flush=True)
k=60;n=2*k;rows=[]
for i in range(k):
    P={(3<<(2*i),0):(1,),UNIT:(rng.randrange(3),)}
    for j in range(n):P[(1<<j,0)]=(rng.choice((1,2)),)
    for j in range(k):
        a,b,c=1<<(2*j),1<<(2*((j+1)%k)),1<<(2*((j+2)%k))
        P[a|b,c]=(rng.choice((1,2)),)
    rows.append(P)
V,d=pack_rows(rows,n);assert saturation(V,range(n),d) is None
R=solve_polynomials(rows,n,cap=1024);assert R['status']=='SAT' and R['bilinear_pairs']==k and R['norms']==0
assert all(not any(evaluate(P,R['witness'],1)) for P in rows)
N=count_mod3(rows,n,enumeration_cap=0);assert N['status']=='EXACT' and N['residue']==pow(2,k,3)
print('high-degree dense controls',dict(equations=k,variables=n,**N),flush=True)
print('all generalized block assertions passed',flush=True)
