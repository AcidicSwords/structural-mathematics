"""Exact finite checks. Exhaustive small independent probes, not general proofs."""
import sys,json,random
from collections import Counter
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from probe_compression import *
C=Counter();R=random.Random(9408)
def ck(x,key):
    if not x:raise AssertionError(key)
    C[key]+=1

def rank(Z,a,b,p):return len(rref([Z[i*b:(i+1)*b] for i in range(a)],p,b)[0])
def transitive(S,a,b,k,p):
    for X in product(range(p),repeat=k*a):
        r=rank(X,k,a,p)
        if r:ck(len(rref([mm(X,A,k,a,b,p) for A in S],p,k*b)[0])==r*b,'exhaustive_residue_probe_images')
def poly(p,d):
    x=Symbol('x')
    for f in product(range(p),repeat=d):
        if Poly(x**d+sum(c*x**i for i,c in enumerate(f)),x,modulus=p).is_irreducible:return list(f)+[1]
    raise AssertionError('finite field existence')
def independent_directions(S,p,a,b,e):
    # Rank one: a primitive residue has a unit pivot and factors iff all
    # entries equal pivot-column times pivot-row divided by pivot.
    q=p**(e+1);out=set()
    for z in product(range(q),repeat=a*b):
        pivot=next((i for i,x in enumerate(z) if x%p),None)
        if pivot is None:continue
        i,j=divmod(pivot,b);c=pow(z[pivot],-1,q)
        if any((z[r*b+s]-z[r*b+j]*z[i*b+s]*c)%q for r in range(a) for s in range(b)):continue
        v=[dot(z,A)%q for A in S];m=min(vp(x,p) for x in v);out.add(normalize([x//p**m for x in v],p))
    return out
def image_residues(S,p,a,b,e):
    q=p**e;probes=[x for x in product(range(q),repeat=a) if any(z%p for z in x)]
    images={x:{tuple(sum(c*y[j] for c,y in zip(cs,[mm(x,A,1,a,b,q) for A in S]))%q for j in range(b)) for cs in product(range(q),repeat=len(S))} for x in probes}
    return {A for A in product(range(q),repeat=a*b) if all(mm(x,A,1,a,b,q) in images[x] for x in probes)}
def main():
    certs=[]
    for p,a,b,k in [(2,2,2,1),(2,2,2,2),(2,2,3,1),(2,3,2,1),(2,3,3,2),(3,2,2,1),(3,2,3,2),(2,4,4,2)]:
        f=poly(p,max(a,b));S=optimal_full(p,a,b,k,f);ck(len(S)==k*max(a,b),'optimal_generator_counts');transitive(S,a,b,k,p)
        certs.append({'kind':'full','p':p,'a':a,'b':b,'k':k,'f':f,'basis':S})
    I=full_basis(4);cases=[[I[0]]+[tuple(2*x for x in s) for s in I[1:]]]
    for seeds in [[(1,0,0,1),(0,1,1,1)]]+[[tuple(R.randrange(2) for _ in range(4)) for _ in range(R.randrange(1,5))] for _ in range(12)]:
        H=hermite_normal_form(Matrix(seeds+[tuple(2*x for x in y) for y in I]).T).T;cases.append([tuple(map(int,row)) for row in H.tolist()])
    for S in cases:
        D=direction_chart(S,2,2,2,1,1);ck(set(D)==independent_directions(S,2,2,2,1),'independent_dual_charts')
        for d,w in D.items():
            z=w['test'];c=[dot(z,s) for s in S];m=min(vp(x,2) for x in c);ck(z[0]*z[3]==z[1]*z[2] and normalize([x//2**m for x in c],2)==d,'actual_rank_one_witness')
        U,count=smallest(D,2,4);ck(avoids(U,D,2),'inside_optimal_acceptance')
        for t in range(len(U)):ck(not any(avoids(v,D,2) for v in product(list(product(range(2),repeat=4)),repeat=t)),'independent_lower_bound')
        G=hull_basis(S,2,2,2,1,1);residues={tuple(sum(c*x[j] for c,x in zip(cs,G))%2 for j in range(4)) for cs in product(range(2),repeat=4)}
        ck(residues==image_residues(S,2,2,2,1),'independent_hull_images');E=direction_chart(G,2,2,2,1,1);V,_=smallest(E,2,4);ck(len(V)<=len(U),'global_no_worse')
        certs.append({'kind':'anisotropic','p':2,'a':2,'b':2,'k':1,'e':1,'source':S,'directions':list(D),'inside':U,'hull':G,'global':V})
    S=cases[0];N=[S[0]]+[tuple(2*x for x in s) for s in S[1:]]
    ck([tuple(x%2 for x in s) for s in S]==[tuple(x%2 for x in s) for s in N] and vp(S[1][1],2)!=vp(N[1][1],2),'ambient_mod_p_breaker')
    for e,cap in [(0,100000),(1,1)]:
        try:direction_chart(S,2,2,2,1,e,cap);raise AssertionError('invalid accepted')
        except ValueError:C['invalid_sandwich_or_budget_refused']+=1
    for d in (2,3,4):
        F=Field(2,poly(2,d));J=tuple(x for u in F.basis for x in F.mul(F.basis[1],u));G=tuple(x for u in F.basis for x in F.power(u,2));I=tuple(int(i==j) for i in range(d) for j in range(d))
        for k in (1,2,d):
            V=[];gj=I
            for j in range(k):
                A=gj
                for i in range(d):V.append(A);A=mm(A,J,d,d,d)
                gj=mm(gj,G,d,d,d)
            if d*k<=8:transitive(V,d,d,k,2)
            else:ck(len(rref(V,2,d*d)[0])==d*d,'full_actual_span')
            ck(len(V)==k*d,'direct_context_chart')
    for p in (2,3,5):
        d=2;N=optimal_full(p,d,d,1,poly(p,d));V=full_basis(4)
        for _ in range(20):
            T=[tuple(Fraction(R.randrange(-3,4),p**R.randrange(3)) for _ in range(4)) for _ in range(3)];scale=Fraction(p)**R.randrange(-2,3)
            E=[tuple(scale*x for x in A) for A in V];H=[tuple(scale*x for x in A) for A in N]
            def vals(L):return [mm(mm(a,b,2,2,2),c,2,2,2) for a,b,c in product(*L)]
            A=vals([[T[0]]+E,[T[1]],[T[2]]+E]);B=vals([[T[0]]+H,[T[1]],[T[2]]+H])
            for i in range(4):ck(min(vp(x[i],p) for x in A)==min(vp(x[i],p) for x in B),'fixed_word_entry_minima')
            for _ in range(3):
                Z=mm(tuple(R.randrange(-2,3) for _ in range(2)),tuple(R.randrange(-2,3) for _ in range(2)),2,1,2);ck(min(vp(dot(Z,x),p) for x in A)==min(vp(dot(Z,x),p) for x in B),'contextual_rank_one_minima')
            B=vals([[T[0]]+[tuple(x+y for x,y in zip(T[0],h)) for h in H],[T[1]],[T[2]]+[tuple(x+y for x,y in zip(T[2],h)) for h in H]])
            ck(minval(A,p)==minval(B,p),'actual_affine_variant_attainment')
    for p,a,b in [(2,3,4),(3,2,3),(5,2,2),(7,2,2)]:
        H=[tuple(int(i+j==s) for i in range(a) for j in range(b)) for s in range(a+b-1)]
        for u in product(range(p),repeat=a):
            if not any(u):continue
            for v in product(range(p),repeat=b):
                if any(v):ck(any(dot(mm(u,v,a,1,b),h)%p for h in H),'all_prime_hankel_instances')
    out={'status':'PASS','counts':dict(C),'certificates':len(certs),'scope':'exact finite instances; universal proofs written, no Lean kernel proof'}
    (ROOT/'evidence/compression_results.json').write_text(json.dumps(out,indent=2)+'\n');(ROOT/'evidence/compression_certificates.json').write_text(json.dumps(certs,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
