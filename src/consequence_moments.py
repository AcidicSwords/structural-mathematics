"""Finite positive moment certificates for Boolean violation weights."""
from itertools import combinations
from math import factorial
from fractions import Fraction

def moments(n,clauses,order):
    """Unnormalized integer moments; enumerate only compatible intersections."""
    cs=[]
    for clause in clauses:
        d={};valid=True
        for a in clause:
            if not 1<=abs(a)<=n:raise ValueError('literal')
            b=int(a<0);i=abs(a)-1 # assignment falsifying this literal
            if i in d and d[i]!=b:valid=False;break
            d[i]=b
        if valid:cs.append(d) # tautologies never violate
    f=[1<<n]
    for j in range(1,min(len(cs),order)+1):
        s=0
        for block in combinations(cs,j):
            d={};valid=True
            for c in block:
                if any(i in d and d[i]!=b for i,b in c.items()):valid=False;break
                d.update(c)
            if valid:s+=1<<(n-len(d))
        f.append(s)
    f.extend([0]*(order+1-len(f)))
    stir=[1];out=[]
    for k in range(order+1):
        out.append(sum(a*factorial(j)*f[j] for j,a in enumerate(stir)))
        stir=[0]+[j*(stir[j] if j<len(stir) else 0)+stir[j-1] for j in range(1,len(stir)+1)]
    return out

def rank(A):
    B=[];piv=[]
    for row in A:
        v=list(map(Fraction,row))
        for i,r in zip(piv,B):
            if v[i]:v=[a-v[i]*b for a,b in zip(v,r)]
        if any(v):
            i=next(j for j,a in enumerate(v) if a);a=v[i]
            piv.append(i);B.append([b/a for b in v])
    return len(B)

def classify(mu,d):
    """Exact if positive-support rank has stabilized; otherwise unresolved."""
    if len(mu)<2*d+2:raise ValueError('insufficient moments')
    pos=rank([[mu[i+j+1] for j in range(d+1)] for i in range(d+1)])
    if pos==d+1:return {'status':'UNRESOLVED','positive_rank':pos}
    whole=rank([[mu[i+j] for j in range(d+1)] for i in range(d+1)])
    assert whole in (pos,pos+1)
    return {'status':'SAT' if whole>pos else 'UNSAT','positive_rank':pos}
