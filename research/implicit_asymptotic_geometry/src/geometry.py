"""Positive arithmetic DAGs, Newton flow certificates, and sharp rate queries.

A circuit is topologically ordered; leaves have positive rational coefficient and
nonnegative integer exponent vector; binary +/* gates refer to previous nodes.
No expansion is used by the certificate checker. LP discovery is untrusted.
"""
from fractions import Fraction as F
from dataclasses import dataclass
from math import prod


def need(p, msg):
    if not p: raise ValueError(msg)


def dot(a,b): return sum((x*y for x,y in zip(a,b) if x and y), F(0))


def log2_floor(q):
    q=F(q);need(q>0,'positive log input')
    k=q.numerator.bit_length()-q.denominator.bit_length()
    if (q.numerator < (q.denominator<<k) if k>=0 else (q.numerator<<(-k)) < q.denominator):k-=1
    return k


def log2_ceil(q):
    q=F(q);k=log2_floor(q)
    exact=(q.numerator==(q.denominator<<k) if k>=0 else (q.numerator<<(-k))==q.denominator)
    return k if exact else k+1


@dataclass(frozen=True)
class Circuit:
    d: int
    gates: tuple
    root: int
    def __post_init__(self):
        need(type(self.d) is int and self.d>=1,'positive dimension')
        need(type(self.root) is int and 0<=self.root<len(self.gates),'root')
        for i,g in enumerate(self.gates):
            need(type(g) is tuple and len(g)==3,'gate shape')
            op,a,b=g
            if op=='leaf':
                need(isinstance(a,F) and a>0,'positive rational coefficient')
                need(type(b) is tuple and len(b)==self.d and all(type(k) is int and k>=0 for k in b),'exponent vector')
            else:
                need(op in ('+','*') and type(a) is int and type(b) is int and 0<=a<i and 0<=b<i,'topological references')
    def order(self,w):
        need(len(w)==self.d,'direction dimension')
        w=tuple(map(F,w));v=[]
        for op,a,b in self.gates:
            v.append(dot(b,w) if op=='leaf' else min(v[a],v[b]) if op=='+' else v[a]+v[b])
        return v[self.root]
    def leading(self,w,amplitude=None):
        """Exact leading exponent and coefficient for rational weights/amplitudes.
        Coefficients may grow enormously; order() does not compute them.
        """
        need(len(w)==self.d,'direction dimension');w=tuple(map(F,w))
        amplitude=(F(1),)*self.d if amplitude is None else tuple(map(F,amplitude))
        need(len(amplitude)==self.d and all(a>0 for a in amplitude),'positive amplitude')
        v=[]
        for op,a,b in self.gates:
            if op=='leaf':v.append((dot(b,w),a*prod(x**e for x,e in zip(amplitude,b))))
            elif op=='*':v.append((v[a][0]+v[b][0],v[a][1]*v[b][1]))
            else:
                x,y=v[a],v[b];v.append(x if x[0]<y[0] else y if y[0]<x[0] else (x[0],x[1]+y[1]))
        return v[self.root]
    def dyadic_bounds(self):
        """Return L,U: every nonzero coefficient >=2^L, Q(1)<=2^U.
        Exponents retained as integers; never materialize 2^L or 2^U.
        """
        lo=[];hi=[]
        for op,a,b in self.gates:
            if op=='leaf':
                lo.append(log2_floor(a));hi.append(log2_ceil(a))
            elif op=='*':lo.append(lo[a]+lo[b]);hi.append(hi[a]+hi[b])
            else:lo.append(min(lo[a],lo[b]));hi.append(max(hi[a],hi[b])+1)
        return lo[self.root],hi[self.root]


class Builder:
    def __init__(self,d): self.d=d;self.g=[]
    def leaf(self,e,c=1):self.g.append(('leaf',F(c),tuple(e)));return len(self.g)-1
    def constant(self,c=1):return self.leaf((0,)*self.d,c)
    def var(self,i,k=1):
        e=[0]*self.d;e[i]=k;return self.leaf(e)
    def op(self,op,a,b):self.g.append((op,a,b));return len(self.g)-1
    def add(self,a,b):return self.op('+',a,b)
    def mul(self,a,b):return self.op('*',a,b)
    def fold(self,op,ids):
        ids=list(ids);need(ids,'empty fold');v=ids[0]
        for k in ids[1:]:v=self.op(op,v,k)
        return v
    def finish(self,root):return Circuit(self.d,tuple(self.g),root)


def flow_projection(Q,masses,edges):
    """Exact checker for expected gate occurrence counts. Edge slots distinct.
    Returns the exponent barycenter, or raises ValueError. O(s*d) dense arithmetic.
    """
    n=len(Q.gates);m=tuple(map(F,masses));e=tuple(tuple(map(F,p)) for p in edges)
    need(len(m)==len(e)==n and all(x>=0 for x in m),'mass schema')
    incoming=[F(0)]*n;incoming[Q.root]=F(1);v=[F(0)]*Q.d
    for i in range(n-1,-1,-1):
        op,a,b=Q.gates[i];need(m[i]==incoming[i],'conservation')
        if op=='leaf':
            need(not e[i],'leaf has no edge')
            if m[i]:
                for j,k in enumerate(b):
                    if k:v[j]+=m[i]*k
        else:
            need(len(e[i])==2 and all(x>=0 for x in e[i]),'edge mass')
            p,q=e[i]
            need(p+q==m[i] if op=='+' else p==q==m[i],'gate law')
            incoming[a]+=p;incoming[b]+=q
    return tuple(v)


def policy_flow(Q,split):
    """Build a feasible flow from probabilities of selecting the first + child."""
    n=len(Q.gates);m=[F(0)]*n;m[Q.root]=F(1);e=[() for _ in m]
    for i in range(n-1,-1,-1):
        op,a,b=Q.gates[i]
        if op=='leaf':continue
        if op=='+':
            p=F(split.get(i,F(1,2)));need(0<=p<=1,'probability');e[i]=(p*m[i],(1-p)*m[i])
        else:e[i]=(m[i],m[i])
        m[a]+=e[i][0];m[b]+=e[i][1]
    return tuple(m),tuple(e)


def check(Q,alpha,cert):
    """Verify exact optimal rate or strict noncontainment, independent of LP solver.
    'optimal': feasible projection+slack and dual direction w>=1 with equality.
    'outside': positive rational direction with strict negative gap.
    """
    alpha=tuple(map(F,alpha));need(len(alpha)==Q.d and all(x>=0 and x.denominator==1 for x in alpha),'numerator exponent')
    w=tuple(map(F,cert['w']));need(len(w)==Q.d and all(x>=1 for x in w),'dual direction')
    gap=dot(alpha,w)-Q.order(w)
    if cert['kind']=='outside':
        need(gap<0,'not separating');return {'status':'UNBOUNDED','gap':gap}
    need(cert['kind']=='optimal','certificate type')
    v=flow_projection(Q,cert['masses'],cert['edges']);s=tuple(a-b for a,b in zip(alpha,v));need(all(x>=0 for x in s),'negative slack')
    delta=sum(s,F(0));need(gap==delta,'duality gap')
    return {'status':'VANISHES' if delta>0 else 'BOUNDED_NOT_VANISHING','delta':delta,'slack':s,'direction':w}


def check_lower_bound(Q,alpha,masses,edges):
    """A feasible flow alone certifies boundedness and a (possibly suboptimal) rate."""
    alpha=tuple(map(F,alpha));need(len(alpha)==Q.d and all(x>=0 and x.denominator==1 for x in alpha),'numerator exponent')
    v=flow_projection(Q,masses,edges);s=tuple(a-b for a,b in zip(alpha,v));need(all(x>=0 for x in s),'negative slack')
    return sum(s,F(0))


def expansion(Q,limit=100000):
    """Independent small oracle only. Never used by the certificate checker."""
    p=[]
    for op,a,b in Q.gates:
        if op=='leaf':r={b:a}
        elif op=='+':
            r=p[a].copy()
            for e,c in p[b].items():r[e]=r.get(e,0)+c
        else:
            r={}
            for e,c in p[a].items():
                for f,k in p[b].items():
                    h=tuple(x+y for x,y in zip(e,f));r[h]=r.get(h,0)+c*k
                    need(len(r)<=limit,'expansion cap')
        need(len(r)<=limit,'expansion cap');p.append(r)
    return p[Q.root]


def sat_circuits(n,clauses):
    """P=all assignments, Q=union with multiplicities of falsifying subcubes.
    Clause literals are signed 1-based indices; require nonempty n, at least
    one nontautological clause, no empty clause (trivial cases handled separately).
    Extra variable z for bounded-ratio vanishing reduction.
    """
    B=Builder(2*n+1);x=[B.var(2*i) for i in range(n)];y=[B.var(2*i+1) for i in range(n)]
    free=[B.add(a,b) for a,b in zip(x,y)];p=B.fold('*',free);terms=[]
    for clause in clauses:
        need(clause and all(type(k) is int and 1<=abs(k)<=n for k in clause),'literal')
        if any(-k in clause for k in clause):continue
        force={abs(k)-1:(y[abs(k)-1] if k>0 else x[abs(k)-1]) for k in clause}
        terms.append(B.fold('*',[force.get(i,free[i]) for i in range(n)]))
    need(terms,'nonzero falsifying polynomial');q=B.fold('+',terms);zp=B.mul(B.var(2*n),p);den=B.add(q,zp)
    return B.finish(p),B.finish(q),B.finish(zp),B.finish(den)


def paired_shape_bound(P,Q,w=None):
    """Uniform rate for two implicit positive DAGs with identical gate topology.
    All parse occurrences are paired; this is sufficient, not necessary.
    Returns None when a coordinate test fails (not a noncontainment verdict).
    """
    need(P.d==Q.d and P.root==Q.root and len(P.gates)==len(Q.gates),'shape mismatch')
    mins=[];totals=[];upper=[]
    for p,q in zip(P.gates,Q.gates):
        op,a,b=p;oq,c,e=q;need(op==oq,'shape mismatch')
        if op=='leaf':
            z=tuple(x-y for x,y in zip(b,e));mins.append(z);totals.append(sum(z));upper.append(log2_ceil(a/c))
        else:
            need(a==c and b==e,'shape mismatch')
            if op=='+':mins.append(tuple(min(x,y) for x,y in zip(mins[a],mins[b])));totals.append(min(totals[a],totals[b]));upper.append(max(upper[a],upper[b]))
            else:mins.append(tuple(x+y for x,y in zip(mins[a],mins[b])));totals.append(totals[a]+totals[b]);upper.append(upper[a]+upper[b])
    z=mins[P.root]
    if any(a<0 for a in z):return None
    delta=totals[P.root];need(delta>=0,'inconsistent minima');sharp=False
    if w is not None:
        w=tuple(map(F,w));need(len(w)==P.d and min(w)==1,'normalized direction')
        sharp=P.order(w)-Q.order(w)==delta
    return {'rate':delta,'coefficient_log2_upper':upper[P.root],'coordinate_minima':z,'sharp_rate':sharp}
