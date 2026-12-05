"""Ternary tension targets, exact graded subgroup coefficients and lifts.
No universal polynomial dictionary bound; modular zero alone is unresolved.
"""
from itertools import product


def add(a,b,s=1):return tuple((x+s*y)%3 for x,y in zip(a,b))
def zero(r):return (0,)*r


def reduce(v,B):
    for b in B:
        i=next(j for j,x in enumerate(b) if x)
        if v[i]:v=add(v,b,-v[i])
    return v


def extend(B,v):
    v=reduce(v,B)
    if not any(v):return B
    i=next(j for j,x in enumerate(v) if x)
    v=tuple(x*v[i]%3 for x in v)
    return tuple(sorted([add(b,v,-b[i]) for b in B]+[v],key=lambda b:next(j for j,x in enumerate(b) if x)))


def span(V):
    B=()
    for v in V:B=extend(B,tuple(v))
    return B


def coefficient(cols,target,precision=None,cap=None):
    """Count sum_e s_e c_e=target, s_e in {1,-1}, exactly or mod 3^e.
    Keys are canonical subspaces. A zero column still contributes two choices.
    """
    target=tuple(target);r=len(target);C=tuple(tuple(v) for v in cols)
    if any(len(v)!=r or any(x not in (0,1,2) for x in v) for v in C) or any(x not in (0,1,2) for x in target):raise ValueError('ternary carrier')
    if precision is not None and (type(precision) is not int or precision<1):raise ValueError('precision')
    mod=None if precision is None else 3**precision
    if cap is not None and cap<1:raise RuntimeError('dictionary cap')
    suffix=[()]*(len(C)+1)
    for j in range(len(C)-1,-1,-1):suffix[j]=extend(suffix[j+1],C[j])
    if any(reduce(target,suffix[0])):return 0,0
    D={():1};peak=1
    for j,c in enumerate(C):
        N={}
        def put(B,x):
            if not x:return
            x+=N.get(B,0)
            if mod is not None:x%=mod
            if x:N[B]=x
            else:N.pop(B,None)
        for B,a in D.items():
            Q=extend(B,c);put(B,-a);put(Q,a*(3 if Q==B else 1))
        D={B:a for B,a in N.items() if not any(reduce(target,span(B+suffix[j+1])))}
        peak=max(peak,len(D))
        if cap is not None and len(D)>cap:raise RuntimeError('dictionary cap')
    v=sum(a for B,a in D.items() if not any(reduce(target,B)))
    return v if mod is None else v%mod,peak


def lift_nonzero(cols,target,precision=None,cap=None):
    C=tuple(map(tuple,cols));t=tuple(target);v,_=coefficient(C,t,precision,cap)
    if not v:return None
    x=[]
    for i,c in enumerate(C):
        q=add(t,c,-1);a,_=coefficient(C[i+1:],q,precision,cap)
        if a:x.append(1);t=q
        else:x.append(2);t=add(t,c,1)
    assert not any(t)
    return tuple(x)


def saturation(cols,target):
    """Acquire actual disjoint pairs saturating new quotient lines.
    Returns a decision-only chart; no assertion of preserving multiplicity.
    """
    C=tuple(map(tuple,cols));t=tuple(target);r=len(t)
    if any(len(v)!=r or any(x not in (0,1,2) for x in v) for v in C) or any(x not in (0,1,2) for x in t):raise ValueError('ternary carrier')
    left=list(range(len(C)));B=();pairs=[];zeros=[]
    while True:
        lines={};pair=None;keep=[]
        for i in left:
            q=reduce(C[i],B)
            if not any(q):zeros.append(i);continue
            keep.append(i);p=next(x for x in q if x);key=tuple(x*p%3 for x in q)
            if pair is None and key in lines:pair=(lines[key],i)
            lines.setdefault(key,i)
        left=keep
        if pair is None:break
        i,j=pair;pairs.append((i,j,B));B=extend(B,C[i]);left=[k for k in left if k not in pair]
    return dict(columns=C,target=t,basis=B,pairs=tuple(pairs),zeros=tuple(zeros),left=tuple(left),
                projected=tuple(reduce(C[i],B) for i in left),projected_target=reduce(t,B))


def lift_saturation(S,choices):
    C=S['columns'];t=S['target'];x=[None]*len(C)
    if len(choices)!=len(S['left']) or any(a not in (1,2) for a in choices):raise ValueError('residual witness')
    for i,a in zip(S['left'],choices):x[i]=a;t=add(t,C[i],-a)
    for i in S['zeros']:x[i]=1;t=add(t,C[i],-1)
    if any(reduce(t,S['basis'])):raise ValueError('incorrect residual target')
    for i,j,B in reversed(S['pairs']):
        for a,b in product((1,2),repeat=2):
            q=add(add(t,C[i],-a),C[j],-b)
            if not any(reduce(q,B)):x[i]=a;x[j]=b;t=q;break
        else:raise AssertionError('missing line lift')
    assert not any(t) and None not in x
    return tuple(x)


def cycle_columns(a):
    """Fundamental cycle equations for an oriented simple graph (u<v).
    Returns edge list, actual forest, and the column in F3 per edge.
    """
    n=len(a);E=tuple((u,v) for v in range(n) for u in range(v) if a[u]>>v&1)
    par=list(range(n));T=[];other=[];adj=[[] for _ in range(n)]
    def root(i):
        while par[i]!=i:par[i]=par[par[i]];i=par[i]
        return i
    for j,(u,v) in enumerate(E):
        if root(u)==root(v):other.append(j)
        else:
            par[root(u)]=root(v);T.append(j);adj[u].append((v,j,1));adj[v].append((u,j,2))
    cols=[[0]*len(other) for _ in E]
    for k,j in enumerate(other):
        u,v=E[j];cols[j][k]=1;P={v:None};Q=[v]
        for w in Q:
            if w==u:break
            for z,i,s in adj[w]:
                if z not in P:P[z]=(w,i,s);Q.append(z)
        w=u
        while w!=v:
            w,i,s=P[w];cols[i][k]=s
    return E,tuple(T),tuple(map(tuple,cols)),len(other)


def integrate(n,E,T,signs):
    """Root-pin each tree component and lift an actual tension assignment."""
    A=[[] for _ in range(n)]
    for j in T:
        u,v=E[j];s=signs[j];A[u].append((v,s));A[v].append((u,-s))
    c=[None]*n
    for i in range(n):
        if c[i] is not None:continue
        c[i]=0;Q=[i]
        for u in Q:
            for v,s in A[u]:
                if c[v] is None:c[v]=(c[u]+s)%3;Q.append(v)
    if any((c[v]-c[u])%3!=s or s not in (1,2) for (u,v),s in zip(E,signs)):
        raise ValueError('not an actual nonzero tension')
    return tuple(c)


def modular_cnf_graph(n,clauses,duplicate=True):
    """Unweighted graph with F,T,B palette triangle, vertex IDs 0,1,2.
    With all three palette colours fixed, #extensions is #CNF mod 3 when
    duplicate=True. Empty clauses attach a K4 to the palette. Width <=3.
    """
    if type(n) is not int or n<0:raise ValueError('variable count')
    C=tuple(tuple(c) for c in clauses)
    if any(len(c)>3 or any(type(a) is not int or not 1<=abs(a)<=n for a in c) for c in C):raise ValueError('clause carrier')
    E={(0,1),(0,2),(1,2)};N=3;bits=[]
    def node():
        nonlocal N
        v=N;N+=1;return v
    def edge(a,b):E.add(tuple(sorted((a,b))))
    def boolean():
        a,b=node(),node();edge(a,b);edge(a,2);edge(b,2);return a,b
    for _ in range(n):bits.append(boolean())
    def lit(a):return bits[abs(a)-1][int(a<0)]
    def nae(a,b,c):
        V=[node() for _ in range(3)]
        for i in range(3):
            edge(V[i],V[(i+1)%3]);edge(V[i],(a,b,c)[i])
    for c in C:
        if not c:
            v=node()
            for j in range(3):edge(v,j)
            continue
        a,b,c1=[lit(x) for x in c+(c[-1],)*(3-len(c))]
        for _ in range(2 if duplicate else 1):
            s,ns=boolean();nae(a,b,s);nae(ns,c1,0)
    return N,tuple(sorted(E)),tuple(bits)
