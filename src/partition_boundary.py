"""Exact partition-lattice boundary algebra and contextual connectivity code.

No third-party dependencies. The graph response counts internal components with a
factor q and retains a partition of all public terminals. For fixed terminals,
join convolution is diagonalized by the zeta transform. The all-connected
receiver has an integer-unimodular diagonalization with factorial weights.
"""
from __future__ import annotations
from collections import Counter
from functools import lru_cache
from math import factorial, gcd, comb


def canonical(blocks):
    d = {}; out = []
    for b in blocks:
        if b not in d:
            d[b] = len(d)
        out.append(d[b])
    return tuple(out)


@lru_cache(None)
def partitions(t: int):
    if t < 1: raise ValueError('t must be positive')
    acc = [(0,)]
    for i in range(1, t):
        acc = [p + (a,) for p in acc for a in range(max(p) + 2)]
    return tuple(sorted(acc, key=lambda p: (-num_blocks(p), p)))


def num_blocks(p): return len(set(p))


def refines(p, q):
    """p <= q in the refinement order."""
    d = {}
    for i in range(len(p)):
        if p[i] in d and d[p[i]] != q[i]: return False
        d[p[i]] = q[i]
    return True


def join(p, q):
    n = len(p)
    parent = list(range(n))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for i in range(n):
        for j in range(i):
            if p[i] == p[j] or q[i] == q[j]:
                parent[find(i)] = find(j)
    return canonical(tuple(find(i) for i in range(n)))


@lru_cache(None)
def geometry(t):
    pts = partitions(t)
    idx = {p:i for i,p in enumerate(pts)}
    z = [[int(refines(p,q)) for q in pts] for p in pts]
    joins = [[idx[join(p,q)] for q in pts] for p in pts]
    return pts, idx, z, joins


def all_connected(t): return (0,) * t


def bottom(t): return tuple(range(t))


def mobius_to_top(p):
    b = num_blocks(p)
    return (-1 if (b-1)%2 else 1) * factorial(b-1)


def zeta(f, t, mod=None):
    pts, idx, z, joins = geometry(t)
    assert len(f)==len(pts)
    return [sum(f[j] for j in range(len(pts)) if z[j][i]) % mod if mod else
            sum(f[j] for j in range(len(pts)) if z[j][i])
            for i in range(len(pts))]


def unzeta(g, t, mod=None):
    pts, idx, z, joins = geometry(t)
    if len(g)!=len(pts): raise ValueError
    f=[]
    for i,p in enumerate(pts):
        a=g[i]-sum(f[j] for j in range(i) if z[j][i])
        f.append(a%mod if mod else a)
    return f


def join_conv_direct(f,g,t,mod=None):
    pts, idx, z, joins=geometry(t)
    out=[0]*len(pts)
    for i,x in enumerate(f):
        if x==0: continue
        for j,y in enumerate(g):
            if y==0: continue
            out[joins[i][j]] += x*y
    return [v%mod for v in out] if mod else out


def join_conv_zeta(f,g,t,mod=None):
    a=zeta(f,t,mod); b=zeta(g,t,mod)
    h=[x*y for x,y in zip(a,b)]
    if mod: h=[x%mod for x in h]
    return unzeta(h,t,mod)


def connectivity_matrix(t):
    pts,idx,z,joins=geometry(t)
    top=idx[all_connected(t)]
    return [[int(joins[i][j]==top) for j in range(len(pts))] for i in range(len(pts))]


def factor_matrix(t):
    pts,idx,Z,joins=geometry(t); n=len(pts)
    d=[mobius_to_top(p) for p in pts]
    return [[sum(Z[i][k]*d[k]*Z[j][k] for k in range(n)) for j in range(n)] for i in range(n)]


def observable_profile(f,t,mod):
    M=connectivity_matrix(t)
    return [sum(a*x for a,x in zip(row,f))%mod for row in M]


def typed_code(f,t,mod):
    pts,idx,z,joins=geometry(t)
    w=[sum(f[i] for i,p in enumerate(pts) if z[i][j]) for j in range(len(pts))] # Z^T f
    out=[]
    for a,p in zip(w,pts):
        divisor=mod//gcd(mod,mobius_to_top(p))
        out.append(a%divisor)
    return tuple(out)


def code_periods(t,mod):
    return tuple(mod//gcd(mod,mobius_to_top(p)) for p in partitions(t))


def profile_from_code(code,t,mod):
    pts,idx,z,joins=geometry(t)
    assert len(code)==len(pts)
    d=[(mobius_to_top(p)*w)%mod for p,w in zip(pts,code)]
    return [sum(z[i][k]*d[k] for k in range(len(pts)))%mod for i in range(len(pts))]


def code_size(t,mod):
    from math import prod
    return prod(code_periods(t,mod))


def stirling_second(t):
    arr=[0]*(t+1); arr[0]=1
    for n in range(1,t+1):
        a=[0]*(t+1)
        for k in range(1,n+1): a[k] = k*arr[k]+arr[k-1]
        arr=a
    return arr


def cut_matrix(t):
    pts=partitions(t)
    cuts=[(0,)+tuple((mask>>j)&1 for j in range(t-1)) for mask in range(1<<(t-1))]
    return [[int(refines(p, canonical(c))) for c in cuts] for p in pts]


def graph_response(t, n_vertices, edges, q=1, mod=None):
    """All vertices 0..t-1 are public. Other vertices are private.
    edges=(u,v,weight) are optional; graph families may have parallel edges."""
    pts,idx,z,joins=geometry(t)
    out=[0]*len(pts)
    for mask in range(1<<len(edges)):
        parent=list(range(n_vertices))
        def find(a):
            while a!=parent[a]:
                parent[a]=parent[parent[a]]; a=parent[a]
            return a
        w=1
        for i,(a,b,val) in enumerate(edges):
            if (mask>>i)&1:
                parent[find(a)]=find(b)
                w*=val
        roots=[find(i) for i in range(n_vertices)]
        p=canonical(roots[:t])
        internal_roots=set(roots)-set(roots[:t])
        out[idx[p]]+=w*q**len(internal_roots)
    return [x%mod for x in out] if mod else out


def parallel_edge_vector(t,a,b,weight=1):
    p=list(range(t));p[b]=p[a]
    pts,idx,z,joins=geometry(t)
    f=[0]*len(pts)
    f[idx[bottom(t)]]=1
    f[idx[canonical(p)]]+=weight
    return f


def complete_parallel_zeta(t,copies,mod):
    """Zeta response for complete graph on t public vertices with L optional
    parallel edges per pair, each optional edge weight 1."""
    out=[]
    for p in partitions(t):
        within=sum(comb(n,2) for n in Counter(p).values())
        out.append(pow(2,copies*within,mod))
    return out


def connected_count_mod_via_partition(t,copies,mod):
    f=unzeta(complete_parallel_zeta(t,copies,mod),t,mod)
    return f[geometry(t)[1][all_connected(t)]]


def connected_count_exact_independent(t,copies):
    """Independent exact recurrence by the size of component containing vertex 0."""
    c=[0]*(t+1)
    for n in range(1,t+1):
        v=1<<(copies*comb(n,2))
        for j in range(1,n):
            v-=comb(n-1,j-1)*c[j]*(1<<(copies*comb(n-j,2)))
        c[n]=v
    return c[t]


def possible_with_all_connected(f,t,mod,context):
    pts,idx,z,joins=geometry(t); target=idx[all_connected(t)]
    return sum(f[i] for i in range(len(pts)) if joins[i][idx[context]]==target)%mod

if __name__=='__main__':
    for t in range(2,8):
        print(t,len(partitions(t)),code_size(t,2),code_size(t,16),connected_count_mod_via_partition(t,12,16))


def graph_zeta_from_edges(t, edges, mod):
    """Source compiler: all t vertices are public, optional weighted edges.
    Exact O(B_t |E|) integer-ring arithmetic; edge tuples (u,v,weight).
    Closed internal components require a separate forget operator.
    """
    if mod<2: raise ValueError('modulus must be >= 2')
    result=[]
    for sigma in partitions(t):
        product=1
        for u,v,w in edges:
            if not 0 <= u < t or not 0 <= v < t: raise ValueError('out of boundary')
            if sigma[u]==sigma[v]:
                product=product*(1+w)%mod
        result.append(product)
    return tuple(result)


def connected_from_zeta(t, zeta_values, mod):
    """Exact all-terminal connection response from any zeta data."""
    return sum(mobius_to_top(p)*a for p,a in zip(partitions(t),zeta_values)) % mod


def fast_parity_certificate(n, edges):
    """An O(n+|E|) solver for parity of connected spanning subgraphs.
    Returns (0 or 1, certificate):
      connected bipartite => (1, colouring),
      disconnected => (0, separating vertex set),
      connected not bipartite => (0, odd cycle).
    Parallel edges and self-loops allowed; n >= 1.
    """
    if n<1: raise ValueError('empty graph excluded')
    adj=[[] for _ in range(n)]
    for a,b in edges:
        if not (0<=a<n and 0<=b<n): raise ValueError('invalid edge')
        adj[a].append(b)
        if a!=b:adj[b].append(a)
    colour=[-1]*n; parent=[-1]*n;depth=[0]*n
    all_components=[]
    odd_cycle=None
    for root in range(n):
        if colour[root]!=-1:continue
        component=[];queue=[root];colour[root]=0
        for a in queue:
            component.append(a)
            for b in adj[a]:
                if colour[b]==-1:
                    colour[b]=1-colour[a]
                    parent[b]=a
                    depth[b]=depth[a]+1
                    queue.append(b)
                elif colour[b]==colour[a] and odd_cycle is None:
                    # Paths from a and b to their lowest common ancestor.
                    x,y=a,b; left=[x];right=[y]
                    while depth[x]>depth[y]: x=parent[x];left.append(x)
                    while depth[y]>depth[x]: y=parent[y];right.append(y)
                    while x!=y:
                        x=parent[x];y=parent[y];left.append(x);right.append(y)
                    odd_cycle=left+list(reversed(right[:-1]))+[a]
        all_components.append(component)
    if len(all_components)>1:
        return 0,{'type':'disconnected', 'separated_set':all_components[0]}
    if odd_cycle is not None:
        assert (len(odd_cycle)-1)%2==1
        return 0,{'type':'odd_cycle','vertices':odd_cycle}
    return 1,{'type':'proper_2_colouring','colours':colour}


def forget_terminal(f,t,u,q,mod=None):
    """Re-type one public terminal as private, with exact closed-component factor q.
    The remaining terminal labels preserve their original order.
    """
    if t<=1 or not 0<=u<t: raise ValueError('requires at least two terminals')
    pts,idx,z,joins=geometry(t)
    pts2,idx2,_,_=geometry(t-1)
    out=[0]*len(pts2)
    for i,pi in enumerate(pts):
        if f[i]==0:continue
        reduced=canonical([pi[j] for j in range(t) if j!=u])
        factor=q if sum(pi[j]==pi[u] for j in range(t))==1 else 1
        out[idx2[reduced]]+=f[i]*factor
    return [v%mod for v in out] if mod else out