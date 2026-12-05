"""JP.10-14: pure-input rigidity, clause activation, and graph-cut bounds.
Finite signatures are exhaustive small-instance references, not fast PIT.
Graph and read-twice routines use the actual source; no count tensor is built.
"""
from itertools import product
from math import gcd, prod
from collections import deque


def unit_orbit(coefficients, modulus):
    a=tuple(x%modulus for x in coefficients)
    return min(tuple(u*x%modulus for x in a) for u in range(modulus) if gcd(u,modulus)==1)


def zero_signatures(modulus, dimensions):
    """All pure-input zero signatures, packed into integers; small domains only."""
    if modulus<2 or not dimensions or any(d<1 for d in dimensions):raise ValueError('carrier')
    dims=tuple(dimensions);m=modulus
    if len(dims)==1:
        X=list(product(range(m),repeat=dims[0]))
        return {a:sum((sum(u*v for u,v in zip(a,x))%m==0)<<i for i,x in enumerate(X)) for a in X}
    tail=zero_signatures(m,dims[1:]);d=dims[0];s=prod(dims[1:]);width=m**sum(dims[1:])
    X=list(product(range(m),repeat=d));out={}
    for a in product(range(m),repeat=d*s):
        sig=0
        for j,x in enumerate(X):
            t=tuple(sum(x[i]*a[i*s+l] for i in range(d))%m for l in range(s))
            sig|=tail[t]<<(j*width)
        out[a]=sig
    return out


def activation_coefficient(n,clauses,selected):
    """Coefficient of product of selected strengths in sum_x prod_c(1+t_c u_c(x))."""
    fixed={}
    for j in selected:
        for literal in clauses[j]:
            if not 1<=abs(literal)<=n:raise ValueError('literal')
            i=abs(literal)-1;b=int(literal<0)
            if i in fixed and fixed[i]!=b:return 0
            fixed[i]=b
    return 1<<(n-len(fixed))


def graph_data(n,edges):
    edges=tuple(tuple(e) for e in edges);inc=[[] for _ in range(n)]
    for i,(a,b) in enumerate(edges):
        if not (0<=a<n and 0<=b<n and a!=b):raise ValueError('loop or endpoint')
        inc[a].append((b,i));inc[b].append((a,i))
    return edges,inc


def orientation_cover(n,edges):
    """Orient each edge toward a vertex so every vertex has a head.
    Return actual heads or an entire tree/isolated component obstruction.
    Parallel edges are allowed. A cycle plus outward tree edges suffices.
    """
    edges,inc=graph_data(n,edges);seen=set();head=[None]*len(edges)
    for root in range(n):
        if root in seen:continue
        seen.add(root);vertices=[root];tree=set();component=set();Q=deque([root])
        while Q:
            v=Q.popleft()
            for w,i in inc[v]:
                component.add(i)
                if w not in seen:seen.add(w);vertices.append(w);tree.add(i);Q.append(w)
        extra=component-tree
        if not extra:return {'status':'UNSAT','component':tuple(sorted(vertices)),'edges':tuple(sorted(component))}
        i=min(extra);r=edges[i][0];head[i]=r
        reached={r};Q=deque([r])
        while Q:
            v=Q.popleft()
            for w,j in inc[v]:
                if j in tree and w not in reached:head[j]=w;reached.add(w);Q.append(w)
        assert len(reached)==len(vertices)
        for j in extra-{i}:head[j]=edges[j][0]
    assert set(head)==set(range(n)) and all(v in e for v,e in zip(head,edges))
    return {'status':'SAT','heads':tuple(head)}


def read_twice_sat(n,clauses):
    """Exact source-specific zero decision; cap out if a variable occurs >2 times.
    Normalize tautologies/duplicates, propagate pure variables, then orient.
    This reference uses repeated scans; the graph orientation is linear time.
    """
    raw=[tuple(c) for c in clauses];C=[];x=[0]*n
    for c in raw:
        if any(not 1<=abs(a)<=n for a in c):raise ValueError('literal')
        S=set(c)
        if not any(-a in S for a in S):C.append(S)
    if any(not c for c in C):return {'status':'UNSAT','reason':'empty clause'}
    while C:
        occ={}
        for i,c in enumerate(C):
            for a in c:occ.setdefault(abs(a),[]).append((i,a>0))
        pure={v:int(L[0][1]) for v,L in occ.items() if all(b==L[0][1] for _,b in L)}
        if pure:
            for v,b in pure.items():x[v-1]=b
            C=[c for c in C if not any(abs(a) in pure for a in c)]
            continue
        if any(len(L)!=2 for L in occ.values()):return {'status':'UNRESOLVED'}
        variables=list(occ);edges=[tuple(i for i,_ in occ[v]) for v in variables]
        result=orientation_cover(len(C),edges)
        if result['status']=='UNSAT':return result
        for v,h in zip(variables,result['heads']):x[v-1]=int(next(b for i,b in occ[v] if i==h))
        break
    assert all(any(x[abs(a)-1]==int(a>0) for a in c) for c in raw)
    return {'status':'SAT','witness':tuple(x)}


def opposite_edge_cnf(n,edges):
    edges,inc=graph_data(n,edges)
    return [tuple(i+1 if edges[i][0]==v else -i-1 for _,i in L) for v,L in enumerate(inc)]


def cut_profile(n,edges,side):
    edges,_=graph_data(n,edges);S=set(side)
    if not S<=set(range(n)):raise ValueError('cut')
    a=sum(u in S and v in S for u,v in edges);b=sum((u in S)!=(v in S) for u,v in edges);c=len(edges)-a-b
    return {'left_internal':a,'boundary':b,'right_internal':c,'rank':1<<b,
            'rectangle_cap':1<<(a+c),'norm_squared':1<<len(edges)}


def split_occurrences(n,tables):
    """Clone each occurrence and use a chain of binary equality factors.
    Every clone has at most three occurrences; each original assignment has
    exactly one extension. Include a unary free factor for unused inputs.
    """
    T=[];clones=[[] for _ in range(n)];origin=[]
    for ids,S in tables:
        ids=tuple(ids);S=frozenset(S)
        if len(set(ids))!=len(ids) or any(not 0<=j<n for j in ids) or any(not 0<=a<1<<len(ids) for a in S):raise ValueError('table')
        new=[]
        for v in ids:
            i=len(origin);origin.append(v);clones[v].append(i);new.append(i)
        T.append((tuple(new),S))
    for v,L in enumerate(clones):
        if not L:
            i=len(origin);origin.append(v);L.append(i);T.append(((i,),frozenset((0,1))))
        for i,j in zip(L,L[1:]):T.append(((i,j),frozenset((0,3))))
    return tuple(origin),T


def conflict_graph(tables):
    """One vertex per allowed local pattern. Max-size (one-per-table)
    independent sets correspond bijectively to consistent local assignments.
    Each returned label is (table index, local mask); edges are incompatible.
    """
    labels=[];patterns=[];groups=[];byvar={}
    for j,(ids,S) in enumerate(tables):
        G=[]
        for s in sorted(S):
            i=len(labels);labels.append((j,s));patterns.append({v:(s>>k)&1 for k,v in enumerate(ids)});G.append(i)
            for v in ids:byvar.setdefault(v,[]).append(i)
        groups.append(tuple(G))
    E=set()
    for G in groups:
        E.update((i,j) for k,i in enumerate(G) for j in G[k+1:])
    for v,L in byvar.items():
        for k,i in enumerate(L):
            for j in L[k+1:]:
                if patterns[i][v]!=patterns[j][v]:E.add((i,j))
    return labels,tuple(sorted(E)),groups


def project_edge_interior(n,edges,boundary):
    """Eliminate opposite-signed private edge bits, retaining exterior clauses.
    boundary[v] is a collection of exterior literals (nonzero signed integers).
    Returns one disjunction per tree component, dropping cyclic components.
    The raw component list also suffices to reconstruct a private witness.
    """
    E,inc=graph_data(n,edges);boundary=[tuple(B) for B in boundary]
    if len(boundary)!=n or any(not a for B in boundary for a in B):raise ValueError('boundary clauses')
    seen=set();components=[];clauses=[]
    for r in range(n):
        if r in seen:continue
        Q=deque([r]);seen.add(r);V=[];F=set()
        while Q:
            v=Q.popleft();V.append(v)
            for u,i in inc[v]:
                F.add(i)
                if u not in seen:seen.add(u);Q.append(u)
        tree=len(F)==len(V)-1
        components.append((tuple(V),tuple(sorted(F)),tree))
        if tree:
            C=tuple(sorted(set(a for v in V for a in boundary[v])))
            if not any(-a in C for a in C):clauses.append(C)
    return clauses,components


def lift_edge_interior(n,edges,boundary,exterior):
    """Given a satisfying projected exterior assignment, lift to edge heads.
    Raises ValueError when the exterior assignment fails the projection.
    """
    E,inc=graph_data(n,edges);boundary=[tuple(B) for B in boundary]
    _,components=project_edge_interior(n,E,boundary)
    def yes(a):
        if not 1<=abs(a)<=len(exterior):raise ValueError('exterior index')
        return exterior[abs(a)-1]==int(a>0)
    covered=[any(yes(a) for a in B) for B in boundary];head=[None]*len(E)
    for V,F,tree in components:
        if tree:
            roots=[v for v in V if covered[v]]
            if not roots:raise ValueError('exterior fails a tree component')
            r=roots[0];seen={r};Q=deque([r])
            while Q:
                v=Q.popleft()
                for u,i in inc[v]:
                    if u not in seen:seen.add(u);head[i]=u;Q.append(u)
        else:
            ids={v:i for i,v in enumerate(V)}
            out=orientation_cover(len(V),[(ids[E[i][0]],ids[E[i][1]]) for i in F])
            assert out['status']=='SAT'
            for i,h in zip(F,out['heads']):head[i]=V[h]
    assert all(h in e for h,e in zip(head,E))
    assert all(covered[v] or v in head for v in range(n))
    return tuple(head)


def condense_cnf(n,clauses):
    """Discover and eliminate pure and opposite read-twice variables.
    Every step preserves exact existential projection on remaining variables.
    Steps store only source-bound graph/assignment data for reverse lifting.
    """
    C=[]
    for c in clauses:
        S=set(c)
        if any(not 1<=abs(a)<=n for a in S):raise ValueError('literal')
        if not any(-a in S for a in S):C.append(tuple(sorted(S)))
    trace=[];removed=set();before=sum(map(len,C))
    while C and all(C):
        occ={}
        for j,c in enumerate(C):
            for a in c:occ.setdefault(abs(a),[]).append((j,a>0))
        pure={v:int(L[0][1]) for v,L in occ.items() if all(b==L[0][1] for _,b in L)}
        if pure:
            trace.append(('pure',tuple(sorted(pure.items()))));removed.update(pure)
            C=[c for c in C if not any(abs(a) in pure for a in c)]
        else:
            private={v:L for v,L in occ.items() if len(L)==2}
            if not private:break
            variables=list(private);E=[tuple(j for j,_ in private[v]) for v in variables]
            first=[int(private[v][0][1]) for v in variables]
            B=[tuple(a for a in c if abs(a) not in private) for c in C]
            trace.append(('edge',len(C),tuple(E),tuple(B),tuple(variables),tuple(first)))
            removed.update(variables);C,_=project_edge_interior(len(C),E,B)
        after=sum(map(len,C));assert after<=before;before=after
    return {'clauses':C,'removed':tuple(sorted(removed)),'trace':trace}


def lift_condensed(n,result,assignment):
    """Lift any full-length assignment satisfying the reduced clauses.
    Coordinates of eliminated variables may initially have arbitrary values.
    """
    x=list(assignment)
    if len(x)!=n or any(b not in (0,1) for b in x):raise ValueError('assignment')
    if not all(any(x[abs(a)-1]==int(a>0) for a in c) for c in result['clauses']):raise ValueError('reduced assignment is not satisfying')
    for step in reversed(result['trace']):
        if step[0]=='pure':
            for v,b in step[1]:x[v-1]=b
        else:
            _,k,E,B,variables,first=step
            heads=lift_edge_interior(k,E,B,x)
            for v,e,b,h in zip(variables,E,first,heads):x[v-1]=b if h==e[0] else 1-b
    return tuple(x)
