"""Exact symbolic gain-colouring boundary of subcubic interiors.

A gain g(u,v) forbids colour[v] = colour[u] + g(u,v), over F3.
Every gain may be an independent affine input. The output is a conjunction
of one affine clause per low-degree component, not a table of its boundary.
"""
from itertools import combinations, product
from collections import deque
import networkx as nx


class Form:
    """Sparse affine form over F3. Key -1 is the constant coordinate."""
    __slots__ = ('terms',)
    def __init__(self, terms=()):
        a = {}
        for i, c in terms:
            a[i] = (a.get(i, 0) + c) % 3
        self.terms = tuple(sorted((i, c) for i, c in a.items() if c))
    @staticmethod
    def var(i): return Form(((i, 1),))
    @staticmethod
    def const(c): return Form(((-1, c),))
    def __add__(self, b): return Form(self.terms + b.terms)
    def __neg__(self): return Form((i, -c) for i, c in self.terms)
    def __sub__(self, b): return self + (-b)
    def __eq__(self, b): return isinstance(b, Form) and self.terms == b.terms
    def __hash__(self): return hash(self.terms)
    def __repr__(self): return f'Form({self.terms!r})'
    def eval(self, x): return sum(c * (1 if i == -1 else x[i]) for i, c in self.terms) % 3


class Guard:
    """Failure or forced-message guard: conjunction of affine zero/nonzero tests.
    A false guard is represented by possible=False. Value outside guard irrelevant.
    """
    __slots__ = ('possible', 'tests')
    def __init__(self, tests=(), possible=True):
        T = set(); self.possible = possible
        for f, nz in tests:
            if not any(i >= 0 for i, _ in f.terms):
                if bool(f.eval({})) != nz: self.possible = False
            else: T.add((f, nz))
        if any((f, not nz) in T for f, nz in T): self.possible = False
        self.tests = tuple(sorted(T, key=lambda a: (a[0].terms, a[1]))) if self.possible else ()
    def meet(self, *others, tests=()):
        return Guard(self.tests + tuple(t for g in others for t in g.tests) + tuple(tests),
                     self.possible and all(g.possible for g in others))
    def eval(self, x): return self.possible and all(bool(f.eval(x)) == nz for f, nz in self.tests)
    def clause(self):
        """OR of affine equalities f=0 (all terms normalized). None = tautology."""
        if not self.possible: return None
        out = set()
        for f, nz in self.tests:
            if nz: out.add(f)
            else: out.update((f - Form.const(1), f - Form.const(2)))
        return tuple(sorted(out, key=lambda f: f.terms))


def source(n, edges, symbolic=False):
    """Edges (u,v,g) in either orientation. If symbolic, gains occupy n+j.
    Return graph and oriented forms, plus values for the chosen gain instance.
    """
    G = nx.Graph(); G.add_nodes_from(range(n)); A = {}; values = {}
    for j, (u,v,g) in enumerate(edges):
        if not (0 <= u < n and 0 <= v < n and u != v) or G.has_edge(u,v):
            raise ValueError('simple graph required')
        G.add_edge(u,v); f=Form.var(n+j) if symbolic else Form.const(g)
        A[u,v]=f; A[v,u]=-f; values[n+j]=g%3
    return G,A,values


def cycle_order(B):
    v=min(B); order=[v]; prev=None
    while True:
        w=min(x for x in B[order[-1]] if x != prev)
        if w==v: break
        prev=order[-1]; order.append(w)
    assert len(order)==len(B)
    return order


def compile_region(G,A,inside):
    """Compile ALL gain and exterior assignments simultaneously. G simple.
    Inside is a connected induced set whose vertices have total degree <=3.
    Result guard true iff there is NO proper gain-colouring extension.
    """
    V=set(inside); H=G.subgraph(V).copy()
    if not V or not nx.is_connected(H) or any(G.degree(v)>3 for v in V):
        raise ValueError('connected degree-three interior required')
    if any(G.degree(v)<3 for v in V):return Guard(possible=False)
    bridges=list(nx.bridges(H)); J=H.copy();J.remove_edges_from(bridges)
    blocks=sorted((tuple(sorted(B)) for B in nx.connected_components(J)))
    idx={v:i for i,B in enumerate(blocks) for v in B}
    tree=nx.Graph();tree.add_nodes_from(range(len(blocks)))
    for u,v in bridges:tree.add_edge(idx[u],idx[v],ports=(u,v))
    assert nx.is_tree(tree)
    cycle={}; potential={}; hol={}
    for i,B in enumerate(blocks):
        if len(B)==1:continue
        K=H.subgraph(B)
        if len(B)==4 and all(K.degree(v)==3 for v in B):
            # K4 consumes every incident port; it is the entire component.
            assert set(B)==V
            root=B[0];p={root:Form.const(0),**{v:A[root,v] for v in B[1:]}}
            return Guard((p[v]-p[u]-A[u,v],False) for u,v in K.edges)
        if not all(K.degree(v)==2 for v in B):
            # A bridge-free subcubic block is 2-connected; mixed-degree
            # or noncomplete cubic blocks admit every degree-list gain input.
            return Guard(possible=False)
        if len(B)%2==0:return Guard(possible=False)
        C=cycle_order(K);cycle[i]=C;p={C[0]:Form.const(0)}
        for u,v in zip(C,C[1:]):p[v]=p[u]+A[u,v]
        potential[i]=p;hol[i]=p[C[-1]]+A[C[-1],C[0]]
    root=0;parents={root:None};order=[root];parent_ports={}
    for i in order:
        for j in tree[i]:
            if j in parents:continue
            parents[j]=i;order.append(j)
            a,b=tree[i][j]['ports']
            if idx[a]!=i:a,b=b,a
            parent_ports[j]=(b,a)
    messages={}
    for i in reversed(order):
        slots={v:[] for v in blocks[i]}
        for v in blocks[i]:
            for u in G[v]:
                if u not in V:slots[v].append((Guard(),Form.var(u)+A[u,v]))
        for j in tree[i]:
            if parents.get(j)==i:
                _,v=parent_ports[j];slots[v].append(messages[j])
        parent=parents[i]
        if i not in cycle:
            v=blocks[i][0];S=slots[v];assert len(S)==(3 if parent is None else 2)
            a,b=S[0][1],S[1][1]
            guard=Guard().meet(*(g for g,_ in S),tests=((a-b,True),))
            if parent is None:
                return guard.meet(tests=((a+b+S[2][1],False),))
            _,p=parent_ports[i];messages[i]=(guard,-a-b+A[v,p])
        else:
            p=potential[i];S=[]
            for v in cycle[i]:
                if parent is not None and v==parent_ports[i][0]:assert not slots[v];continue
                assert len(slots[v])==1
                g,f=slots[v][0];S.append((g,f-p[v]))
            assert S
            a=S[0][1]
            guard=Guard().meet(*(g for g,_ in S),tests=((hol[i],False),)+tuple((b-a,False) for _,b in S[1:]))
            if parent is None:return guard
            v,q=parent_ports[i];messages[i]=(guard,a+p[v]+A[v,q])
    raise AssertionError('missing root')


def greedy_toward(H,L,A,roots):
    """Color outside roots in reverse BFS distance, preserving degree lists."""
    dist={v:0 for v in roots};Q=deque(roots)
    while Q:
        v=Q.popleft()
        for u in H[v]:
            if u not in dist:dist[u]=dist[v]+1;Q.append(u)
    assert len(dist)==len(H)
    out={};L={v:set(s) for v,s in L.items()}
    for v in sorted(set(H)-set(roots),key=lambda v:-dist[v]):
        if not L[v]:raise AssertionError('greedy lost degree slack')
        c=min(L[v]);out[v]=c
        for u in H[v]:L[u].discard((c+A[v,u])%3)
    return out,L


def cycle_choices(B,L,A,fixed=None):
    """A cycle list-colouring witness, via 3-state path DP; fixed=(v,c)."""
    C=cycle_order(B)
    if fixed is not None:
        i=C.index(fixed[0]);C=C[i:]+C[:i]
    for c in sorted(L[C[0]] if fixed is None else set(L[C[0]]) & {fixed[1]}):
        D={c:(c,)}
        for u,v in zip(C,C[1:]):
            N={}
            for a,path in D.items():
                for b in L[v]:
                    if b!=(a+A[u,v])%3:N.setdefault(b,path+(b,))
            D=N
        for a,path in D.items():
            if c!=(a+A[C[-1],C[0]])%3:return dict(zip(C,path))
    return None


def good_block_lift(H,L,A,B):
    """Degree-list gain colouring of a good nontrivial bridge-free block."""
    out,L=greedy_toward(H,L,A,B);K=H.subgraph(B).copy()
    if all(K.degree(v)==2 for v in K):
        q=cycle_choices(K,L,A);assert q is not None;return out|q
    if any(len(L[v])>K.degree(v) for v in K):
        v=next(v for v in K if len(L[v])>K.degree(v));q,M=greedy_toward(K,L,A,[v]);q[v]=min(M[v]);return out|q
    if len({K.degree(v) for v in K})>1:
        u,v=next((u,v) for u,v in K.edges if K.degree(u)!=K.degree(v))
        if K.degree(u)<K.degree(v):u,v=v,u
        a=next(c for c in L[u] if (c+A[u,v])%3 not in L[v])
        M={w:set(L[w]) for w in K if w!=u}
        for w in K[u]:M[w].discard((a+A[u,w])%3)
        q,M=greedy_toward(K.subgraph(M),M,A,[v]);q[v]=min(M[v]);q[u]=a;return out|q
    # Cubic, 2-connected, non-K4. Constructive Brooks pair.
    for v in K:
        for a,b in combinations(K[v],2):
            if K.has_edge(a,b) or not nx.is_connected(K.subgraph(set(K)-{a,b})):continue
            ca=0;cb=(A[a,v]-A[b,v])%3;M={w:set(L[w]) for w in K if w not in (a,b)}
            for u,c in ((a,ca),(b,cb)):
                for w in K[u]:
                    if w in M:M[w].discard((c+A[u,w])%3)
            q,M=greedy_toward(K.subgraph(M),M,A,[v]);q[v]=min(M[v]);q[a]=ca;q[b]=cb;return out|q
    raise AssertionError('missing Brooks pair')


def lift_region(G,A,inside,values):
    """Independent constructive lift using degree lists and block-tree DP.
    Returns None precisely when no extension. A is symbolic or numeric forms.
    """
    V=set(inside);H=G.subgraph(V).copy();g={e:f.eval(values) for e,f in A.items()}
    L={v:set(range(3))-{(values[u]+g[u,v])%3 for u in G[v] if u not in V} for v in V}
    if any(len(L[v])>H.degree(v) for v in V):
        v=next(v for v in V if len(L[v])>H.degree(v));out,M=greedy_toward(H,L,g,[v]);out[v]=min(M[v]);return out
    J=H.copy();bridges=list(nx.bridges(H));J.remove_edges_from(bridges)
    blocks=sorted(tuple(sorted(B)) for B in nx.connected_components(J));idx={v:i for i,B in enumerate(blocks) for v in B}
    tree=nx.Graph();tree.add_nodes_from(range(len(blocks)))
    for u,v in bridges:tree.add_edge(idx[u],idx[v],ports=(u,v))
    for B in blocks:
        if len(B)==1:continue
        K=H.subgraph(B)
        if len(B)==4 and all(K.degree(v)==3 for v in B):
            for c in product(range(3),repeat=4):
                q=dict(zip(B,c))
                if all(q[v]!=(q[u]+g[u,v])%3 for u,v in K.edges):return q
            return None
        if not all(K.degree(v)==2 for v in B):return good_block_lift(H,L,g,B)
    # Every remaining block is a cycle or singleton; ordinary exact DP.
    root=0;parent={root:None};order=[root];ports={};tab={}
    for i in order:
        for j in tree[i]:
            if j in parent:continue
            parent[j]=i;order.append(j);a,b=tree[i][j]['ports']
            if idx[a]!=i:a,b=b,a
            ports[j]=(b,a)
    for i in reversed(order):
        B=blocks[i];M={v:set(L[v]) for v in B}
        for j in tree[i]:
            if parent.get(j)!=i:continue
            u,v=ports[j]
            M[v]={a for a in M[v] if any(a!=(c+g[u,v])%3 for c in tab[j])}
        r=B[0] if parent[i] is None else ports[i][0];D={}
        for c in M[r]:
            q={r:c} if len(B)==1 else cycle_choices(H.subgraph(B),M,g,(r,c))
            if q is not None:D[c]=q
        tab[i]=D
    if not tab[root]:return None
    out={};sel={root:next(iter(tab[root]))}
    for i in order:
        out.update(tab[i][sel[i]])
        for j in tree[i]:
            if parent.get(j)==i:
                u,v=ports[j];sel[j]=next(c for c in tab[j] if out[v]!=(c+g[u,v])%3)
    return out


def compile_graph(n,edges,symbolic=False):
    G,A,values=source(n,edges,symbolic);low={v for v in G if G.degree(v)<=3};high=tuple(sorted(set(G)-low))
    components=tuple(tuple(sorted(C)) for C in nx.connected_components(G.subgraph(low)))
    guards=tuple(compile_region(G,A,C) for C in components)
    # Edges among high vertices are ordinary affine clauses L != 0.
    clauses=[(Form.var(v)-Form.var(u)-A[u,v]-Form.const(1),Form.var(v)-Form.var(u)-A[u,v]-Form.const(2)) for u,v in G.edges if u in high and v in high]
    clauses.extend(c for g in guards if (c:=g.clause()) is not None)
    return G,A,values,high,components,guards,tuple(clauses)


def reduce_equations(rows,n):
    """Canonical F3 RREF, last position affine constant, equation row=0."""
    R={}
    for f in rows:
        v=list(f)
        for p,w in sorted(R.items()):
            if v[p]:v=[(a-v[p]*b)%3 for a,b in zip(v,w)]
        p=next((i for i in range(n) if v[i]),None)
        if p is None:
            if v[n]:return None
            continue
        v=[a*v[p]%3 for a in v]
        for q,w in list(R.items()):
            if w[p]:R[q]=tuple((a-w[p]*b)%3 for a,b in zip(w,v))
        R[p]=tuple(v)
    return tuple(R[p] for p in sorted(R))


def solve_affine_clauses(clauses,variables,values,cap=None):
    """Exact residual search with affine implication/unit closure, actual
    independent branching equations. Returns UNKNOWN on explicit node cap.
    """
    I=tuple(variables);pos={v:i for i,v in enumerate(I)};n=len(I)
    def dense(f):
        v=[0]*(n+1)
        for j,c in f.terms:
            if j in pos:v[pos[j]]=(v[pos[j]]+c)%3
            else:v[n]=(v[n]+c*(1 if j==-1 else values[j]))%3
        return tuple(v)
    C=tuple(tuple(dense(f) for f in clause) for clause in clauses);nodes=units=0
    class Limit(Exception):pass
    def search(R):
        nonlocal nodes,units
        nodes+=1
        if cap is not None and nodes>cap:raise Limit
        while True:
            P=[(next(i for i,v in enumerate(w[:-1]) if v),w) for w in R];out=[];forced=None
            for clause in C:
                L=set();taut=False
                for f in clause:
                    v=list(f)
                    for i,w in P:
                        if v[i]:v=[(a-v[i]*b)%3 for a,b in zip(v,w)]
                    p=next((i for i in range(n) if v[i]),None)
                    if p is None:
                        if not v[-1]:taut=True;break
                    else:L.add(tuple(a*v[p]%3 for a in v))
                if taut:continue
                if not L:return None
                if len(L)==1:forced=next(iter(L));break
                # Three different constants of one nonzero normalized form
                # cover every possible value, hence the clause is tautological.
                if any(sum(v[:-1]==w[:-1] for w in L)==3 for v in L):continue
                out.append(tuple(sorted(L)))
            if forced is None:break
            R=reduce_equations(R+(forced,),n);assert R is not None;units+=1
        if not out:
            x=[0]*n
            for i,w in P:x[i]=-w[-1]%3
            return dict(zip(I,x))
        # Each branch imposes an actual, nonconstant affine equation, so
        # dimension strictly decreases. No inference from a capped branch.
        f=min(out,key=len)[0]
        for k in range(3):
            row=f[:-1]+((f[-1]+k)%3,)
            S=reduce_equations(R+(row,),n)
            if S is not None:
                x=search(S)
                if x is not None:return x
        return None
    try:x=search(())
    except Limit:return {'status':'UNKNOWN','nodes':nodes,'units':units}
    return {'status':'SAT' if x is not None else 'UNSAT','witness':x,'nodes':nodes,'units':units}


def solve_graph(n,edges,cap=None):
    G,A,values,I,components,guards,C=compile_graph(n,edges)
    R=solve_affine_clauses(C,I,values,cap);R.update(core=len(I),components=len(components),clauses=len(C),atoms=sum(map(len,C)))
    if R['status']!='SAT':return R
    x=R['witness']
    for H,g in zip(components,guards):
        assert not g.eval(x);q=lift_region(G,A,H,x);assert q is not None;x.update(q)
    assert len(x)==n and all(x[v]!=(x[u]+A[u,v].eval(x))%3 for u,v in G.edges)
    R['witness']=tuple(x[i] for i in range(n));return R


def scale(f,k): return Form((j,k*c) for j,c in f.terms)
def coeff(f,x): return next((c for j,c in f.terms if j==x),0)
def subst(f,x,a): return Form((j,c) for j,c in f.terms if j!=x)+scale(a,coeff(f,x))
def depends(g,x): return any(coeff(f,x) for f,_ in g.tests)


def fixed_guard(g,values):
    return Guard(((Form((i,c) for i,c in f.terms if i not in values)+
                   Form.const(sum(c*values[i] for i,c in f.terms if i in values)),nz)
                  for f,nz in g.tests),g.possible)


def canonical_guard(g):
    """Exact equality reduction and implied zero/nonzero tests. Not a
    complete feasibility test for the remaining hyperplane avoidance."""
    if not g.possible:return g
    I=sorted({i for f,_ in g.tests for i,c in f.terms if i>=0});n=len(I)
    def row(f):return tuple(coeff(f,i) for i in I)+ (coeff(f,-1),)
    def form(v):return Form(tuple(zip(I,v[:-1]))+((-1,v[-1]),))
    R=reduce_equations([row(f) for f,nz in g.tests if not nz],n)
    if R is None:return Guard(possible=False)
    P=[(next(i for i,a in enumerate(w[:-1]) if a),w) for w in R];T=[(form(w),False) for w in R]
    for f,nz in g.tests:
        if not nz:continue
        v=list(row(f))
        for i,w in P:
            if v[i]:v=[(a-v[i]*b)%3 for a,b in zip(v,w)]
        p=next((i for i in range(n) if v[i]),None)
        if p is None:
            if not v[-1]:return Guard(possible=False)
        else:T.append((form([a*v[p]%3 for a in v]),True))
    return Guard(T)


def at_most_two(forms):
    """Exact universal test that affine candidates NEVER attain all 3
    colours simultaneously. No enumeration of the ambient cube."""
    F=tuple(set(forms))
    if len(F)<=2:return True
    D=[f-F[0] for f in F];V=[Form((j,c) for j,c in f.terms if j>=0) for f in D]
    a=next((f for f in V if f.terms),None)
    if a is None:return len({coeff(f,-1) for f in D})<=2
    p,c=a.terms[0];k=[coeff(f,p)*c%3 for f in V]
    if any(scale(a,b)!=f for b,f in zip(k,V)):return False
    return all(len({(b*t+coeff(f,-1))%3 for b,f in zip(k,D)})<=2 for t in range(3))


def project_guards(guards,x,cap=None):
    """Exact existential projection by coverage of all three values.
    Returns (new guards, removed incident guards, certificate kind), or
    None if the explicit candidate cap would be exceeded. No approximation.
    The input predicates are forbidden guards; a solution avoids all of them.
    """
    H=tuple(g for g in guards if g.possible and depends(g,x));keep=tuple(g for g in guards if g.possible and not depends(g,x))
    if not H:return keep,H,'unused'
    def substitute(g,a):return canonical_guard(Guard(((subst(f,x,a),nz) for f,nz in g.tests),g.possible))
    # Each zero test with nonzero x coefficient restricts the forbidden
    # set to one affine candidate. Retain the actual activation of that row.
    single=[]
    for g in H:
        f=next((f for f,nz in g.tests if not nz and coeff(f,x)),None)
        if f is None:break
        a=scale(Form((j,c) for j,c in f.terms if j!=x),-coeff(f,x));q=substitute(g,a)
        if q.possible:single.append((a,q))
    out={};attempts=0
    def put(g):
        nonlocal attempts
        attempts+=1
        if cap is not None and attempts>cap:raise OverflowError
        g=canonical_guard(g)
        if g.possible:out[g.tests]=g
    try:
        if len(single)==len(H) or all(any(not nz and coeff(f,x) for f,nz in g.tests) for g in H):
            if at_most_two(a for a,_ in single):return keep,H,'affine-range'
            groups={}
            for a,g in single:groups.setdefault(a,[]).append(g)
            for a,b,c in combinations(groups,3):
                rainbow=canonical_guard(Guard(((a+b+c,False),(a-b,True))))
                if not rainbow.possible:continue
                for i,j,k in product(groups[a],groups[b],groups[c]):put(rainbow.meet(i,j,k))
            kind='rainbow-cover'
        else:
            # Absolute three-value cover works for every guard grammar.
            B=[tuple(q for g in H if (q:=substitute(g,Form.const(v))).possible) for v in range(3)]
            for i,j,k in product(*B):put(i.meet(j,k))
            kind='three-fiber-cover'
    except OverflowError:return None
    return keep+tuple(out.values()),H,kind


def guarded_solve(guards,variables,values=None,projection_cap=1024,search_cap=None):
    """Polynomial bounded-size exact projection phase, then complete affine
    search. The latter has no claimed general polynomial cost bound."""
    values={} if values is None else dict(values)
    current=tuple(q for g in guards if (q:=canonical_guard(fixed_guard(g,values))).possible)
    left=set(variables);trace=[];kinds={};budget=sum(1+len(g.tests) for g in current)
    while left:
        if any(not g.tests for g in current):return dict(status='UNSAT',projected=len(trace),kinds=kinds,nodes=0)
        chosen=None
        for x in sorted(left,key=lambda x:(sum(depends(g,x) for g in current),x)):
            q=project_guards(current,x,projection_cap)
            if q is not None and sum(1+len(g.tests) for g in q[0])<=budget:
                chosen=(x,q);break
        if chosen is None:break
        x,(current,incident,kind)=chosen;left.remove(x);trace.append((x,incident));kinds[kind]=kinds.get(kind,0)+1
    C=tuple(g.clause() for g in current);R=solve_affine_clauses(C,sorted(left),values,search_cap)
    R.update(projected=len(trace),kinds=kinds,residual=len(left),residual_guards=len(current))
    if R['status']!='SAT':return R
    w=R['witness'];z=values|w
    for x,H in reversed(trace):
        for a in range(3):
            z[x]=a
            if all(not g.eval(z) for g in H):w[x]=a;break
        else:raise AssertionError('projection lift failed')
    assert all(not g.eval(z) for g in guards)
    return R


def solve_graph_projected(n,edges,projection_cap=1024,search_cap=None):
    G,A,values,I,components,guards,_=compile_graph(n,edges)
    H=tuple(Guard(((Form.var(v)-Form.var(u)-A[u,v],False),)) for u,v in G.edges if u in I and v in I)
    R=guarded_solve(guards+H,I,values,projection_cap,search_cap);R['core']=len(I)
    if R['status']!='SAT':return R
    x=R['witness']
    for V,g in zip(components,guards):
        q=lift_region(G,A,V,x);assert q is not None;x.update(q)
    assert len(x)==n and all(x[v]!=(x[u]+A[u,v].eval(x))%3 for u,v in G.edges)
    R['witness']=tuple(x[i] for i in range(n));return R
