"""Target-forced, shared unary arithmetic excursions in a paid cut.

The base is attained, not freely granted in the final program. Each new
write uses at most one distinct value outside the base (self-products and
self-sums included). The exact finite receiver graph is acquired backwards
from its exits, intersecting with the first-entry values. A directed Steiner
tree DP then charges shared intermediate values once.
"""
from functools import lru_cache
from heapq import heapify, heappop, heappush
from itertools import combinations_with_replacement
from math import isqrt
from time import monotonic

class Limit(Exception):
    pass


def eval_op(op,a,b,L):
    if op=='+':v=a+b
    elif op=='-':v=a-b
    elif op=='*':v=a*b
    elif op=='/' and a%b==0:v=a//b
    else:return None
    return v if 1<=v<=L else None


def pair(a,b,L):
    a,b=sorted((a,b))
    for op,x,y in (('+',a,b),('*',a,b),('-',b,a),('/',b,a)):
        v=eval_op(op,x,y,L)
        if v is not None and v not in (a,b):yield v,(op,x,y)


def predecessors(t,base,L):
    """All nonbase x with a legal t=f(x,a), a in base, or t=f(x,x).

    x/x=1 is deliberately omitted: 1 is a direct base/base entry, so this
    edge is never needed in a minimum rooted tree.
    """
    for a in base:
        for x,r in ((t-a,('+',t-a,a)),(t+a,('-',t+a,a)),
                    (a-t,('-',a,a-t)),(t*a,('/',t*a,a))):
            if 1<=x<=L and x!=t and x not in base:yield x,r
        if t%a==0:
            x=t//a
            if x!=t and x not in base:yield x,('*',x,a)
        if a%t==0:
            x=a//t
            if x!=t and x not in base:yield x,('/',a,x)
    if t%2==0 and t//2 not in base:yield t//2,('+',t//2,t//2)
    x=isqrt(t)
    if x*x==t and x!=t and x not in base:yield x,('*',x,x)


def acquire(base, exits, L, helpers, node_cap=100000, time_cap=5):
    """Acquire every useful vertex of any unary tree with <= helpers helpers.

    Targets are temporarily allowed as segment anchors for *discovery* only.
    They have no free incoming edge in the actual optimization graph.
    """
    base=frozenset(base); exits=frozenset(exits)-base
    if not base or helpers<0 or any(type(v) is not int or not 1<=v<=L for v in base|exits):
        raise ValueError('invalid cut')
    deadline=monotonic()+time_cap
    direct={}
    for a,b in combinations_with_replacement(sorted(base),2):
        for v,r in pair(a,b,L):
            if v not in base:direct.setdefault(v,r)
    entry=set(direct)
    for a in exits:
        for b in (*base,a):
            for v,r in pair(a,b,L):
                if v not in base|exits:entry.add(v)
    # A root-to-exit path may be cut at intervening exits. The remaining
    # segment has <= helpers non-exit vertices, starts at a first entry,
    # and ends at an exit. Only keep vertices of actual joined segments.
    nodes=0; work=0; kept=set(exits)
    @lru_cache(None)
    def prev(v):
        nonlocal work
        a={}
        for x,r in predecessors(v,base,L):
            work+=1
            if x not in base|exits:a.setdefault(x,r)
        return a
    @lru_cache(None)
    def joined(v,k):
        nonlocal nodes
        nodes+=1
        if nodes>node_cap or monotonic()>deadline:raise Limit('entry/exit acquisition budget')
        good=v in entry
        if k>1:
            for p in prev(v):
                if joined(p,k-1):good=True
        if good:kept.add(v)
        return good
    if helpers:
        for t in sorted(exits):
            for v in prev(t):joined(v,helpers)
    # Root 0 is a symbol, not a legal Santa value. Every other edge is
    # one paid write, using one nonbase predecessor and free base values.
    edges={v:{} for v in kept|{0}}
    for v in kept:
        if v in direct:edges[0][v]=direct[v]
        for x,r in predecessors(v,base,L):
            if x in kept:edges[x][v]=r
    return edges,dict(entry_values=len(entry),joined_states=nodes,inverse_incidences=work,vertices=len(kept),edges=sum(map(len,edges.values())))


def steiner(edges,exits, budget, root=0, state_cap=1000000):
    """Exact minimum unit-edge directed Steiner tree in acquired graph.

    DP[v,U]: least cost of a rooted tree from v to all terminals in U.
    Subset partitions are joined at a branch; multi-source reverse shortest
    paths move the branch to any preceding vertex. Positive edge costs
    ensure terminating reconstruction. Values are never priced twice.
    """
    exits=sorted(set(exits));V=sorted(edges);n=len(V);idx={v:i for i,v in enumerate(V)}
    if not exits:return {},dict(dp_states=0,tree_cost=0)
    if len(exits)>12:raise Limit('terminal subset budget')
    rev=[[] for _ in V]
    for u,ee in edges.items():
        for v in ee:rev[idx[v]].append(idx[u])
    N=1<<len(exits); inf=budget+1
    if n*(N-1)>state_cap:raise Limit('Steiner state cap')
    dp=[None]*N;back=[None]*N
    for m in range(1,N):
        a=[inf]*n;b=[None]*n
        if m&(m-1)==0:
            j=idx[exits[m.bit_length()-1]];a[j]=0;b[j]=('end',)
        else:
            low=m&-m;s=(m-1)&m
            while s:
                t=m^s
                if s&low and t:
                    for j,(x,y) in enumerate(zip(dp[s],dp[t])):
                        if x+y<a[j]:a[j]=x+y;b[j]=('split',s,t)
                s=(s-1)&m
        q=[(x,j) for j,x in enumerate(a) if x<inf];heapify(q)
        while q:
            d,j=heappop(q)
            if d!=a[j]:continue
            for i in rev[j]:
                if d+1<a[i]:a[i]=d+1;b[i]=('edge',j);heappush(q,(d+1,i))
        dp[m]=a;back[m]=b
    best=dp[-1][idx[root]]
    if best>budget:return None,dict(dp_states=n*(N-1),tree_cost=None)
    chosen=set();pending=[(idx[root],N-1)];seen=set()
    while pending:
        i,m=pending.pop()
        if (i,m) in seen:continue
        seen.add((i,m));b=back[m][i]
        if b[0]=='split':pending.extend(((i,b[1]),(i,b[2])))
        elif b[0]=='edge':chosen.add((V[i],V[b[1]]));pending.append((b[1],m))
    graph={};live={root};pending=sorted(chosen)
    while pending:
        after=[];change=False
        for u,v in pending:
            if v in live:continue
            if u in live:live.add(v);graph[v]=edges[u][v];change=True
            else:after.append((u,v))
        if not change:raise AssertionError('unrooted reconstruction')
        pending=after
    assert set(exits)<=live and len(graph)==best
    return graph,dict(dp_states=n*(N-1),tree_cost=best)


def solve(base,exits,L,helpers,node_cap=100000,time_cap=5):
    exits=set(exits)-set(base)
    edges,stats=acquire(base,exits,L,helpers,node_cap,time_cap)
    graph,extra=steiner(edges,exits,len(exits)+helpers)
    stats.update(extra)
    if graph is not None:
        live=set(base)
        for v,(op,a,b) in graph.items():
            assert a in live and b in live and eval_op(op,a,b,L)==v
            live.add(v)
        assert exits<=live
    return graph,stats


def finite_grammar(base, values, L):
    """Actual unary arcs and binary merge gates on a supplied finite dictionary."""
    base=set(base); V=set(values)-base;edges={v:{} for v in V|{0}};merges=[]
    for a,b in combinations_with_replacement(sorted(base|V),2):
        outside={a,b}-base
        for v,r in pair(a,b,L):
            if v not in V:continue
            if len(outside)<2:
                edges[next(iter(outside),0)].setdefault(v,r)
            else:merges.append((v,r))
    return edges,merges


def one_merge(base, exits, L, values, budget):
    """Exact optimum with at most one binary merge in a supplied dictionary.

    This is distinct from unbounded dictionary acquisition. The unary
    arborescence and the merge-rooted arborescence may overlap; concatenate
    their legal traces and remove repeated writes. A returned program can
    use fewer than one merge. Every one-merge optimum decomposes into two
    such trees, so the minimum decomposed price is exact.
    """
    T=tuple(sorted(set(exits)-set(base)));B=set(base)
    if not set(T)<=set(values):raise ValueError('exit outside dictionary')
    if len(T)>9:raise Limit('one-merge terminal cap')
    edges,merges=finite_grammar(B,values,L)
    best,_=steiner(edges,T,budget);price=budget+1 if best is None else len(best)
    tested=0;cache={}
    def tree(root,targets,cap):
        k=(root,tuple(sorted(set(targets)-{root})))
        if k not in cache:
            cache[k]=steiner(edges,k[1],budget,root=root)[0]
        g=cache[k];return g if g is not None and len(g)<=cap else None
    for c,r in merges:
        a,b=r[1:]
        for mask in range(1<<len(T)):
            left={v for i,v in enumerate(T) if mask>>i&1};right=set(T)-left
            g1=tree(0,left|{a,b},price-2)
            if g1 is None:continue
            g2=tree(c,right,price-2-len(g1))
            if g2 is None:continue
            tested+=1
            g=dict(g1);g.setdefault(c,r)
            for v,r2 in g2.items():g.setdefault(v,r2)
            live=B.copy()
            for v,(op,x,y) in g.items():
                assert x in live and y in live and eval_op(op,x,y,L)==v;live.add(v)
            assert set(T)<=live
            if len(g)<price:price=len(g);best=g
    return best,dict(merge_incidences=len(merges),joined_forests=tested,tree_queries=len(cache))


def trim(graph,targets):
    need=set(targets)
    for v,r in reversed(list(graph.items())):
        if v in need:need.update(r[1:])
    return {v:r for v,r in graph.items() if v in need}


def exchange(starts,targets,limit,incumbent_graph,cut_cap=64,helper_cap=3,seconds=20,node_cap=100000,merge_cap=0,joint=False):
    """Actual deletion-closure base, then exact shared unary receiver synthesis.

    Search selected old-helper deletions; require every remaining but blocked
    old value. Each omitted helper is a unit credit; fewer new helpers gives
    a strict numerical saving. Physical schedule and replay remain authority.
    Returns rooted graphs for the caller's existing register allocator.
    """
    from implicit_boundary import closure
    from itertools import combinations
    if helper_cap<0 or cut_cap<1 or merge_cap<0 or (joint and merge_cap):raise ValueError('invalid or conflicting search options')
    S=set(starts);T=set(targets);G=trim(incumbent_graph,T);H=set(G)-T;D=S|set(G)
    degree={v:0 for v in H}
    for r in G.values():
        for u in set(r[1:])&H:degree[u]+=1
    # Enumerate only a bounded family of actual helper deletions, prioritizing
    # low fanout. No global exclusion is inferred from the cutoff.
    order=sorted(H,key=lambda v:(degree[v],v));deadline=monotonic()+seconds
    candidates=[];seen=set();tested=capped=attempted=work=core_work=core_joins=0
    def finish():
        return sorted(candidates,key=len),dict(attempted=attempted,completed=tested,capped=capped,joined_states=work,merge_cap=merge_cap,joint=joint,core_work=core_work,core_joins=core_joins)
    for k in range(min(helper_cap+1,len(order)),0,-1):
        for U in combinations(order,k):
            if attempted>=cut_cap or monotonic()>=deadline:return finish()
            attempted+=1;R,g,_=closure(S,T,H-set(U),limit)
            E=D-set(U)-R
            if len(E)>8:continue
            remaining=min(2,max(.001,deadline-monotonic()))
            if joint:
                from joint_core import decide
                status,g2,stats=decide(R,E,limit,k-1,seconds=remaining,
                                       states=node_cap,work=max(100000,node_cap*10),
                                       prefer=set(G)-set(U)-R)
                core_work+=stats.get('work',0);core_joins+=stats.get('joins',0)
                if status=='UNKNOWN':capped+=1;continue
            elif merge_cap:
                from interaction_core import decide
                status,g2,stats=decide(R,E,limit,len(E)+k-1,merge_cap,
                                       states=node_cap,seconds=remaining,
                                       work=max(100000,node_cap*10))
                core_work+=stats['work'];core_joins+=stats['joins']
                if status=='UNKNOWN':capped+=1;continue
            else:
                try:g2,stats=solve(R,E,limit,k-1,node_cap,remaining)
                except Limit:capped+=1;continue
                work+=stats['joined_states']
            tested+=1
            if g2 is None:continue
            candidate=trim({**g,**g2},T);key=frozenset(candidate.items())
            if len(candidate)>=len(G) or key in seen:continue
            seen.add(key);candidates.append(candidate)
    return finish()
