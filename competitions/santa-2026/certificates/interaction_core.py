"""Last-merge elimination on the implicit positive integer universe.

Exact bounded persistent decision (no supplied value dictionary). Every cap
returns UNKNOWN. A witness is an actual rooted arithmetic graph, subsequently
scheduled by the portfolio optimizer. The merge count is relative to the
fixed attained base, not to a changing collection of free values.
"""
from collections import deque
from itertools import combinations, combinations_with_replacement
from heapq import heappush, heappop, heapify
from math import isqrt
from time import monotonic
from return_tree import eval_op, pair, predecessors, solve as unary_solve, Limit as TreeLimit, trim


class Limit(Exception):
    pass


class Budget:
    def __init__(self, states=250000, seconds=10, work=5000000):
        self.state_cap = states
        self.work_cap = work
        self.deadline = monotonic() + seconds
        self.states = self.work = 0
        self.calls = self.joins = self.core = self.receiver_states = 0
        self.memo_hits = self.unary_calls = 0
        self.fork_equations = self.fork_roots = self.fork_candidates = 0

    def tick(self, work=1, states=0):
        self.work += work; self.states += states
        if self.states > self.state_cap or self.work > self.work_cap or monotonic() >= self.deadline:
            raise Limit('acquisition budget')

    def stats(self):
        return {k: getattr(self,k) for k in ('states','work','calls','joins','core','receiver_states','memo_hits','unary_calls','fork_equations','fork_roots','fork_candidates')}


def inverse(t,a,L):
    """All b with a,b -> t, excluding an operand equal to the output."""
    for b,r in ((t-a,('+',a,t-a)),(a-t,('-',a,a-t)),(a+t,('-',a+t,a)),(a*t,('/',a*t,a))):
        if 1<=b<=L and b!=t and a!=t and a!=b:yield b,r
    if t%a==0:
        b=t//a
        if b!=t and a!=t and a!=b:yield b,('*',a,b)
    if a%t==0:
        b=a//t
        if b!=t and a!=t and a!=b:yield b,('/',a,b)


def unary_successors(x,B,L):
    for a in B:
        yield from pair(x,a,L)
    yield from pair(x,x,L)


def reverse_ball(B,E,L,h,budget):
    """All possible last-merge-to-target path roots, charging helper labels.

    Exits are zero-charge *for acquisition only*. Actual suffix cost is
    computed on unit-write arcs, and the root of the suffix is paid by its
    merge. The backward cost includes its starting vertex when a helper.
    """
    d={v:0 for v in E};q=deque(sorted(E));budget.tick(states=len(d))
    while q:
        v=q.popleft();dv=d[v]
        # If no positive budget remains, any valid predecessor with zero
        # charge is already an exit and already initialized at distance 0.
        if dv==h:continue
        for x,r in predecessors(v,B,L):
            budget.tick()
            if x in B or x==v:continue
            nd=dv+(x not in E)
            if nd<=h and nd<d.get(x,h+1):
                budget.tick(states=int(x not in d));d[x]=nd
                if x in E:q.appendleft(x)
                else:q.append(x)
    return d


def forward_ball(B,E,L,h,m,budget):
    """Optimistic prefix entry chart, with all exits granted for discovery.

    For a zero-merge prefix this is the unary distance in helper vertices.
    For other prefixes the pooled forward layers are a sound relaxation:
    they ignore the cost of constructing both operands jointly and ignore
    the remaining merge budget. They are never used as a feasibility test.
    """
    d={v:0 for v in E};budget.tick(states=len(d))
    if h<=0:return d
    live=set(B)|set(E);level=set()
    if m==0:
        for a,b in combinations_with_replacement(sorted(B),2):
            budget.tick()
            for v,r in pair(a,b,L):
                if v not in live:level.add(v)
        for a in E:
            for v,r in unary_successors(a,B,L):
                budget.tick()
                if v not in live:level.add(v)
    else:
        for a,b in combinations_with_replacement(sorted(live),2):
            budget.tick()
            for v,r in pair(a,b,L):
                if v not in live:level.add(v)
    for i in range(1,h+1):
        budget.tick(states=len(level));d.update((v,i) for v in level)
        if i==h or not level:break
        live|=level;out=set()
        if m==0:
            for a in level:
                for v,r in unary_successors(a,B,L):
                    budget.tick()
                    if v not in live:out.add(v)
        else:
            for a in level:
                for b in live:
                    budget.tick()
                    for v,r in pair(a,b,L):
                        if v not in live:out.add(v)
        level=out
    return d


def entry_test(v,allowed,B,E,L,prefix_merges,budget):
    """Necessary acquisition in one more helper write (pooled when m>0)."""
    if v in allowed:return True
    if prefix_merges==0:
        # A direct base/base recipe or unary predecessor from the ball.
        for a in B:
            for b,r in inverse(v,a,L):
                budget.tick()
                if b in B:return True
            if eval_op('+',a,a,L)==v or eval_op('*',a,a,L)==v or v==1:return True
        for a,r in predecessors(v,B,L):
            budget.tick()
            if a in allowed:return True
        return False
    P=B|allowed
    if v==1:return True
    for a in P:
        budget.tick()
        if eval_op('+',a,a,L)==v or eval_op('*',a,a,L)==v:return True
        for b,r in inverse(v,a,L):
            if b in P:return True
    return False


def cores(B,E,L,h,m,budget):
    """Acquire potential last interactions by output/earlier-input join.

    If at least one operand is a helper, the suffix uses <=h-1 helpers.
    Two helper operands need <=h-2 suffix helpers and the chronologically
    earlier operand lies in forward radius h-suffix_cost-1. The other
    operand is forced by the inverse equation; never enumerate its domain.
    If both operands are exits, their possible outputs are direct images
    of that finite set and need no reverse cone for acquisition.
    """
    found={}
    def add(c,a,b,r):
        if c in B or a in B or b in B or a==b or c in (a,b):return
        assert eval_op(*r,L)==c
        key=(c,min(a,b),max(a,b))
        if key not in found:
            budget.tick(states=1);found[key]=r
    # Case 0: both operands have to be credited before the merge.
    for a,b in combinations(sorted(E),2):
        budget.tick()
        for c,r in pair(a,b,L):
            if c not in E and h<1:continue
            add(c,a,b,r)
    if h==0:
        budget.core+=len(found);return found
    back=reverse_ball(B,E,L,h-1,budget)
    # At three helpers with a propagation-only prefix, do not acquire the
    # second forward layer. Its only missing pair shape is a common fork or
    # a chain of three helpers, whose merge equation solves its root.
    algebraic=(h==3 and m==1)
    depth=1 if algebraic else h-1
    f=forward_ball(B,E,L,depth,m-1,budget) if h>=2 else {v:0 for v in E}
    by=[{v for v,d in f.items() if d<=i} for i in range(h)]
    cache={};reach_cache={};successors={}
    first=by[min(1,h-1)]
    def reach(v,p):
        if v in E:return True
        if p<=0:return False
        if v in first:return True
        if p==1:return False
        key=(v,p)
        if key not in reach_cache:
            ans=False
            for x,r in predecessors(v,B,L):
                budget.tick()
                if reach(x,p-1):ans=True;break
            reach_cache[key]=ans
        return reach_cache[key]
    def direct_pair(a,b,p):
        # In the three-helper route a is a granted exit or first entry.
        if a in E:return reach(b,p)
        if b in E:return True
        if p<2:return False
        if b in first:return True
        for x,r in predecessors(b,B,L):
            budget.tick()
            if x==a:return True
            if p>=3:
                if x in first:return True
                if a not in successors:
                    ss=set()
                    for w,_ in unary_successors(a,B,L):
                        budget.tick();ss.add(w)
                    successors[a]=ss
                if x in successors[a]:return True
        return False
    for c,d in back.items():
        p=h-d
        # Query a missing last layer via inverse incidence rather than
        # materializing the quadratic forward closure of that layer.
        def check(b):
            key=(b,p)
            if key not in cache:
                cache[key]=entry_test(b,by[p-1],B,E,L,m-1,budget)
            return cache[key]
        A=by[p-1] if p>=2 else E
        for a in A:
            if a==c or a in B:continue
            budget.tick()
            for b,r in inverse(c,a,L):
                budget.joins+=1;budget.tick()
                if b in B or (a in E and b in E):continue
                if int(a not in E)+int(b not in E)>p:continue
                if algebraic:
                    if not direct_pair(a,b,p):continue
                elif not check(b):continue
                add(c,a,b,r)
    if algebraic:
        from fork_equations import fork_candidates
        more,stats=fork_candidates(B,E,L,first,lambda v:reach(v,2),budget.tick)
        budget.fork_equations+=stats['equations'];budget.fork_roots+=stats['roots'];budget.fork_candidates+=len(more)
        for (c,a,b),r in more.items():add(c,a,b,r)
    budget.core+=len(found);return found


def suffix_graph(B,E,L,h,core,budget):
    """Acquire unary suffix graph jointly from core outputs and receivers.

    For each candidate output the prefix must already have paid each
    non-exit operand. Multi-source forward distances start with these
    paid helper roles, plus the merge output when it is a helper. No
    vertex with no remaining helper budget is expanded into a helper.
    Retain only vertices that can return to a required exit. We do not
    use any candidate core as an uncharged executable base.
    """
    d={};q=[]
    for c,a,b in core:
        p=int(a not in E)+int(b not in E)+int(c not in E)
        if p<=h and p<d.get(c,h+1):d[c]=p;heappush(q,(p,c))
    budget.tick(states=len(d));edges={v:{} for v in d}
    # Generating both ends of each unary arc is cheap relative to all
    # pairs of values. At the terminal budget, check only actual exits.
    while q:
        k,v=heappop(q)
        if k!=d[v]:continue
        for w,r in unary_successors(v,B,L):
            budget.tick()
            if w in B:continue
            nd=k+int(w not in E)
            if nd>h:continue
            edges[v][w]=r
            if w not in d:budget.tick(states=1);edges[w]={}
            if nd<d.get(w,h+1):d[w]=nd;heappush(q,(nd,w))
    # All E are included as isolated vertices if no acquired root reaches
    # them, so the subset DP can express their impossible suffix prices.
    for v in E:edges.setdefault(v,{})
    rev={v:[] for v in edges}
    for v,rs in edges.items():
        for w in rs:rev[w].append(v)
    live=set(E);q=deque(E)
    while q:
        w=q.popleft()
        for v in rev[w]:
            if v not in live:live.add(v);q.append(v)
    return {v:{w:r for w,r in edges[v].items() if w in live} for v in live}


class ReceiverProfile:
    """Single subset-Steiner DP for every acquired interaction root."""
    def __init__(self,edges,E,K,budget):
        self.E=tuple(sorted(E));self.V=tuple(sorted(edges));self.idx={v:i for i,v in enumerate(self.V)}
        self.edges=edges;self.K=K;n=len(self.V);N=1<<len(E);inf=K+1
        if len(E)>10:raise Limit('receiver subset cap')
        budget.tick(states=n*(N-1));budget.receiver_states+=n*(N-1)
        rev=[[] for _ in self.V]
        for v,rs in edges.items():
            for w in rs:rev[self.idx[w]].append(self.idx[v])
        self.dp=[None]*N;self.back=[None]*N
        for m in range(1,N):
            a=[inf]*n;b=[None]*n
            if m&(m-1)==0:
                j=self.idx[self.E[m.bit_length()-1]];a[j]=0;b[j]=('end',)
            else:
                s=(m-1)&m;low=m&-m
                while s:
                    t=m^s
                    if t and s&low:
                        budget.tick(work=n)
                        for j,(x,y) in enumerate(zip(self.dp[s],self.dp[t])):
                            if x+y<a[j]:a[j]=x+y;b[j]=('split',s,t)
                    s=(s-1)&m
            q=[(x,j) for j,x in enumerate(a) if x<inf];heapify(q)
            while q:
                k,j=heappop(q)
                if a[j]!=k:continue
                for i in rev[j]:
                    budget.tick()
                    if k+1<a[i]:a[i]=k+1;b[i]=('edge',j);heappush(q,(k+1,i))
            self.dp[m]=a;self.back[m]=b

    def cost(self,c,m):
        return self.dp[m][self.idx[c]] if c in self.idx else self.K+1

    def tree(self,c,m):
        if self.cost(c,m)>self.K:raise ValueError('infeasible root')
        todo=[(self.idx[c],m)];seen=set();chosen=set()
        while todo:
            i,u=todo.pop()
            if (i,u) in seen:continue
            seen.add((i,u));step=self.back[u][i]
            if step[0]=='split':todo.extend(((i,step[1]),(i,step[2])))
            elif step[0]=='edge':chosen.add((self.V[i],self.V[step[1]]));todo.append((step[1],u))
        live={c};out={};pending=sorted(chosen)
        while pending:
            nxt=[];change=False
            for v,w in pending:
                if w in live:continue
                if v in live:out[w]=self.edges[v][w];live.add(w);change=True
                else:nxt.append((v,w))
            if not change:raise AssertionError('unrooted suffix')
            pending=nxt
        assert len(out)==self.cost(c,m)
        assert all(t in live for i,t in enumerate(self.E) if m>>i&1)
        return out


def verify(B,E,L,g,K,m):
    live=set(B);merges=0
    for v,r in g.items():
        a,b=r[1:];assert a in live and b in live and v not in live and eval_op(*r,L)==v
        merges+=int(a!=b and a not in B and b not in B);live.add(v)
    assert set(E)<=live and len(g)<=K and merges<=m
    return merges



def target_only(B,E,L,m,budget):
    """Exact zero-helper core selection. Each attained target costs one write.

    Saturate all unary target writes; then branch only on the next distinct
    target output, not its interchangeable producing recipes. This is a
    consequence quotient within the fixed target-only dictionary.
    """
    E=set(E);unary={v:[] for v in E};binary={v:[] for v in E}
    for a,b in combinations_with_replacement(sorted(B|E),2):
        budget.tick()
        for v,r in pair(a,b,L):
            if v in E:(binary if a!=b and a not in B and b not in B else unary)[v].append(r)
    memo={}
    def walk(H,k):
        budget.tick(states=1);key=(H,k)
        if key in memo:return memo[key]
        live=set(B)|set(H);prefix={};change=True
        while change:
            change=False
            for v in sorted(E-live):
                for r in unary[v]:
                    budget.tick()
                    if r[1] in live and r[2] in live:
                        prefix[v]=r;live.add(v);change=True;break
        if E<=live:memo[key]=prefix;return prefix
        if k:
            for v in sorted(E-live):
                for r in binary[v]:
                    budget.tick()
                    if r[1] in live and r[2] in live:
                        suffix=walk(frozenset((live-B)|{v}),k-1)
                        if suffix is not None:
                            ans={**prefix,v:r,**suffix};memo[key]=ans;return ans
                        break # all recipes for this output have the same future live set
        memo[key]=None;return None
    return walk(frozenset(),m)

def decide(B,E,L,K,m,states=250000,seconds=10,work=5000000):
    """Complete budget decision if uncapped; returns YES/NO/UNKNOWN + stats."""
    B=frozenset(B);E=frozenset(E)-B
    if not B or K<0 or m<0 or any(type(v) is not int or not 1<=v<=L for v in B|E):raise ValueError('invalid query')
    budget=Budget(states,seconds,work);memo={}
    def rec(T,K,m):
        budget.tick();budget.calls+=1
        if not T:return {}
        if K<len(T):return None
        key=(T,K,m)
        if key in memo:budget.memo_hits+=1;return memo[key]
        h=K-len(T)
        if h==0:
            g=target_only(B,T,L,m,budget)
            if g is not None:verify(B,T,L,g,K,m)
            memo[key]=g;return g
        # The exact propagation component is already available. A cap in
        # that component is not a proof of NO, including when m>0.
        budget.unary_calls+=1
        try:
            g,stats=unary_solve(B,T,L,h,node_cap=max(1,min(50000,budget.state_cap-budget.states)),time_cap=max(.001,min(1,budget.deadline-monotonic())))
            budget.tick(work=stats['inverse_incidences']+stats['dp_states']+stats['entry_values'],states=stats['joined_states']+stats['dp_states'])
        except TreeLimit as e:
            g=None;unknown=True
        else:unknown=False
        if g is not None:verify(B,T,L,g,K,m);memo[key]=g;return g
        if m==0:
            if unknown:raise Limit('propagation budget')
            memo[key]=None;return None
        candidates=cores(B,T,L,h,m,budget)
        if not candidates:
            if unknown:raise Limit('propagation budget')
            memo[key]=None;return None
        edges=suffix_graph(B,T,L,h,candidates,budget)
        profile=ReceiverProfile(edges,T,K,budget)
        # Only affordable receiver signatures become recursive prefix queries.
        # This is a joint target condition, not just individual reachability.
        jobs=[];E0=profile.E
        for (c,a,b),r in candidates.items():
            if c not in edges:continue
            for mask in range(1,1<<len(T)):
                budget.tick()
                U=frozenset(v for i,v in enumerate(E0) if mask>>i&1)
                if (a in U or b in U or (c in T and c not in U)):continue
                tail=profile.cost(c,mask);P=(T-U)|{a,b}
                if tail+1+len(P)>K:continue
                budget.tick(states=1)
                jobs.append((tail+1+len(P),-len(U),tail,c,a,b,mask,P,r))
        jobs.sort(key=lambda j:j[:7])
        for _,_,tail,c,a,b,mask,P,r in jobs:
            try:prefix=rec(P,K-tail-1,m-1)
            except Limit:
                unknown=True
                if monotonic()>=budget.deadline or budget.states>budget.state_cap or budget.work>budget.work_cap:raise
                continue
            if prefix is None:continue
            g=dict(prefix);g.setdefault(c,r)
            for v,rv in profile.tree(c,mask).items():g.setdefault(v,rv)
            g=trim(g,T);verify(B,T,L,g,K,m);memo[key]=g;return g
        if unknown:raise Limit('incomplete component')
        memo[key]=None;return None
    try:g=rec(E,K,m)
    except Limit as e:return 'UNKNOWN',None,{**budget.stats(),'reason':str(e)}
    return ('YES' if g is not None else 'NO'),g,budget.stats()
