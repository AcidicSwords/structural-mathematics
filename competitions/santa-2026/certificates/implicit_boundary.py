"""Implicit numerical universe: exact target-closed cut separation for Santa.

The unrestricted persistent-support lower bound never assumes a dictionary.
A finite master is solved exactly or reported UNKNOWN. A physical optimum
requires a legal realization attaining that lower bound.
"""
from collections import defaultdict
from time import monotonic

class Limit(Exception):
    pass

def outcomes(a,b,L):
    a,b=sorted((a,b))
    if a+b<=L:yield a+b,('+',a,b)
    if a<=L//b:yield a*b,('*',a,b)
    if a<b:yield b-a,('-',b,a)
    if b%a==0:yield b//a,('/',b,a)

def closure(starts,targets,helpers,L):
    """Rooted closure and exact boundary over the ENTIRE legal value interval."""
    starts=set(starts);targets=set(targets);allowed=starts|targets|set(helpers)
    if any(type(x) is not int or not 1<=x<=L for x in allowed):raise ValueError('out of bounds')
    live=set(starts);order=sorted(starts);graph={};frontier=set();i=0
    while i<len(order):
        a=order[i]
        for b in order[:i+1]:
            for v,r in outcomes(a,b,L):
                if v in live:continue
                if v in allowed:
                    live.add(v);order.append(v);graph[v]=r
                else:frontier.add(v)
        i+=1
    return live,graph,frozenset(frontier-live)

def reduce_cuts(cuts):
    out=[]
    for c in sorted(set(map(frozenset,cuts)),key=lambda x:(len(x),tuple(sorted(x)))):
        if not any(p<=c for p in out):out.append(c)
    return out

def master(cuts,prefer=(),node_cap=200000,time_cap=5.0):
    """Minimum transversal of acquired cuts; no arithmetic assumptions.

    Equal incidence columns are identified ONLY for this master. A future
    actual boundary may separate them. Superset columns dominate within
    the master; they are never deleted from the arithmetic universe.
    """
    cuts=reduce_cuts(cuts);prefer=set(prefer);n=len(cuts)
    if any(not c for c in cuts):return None,dict(nodes=0,cuts=n,variables=0,columns=0)
    col=defaultdict(int)
    for i,c in enumerate(cuts):
        for v in c:col[v]|=1<<i
    rep={}
    def priority(v):return (v not in prefer,v)
    for v,m in col.items():
        if m not in rep or priority(v)<priority(rep[m]):rep[m]=v
    # Delete dominated columns when the quotient is modest.
    masks=sorted(rep,key=lambda m:(-m.bit_count(),priority(rep[m])))
    if len(masks)<=4096:
        kept=[]
        for m in masks:
            if not any(m&k==m for k in kept):kept.append(m)
        masks=kept
    by=[[] for _ in cuts]
    for m in masks:
        x=m
        while x:
            k=x&-x;x-=k;by[k.bit_length()-1].append(m)
    deadline=monotonic()+time_cap;nodes=0;memo={0:()}
    def rec(U):
        nonlocal nodes
        if U in memo:return memo[U]
        nodes+=1
        if nodes>node_cap or monotonic()>deadline:raise Limit('master budget')
        # A residual cover with one column closes immediately.
        ids=[i for i in range(n) if U>>i&1]
        i=min(ids,key=lambda j:len(by[j]))
        # Different full columns with equal residual coverage are equivalent.
        choices={}
        for m in by[i]:
            c=m&U
            if c not in choices or priority(rep[m])<priority(rep[choices[c]]):choices[c]=m
        if U in choices:
            ans=(rep[choices[U]],);memo[U]=ans;return ans
        best=None
        for c,m in sorted(choices.items(),key=lambda q:(-q[0].bit_count(),priority(rep[q[1]]))):
            tail=rec(U&~c);a=(rep[m],)+tail
            if best is None or (len(a),sum(v not in prefer for v in a),a)<(len(best),sum(v not in prefer for v in best),best):best=a
            if len(best)==2:break # one-column case already excluded
        memo[U]=best;return best
    result=rec((1<<n)-1)
    if result is not None:assert all(set(result)&c for c in cuts)
    return result,dict(nodes=nodes,cuts=n,variables=len(col),columns=len(masks))

def solve(starts,targets,L,incumbent_helpers=(),max_iterations=100,node_cap=200000,seconds=10,layer_cap=150):
    """Unrestricted auxiliary-support optimum, or a valid lower bound + UNKNOWN.

    A capped master never advances the lower bound. A retained feasible
    witness must be independently replayed and scheduled before scoring.
    """
    starts=set(starts);targets=set(targets);incumbent_helpers=set(incumbent_helpers)-starts-targets
    cuts=[];regions=[];log=[];lower=0;deadline=monotonic()+seconds
    if not starts:raise ValueError("nonempty input required")
    def append(R,B):
        assert starts<=R and not targets<=R and not targets&B
        cuts.append(B);regions.append(sorted(R))
    def receipt(status,**extra):
        return dict(status=status,lower=lower,cuts=[sorted(x) for x in cuts],regions=regions,log=log,**extra)
    # Nested pooled target closures supply disjoint entry cuts. Stop before
    # admitting an oversized layer; actual closure is never truncated.
    granted=set();layers=0
    while monotonic()<deadline:
        live,g,b=closure(starts,targets,granted,L)
        if targets<=live:break
        append(live,b);layers+=1
        if not b:return receipt('IMPOSSIBLE')
        if len(live)+len(b)>layer_cap:break
        granted|=b
    lower=layers # all these cuts are pairwise disjoint by nesting
    for i in range(max_iterations):
        remaining=deadline-monotonic()
        if remaining<=0:break
        try:H,stat=master(cuts,incumbent_helpers,node_cap,remaining)
        except Limit:break
        if H is None:return receipt('IMPOSSIBLE')
        lower=max(lower,len(H));live,g,b=closure(starts,targets,H,L)
        log.append(dict(iteration=i,lower=lower,selected=len(H),attained_targets=len(live&targets),**stat))
        if targets<=live:
            assert len(set(g)-targets)==len(H)
            return receipt('OPTIMAL_PERSISTENT',helpers=list(H),graph=g)
        assert not (set(H)&b) and b not in cuts
        append(live,b)
        if not b:return receipt('IMPOSSIBLE')
    return receipt('UNKNOWN')

def validate_cut(starts,targets,L,cut):
    """For tiny domains only: check a cut by allowing all other integers."""
    live,_,_=closure(starts,targets,set(range(1,L+1))-set(cut),L)
    return not set(targets)<=live


def check_regions(starts,targets,L,receipt):
    """Verify every unrestricted cut from its actual finite region."""
    S=set(starts);T=set(targets)
    if len(receipt['cuts'])!=len(receipt['regions']):raise ValueError('missing cut region')
    for rr,bb in zip(receipt['regions'],receipt['cuts']):
        R=set(rr);B=set(bb)
        if not S<=R or T<=R or any(not 1<=v<=L for v in R):raise ValueError('invalid region')
        actual={v for a in R for b in R for v,_ in outcomes(a,b,L)}-R
        if B!=actual or B&T:raise ValueError('invalid target-closed boundary')
    return True


def private_signatures(starts,targets,helpers,L):
    """Acquire private-cut columns; a shorter persistent support must contain
    some new value hitting at least two private cuts IF all old helpers are
    indispensable. This is a necessary screen, not an improvement witness.
    """
    S=set(starts);T=set(targets);H=set(helpers)-S-T
    live,_,_=closure(S,T,H,L)
    if not T<=live:raise ValueError('invalid incumbent support')
    signatures=defaultdict(int);dispensable=[];cuts=0
    for h in sorted(H):
        R,_,B=closure(S,T,H-{h},L)
        if T<=R:dispensable.append(h);continue
        assert H&B=={h}
        for v in B-H:signatures[v]|=1<<cuts
        cuts+=1
    return dict(old_helpers=len(H),dispensable=dispensable,private_cuts=cuts,
                new_values=len(signatures),multiple=sum(m.bit_count()>=2 for m in signatures.values()),
                max_coverage=max((m.bit_count() for m in signatures.values()),default=0))
