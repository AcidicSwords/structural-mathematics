"""Exact one-dimensional integer arithmetic-grammar acquisition for Santa.

All sum/product incidences and coordinate equalities are acquired as roots
of degree <= 2 polynomials. Difference and exact division are inverse
orientations of those incidences on the positive integer domain.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt, lcm

from coordinate_optimizer import ancestors, closure, prune, replay, results, schedule, value
from support_bdd import acquire, ResourceLimit


def integer_roots(a, b, c):
    """Roots of a*s^2+b*s+c. None means identically zero."""
    if not a:
        if not b:
            return None if not c else ()
        return (-c//b,) if c % b == 0 else ()
    d = b*b-4*a*c
    if d < 0:
        return ()
    r = isqrt(d)
    if r*r != d:
        return ()
    return tuple(sorted({n//(2*a) for n in (-b-r,-b+r) if n % (2*a) == 0}))


def interval(forms, limit):
    lo, hi = -limit, limit
    for a,b in forms:
        if not 1 <= a <= limit:
            raise ValueError('chart origin outside value limit')
        if b > 0:
            lo=max(lo,-((a-1)//b)); hi=min(hi,(limit-a)//b)
        elif b < 0:
            lo=max(lo,-((limit-a)//(-b))); hi=min(hi,(a-1)//(-b))
    return lo,hi


class Fiber:
    """All grammar events, without enumerating the integer interval.

    A representative of the complement and every exceptional integer are
    sufficient even for arbitrary register schedules and recomputation.
    Each coordinate is a label; coincident labels denote the same value.
    """
    def __init__(self, forms, limit, parameters=None):
        self.forms=tuple(forms); self.limit=limit
        self.lo,self.hi=interval(forms,limit)
        self.parameters=None if parameters is None else frozenset(parameters)
        if self.parameters is not None and any(not self.lo<=s<=self.hi for s in self.parameters):
            raise ValueError("parameter outside chart")
        self.identities=[]; self.events=defaultdict(list)
        const=defaultdict(list); moving=[]
        for i,(a,b) in enumerate(self.forms):
            if b: moving.append(i)
            else: const[a].append(i)
        n=len(forms)
        def record(poly, relation):
            r=integer_roots(*poly)
            if r is None:
                self.identities.append(relation)
            else:
                for s in r:
                    if self.lo<=s<=self.hi and (self.parameters is None or s in self.parameters):self.events[s].append(relation)
        for i,j in combinations(range(n),2):
            a,b=forms[i]; c,d=forms[j]
            record((0,b-d,a-c),('=',i,j,-1))
        for i,j in combinations_with_replacement(range(n),2):
            a,b=forms[i]; c,d=forms[j]
            for op,p2,p1,p0 in (('+',0,b+d,a+c),('*',b*d,a*d+b*c,a*c)):
                if p2 or p1:
                    destinations=range(n)
                else:
                    destinations=(*const.get(p0,()),*moving)
                for k in destinations:
                    e,f=forms[k]
                    record((p2,p1-f,p0-e),(op,i,j,k))
        if self.parameters is not None:
            self.generic=None
            return
        self.generic=self.lo
        while self.generic<=self.hi and self.generic in self.events:
            self.generic+=1
        if self.generic>self.hi:self.generic=None

    def representatives(self):
        if self.parameters is not None:return sorted(self.parameters)
        return sorted(set(self.events)|({self.generic} if self.generic is not None else set()))

    def reachable_classes(self, starts, targets):
        """CR.01 first-entry closure lifted to all parameter classes at once.

        A Python integer bit is an actual parameter class. Every legal
        relation has exactly its truth-mask, and every value label has its
        attained-mask. Least fixed point is exact persistent reachability
        in every represented grammar, including coincidences.
        """
        reps=self.representatives(); full=(1<<len(reps))-1
        labels=defaultdict(list)
        for i,(a,b) in enumerate(self.forms):
            if not b:labels[a].append(i)
        if not (set(starts)|set(targets))<=set(labels):
            raise ValueError('start/target coordinates must remain fixed')
        masks={r:full for r in self.identities}
        for i,s in enumerate(reps):
            for r in self.events.get(s,()):masks[r]=masks.get(r,0)|(1<<i)
        live=[0]*len(self.forms)
        for a in starts:
            for i in labels[a]:live[i]=full
        rounds=0
        while True:
            rounds+=1;change=False
            for (op,i,j,k),m in masks.items():
                if op=='=':
                    q=(live[i]|live[j])&m
                    for u in (i,j):
                        if q&~live[u]:live[u]|=q;change=True
                else:
                    for u,v,w in ((k,i,j),(i,k,j),(j,k,i)):
                        q=live[v]&live[w]&m
                        if q&~live[u]:live[u]|=q;change=True
            if not change:break
        ok=full
        for t in targets:
            # The fixed labels for a target coincide identically.
            ok&=live[labels[t][0]]
        return [s for i,s in enumerate(reps) if ok>>i&1], rounds

    def dictionary(self,s):
        if not self.lo<=s<=self.hi or (self.parameters is not None and s not in self.parameters):raise ValueError('parameter outside chart')
        return tuple(a+b*s for a,b in self.forms)

    def recipes(self,s,starts):
        values=self.dictionary(s); recipes={v:set() for v in set(values)-set(starts)}
        for op,i,j,k in (*self.identities,*self.events.get(s,())):
            if op=='=':continue
            a,b,c=values[i],values[j],values[k]
            inv='-' if op=='+' else '/'
            for t,r in ((c,(op,a,b)),(a,(inv,c,b)),(b,(inv,c,a))):
                if t in recipes and t not in r[1:]:recipes[t].add(r)
        return recipes



def concrete_recipes(values, starts, limit):
    """Acquire only arithmetic edges internal to the supplied dictionary."""
    pool={v:set() for v in set(values)-set(starts)}
    for a,b in combinations_with_replacement(sorted(set(values)),2):
        for v,r in results(a,b,limit):
            if v in pool and v not in r[1:]:pool[v].add(r)
    return pool


def entry_classes(forms, starts, targets, limit):
    """Exact first-entry slicing, without acquiring the whole grammar arrangement.

    Any execution either stays in the constant dictionary, or first produces
    a nonconstant-coordinate value from two actually reachable constants.
    The latter forces a linear equality and thus a unique integer parameter.
    The returned constant grammar is an independent alternative; even if
    it already reaches the targets, the forced parameters may improve cost.
    """
    lo,hi=interval(forms,limit)
    fixed={a for a,b in forms if not b};moving=[(a,b) for a,b in forms if b]
    if not (set(starts)|set(targets))<=fixed:raise ValueError('unfixed boundary')
    pool=concrete_recipes(fixed,starts,limit)
    live,_=closure(starts,pool,set(pool),{})
    entry=set()
    for x,y in combinations_with_replacement(sorted(live),2):
        for v,_ in results(x,y,limit):
            if v in fixed:continue
            for a,b in moving:
                if (v-a)%b==0:
                    s=(v-a)//b
                    if lo<=s<=hi:entry.add(s)
    return pool,sorted(entry),len(live)

def charts(starts,targets,graph):
    """Acquire lines from proportional actual target derivative columns.

    Derivatives only propose directions. Reject moving products and moving
    denominators, then replay the exact affine coefficients at every gate.
    """
    d={v:{} for v in starts}; masks,ids=ancestors(starts,graph)
    for v,(op,a,b) in graph.items():
        ca,cb={'+':(1,1),'-':(1,-1),'*':(b,a),'/':(Q(1,b),-Q(a,b*b))}[op]
        r={k:ca*w for k,w in d[a].items()}
        for k,w in d[b].items():r[k]=r.get(k,0)+cb*w
        r[v]=1;d[v]={k:Q(w) for k,w in r.items() if w}
    groups=defaultdict(list)
    for p in graph:
        col=tuple(d[t].get(p,0) for t in targets)
        pivot=next((v for v in col if v),None)
        if pivot is not None:groups[tuple(Q(x)/pivot for x in col)].append((p,pivot))
    for group in groups.values():
        for (p,a),(q,b) in combinations(group,2):
            if masks[p]&ids[q] or masks[q]&ids[p]:continue
            slopes={v:Q(d[v].get(p,0)*b-d[v].get(q,0)*a) for v in graph}
            slopes={v:x for v,x in slopes.items() if x}
            if not slopes or any(t in slopes for t in targets):continue
            if any((op=='*' and x in slopes and y in slopes) or (op=='/' and y in slopes)
                   for v,(op,x,y) in graph.items() if v not in (p,q)):continue
            scale=lcm(*(s.denominator for s in slopes.values()))
            w={v:int(s*scale) for v,s in slopes.items()};g=gcd(*w.values());w={v:s//g for v,s in w.items()}
            for v,(op,x,y) in graph.items():
                if v in (p,q):continue
                dx,dy=w.get(x,0),w.get(y,0)
                expected={'+':dx+dy,'-':dx-dy,'*':x*dy+y*dx,'/':Q(dx,y)}[op]
                if w.get(v,0)!=expected:raise AssertionError('incorrect affine replay')
            yield (p,q),w



def search(starts,targets,limit,capacity,graph,chart_cap=3,representative_cap=10000,node_cap=400000):
    """First-entry acquisition, exact support on selected dictionaries, physical replay.

    Parameter generation is complete for each line. The cap on acquired
    charts and support/schedule heuristics prevent a global optimum claim.
    """
    best=None;stats=[];original=prune(graph,targets);graph=original
    candidates=list(charts(starts,targets,graph));D=tuple(dict.fromkeys((*starts,*graph)))
    candidates.sort(key=lambda item:(-len(item[1]),item[0]));cache={}
    for ports,d in candidates[:chart_cap]:
        forms=[(v,d.get(v,0)) for v in D];fixed,reps,root_count=entry_classes(forms,starts,targets,limit)
        lo,hi=interval(forms,limit)
        rec=dict(ports=ports,moving=len(d),interval=[lo,hi],first_entry_parameters=len(reps),fixed_reachable=root_count,tested=0,reachable=0,least_greedy=None,least_support=None)
        fiber=Fiber(forms,limit,parameters=reps)
        reached,rounds=fiber.reachable_classes(starts,targets)
        rec.update(reachable_classes=len(reached),closure_rounds=rounds)
        selected=sorted(reached,key=lambda s:(abs(s),s))[:representative_cap]
        ranked=[]
        def inspect(s,values,pool=None):
            key=frozenset(values);rec['tested']+=1
            if key not in cache:
                if pool is None:pool=concrete_recipes(key,starts,limit)
                rank={v:i for i,v in enumerate(values)}
                live,g=closure(starts,pool,set(pool),rank)
                if set(targets)<=live:cache[key]=prune(g,targets)
                else:cache[key]=None
            g=cache[key]
            if g is None:return
            rec['reachable']+=1
            rec['least_greedy']=len(g) if rec['least_greedy'] is None else min(rec['least_greedy'],len(g))
            ranked.append((len(g),s,key))
            attempt(g)
        def attempt(g):
            nonlocal best
            if len(g)>=len(original) or (best is not None and len(g)>=len(best)):return
            program=schedule(g,starts,targets,limit,capacity,list(g))
            if program is not None:best=program
        inspect(None,tuple(v for v,_ in forms if not d.get(v,0)),fixed)
        for s in selected:inspect(s,fiber.dictionary(s),fiber.recipes(s,starts))
        # Do not re-solve the same origin dictionary on every affine line.
        for _,s,key in sorted(ranked,key=lambda z:(z[0],z[1] is None,abs(z[1] or 0)))[:3]:
            if key==frozenset(D):continue
            recipes=concrete_recipes(key,starts,limit)
            try:support,*_=acquire(starts,targets,recipes,node_cap=node_cap)
            except (ResourceLimit,RecursionError):continue
            if support is None:continue
            rec['least_support']=len(support) if rec['least_support'] is None else min(rec['least_support'],len(support))
            live,g=closure(starts,recipes,support,{})
            if not set(targets)<=live:raise AssertionError('support replay')
            attempt(prune(g,targets))
        stats.append(rec)
    if best is not None:replay(starts,targets,limit,capacity,best)
    return best,dict(charts_discovered=len(candidates),charts_tested=stats)
