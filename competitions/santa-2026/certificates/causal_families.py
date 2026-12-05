"""Implicit, many-component rooted acquisition by conditional closure.

A reduced sparse MDD represents Boolean functions on root assignments.
Unmentioned coordinates remain free; explicit arcs are integer equalities,
not independent Boolean literals. Numeric label acquisition is lazy and
only a conjunction of compatible attained supports can enable an operation.
No entry permutations or expanded rational compositions are constructed.
"""
from collections import Counter
from functools import lru_cache
from math import prod
from time import monotonic
from implicit_boundary import closure, outcomes
from joint_core import at, inv, values, small_domain


class Limit(Exception):
    pass


class Residuals:
    """Canonical finite-exception functions on an ordered integer product.

    Each node (i, default, exceptions) has one residual for all unlisted
    integers. The default is meaningful on the infinite extension of each
    coordinate domain, even if a particular bounded chart excludes it.
    Terminal 0/1 = false/true. Every nonterminal child is at a later level.
    """
    def __init__(self, n, tick=lambda n=1:None, node_cap=100000):
        self.n=n;self.tick=tick;self.cap=node_cap
        self.nodes=[(n,0,()),(n,1,())];self.unique={};self.cache={}
        self.calls=0;self.hits=0

    def node(self,i,default,edges):
        E=tuple(sorted((v,c) for v,c in edges.items() if c!=default))
        if not E:return default
        key=(i,default,E)
        if key in self.unique:return self.unique[key]
        self.tick()
        if len(self.nodes)>=self.cap:raise Limit('residual node cap')
        assert all(self.nodes[c][0]>i for _,c in E) and self.nodes[default][0]>i
        out=len(self.nodes);self.nodes.append(key);self.unique[key]=out
        return out

    def atom(self,i,v):
        return self.node(i,0,{v:1})

    def one_of(self,i,vs):
        return self.node(i,0,dict.fromkeys(vs,1))

    def apply(self,op,a,b):
        if op in ('and','or') and a>b:a,b=b,a
        if op=='and':
            if a==0 or b==0:return 0
            if a==1:return b
            if b==1 or a==b:return a
        elif op=='or':
            if a==1 or b==1:return 1
            if a==0:return b
            if b==0 or a==b:return a
        elif op=='diff':
            if a==0 or b==1 or a==b:return 0
            if b==0:return a
        else:raise ValueError('unknown Boolean operation')
        self.calls+=1;k=(op,a,b)
        if k in self.cache:self.hits+=1;return self.cache[k]
        self.tick()
        if len(self.cache)>=self.cap*8:raise Limit('residual apply cache cap')
        i=min(self.nodes[a][0],self.nodes[b][0]);assert i<self.n
        da,ea=(self.nodes[a][1],dict(self.nodes[a][2])) if self.nodes[a][0]==i else (a,{})
        db,eb=(self.nodes[b][1],dict(self.nodes[b][2])) if self.nodes[b][0]==i else (b,{})
        self.tick(len(ea.keys()|eb.keys()))
        d=self.apply(op,da,db)
        out=self.node(i,d,{v:self.apply(op,ea.get(v,da),eb.get(v,db)) for v in ea.keys()|eb.keys()})
        self.cache[k]=out;return out

    def either(self,a,b):return self.apply('or',a,b)
    def both(self,a,b):return self.apply('and',a,b)
    def minus(self,a,b):return self.apply('diff',a,b)

    def child(self,a,i,v):
        level,default,E=self.nodes[a]
        if level>i:return a
        assert level==i
        return dict(E).get(v,default)

    def eval(self,a,x):
        for i,v in enumerate(x):a=self.child(a,i,v)
        assert a in (0,1)
        return bool(a)

    def pick(self,a,domains,prefer=()):
        """One actual assignment from the finite acquired root banks."""
        prefer=set(prefer)
        @lru_cache(None)
        def go(i,u):
            self.tick()
            if not u:return None
            if i==self.n:return ()
            for v in sorted(domains[i],key=lambda v:(v not in prefer,v)):
                self.tick();tail=go(i+1,self.child(u,i,v))
                if tail is not None:return (v,)+tail
            return None
        return go(0,a)

    def count(self,a,domains):
        """Exact number of represented assignments, not enumeration."""
        @lru_cache(None)
        def go(i,u):
            if not u:return 0
            if u==1:return prod(len(d) for d in domains[i:])
            if i==self.n:raise AssertionError('unbound residual')
            level,default,E=self.nodes[u]
            if level>i:return len(domains[i])*go(i+1,u)
            # Aggregate the whole default class with its multiplicity.
            edges={v:c for v,c in E if v in domains[i]}
            return (len(domains[i])-len(edges))*go(i+1,default)+sum(go(i+1,c) for c in edges.values())
        return go(0,a)

    def finite(self,a,domains):
        """Canonical restriction to the *actual* finite root banks.

        The default is the residual at the smallest admitted root. Two
        codes are equal iff their functions agree on the bank product.
        No ambient product is acquired; recurse on existing residuals.
        """
        if any(not d for d in domains):return 0
        @lru_cache(None)
        def go(u):
            self.tick()
            if u<2:return u
            i,default,E=self.nodes[u];E=dict(E)
            self.tick(len(domains[i]))
            children={v:go(E.get(v,default)) for v in domains[i]}
            return self.node(i,children[min(children)],children)
        return go(a)

    def boundary(self,a,domains,k):
        """Exact receiver residuals after k root coordinates, with actual
        prefix representatives and multiplicities. Input a is finite().
        This is a deterministic contextual quotient, not a linear span.
        """
        states={a:(1,())}
        for i in range(k):
            nxt={}
            for u,(n,rep) in states.items():
                for v in sorted(domains[i]):
                    self.tick();w=self.child(u,i,v)
                    m,r=nxt.get(w,(0,rep+(v,)))
                    nxt[w]=(m+n,min(r,rep+(v,)))
            states=nxt
        return states

    def separator(self,a,b,domains,k):
        """An actual suffix separating unequal finite residuals (or None)."""
        z=self.either(self.minus(a,b),self.minus(b,a))
        @lru_cache(None)
        def go(u,i):
            self.tick()
            if not u:return None
            if i==self.n:return ()
            for v in sorted(domains[i]):
                tail=go(self.child(u,i,v),i+1)
                if tail is not None:return (v,)+tail
            return None
        return go(z,k)

    def scope(self,a):
        return frozenset(self.nodes[u][0] for u in self.live([a]) if u>=2)

    def exists(self,a,i,domains):
        """Boolean existential abstraction over one actual root bank."""
        if not domains[i]:return 0
        @lru_cache(None)
        def go(u):
            self.tick();j,d,E=self.nodes[u]
            if j>i:return u
            if j==i:
                ee={v:c for v,c in E if v in domains[i]}
                z=d if len(ee)<len(domains[i]) else 0
                for c in set(ee.values()):z=self.either(z,c)
                return z
            return self.node(j,go(d),{v:go(c) for v,c in E})
        return go(a)

    def solve_factors(self,fs,domains,prefer=()):
        """Exact source-bank bucket contraction; never form the full product.

        A variable is forgotten only after joining every remaining factor
        in its actual scope. Retain the pre-forget bucket for witness lift.
        All factors have been reduced on the SAME finite root banks.
        """
        stat=dict(buckets=0,peak_interface=0,peak_bucket_nodes=0,peak_factors=0)
        if any(not d for d in domains):return None,stat
        factors={self.finite(u,domains) for u in fs};factors.discard(1)
        if 0 in factors:return None,stat
        scopes={u:self.scope(u) for u in factors};todo=set(range(self.n));trace=[]
        while todo:
            stat['peak_factors']=max(stat['peak_factors'],len(factors))
            def select(i):
                scope=set().union(*(scopes[u] for u in factors if i in scopes[u]))
                scope.discard(i)
                return len(scope),prod(len(domains[j]) for j in scope),i
            i=min(todo,key=select);todo.remove(i)
            bucket={u for u in factors if i in scopes[u]};u=1
            for v in sorted(bucket):
                self.tick();u=self.both(u,v)
                if not u:return None,stat
            stat['buckets']+=1
            stat['peak_interface']=max(stat['peak_interface'],len(self.scope(u)-{i}))
            stat['peak_bucket_nodes']=max(stat['peak_bucket_nodes'],len(self.live([u])))
            trace.append((i,u));factors-=bucket
            w=self.exists(u,i,domains)
            if not w:return None,stat
            if w!=1:factors.add(w);scopes[w]=self.scope(w)
        assert not factors
        x=[min(d) for d in domains];pref=set(prefer)
        for i,u in reversed(trace):
            for v in sorted(domains[i],key=lambda v:(v not in pref,v)):
                self.tick();x[i]=v
                if self.eval(u,x):break
            else:raise AssertionError('existential lift failed')
        assert all(self.eval(u,x) for u in fs)
        return tuple(x),stat

    def live(self,roots):
        seen=set();todo=list(roots)
        while todo:
            u=todo.pop()
            if u in seen:continue
            seen.add(u)
            if u>=2:
                _,d,E=self.nodes[u];todo.append(d);todo.extend(c for v,c in E)
        return seen

    def width(self,roots):
        return dict(Counter(self.nodes[u][0] for u in self.live(roots) if u>=2))


class Family:
    def __init__(self,B,T,F,L,C,seconds=5,work=1000000,node_cap=100000,tick=lambda n=1:None):
        self.B=frozenset(B);self.T=frozenset(T)-self.B;self.F=frozenset(F);self.K=self.B|self.T|self.F
        self.C=tuple(tuple(c) for c in C);self.L=L;self.r=len(C)
        if not B or self.F&(self.B|self.T) or any(not 1<=v<=L for v in self.K):raise ValueError('invalid fixed carrier')
        if any(not c or len(set(c))!=len(c) for c in C):raise ValueError('invalid components')
        self.work=0;self.cap=work;self.deadline=monotonic()+seconds;self.outer_tick=tick
        self.dd=Residuals(self.r,self.tick,node_cap);self.domains=[{} for _ in C]
        self.admission={};self.valid_cache={};self.reached={};self.delta={};self.rounds=0;self.pairs=0;self.joins=0;self.outputs=0;self.models=0;self.collisions=0;self.collision_clauses=0;self.satisfying=0;self.max_live=0;self.goal=0;self.factors=[];self.bucket_runs=0;self.bucket_stats={};self.blockers=set()
        self.inverse=tuple(tuple(inv(f) for f in c) for c in C)
        self.explicit={};self.finite_labels={};self.free=[]
        # A small integral chart domain is a sound complete bank, not an
        # attainment grant. Large domains remain lazily source-acquired.
        for i,c in enumerate(self.C):
            self.tick();I=small_domain(c,L)
            if I is None:self.free.append(i);continue
            self.explicit[i]=I
            for x in I:
                H=self.chart(i,x)
                if H is None:continue
                self.domains[i][x]=H
                for v in H:
                    self.finite_labels.setdefault(v,{}).setdefault(i,set()).add(x)
        for v,groups in self.finite_labels.items():
            a=0
            for i,X in groups.items():a=self.dd.either(a,self.dd.one_of(i,X))
            if not self.free:self.admission[v]=a

    def tick(self,n=1):
        self.work+=n;self.outer_tick(n)
        if self.work>self.cap or monotonic()>=self.deadline:raise Limit('family acquisition cap')

    def chart(self,i,x):
        key=(i,x)
        if key not in self.valid_cache:
            self.tick(len(self.C[i]));H=values(self.C[i],x,self.L)
            self.valid_cache[key]=H if H is not None and not H&self.K else None
        return self.valid_cache[key]

    def at_label(self,i,v):
        """Return all legal root preimages of v in this component."""
        X=set()
        for f in self.inverse[i]:
            self.tick();x=at(f,v,self.L)
            if x is not None and x not in X and self.chart(i,x) is not None:X.add(x)
        return X

    def allow(self,v):
        if v in self.K:return 1
        if v in self.admission:return self.admission[v]
        if not self.free:return 0
        a=0
        for i,X in self.finite_labels.get(v,{}).items():a=self.dd.either(a,self.dd.one_of(i,X))
        for i in self.free:
            X=self.at_label(i,v)
            if X:
                for x in X:self.domains[i][x]=self.chart(i,x)
                a=self.dd.either(a,self.dd.one_of(i,X))
        self.admission[v]=a;return a

    def receiver_factors(self):
        """All paid labels attained, not just numerical first-hit equations.

        Keep a conjunction of functions instead of materializing a full
        joint receiver. Individual factors share the same root variables.
        """
        D=self.dd;fs=[]
        for v in sorted(self.T|self.F):
            u=self.reached.get(v,0)
            if not u:return [0]
            fs.append(u)
        for i,bank in enumerate(self.domains):
            H=0
            for x,V in bank.items():
                self.tick();u=D.atom(i,x)
                for v in V:
                    u=D.both(u,self.reached.get(v,0))
                    if not u:break
                H=D.either(H,u)
            if not H:return [0]
            fs.append(H)
        return fs

    def receiver(self):
        D=self.dd;G=1
        for u in self.receiver_factors():G=D.both(G,u)
        return G

    def assignment(self,G,all_placements=False,prefer=()):
        """Reject an entire pair collision fiber, not individual full models."""
        D=self.dd;out={}
        # All roots appear in receiver clauses, so finite banks suffice.
        while G:
            self.tick();x=D.pick(G,self.domains,prefer)
            if x is None:break
            self.models+=1;H=[self.domains[i][a] for i,a in enumerate(x)];bad=False
            for i in range(self.r):
                for j in range(i):
                    common=H[i]&H[j]
                    if common:
                        self.collisions+=1
                        # Same shared numerical label can arise through a
                        # different root in either component. Exclude all.
                        v=min(common)
                        Xi=self.at_label(i,v);Xj=self.at_label(j,v)
                        q=D.both(D.one_of(i,Xi),D.one_of(j,Xj));G=D.minus(G,q)
                        self.collision_clauses+=1;bad=True;break
                if bad:break
            if bad:continue
            U=set().union(*H) if H else set();self.tick((len(self.K)+len(U))**2)
            live,g,_=closure(self.B,self.T,self.F|U,self.L)
            assert self.K|U<=live,'conditional support failed independent replay'
            self.satisfying+=1;out[x]=g
            if not all_placements:return out
            # Literal enumeration is a TEST mode only. Remove this exact
            # point, retaining the rest of the shared relation.
            q=1
            for i,v in enumerate(x):q=D.both(q,D.atom(i,v))
            G=D.minus(G,q)
        return out

    def factor_assignment(self,fs,prefer=()):
        """Feasibility via exact bucket separators; learn collisions as
        root-local residual factors. No full model product or order scan.
        """
        D=self.dd;self.factors=fs
        if 0 in fs or any(not d for d in self.domains):return {}
        while True:
            self.bucket_runs+=1
            x,st=D.solve_factors([*fs,*self.blockers],self.domains,prefer)
            for k,v in st.items():self.bucket_stats[k]=max(v,self.bucket_stats.get(k,0))
            if x is None:return {}
            self.models+=1;H=[self.domains[i][a] for i,a in enumerate(x)];bad=False
            for i in range(self.r):
                for j in range(i):
                    common=H[i]&H[j]
                    if common:
                        v=min(common);Xi=self.at_label(i,v);Xj=self.at_label(j,v)
                        q=D.both(D.one_of(i,Xi),D.one_of(j,Xj));self.blockers.add(D.minus(1,q))
                        self.collisions+=1;self.collision_clauses+=1;bad=True;break
                if bad:break
            if bad:continue
            U=set().union(*H) if H else set();self.tick((len(self.K)+len(U))**2)
            live,g,_=closure(self.B,self.T,self.F|U,self.L)
            assert self.K|U<=live,'factor support failed independent replay'
            self.satisfying+=1;return {x:g}

    def run(self,all_placements=False,prefer=()):
        """Synchronous semi-naive closure, exact if resource caps do not fire.

        Each wave uses only previous-wave attained values. The new support
        of a gate uses a delta operand, hence no replay of entry chronology.
        All worlds have at most |K|+sum |C_i| allowed values. Consequently
        that many waves suffice, irrespective of L and expression degrees.
        """
        D=self.dd;self.tick(len(self.K)**2)
        R,_,_=closure(self.B,self.T,self.F,self.L)
        self.reached=dict.fromkeys(R,1);self.delta=dict(self.reached)
        # All placements require a saturated fixed point; decision may stop
        # as soon as a complete rooted world has been independently replayed.
        n=len(self.K)+sum(map(len,self.C))
        while self.delta:
            self.rounds+=1
            assert self.rounds<=n+1,'closure height exceeded'
            S=self.reached;dS=self.delta;new={};keys=tuple(S)
            self.max_live=max(self.max_live,len(S))
            for a,da in dS.items():
                for b in keys:
                    if b in dS and b<a:continue
                    self.pairs+=1;self.tick()
                    u=D.both(da,S[b])
                    if a!=b and b in dS:u=D.either(u,D.both(S[a],dS[b]))
                    if not u:continue
                    self.joins+=1
                    for c,_ in outcomes(a,b,self.L):
                        self.outputs+=1;self.tick()
                        old=D.either(S.get(c,0),new.get(c,0))
                        if old==1:continue
                        fresh=D.minus(u,old)
                        if not fresh:continue
                        v=D.both(fresh,self.allow(c))
                        if v:new[c]=D.either(new.get(c,0),v)
            self.delta=new
            for c,u in new.items():S[c]=D.either(S.get(c,0),u)
            # Receiver acquisition requires each component to have at least
            # one actual entry; a bank can be empty for an impossible chart.
            if all(self.domains) and all(v in S for v in self.T|self.F):
                if not all_placements:
                    out=self.factor_assignment(self.receiver_factors(),prefer=prefer)
                    if out:return out
        if not all_placements:return self.factor_assignment(self.receiver_factors(),prefer=prefer)
        self.goal=self.receiver()
        return self.assignment(self.goal,all_placements,prefer)

    def stats(self):
        D=self.dd;rr=[*self.factors,*self.blockers,self.goal];live=D.live([*self.reached.values(),*rr]);width=D.width([*self.reached.values(),*rr])
        return dict(work=self.work,rounds=self.rounds,values=len(self.reached),pairs=self.pairs,compatible_pairs=self.joins,outputs=self.outputs,
                    root_banks=[len(x) for x in self.domains],explicit_domains=len(self.explicit),potential_worlds=prod(len(x) for x in self.domains),
                    nodes=len(D.nodes),live_nodes=len(live),width=width,apply_calls=D.calls,apply_hits=D.hits,
                    models=self.models,collisions=self.collisions,collision_clauses=self.collision_clauses,witnesses=self.satisfying,
                    receiver_nodes=len(D.live(rr)),bucket_runs=self.bucket_runs,**self.bucket_stats)


def solve(B,T,F,L,C,seconds=5,work=1000000,node_cap=100000,tick=lambda n=1:None,all_placements=False,prefer=()):
    f=None
    try:
        f=Family(B,T,F,L,C,seconds,work,node_cap,tick)
        out=f.run(all_placements,prefer)
    except Limit as e:return 'UNKNOWN',{},({} if f is None else f.stats())|{'reason':str(e)}
    return ('YES' if out else 'NO'),out,f.stats()
