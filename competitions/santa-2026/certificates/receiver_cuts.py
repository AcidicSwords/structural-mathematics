"""Receiver-directed arithmetic factor acquisition on a contracted chart.

The master stores necessary cut factors, never conditional supports for all
reachable integers. A finite label cut is acquired by inverse arithmetic at
its required outputs. An unacquired root bank is represented by the default
class 0; concrete numerical cuts refine that class by exact inverse images.
Every returned model is checked against actual rooted closure. No capped
search is a negative certificate.
"""
from collections import defaultdict
from itertools import combinations_with_replacement
from time import monotonic
from math import prod
from causal_families import Residuals, Limit
from joint_core import at, inv, values, small_domain, anchors, relations, mul, eq
from fork_equations import roots
from implicit_boundary import closure, outcomes


def partners(t,a,L):
    """Complete inverse operands for a first write of t distinct from a."""
    if t==a:return ()
    b={t-a,a-t,a+t,a*t}
    if t%a==0:b.add(t//a)
    if a%t==0:b.add(a//t)
    return tuple(v for v in b if 1<=v<=L and v!=t)


class ReceiverCuts:
    def __init__(self,B,T,F,L,C,seconds=5,work=1000000,node_cap=100000,tick=lambda n:None,
                 prefer=(),force_lazy=False,seed=True):
        self.B=frozenset(B);self.T=frozenset(T)-self.B;self.F=frozenset(F);self.K=self.B|self.T|self.F
        self.C=tuple(tuple(c) for c in C);self.L=L;self.r=len(C)
        if not B or self.F&(self.B|self.T) or any(type(v) is not int or not 1<=v<=L for v in self.K):raise ValueError('invalid carrier')
        if any(not c or len(set(c))!=len(c) for c in C):raise ValueError('invalid chart')
        self.cap=work;self.deadline=monotonic()+seconds;self.outer_tick=tick;self.work=0;self.prefer=frozenset(prefer)
        self.dd=Residuals(self.r,self.tick,node_cap);self.banks=[{} for _ in C];self.explicit=[]
        self.ic=tuple(tuple(inv(f) for f in c) for c in C);self.vcache={};self.pcache={}
        self.factors=set();self.regions=set();self.numeric_regions=set();self.collisions=set();self.point_blockers=set()
        self.models=self.replays=self.cut_queries=self.inverse_probes=self.matches=self.master_runs=self.boundary_pairs=0
        self.first_write_cuts=self.numeric_cuts=self.label_cuts=self.shrink_steps=self.identity_cuts=0
        self.max_bucket={};self.labels=[(None,v) for v in sorted(self.K)]
        self.labels += [(i,f) for i,c in enumerate(C) for f in c]
        self.fixed_ids={v:i for i,(j,v) in enumerate(self.labels) if j is None}
        self.seed=seed;self.seen_labels=set();self.lcache={};self.dynamic_targets=[];self.dynamic_calls=0;self.dynamic_edges=0;self.dynamic_cache={}
        for i,c in enumerate(C):
            self.tick();I=None if force_lazy else small_domain(c,L)
            self.explicit.append(I is not None)
            if I is not None:
                for x in I:self.add_root(i,x)
            else:
                # A preferred incumbent is only a proposal; no value is
                # initially attained except B, and the default class stays.
                for v in self.prefer:self.preimages(i,v)

    def tick(self,n=1):
        self.work+=n;self.outer_tick(n)
        if self.work>self.cap or monotonic()>=self.deadline:raise Limit('receiver-directed acquisition cap')

    def valid_root(self,i,x):
        key=(i,x)
        if key not in self.vcache:
            self.tick(len(self.C[i]));H=values(self.C[i],x,self.L)
            self.vcache[key]=H if H is not None and not H&self.K else None
        return self.vcache[key]

    def add_root(self,i,x):
        H=self.valid_root(i,x)
        if H is not None:self.banks[i][x]=H
        return H

    def preimages(self,i,v):
        key=(i,v)
        if key in self.pcache:return self.pcache[key]
        X=set()
        for f in self.ic[i]:
            self.tick();x=at(f,v,self.L)
            if x is not None and (not self.explicit[i] or x in self.banks[i]) and self.add_root(i,x) is not None:X.add(x)
        self.pcache[key]=X;return X

    def domains(self):
        return [set(H) if e else set(H)|{0} for H,e in zip(self.banks,self.explicit)]

    def clause(self,a):
        if a==1:self.identity_cuts+=1;return
        self.factors.add(a)

    def label_values(self,k):
        """Exact value support for a single actual label on a finite bank."""
        if k in self.lcache:return self.lcache[k]
        i,f=self.labels[k]
        if i is None:out={f:1}
        else:
            out={}
            for x in self.banks[i]:
                self.tick();v=at(f,x,self.L);assert v is not None
                assert v not in out # invertibility of each label map
                out[v]=self.dd.atom(i,x)
        self.lcache[k]=out;return out

    def index(self,ks):
        out={};D=self.dd
        for k in ks:
            for v,a in self.label_values(k).items():
                self.tick();out[v]=D.either(out.get(v,0),a)
        return out

    def label_factor(self,U):
        """Inverse join: OR of the actual gates crossing the omitted labels.

        No output outside the demanded label index is acquired, nor any
        conditional reachability support. Within each gate, root assignments
        are joined, never treated as independent copies of the same root.
        """
        U=frozenset(U);assert U and not U&{self.fixed_ids[v] for v in self.B}
        self.cut_queries+=1;D=self.dd
        outside=self.index(U);inside=self.index(set(range(len(self.labels)))-U)
        self.seen_labels.update(outside);q=0
        # For large output cuts use a forward hash join into that exact
        # receiver index. Do not create any off-receiver value support.
        if len(outside)*len(inside)>len(inside)*(len(inside)+1)//2:
            for a,b in combinations_with_replacement(sorted(inside),2):
                self.inverse_probes+=1;self.tick();s=D.both(inside[a],inside[b])
                if not s:continue
                for t,_ in outcomes(a,b,self.L):
                    if t in outside:
                        self.matches+=1;q=D.either(q,D.both(s,outside[t]))
                        if q==1:return q
        else:
            for t,ot in outside.items():
                for a,ia in inside.items():
                    self.inverse_probes+=1;self.tick()
                    if a==t:continue
                    s=D.both(ot,ia)
                    if not s:continue
                    for b in partners(t,a,self.L):
                        if b<a or b not in inside:continue
                        self.matches+=1;q=D.either(q,D.both(s,inside[b]))
                        if q==1:return q
        return q

    def learn_label(self,U):
        U=frozenset(U)
        if U in self.regions:raise AssertionError('duplicate failed label cut')
        self.regions.add(U);a=self.label_factor(U);self.clause(a);self.label_cuts+=1
        return a

    def seed_fixed(self):
        # All noninitial fixed labels must have a first producer. If they
        # have a fixed-only recipe, the necessary singleton cut is trivial.
        for t in sorted(self.T|self.F):
            self.tick();K=self.K-{t}
            if any(any(b in K for b in partners(t,a,self.L)) for a in K):continue
            self.learn_label({self.fixed_ids[t]});self.first_write_cuts+=1

    def seed_lazy(self):
        # The fixed-output incidence disjunction has only unary or binary
        # root scopes. Acquire the exact unary alternatives now. Pair
        # alternatives remain partial bijections; unknown-unknown edges
        # are optimistic, never treated as actual witnesses.
        for t in sorted(self.T|self.F):
            K=self.K-{t}
            if any(any(b in K for b in partners(t,a,self.L)) for a in K):continue
            X=anchors(t,self.K,self.L);R=relations(t);unary=0
            for i,c in enumerate(self.C):
                U=set()
                for v in X:U.update(self.preimages(i,v))
                for f,g in combinations_with_replacement(c,2):
                    if f==g:continue
                    for r in R:
                        self.tick();zs=roots(eq(g,mul(r,f)),1,self.L)
                        if zs is None:unary=1;break
                        for x in zs:
                            if (not self.explicit[i] or x in self.banks[i]) and self.add_root(i,x) is not None:U.add(x)
                    if unary==1:break
                if unary==1:break
                unary=self.dd.either(unary,self.dd.one_of(i,U))
            if unary!=1:self.dynamic_targets.append((t,unary,R))

    def dynamic_pair(self,t,i,j,R):
        # Abstract each exact projective pair relation on the current banks.
        # A concrete/concrete row is exact; a known/unseen row is possible
        # only if its forced partner is a valid root not yet in that bank.
        # The unseen/unseen case is deliberately an overapproximation.
        key=(t,i,j,tuple(sorted(self.banks[i])),tuple(sorted(self.banks[j])))
        if key in self.dynamic_cache:return self.dynamic_cache[key]
        D=self.dd;edges=defaultdict(set)
        trans={mul(inv(g),mul(r,f)) for f in self.C[i] for g in self.C[j] for r in R}
        for z in trans:
            zi=inv(z)
            for x in self.banks[i]:
                self.tick();y=at(z,x,self.L)
                if y in self.banks[j]:edges[x].add(y)
                elif y is not None and not self.explicit[j] and self.valid_root(j,y) is not None:edges[x].add(0)
            if not self.explicit[i]:
                for y in self.banks[j]:
                    self.tick();x=at(zi,y,self.L)
                    if x is not None and x not in self.banks[i] and self.valid_root(i,x) is not None:edges[0].add(y)
        if not self.explicit[i] and not self.explicit[j]:edges[0].add(0)
        self.dynamic_edges+=sum(map(len,edges.values()));q=0
        for x,Y in edges.items():q=D.either(q,D.both(D.atom(i,x),D.one_of(j,Y)))
        self.dynamic_cache[key]=q;return q

    def target_factors(self):
        D=self.dd;out=[]
        for t,u,R in self.dynamic_targets:
            self.dynamic_calls+=1
            for i in range(self.r):
                for j in range(i+1,self.r):u=D.either(u,self.dynamic_pair(t,i,j,R))
            out.append(u)
        return out

    def numeric_factor(self,R,P):
        """Universal numerical cut, including the conditional stay case.

        If all required labels are already in R, no crossing is necessary.
        Otherwise an actual first crossing must write an allowed boundary
        value. Each finite inverse image is acquired before solving master.
        """
        D=self.dd;entry=0;stay=int(self.K<=R)
        if P&self.K:entry=1 # R need not be a target-closed region in general.
        for i in range(self.r):
            cross=set();inside=set()
            for v in P:cross|=self.preimages(i,v)
            entry=D.either(entry,D.one_of(i,cross))
            if stay:
                # The root is itself a map in the chart; nevertheless
                # invert every label for a general supplied representation.
                X=set()
                for v in R:X|=self.preimages(i,v)
                inside={x for x in X if self.banks[i][x]<=R}
                stay=D.both(stay,D.one_of(i,inside))
        return D.either(stay,entry)

    def learn_numeric(self,R,P):
        R=frozenset(R);assert self.B<=R
        if R in self.numeric_regions:raise AssertionError('duplicate failed numeric cut')
        self.numeric_regions.add(R);a=self.numeric_factor(R,P);self.clause(a);self.numeric_cuts+=1
        return a

    def collision(self,i,j,v):
        k=(min(i,j),max(i,j),v)
        if k in self.collisions:raise AssertionError('duplicate collision')
        self.collisions.add(k);D=self.dd
        a=D.both(D.one_of(i,self.preimages(i,v)),D.one_of(j,self.preimages(j,v)))
        self.clause(D.minus(1,a))

    def concrete_values(self,x):
        return tuple(v if i is None else at(v,x[i],self.L) for i,v in self.labels)

    def shrink(self,U,vs):
        """Acquire a smaller actual trap by granting omitted labels in a
        relaxation. All labels are paid and demanded in this fixed chart.
        The resulting cut is not an executable prefix.
        """
        V=set(vs);I={v:k for k,v in enumerate(vs)};G={v:[] for v in V};self.tick(len(V)**2)
        for a,b in combinations_with_replacement(sorted(V),2):
            for v,_ in outcomes(a,b,self.L):
                if v in V and v not in (a,b):G[v].append({I[a],I[b]})
        # A single label lacking ANY recipe is the strongest small cut.
        for k in sorted(U):
            if not G[vs[k]]:return {k}
        U=set(U)
        for k in sorted(U):
            if k not in U or len(U)<=1:continue
            W=U-{k};change=True
            while change:
                change=False
                for j in tuple(W):
                    self.tick(len(G[vs[j]])+1)
                    if any(not (r&W) for r in G[vs[j]]):W.remove(j);change=True
            if W:U=W;self.shrink_steps+=1
        return U

    def run(self,all_placements=False):
        D=self.dd;out={}
        if self.seed:
            if all(self.explicit):self.seed_fixed()
            else:self.seed_lazy()
        while True:
            self.tick();self.master_runs+=1
            x,st=D.solve_factors([*self.factors,*self.target_factors()],self.domains(),self.prefer)
            for k,v in st.items():self.max_bucket[k]=max(v,self.max_bucket.get(k,0))
            if x is None:return out
            self.models+=1;Hs=[self.banks[i][v] if v else frozenset() for i,v in enumerate(x)]
            bad=False
            for i,H in enumerate(Hs):
                for j in range(i):
                    if common:=H&Hs[j]:self.collision(i,j,min(common));bad=True;break
                if bad:break
            if bad:continue
            H=set().union(*Hs);V=self.K|H;self.replays+=1;self.tick(len(V)**2)
            R,g,P=closure(self.B,self.T,self.F|H,self.L)
            if V<=R and all(x):
                out[x]=g
                if not all_placements:return out
                a=1
                for i,v in enumerate(x):a=D.both(a,D.atom(i,v))
                self.clause(D.minus(1,a));continue
            if all(self.explicit):
                vs=self.concrete_values(x);assert len(set(vs))==len(vs)
                U=self.shrink({k for k,v in enumerate(vs) if v not in R},vs)
                a=self.learn_label(U)
            else:
                self.boundary_pairs+=len(R)*(len(R)+1)//2
                a=self.learn_numeric(R,P)
            assert not D.eval(a,x),'new receiver cut must exclude the failed abstract assignment'

    def stats(self):
        return dict(work=self.work,models=self.models,replays=self.replays,master_runs=self.master_runs,
                    cut_queries=self.cut_queries,first_write_cuts=self.first_write_cuts,label_cuts=self.label_cuts,
                    numeric_cuts=self.numeric_cuts,collision_clauses=len(self.collisions),identity_cuts=self.identity_cuts,
                    inverse_probes=self.inverse_probes,matched_incidences=self.matches,boundary_pairs=self.boundary_pairs,
                    shrink_steps=self.shrink_steps,root_banks=[len(x) for x in self.banks],
                    potential_worlds=prod(len(x) for x in self.banks),nodes=len(self.dd.nodes),
                    live_nodes=len(self.dd.live(self.factors)),required_output_values=len(self.seen_labels),
                    factors=len(self.factors),dynamic_targets=len(self.dynamic_targets),dynamic_calls=self.dynamic_calls,dynamic_edges=self.dynamic_edges,**self.max_bucket)


def solve(B,T,F,L,C,seconds=5,work=1000000,node_cap=100000,tick=lambda n:None,all_placements=False,
          prefer=(),force_lazy=False,seed=True):
    s=None
    try:
        s=ReceiverCuts(B,T,F,L,C,seconds,work,node_cap,tick,prefer,force_lazy,seed);out=s.run(all_placements)
    except Limit as e:return 'UNKNOWN',{},({} if s is None else s.stats())|{'reason':str(e)}
    return ('YES' if out else 'NO'),out,s.stats()
