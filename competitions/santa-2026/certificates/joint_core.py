"""Acquire coupled target-labelled arithmetic cores, with no integer-universe scan.

A component is a finite set of distinct invertible Mobius maps of one
actual helper coordinate. Cross-component incidences merge coordinates;
within-component incidences are quadratic or identities. Fixed values and
remaining component roots are acquired before independent rooted replay.
The complete bounded helper decision has explicit UNKNOWN caps.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt
from time import monotonic
from implicit_boundary import closure, outcomes
from fork_equations import roots

ID=(1,0,0,1)


def norm(a,b,c,d):
    g=gcd(a,b,c,d)
    assert a*d-b*c
    if next(v for v in (a,b,c,d) if v)<0:g=-g
    return a//g,b//g,c//g,d//g


def mul(f,g):
    a,b,c,d=f;e,h,i,j=g
    return norm(a*e+b*i,a*h+b*j,c*e+d*i,c*h+d*j)


def inv(f):
    a,b,c,d=f
    return norm(d,-b,-c,a)


def at(f,x,L):
    a,b,c,d=f;n=a*x+b;q=c*x+d
    return n//q if q and n%q==0 and 1<=n//q<=L else None


def relations(t):
    """y=R(x), exactly the six ordered pair relations for required t."""
    return (norm(-1,t,0,1),norm(1,-t,0,1),norm(1,t,0,1),
            norm(0,t,1,0),norm(1,0,0,t),norm(t,0,0,1))


def eq(f,g):
    a,b,c,d=f;e,h,i,j=g
    return (b*j-h*d,a*j+b*i-e*d-h*c,a*i-e*c)


@lru_cache(maxsize=20000)
def canonical(C):
    """Re-root at any actual coordinate; quotient label permutations exactly."""
    return min(tuple(sorted(mul(f,inv(g)) for f in C)) for g in C)


def values(C,x,L):
    vs=tuple(at(f,x,L) for f in C)
    return frozenset(vs) if None not in vs and len(set(vs))==len(C) else None


def constrain(lo,hi,a,b):
    """a*x+b >= 0, exact integer interval."""
    if a>0:lo=max(lo,-(b//a))
    elif a<0:hi=min(hi,b//(-a))
    elif b<0:return None
    return (lo,hi) if lo<=hi else None


def congruence(r,m,s,n):
    g=gcd(m,n)
    if (s-r)%g:return None
    q=n//g;u=0 if q==1 else ((s-r)//g*pow(m//g,-1,q))%q
    return (r+m*u)%(m*q),m*q


@lru_cache(maxsize=20000)
def domain(C,L):
    """Exact range inequalities, affine integrality lattice, determinant bound.

    Nonconstant denominator divisibility is checked at actual assignments.
    These intervals are an outer domain, not a feasibility certificate.
    """
    I=[(1,L)];r,m=0,1
    for a,b,c,d in C:
        if c==0:
            n=abs(d);g=gcd(a,n)
            if b%g:return (),0,1
            q=n//g;s=0 if q==1 else (-b//g*pow(a//g,-1,q))%q
            R=congruence(r,m,s,q)
            if R is None:return (),0,1
            r,m=R
        J=[];det=abs(a*d-b*c)
        for lo,hi in I:
            for s in (1,-1):
                z=(lo,hi)
                constraints=[(s*c,s*d-1),(s*(a-c),s*(b-d)),(s*(L*c-a),s*(L*d-b))]
                if c:constraints.append((-s*c,det-s*d))
                for p,q in constraints:
                    z=constrain(*z,p,q)
                    if z is None:break
                if z is not None:J.append(z)
        I=sorted(J)
        if not I:return (),0,1
    return tuple((lo,hi) for lo,hi in I if lo+(r-lo)%m<=hi),r,m


@lru_cache(maxsize=10000)
def small_domain(C,L,cap=64):
    """Exact small root domains from lattice intervals or determinant divisors.

    Return None when the domain is not cheaply acquired. This is not NO.
    If c*x+d divides a*x+b then it divides ad-bc; full evaluation restores
    exact divisibility (the determinant test alone is only necessary).
    """
    I,r,m=domain(C,L)
    if not I:return ()
    count=sum((hi-(lo+(r-lo)%m))//m+1 for lo,hi in I)
    if count<=cap:
        xs={x for lo,hi in I for x in range(lo+(r-lo)%m,hi+1,m)}
    else:
        ds=[(abs(a*d-b*c),c,d) for a,b,c,d in C if c]
        if not ds:return None
        D,c,d=min(ds)
        if isqrt(D)>512:return None
        div=set()
        for u in range(1,isqrt(D)+1):
            if D%u==0:div.update((u,D//u,-u,-D//u))
        xs={(v-d)//c for v in div if (v-d)%c==0}
        if len(xs)>cap:return None
    return tuple(sorted(x for x in xs if x%m==r and any(lo<=x<=hi for lo,hi in I) and values(C,x,L) is not None))


def anchors(t,K,L):
    """One unknown operand (including a repeated operand)."""
    A=set()
    for a in K-{t}:
        A.update((t-a,a-t,t+a,t*a))
        if t%a==0:A.add(t//a)
        if a%t==0:A.add(a//t)
    if t%2==0:A.add(t//2)
    x=isqrt(t)
    if x*x==t:A.add(x)
    # self-division is unnecessary: nonempty base produces 1 directly.
    return {v for v in A if 1<=v<=L and v not in K}


class Limit(Exception):pass


class Search:
    def __init__(self,B,T,L,h,seconds=5,states=100000,work=2000000,prefer=(),internal=True,families=True):
        self.B=frozenset(B);self.T=frozenset(T)-self.B;self.K=self.B|self.T
        if not self.B or h<0 or any(type(v) is not int or not 1<=v<=L for v in self.K):raise ValueError('bad problem')
        self.L=L;self.h=h;self.deadline=monotonic()+seconds;self.state_cap=states;self.work_cap=work
        self.prefer=frozenset(prefer);self.states=self.work=self.joins=self.cycles=self.entries=self.fixed_domains=self.replays=self.memo_hits=0
        self.memo=set();self.solution=None
        self.internal=internal;self.incidence_receipt=None
        self.families=families;self.family_receipt=None
        self.family_calls=self.family_completed=self.family_fallbacks=self.family_witnesses=0
        self.family_work=self.family_pairs=self.family_nodes=self.family_live_nodes=self.family_worlds=0
        self.family_interface=0
        self.receiver_calls=self.receiver_completed=self.receiver_fallbacks=0
        self.receiver_inverse_probes=self.receiver_replays=0
        self.incidence_calls=self.incidence_fallbacks=self.incidence_curves=0
        self.incidence_resultants=self.incidence_internal_resultants=0
        self.incidence_projected_away=self.incidence_pairs=self.incidence_witnesses=0
        self.incidence_transposed=self.incidence_replays=self.incidence_binary_witnesses=0
        self.incidence_fixed_clauses=self.incidence_internal_clauses=0
        self.forced=frozenset(t for t in self.T if not self.has_recipe(t,self.K))
    def tick(self,n=1):
        self.work+=n
        if self.work>self.work_cap or self.states>self.state_cap or monotonic()>self.deadline:raise Limit('joint acquisition cap')
    def has_recipe(self,t,K):
        # t cannot be its own first producer. Use inverse relations instead of all pairs.
        P=K-{t}
        if t==1 and P:return True
        for a in P:
            self.tick()
            if (t-a in P or a-t in P or a+t in P or a*t in P or
                (t%a==0 and t//a in P) or (a%t==0 and a//t in P)):return True
        return False
    def pin(self,F,C,i,x):
        self.tick();V=values(C[i],x,self.L)
        if V is None or V&(self.K|F):return None
        return F|V,C[:i]+C[i+1:]
    def merge(self,F,C,i,j,f,g,R):
        # g(y)=R(f(x)); retain x as temporary root then canonicalize.
        trans=mul(inv(g),mul(R,f))
        D=tuple(sorted(C[i]+tuple(mul(z,trans) for z in C[j])))
        if len(set(D))!=len(D):return None
        D=canonical(D)
        if not domain(D,self.L)[0]:return None
        self.joins+=1
        return F,tuple(sorted(tuple(c for k,c in enumerate(C) if k not in (i,j))+(D,)))
    def target_options(self,F,C,t):
        """None means an identity on this entire chart; else strict dimension drops."""
        K=self.K|F
        if self.has_recipe(t,K):return None
        R=relations(t)
        # Test identities first; do not branch on an already-implied target.
        for D in set(C):
            for f,g in combinations(D,2):
                for r in R:
                    self.tick()
                    if mul(r,f)==g:return None
        opt=set();A=anchors(t,K,self.L)
        for i,D in enumerate(C):
            if i and D==C[i-1]:continue
            for f in D:
                finv=inv(f)
                for a in A:
                    self.tick();x=at(finv,a,self.L)
                    if x is not None:
                        p=self.pin(F,C,i,x)
                        if p is not None:opt.add(p)
            for f,g in combinations(D,2):
                for r in R:
                    self.tick();rr=roots(eq(g,mul(r,f)),1,self.L)
                    assert rr is not None
                    for x in rr:
                        p=self.pin(F,C,i,x)
                        if p is not None:opt.add(p);self.cycles+=1
            for j in range(i+1,len(C)):
                if j>i+1 and C[j]==C[j-1]:continue
                for f in D:
                    for g in C[j]:
                        for r in R:
                            self.tick();p=self.merge(F,C,i,j,f,g,r)
                            if p is not None:opt.add(p)
        return opt
    def entry_options(self,F,C,R,P):
        """Actual first entry out of the fixed, rooted closure.

        If R is the closure of the starts inside K union F, any successful
        trace using a still-free component must first leave R through a
        legal arithmetic result in P. No free target grant at this stage.
        """
        out=set()
        for i,D in enumerate(C):
            if i and D==C[i-1]:continue
            for f in D:
                fi=inv(f)
                for v in P:
                    self.tick();x=at(fi,v,self.L)
                    if x is not None:
                        p=self.pin(F,C,i,x)
                        if p is not None:out.add(p)
        self.entries+=len(out)
        return out
    def roots_for_target(self,F,D,t):
        """Exact root set for this required first hit, or unrestricted None."""
        K=self.K|F
        if self.has_recipe(t,K):return None
        A=anchors(t,K,self.L);R=relations(t);X=set()
        for f,g in combinations(D,2):
            for r in R:
                self.tick();rr=roots(eq(g,mul(r,f)),1,self.L)
                if rr is None:return None
                X.update(rr)
        for f in D:
            fi=inv(f)
            for v in A:
                self.tick();x=at(fi,v,self.L)
                if x is not None:X.add(x)
        return X
    def family(self,F,C):
        from causal_families import solve as forward_solve
        from receiver_cuts import solve as receiver_solve
        self.family_calls+=1
        def attempt(solve,work,seconds):
            return solve(self.B,self.T,F,self.L,C,
                seconds=min(seconds,max(.001,self.deadline-monotonic())),
                work=min(work,max(1,(self.work_cap-self.work)//4)),
                node_cap=16000,tick=self.tick,prefer=self.prefer)
        # For fully acquired small root banks, inverse receiver cut factors
        # avoid building the full conditional arithmetic supports. The
        # open-bank forward/causal route remains cheaper on several rows.
        if all(small_domain(c,self.L) is not None for c in C):
            self.receiver_calls+=1
            status,models,info=attempt(receiver_solve,60000,.12)
            self.receiver_inverse_probes+=info.get('inverse_probes',0)
            self.receiver_replays+=info.get('replays',0)
            if status=='UNKNOWN':
                self.receiver_fallbacks+=1
                self.family_work+=info.get('work',0)
                status,models,info=attempt(forward_solve,120000,.25)
            else:
                self.receiver_completed+=1
                info['route']='direct_receiver_cuts'
        else:
            status,models,info=attempt(forward_solve,120000,.25)
        self.family_work+=info.get('work',0);self.family_pairs+=info.get('pairs',0)
        self.family_nodes=max(self.family_nodes,info.get('nodes',0))
        self.family_live_nodes=max(self.family_live_nodes,info.get('live_nodes',0))
        self.family_worlds=max(self.family_worlds,info.get('potential_worlds',0))
        self.family_interface=max(self.family_interface,info.get('peak_interface',0))
        if status!='UNKNOWN':
            self.family_completed+=1
            if models:
                self.family_witnesses+=1
                x,g=next(iter(models.items()));self.family_receipt=dict(fixed=tuple(sorted(F)),components=C,roots=x,**info)
                return status,g
            return status,None
        self.family_fallbacks+=1
        return status,None

    def walk(self,F,C):
        key=(F,C)
        if key in self.memo:self.memo_hits+=1;return None
        self.memo.add(key);self.states+=1;self.tick()
        # First test the concrete rooted carrier. Paid-but-unattained
        # constants, including targets, are not a free physical prefix.
        self.replays+=1;R,g,P=closure(self.B,self.T,F,self.L)
        if self.T<=R:return g
        if not C:return None
        family_tried=False
        if self.families and len(C)>=3 and len(self.K|F)+sum(map(len,C))<=30 and all(small_domain(c,self.L) is not None for c in C):
            family_tried=True
            status,g2=self.family(F,C)
            if status!='UNKNOWN':return g2
        # The two-component case is closed by automatically acquired
        # internal first-entry incidences. On large label banks or local
        # acquisition caps, fall back to the exact dimension-drop route.
        if self.internal and len(C)==2:
            from incidence_acquisition import causal_solve, transposed_solve
            symbolic=sum(map(len,C))>=3 and len(self.K|F)+sum(map(len,C))<=18
            local_cap=60000 if symbolic else 1000000
            class LocalCap(Exception):pass
            local=0
            def local_tick(n=1):
                nonlocal local
                local+=n
                self.tick(n)
                if local>local_cap:raise LocalCap()
            self.incidence_calls+=1
            try:
                if symbolic:
                    g2,info=causal_solve(self.B,self.T,F,self.L,*C,tick=local_tick,
                                         projection_cap=2000,minimal=True,prefer=self.prefer)
                else:
                    self.incidence_transposed+=1
                    g2,info=transposed_solve(self.B,self.T,F,self.L,*C,tick=local_tick,prefer=self.prefer)
            except LocalCap:self.incidence_fallbacks+=1
            else:
                for a,b in (('curves','curves'),('resultants','resultants'),
                            ('internal_resultants','internal_resultants'),
                            ('projected_away','projected_away'),('pairs','root_pairs'),
                            ('replays','replays'),('fixed_clauses','fixed_clauses'),
                            ('internal_clauses','internal_clauses')):
                    k='incidence_'+a;setattr(self,k,getattr(self,k)+info.get(b,0))
                if g2 is not None:
                    self.incidence_witnesses+=1
                    self.incidence_binary_witnesses+=int(info['binary_entries']>0)
                    self.incidence_receipt=dict(fixed=tuple(sorted(F)),components=C,**info)
                return g2
        # With a single free coordinate all target disjunctions are sets
        # of roots. Intersect them BEFORE decoding the helper values.
        if len(C)==1:
            X=None
            for t in sorted(self.forced):
                A=self.roots_for_target(F,C[0],t)
                if A is not None:X=A if X is None else X&A
                if X==set():return None
            if X is not None:
                self.fixed_domains+=1
                # The first entry into this component must be attainable
                # from R. Invert every possible entry at each label.
                D=C[0];entry=set()
                for f in D:
                    fi=inv(f)
                    for v in P:
                        self.tick();x=at(fi,v,self.L)
                        if x is not None:entry.add(x)
                self.entries+=len(X&entry)
                for x in sorted(X&entry,key=lambda x:(x not in self.prefer,x)):
                    p=self.pin(F,C,0,x)
                    if p is not None:
                        ans=self.walk(*p)
                        if ans is not None:return ans
                return None
        # Acquire the most selective outstanding receiver incidence.
        # Every option loses exactly one free component coordinate.
        best=None
        for t in sorted(self.forced,key=lambda t:-t):
            O=self.target_options(F,C,t)
            if O is None:continue
            if not O:return None
            if best is None or len(O)<len(best):best=O
            if len(best)==1:break
        if best is None:
            # No more forced-target contraction: acquire the remaining
            # components jointly. Prefer the symbolic residual quotient
            # for small charts; preserve the exact original fallback.
            if self.families and not family_tried and len(C)>=3 and len(self.K|F)+sum(map(len,C))<=30:
                status,g2=self.family(F,C)
                if status!='UNKNOWN':return g2
            # All forced target equations hold throughout the chart. Now
            # restrict an integer domain or acquire an actual first entry.
            for i,D in enumerate(C):
                I=small_domain(D,self.L) if len(D)>1 else None
                if I is not None:
                    self.fixed_domains+=1
                    for x in I:
                        p=self.pin(F,C,i,x)
                        if p is not None:
                            ans=self.walk(*p)
                            if ans is not None:return ans
                    return None
            best=self.entry_options(F,C,R,P)
        for f,c in sorted(best,key=lambda q:(-len(q[0]&self.prefer),-len(q[0]),q[1],tuple(sorted(q[0])))):
            ans=self.walk(f,c)
            if ans is not None:return ans
        return None
    def solve(self):
        for k in range(self.h+1):
            g=self.walk(frozenset(),((ID,),)*k)
            if g is not None:return g
        return None
    def stats(self):
        return {k:getattr(self,k) for k in ('states','work','joins','cycles','entries','fixed_domains','replays','memo_hits','incidence_calls','incidence_fallbacks','incidence_curves','incidence_resultants','incidence_internal_resultants','incidence_projected_away','incidence_pairs','incidence_witnesses','incidence_transposed','incidence_replays','incidence_binary_witnesses','incidence_fixed_clauses','incidence_internal_clauses','family_calls','family_completed','family_fallbacks','family_witnesses','family_work','family_pairs','family_nodes','family_live_nodes','family_worlds','family_interface','receiver_calls','receiver_completed','receiver_fallbacks','receiver_inverse_probes','receiver_replays')}|{'forced':len(self.forced)}


def decide(B,T,L,h,seconds=5,states=100000,work=2000000,prefer=(),internal=True,families=True):
    """Exact persistent <=h-helper decision if uncapped, no numerical dictionary."""
    s=None
    try:
        s=Search(B,T,L,h,seconds,states,work,prefer,internal,families);g=s.solve()
    except Limit as e:return 'UNKNOWN',None,({} if s is None else s.stats())|{'reason':str(e)}
    return ('YES' if g is not None else 'NO'),g,s.stats()
