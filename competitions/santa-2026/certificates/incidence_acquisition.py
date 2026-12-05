"""Automatically acquire the internal incidence disjunctions of a two-root chart.

No caller supplies a gate topology. All labels are paid or original inputs;
all selected equations are actual arithmetic incidences. Closed-cut clauses
are necessary even when all their hypothetical source labels are not yet
attained. Algebraic projection never grants these labels to the executor.
"""
from itertools import combinations_with_replacement
from math import gcd
from joint_core import at, inv, values
from implicit_boundary import closure, outcomes
from coupled_system import equation, transpose, common_roots, trim, Z
from fork_equations import poly, ev

ZERO=(Z,)


def primitive(p):
    """Canonical integer polynomial up to nonzero rational scalar."""
    g=0;first=0
    for row in p:
        for a in row:
            g=gcd(g,a)
            if not first and a:first=a
    if not g:return ZERO
    if first<0:g=-g
    return trim(tuple(poly(a//g for a in row) for row in p))


def const_nonzero(p):
    return len(p)==1 and len(p[0])==1 and p!=ZERO


class Grammar:
    """Finite symbolic hypergraph of all possible first-write incidences.

    Addition/product relations have all three inverse orientations, except
    self-dependences. Self-division to 1 is already available directly from
    the nonempty base; no optimum needs a different such recipe.
    """
    def __init__(self,B,T,F,C,D,L,tick=lambda n=1:None):
        self.B=frozenset(B);self.T=frozenset(T)-self.B;self.F=frozenset(F)
        self.K=self.B|self.T|self.F;self.C=C;self.D=D;self.L=L;self.tick=tick
        fixed=sorted(self.K)
        self.labels=tuple([(None,v) for v in fixed]+[(0,f) for f in C]+[(1,f) for f in D])
        self.n=len(self.labels);self.all=(1<<self.n)-1
        self.index={v:i for i,v in enumerate(self.labels)}
        if len(self.index)!=self.n:raise ValueError('duplicate chart labels')
        self.base=sum(1<<self.index[(None,v)] for v in self.B)
        self.target=sum(1<<self.index[(None,v)] for v in self.T)
        self.helpers=self.all & ~(self.base|self.target)
        self.comps=tuple(sum(1<<i for i,(j,f) in enumerate(self.labels) if j==r) for r in (0,1))
        self.edges=set();self.internal=set()
        m=len(fixed);fixed_id={v:i for i,v in enumerate(fixed)}
        for i,j in combinations_with_replacement(range(self.n),2):
            for op in '+*':
                if j<m:
                    v=fixed[i]+fixed[j] if op=='+' else fixed[i]*fixed[j]
                    if v>L:continue
                    k0=fixed_id.get(v)
                    ks=(*range(m,self.n),*(() if k0 is None else (k0,)))
                else:ks=range(self.n)
                for k in ks:
                    if k in (i,j):continue
                    tick()
                    p=primitive(equation(op,self.labels[i],self.labels[j],self.labels[k]))
                    if const_nonzero(p):continue
                    for a,b,c in ((i,j,k),(k,j,i),(k,i,j)):
                        if c in (a,b) or self.base>>c&1:continue
                        mask=(1<<a)|(1<<b);out=1<<c
                        edge=(mask,out,p);self.edges.add(edge)
                        # Both components occur and the output is a helper.
                        if out&self.helpers and (mask|out)&self.comps[0] and (mask|out)&self.comps[1]:
                            self.internal.add(p)
        # Self-division to 1 also when 1 is a moving coordinate. The product
        # identity x*1=x is deliberately not included in the loop above.
        i=self.index[(None,min(self.B))]
        for k,z in enumerate(self.labels):
            if self.base>>k&1 or k==i:continue
            p=primitive(equation('/',self.labels[i],self.labels[i],z))
            if not const_nonzero(p):self.edges.add((1<<i,1<<k,p))
        self.edges=tuple(sorted(self.edges));self.identities=tuple((a,c) for a,c,p in self.edges if p==ZERO)
        self.stats=dict(labels=self.n,incidences=len(self.edges),identities=len(self.identities),
                        internal_polynomials=len(self.internal),cuts=0,internal_cuts=0,groups=0)

    def identity_close(self,R):
        while True:
            S=R
            for a,c in self.identities:
                if a&R==a:S|=c
            if S==R:return R
            R=S

    def cut(self,R):
        """Every attained label outside R requires some actual crossing."""
        if R&self.base!=self.base:raise ValueError('missing base')
        if R==self.all:return None
        ps={p for a,c,p in self.edges if a&R==a and not c&R}
        if ZERO in ps:return None
        return frozenset(ps)

    def groups(self,minimal=False):
        """Source-derived clauses, not selected recipe topologies.

        All labels outside the base must be attained in this exact-cardinality
        chart. Pair traps break circular identity recipes. With minimal=True
        the helper exit clauses additionally follow from deleting dead writes.
        """
        regions={self.identity_close(self.base)}
        demanded=[i for i in range(self.n) if not self.base>>i&1]
        helpers=[i for i in demanded if self.helpers>>i&1]
        for i in demanded:regions.add(self.identity_close(self.all^(1<<i)))
        # Exclude pairs of demanded labels, one of them a helper, before
        # closing identities. This exposes internal producer equations that
        # a target/helper identity cycle can otherwise hide.
        for i in helpers:
            for j in demanded:
                if i==j:continue
                self.tick();regions.add(self.identity_close(self.all^((1<<i)|(1<<j))))
        for A in (*self.comps,self.comps[0]|self.comps[1],self.helpers):
            regions.add(self.identity_close(self.all^A))
        out=set()
        for R in sorted(regions):
            self.tick(len(self.edges));G=self.cut(R)
            if G is None:continue
            self.stats['cuts']+=1
            self.stats['internal_cuts']+=int(bool(G&self.internal))
            out.add(G)
        if minimal:
            # In a trimmed minimum trace every nonempty set of helper labels
            # has an outgoing use. No target or input belongs to that set.
            for A in (*(1<<i for i in helpers),*self.comps,self.helpers):
                if not A:continue
                G=frozenset(p for a,c,p in self.edges if a&A and not c&A)
                if ZERO not in G:out.add(G)
        # Implication by inclusion: satisfying a smaller disjunction suffices.
        keep=[]
        for G in sorted(out,key=lambda g:(len(g),tuple(sorted(g)))):
            if not any(H<=G for H in keep):keep.append(G)
        self.stats['groups']=len(keep)
        self.stats['alternatives']=sum(map(len,keep))
        return tuple(keep)


def linear_projection(p,q):
    """Res_y(p,q) for p=A(x)*y+B(x), up to irrelevant sign.

    On a valid arithmetic-entry fiber A cannot vanish: the output label is
    invertible and its actual input operands have positive defined values.
    The projected equation is A^deg(q)*q(x,-B/A). No division is used.
    """
    from fork_equations import mul,add
    if len(p)!=2:raise ValueError('linear entry polynomial required')
    B,A=p;N=tuple(-v for v in B);n=len(q)-1
    powersA=[(1,)];powersN=[(1,)]
    for _ in range(n):powersA.append(mul(powersA[-1],A));powersN.append(mul(powersN[-1],N))
    z=Z
    for i,c in enumerate(q):z=add(z,mul(c,mul(powersN[i],powersA[n-i])))
    return z


def causal_solve(B,T,F,L,C,D,tick=lambda n=1:None,projection_cap=20000,
                 minimal=False,prefer=(),all_placements=False):
    """Acquire internal incidences by a causal separator, then project jointly.

    Exact two-root chart decision. First component must enter from the
    actual fixed closure. The first gate into the other component fixes
    its root as a rational function of the first (degree <=2). Each such
    curve is source-generated; no interaction topology is supplied. The
    disjunctive cut groups are projected on that curve BEFORE decoding a
    root pair. A projection cap weakens pruning, never feasibility. Only
    actual rooted replay admits a placement.
    """
    B=set(B);T=set(T)-B;F=set(F);K=B|T|F
    if not B or F&(B|T):raise ValueError('invalid fixed helper carrier')
    gr=Grammar(B,T,F,C,D,L,tick);G=gr.groups(minimal)
    stats={**gr.stats,'curves':0,'mixed_curves':0,'resultants':0,'nonzero_resultants':0,
           'internal_resultants':0,'projection_caps':0,'entry_roots':0,'curve_roots':0,
           'projected_away':0,'root_pairs':0,'replays':0,'mixed_witness':False,
           'enabled_curve_roots':0,'all_curve_roots':0,'internal_entries':0,'binary_entries':0}
    if G and not G[0]:return ({} if all_placements else None),stats
    _,_,boundary=closure(B,T,F,L);ans={};seen=set();pref=set(prefer)
    for i,M,N in (((0,C,D),) if C==D and not all_placements else ((0,C,D),(1,D,C))):
        roots0=set()
        for f in M:
            fi=inv(f)
            for v in boundary:
                tick();x=at(fi,v,L)
                if x is not None:roots0.add(x)
        # No numerical second-component values are acquired here.
        Hs={x:H for x in roots0 if (H:=values(M,x,L)) is not None and not H&K}
        if not Hs:continue
        stats['entry_roots']+=len(Hs)
        A=tuple(sorted(Hs,key=lambda x:(x not in pref,x)));full=(1<<len(A))-1
        rootbit={x:1<<j for j,x in enumerate(A)}
        R=gr.comps[1-i];available=[0]*gr.n;prefix={}
        # Acquire the actually rooted prefix of each first-component entry
        # concurrently. A blocked fixed label cannot enable an entry edge.
        for j,x in enumerate(A):
            tick();reached,g0,_=closure(B,T,F|Hs[x],L);prefix[x]=(reached,g0)
            for k,(r,f) in enumerate(gr.labels):
                v=f if r is None else at(f,x,L) if r==i else None
                if v in reached:available[k]|=1<<j
        polys={};entry_edges={}
        for a,c,p in gr.edges:
            if not c&R or a&R:continue
            tick();u=full;w=a
            while w:
                bit=w&-w;w-=bit;u&=available[bit.bit_length()-1]
            if not u:continue
            if i:p=transpose(p)
            # A legal first entry has just one output label from the other
            # component. Its nonconstant invertible chart makes the equation
            # linear there. Degenerate no-root cases can only be infeasible.
            if len(p)!=2:continue
            polys[p]=polys.get(p,0)|u
            entry_edges.setdefault(p,[]).append((a,c,u))
        stats['all_curve_roots']+=len(A)*len(polys)
        stats['enabled_curve_roots']+=sum(u.bit_count() for u in polys.values())
        Q=G if not i else tuple(frozenset(transpose(p) for p in g) for g in G)
        internal=gr.internal if not i else {transpose(p) for p in gr.internal}
        # Different actual gates can induce the same curve; they are not
        # separate topology branches. Mixed entries are tried first.
        def mixed(p):return any(len(row)>1 for row in p)
        def binary(p):return any(a.bit_count()==2 and a&gr.comps[i]==a for a,c,u in entry_edges[p])
        ps=sorted((p for p in polys if len(p)==2),key=lambda p:(not binary(p),not mixed(p),sum(map(len,p)),p))
        pure_masks={};proj_cache={}
        def mask(z):
            z=poly(z)
            if z==Z:return full
            if z not in pure_masks:
                # The roots are acquired algebraically, then intersected with
                # the actual first-entry domain. For a tiny domain Horner
                # evaluation is cheaper and is exactly equivalent.
                if len(A)<=8:
                    u=sum(rootbit[x] for x in A if ev(z,x)==0)
                else:
                    u=0
                    for x in common_roots([z],L):u|=rootbit.get(x,0)
                pure_masks[z]=u
            return pure_masks[z]
        for p in ps:
            tick();stats['curves']+=1;stats['mixed_curves']+=int(mixed(p));live=polys[p];before=live.bit_count()
            for group in Q:
                if p in group:continue
                if stats['resultants']>=projection_cap:
                    stats['projection_caps']+=1;break
                allowed=0
                for q in sorted(group,key=lambda q:(len(q),q)):
                    tick()
                    if len(q)==1:u=mask(q[0])
                    else:
                        key=(p,q)
                        if key not in proj_cache:
                            if stats['resultants']>=projection_cap:
                                allowed=full;stats['projection_caps']+=1;break
                            z=linear_projection(p,q);stats['resultants']+=1
                            stats['nonzero_resultants']+=int(z!=Z)
                            stats['internal_resultants']+=int(p in internal or q in internal)
                            proj_cache[key]=mask(z)
                        u=proj_cache[key]
                    allowed|=u
                    if (allowed&live)==live:break
                live&=allowed
                if not live:break
            stats['projected_away']+=before-live.bit_count()
            stats['curve_roots']+=live.bit_count()
            while live:
                bit=live&-live;live-=bit;x=A[bit.bit_length()-1];tick()
                b,a=(ev(r,x) for r in p)
                if not a or (-b)%a:continue
                y=-b//a
                if not 1<=y<=L:continue
                W=values(N,y,L);H=Hs[x]
                if W is None or W&(K|H):continue
                u,v=(x,y) if i==0 else (y,x)
                key=tuple(sorted((u,v))) if C==D and not all_placements else (u,v)
                if key in seen:continue
                seen.add(key);stats['root_pairs']+=1
                # Realize the acquired first-entry incidence itself, not
                # merely some other derivation satisfying its equation.
                reached,g0=prefix[x]
                def label(k):
                    r,f=gr.labels[k];return f if r is None else at(f,(u,v)[r],L)
                choice=None
                enabled=[(a,c) for a,c,u0 in entry_edges[p] if u0&bit]
                for a,c in sorted(enabled,key=lambda ac:(not (ac[0].bit_count()==2 and ac[0]&gr.comps[i]==ac[0]),ac)):
                    vv=label(c.bit_length()-1);ab=[label(k) for k in range(gr.n) if a>>k&1]
                    if len(ab)==1:ab*=2
                    if not set(ab)<=reached:raise AssertionError('entry not rooted')
                    rr=next((r for z,r in outcomes(*ab,L) if z==vv),None)
                    if rr is not None:choice=(a,c,vv,rr);break
                if choice is None:raise AssertionError('acquired polynomial did not lift')
                a,c,vv,rr=choice
                R2,g2,_=closure(reached|{vv},T,F|H|W,L);stats['replays']+=1
                if T|F|H|W<=R2:
                    g={**g0,vv:rr,**g2}
                    assert sum(ev(r,x)*y**j for j,r in enumerate(p))==0
                    stats['mixed_witness']|=mixed(p)
                    stats['internal_entries']+=int(mixed(p))
                    stats['binary_entries']+=int(a.bit_count()==2 and a&gr.comps[i]==a)
                    if not all_placements:
                        stats['entry_labels']=(a,c);stats['entry_write']=(vv,rr)
                        stats['entry_equation']=p;stats['first_component']=i;stats['roots']=(u,v)
                        return g,stats
                    ans[u,v]=g
    return (ans if all_placements else None),stats


def fixed_recipe(t,K,tick):
    P=K-{t}
    if t==1 and P:return True
    for a in P:
        tick()
        if (t-a in P or a-t in P or a+t in P or a*t in P or
            (t%a==0 and t//a in P) or (a%t==0 and a//t in P)):return True
    return False


def fixed_requirements(B,K,D,L,tick=lambda n=1:None,unexplained=None):
    """Specialize every paid fixed label's first-write disjunction to root y.

    K includes the already assigned component, but its labels are not
    treated as attained. If a fixed label has no fixed-only recipe, its
    first hit forces a root from a one-helper inverse or a two-helper cycle.
    Unlike a target-only screen this includes blocked INTERNAL helpers.
    """
    from joint_core import anchors,relations,eq,mul
    from fork_equations import roots
    from itertools import combinations
    Y=None;forced=0;internal=[]
    for t in sorted(K-set(B) if unexplained is None else unexplained,reverse=True):
        if fixed_recipe(t,K,tick):continue
        forced+=1;A=anchors(t,K,L);W=set();identity=False
        for f,g in combinations(D,2):
            for r in relations(t):
                tick();rr=roots(eq(g,mul(r,f)),1,L)
                if rr is None:identity=True;break
                W.update(rr)
            if identity:break
        if identity:continue
        for f in D:
            fi=inv(f)
            for a in A:
                tick();y=at(fi,a,L)
                if y is not None:W.add(y)
        Y=W if Y is None else Y&W
        internal.append(t)
        if not Y:break
    return Y,forced,internal


def entry_recipes(R,H,L,tick):
    """Actual first-entry boundary, retaining a recipe rather than a value only."""
    out={}
    for a,b in combinations_with_replacement(sorted(R),2):
        tick()
        for v,r in outcomes(a,b,L):
            if v in R:continue
            key=(not (a!=b and a in H and b in H),not (a in H or b in H),v,r)
            if v not in out or key<out[v]:out[v]=key
    return out


def resume(R,W,allowed,L,entries,z,tick=lambda n=1:None):
    """Exact differential closure after allowing the second component.

    All old/old outcomes were already acquired by the prefix closure. Add
    its newly admissible entry values, then process only pairs containing
    a value acquired after that prefix. This is the least rooted closure.
    """
    order=sorted(R);live=set(R);i=len(order);g={}
    for v in [z,*sorted((W&entries.keys())-{z})]:
        g[v]=entries[v][3];order.append(v);live.add(v)
    while i<len(order):
        a=order[i]
        for b in order[:i+1]:
            tick()
            for v,r in outcomes(a,b,L):
                if v in allowed and v not in live:live.add(v);order.append(v);g[v]=r
        i+=1
    return live,g


def transposed_solve(B,T,F,L,C,D,tick=lambda n=1:None,prefer=(),all_placements=False):
    """Same causal quotient, with specialization before incidence enumeration.

    Acquire the first root from actual entry. Project every fixed label's
    first-write disjunction onto the second root by inverse arithmetic and
    within-component quadratic equations. Intersect all finite root sets
    before acquiring an internal entry gate into the second component.
    This avoids the O(n^3) symbolic bank on large constant dictionaries.
    The complete chart decision does not rely on selected topology.
    """
    B=set(B);T=set(T)-B;F=set(F);K=B|T|F
    if not B or F&(B|T):raise ValueError('invalid fixed carrier')
    _,_,boundary=closure(B,T,F,L);ans={};seen=set();pref=set(prefer)
    baseline={t for t in K-B if not fixed_recipe(t,K,tick)}
    stat=dict(first_roots=0,first_valid=0,fixed_clauses=0,internal_clauses=0,empty_fibers=0,
              finite_fibers=0,entry_roots=0,root_pairs=0,replays=0,mixed_witness=False,binary_entries=0,
              curves=0,resultants=0,internal_resultants=0,projected_away=0)
    for i,M,N in (((0,C,D),) if C==D and not all_placements else ((0,C,D),(1,D,C))):
        X=set()
        for f in M:
            fi=inv(f)
            for v in boundary:
                tick();x=at(fi,v,L)
                if x is not None:X.add(x)
        stat['first_roots']+=len(X)
        for x in sorted(X,key=lambda x:(x not in pref,x)):
            tick();H=values(M,x,L)
            if H is None or H&K:continue
            stat['first_valid']+=1
            Y,n,ts=fixed_requirements(B,K|H,N,L,tick,baseline|H)
            stat['fixed_clauses']+=n;stat['internal_clauses']+=sum(t in H|F for t in ts)
            if Y==set():stat['empty_fibers']+=1;continue
            if Y is not None:stat['finite_fibers']+=1
            R,g0,P=closure(B,T,F|H,L)
            if Y is None:
                Y=set()
                for f in N:
                    fi=inv(f)
                    for v in P:
                        tick();y=at(fi,v,L)
                        if y is not None:Y.add(y)
            stat['entry_roots']+=len(Y);entries=None
            for y in sorted(Y,key=lambda y:(y not in pref,y)):
                tick();W=values(N,y,L)
                if W is None or W&(K|H) or not W&P:continue
                u,v=(x,y) if i==0 else (y,x)
                key=tuple(sorted((u,v))) if C==D and not all_placements else (u,v)
                if key in seen:continue
                seen.add(key);stat['root_pairs']+=1
                # Acquire and realize one actual internal entry. Every
                # candidate remaining root has at least one such write.
                if entries is None:entries=entry_recipes(R,H,L,tick)
                assert W&entries.keys()
                _,_,z,r=min(entries[v] for v in W&entries.keys())
                R2,g2=resume(R,W,K|H|W,L,entries,z,tick);stat['replays']+=1
                if T|F|H|W<=R2:
                    g={**g0,**g2}
                    by={a:(None,a) for a in K}
                    by.update((at(f,x,L),(i,f)) for f in M)
                    by.update((at(f,y,L),(1-i,f)) for f in N)
                    p=primitive(equation(r[0],by[r[1]],by[r[2]],by[z]))
                    if i:p=transpose(p)
                    assert len(p)==2 and ev(p[0],x)+y*ev(p[1],x)==0 and ev(p[1],x)!=0
                    stat['mixed_witness']|=r[1] in H or r[2] in H
                    stat['binary_entries']+=int(r[1]!=r[2] and r[1] in H and r[2] in H)
                    if not all_placements:
                        stat.update(entry_equation=p,entry_write=(z,r),roots=(u,v),first_component=i)
                        return g,stat
                    ans[u,v]=g
    return (ans if all_placements else None),stat
