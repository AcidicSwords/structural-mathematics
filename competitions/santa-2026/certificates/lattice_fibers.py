"""Source-derived affine integer fibers and cost-conditioned entry equations.

A chart row is (offset, coefficient_0, ..., coefficient_d-1). Every
parameter ranges over Z. Slices use unimodular column operations, never a
rational kernel rounded to integers. Bounds and arithmetic are exact.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm

from coordinate_optimizer import ancestors, closure, needed, partners, prune, results, schedule, replay
from affine_fibers import concrete_recipes, charts as line_charts
from support_bdd import acquire, ResourceLimit


def egcd(a,b):
    """Positive gcd and signed Bezout coefficients."""
    x,y,s,t=1,0,0,1
    while b:
        q=a//b;a,b=b,a-q*b;x,s=s,x-q*s;y,t=t,y-q*t
    return (a,x,y) if a>=0 else (-a,-x,-y)


def diagonalize(rows,coeff):
    """Return transformed rows and (g,0,...,0)=coeff U for unimodular U."""
    c=list(map(int,coeff));r=[list(row) for row in rows]
    k=next((i for i,x in enumerate(c) if x),None)
    if k is None:return tuple(map(tuple,r)),0
    c[0],c[k]=c[k],c[0]
    for row in r:row[1],row[1+k]=row[1+k],row[1]
    for j in range(1,len(c)):
        if not c[j]:continue
        a,b=c[0],c[j];g,s,t=egcd(a,b)
        for row in r:
            u,v=row[1],row[1+j]
            row[1],row[1+j]=s*u+t*v,(-b//g)*u+(a//g)*v
        c[0],c[j]=g,0
    if c[0]<0:
        for row in r:row[1]=-row[1]
        c[0]=-c[0]
    return tuple(map(tuple,r)),c[0]


def intersect(rows,coeff,rhs):
    """All integer points satisfying coeff.z=rhs; None means empty."""
    assert len(coeff)==len(rows[0])-1
    coeff=tuple(map(Q,coeff));rhs=Q(rhs)
    m=lcm(rhs.denominator,*(a.denominator for a in coeff))
    r,g=diagonalize(rows,[int(a*m) for a in coeff]);rhs=int(rhs*m)
    if g==0:return r if rhs==0 else None
    if rhs%g:return None
    t=rhs//g
    return tuple((a+b*t,*rest) for a,b,*rest in r)


def integralize(rows):
    """Restrict to the full lattice on which ALL rational row values are integral.

    Offsets are the integer source values. Each denominator imposes a
    homogeneous congruence; diagonalization solves it in Z^d exactly.
    """
    r=tuple(tuple(map(Q,row)) for row in rows)
    for i in range(len(r)):
        a,*c=r[i]
        if a.denominator!=1:raise ValueError('nonintegral source origin')
        m=lcm(*(b.denominator for b in c))
        if m==1:continue
        r,g=diagonalize(r,[int(b*m) for b in c]);period=m//gcd(m,g)
        r=tuple((a,b*period,*rest) for a,b,*rest in r)
    assert all(x.denominator==1 for row in r for x in row)
    return tuple(tuple(map(int,row)) for row in r)


def fixed(row):return not any(row[1:])


def maximal_affine(starts,targets,graph,ports,branch_cap=128):
    """Cover the affine tangent strata through the actual source for a cut.

    Ports are independent *replacement* values; their defining writes are
    dropped. The other arithmetic equations are retained. At a product,
    one factor must remain constant for the identity to hold on a linear
    parameter space. Exact division is handled as a product identity.
    Freeze choices contract the receiver nullspace, not individual points.
    A cap explicitly leaves unvisited branches unknown.
    """
    labels=tuple(dict.fromkeys((*starts,*graph)));index={v:i for i,v in enumerate(labels)}
    ports=tuple(dict.fromkeys(ports));pidx={v:i for i,v in enumerate(ports)};d=len(ports)
    if not set(ports)<=set(graph):raise ValueError('port not produced')
    z=(Q(0),)*d;coeff={v:z for v in starts};products=[]
    for v,(op,a,b) in graph.items():
        if v in pidx:coeff[v]=tuple(Q(j==pidx[v]) for j in range(d));continue
        x,y=coeff[a],coeff[b]
        if op=='+':c=tuple(u+w for u,w in zip(x,y))
        elif op=='-':c=tuple(u-w for u,w in zip(x,y))
        elif op=='*':
            c=tuple(b*u+a*w for u,w in zip(x,y));products.append((index[a],index[b]))
        elif op=='/':
            c=tuple((u-v*w)/b for u,w in zip(x,y));products.append((index[v],index[b]))
        else:raise ValueError('unknown op')
        coeff[v]=c
    rows=tuple((Q(v),*coeff[v]) for v in labels)
    for t in targets:
        rows=intersect(rows,rows[index[t]][1:],0)
        assert rows is not None
    pending=[rows];seen=set();out=[];visited=0
    while pending and visited<branch_cap:
        r=pending.pop();sig=tuple(i for i,row in enumerate(r) if fixed(row))
        # All contractions were coordinate-zero equalities; the fixed-label
        # signature determines the slice inside the initial receiver kernel.
        if sig in seen:continue
        seen.add(sig);visited+=1
        pair=next(((a,b) for a,b in products if not fixed(r[a]) and not fixed(r[b])),None)
        if pair is None:
            if len(r[0])>1:out.append(integralize(r))
            continue
        for i in sorted(set(pair),reverse=True):
            nxt=intersect(r,r[i][1:],0);assert nxt is not None
            pending.append(nxt)
    # Every output is an exact affine identity, not a tangent approximation.
    for r in out:
        assert all(fixed(r[index[t]]) for t in targets)
        for v,(op,a,b) in graph.items():
            if v in pidx:continue
            x,y,w=r[index[a]],r[index[b]],r[index[v]]
            if op in '+-':assert w==tuple(u+(j if op=='+' else -j) for u,j in zip(x,y))
            else:
                if op=='/':x,w=w,x
                assert fixed(x) or fixed(y)
                if fixed(x):assert w==tuple(x[0]*t for t in y)
                else:assert w==tuple(y[0]*t for t in x)
    return labels,out,dict(strata=len(out),freeze_states=visited,complete=not pending)


def signature(rows):return tuple((i,r[0]) for i,r in enumerate(rows) if fixed(r))


def constant_closure(rows,starts,limit,parent=None):
    V={r[0] for r in rows if fixed(r)}
    if any(not 1<=v<=limit for v in V):return None,None,None
    if parent is None:
        live=set(starts);g={};front=list(sorted(live));old=set()
    else:
        old,g,outputs=parent;live=set(old);g=dict(g)
        front=[]
        for v in sorted(V-live):
            if v in outputs:live.add(v);g[v]=outputs[v];front.append(v)
    if parent is not None:
        pending=V-live
        for a in front:
            for v in sorted(pending):
                r=next((r for b,r in partners(v,a,limit) if b in live),None)
                if r is not None:pending.remove(v);live.add(v);g[v]=r;front.append(v)
    else:
        # Root closure: each attained unordered operand pair is inspected once.
        done=set()
        for a in front:
            done.add(a)
            for b in sorted(done):
                for v,r in results(a,b,limit):
                    if v in V-live:live.add(v);g[v]=r;front.append(v)
    # g is a topological actual-word witness, not a selected cyclic grammar.
    return V,live,g


def outputs_of(live,limit):
    out={}
    for a,b in combinations_with_replacement(sorted(live),2):
        for v,r in results(a,b,limit):out.setdefault(v,r)
    return out


def entry_equations(rows,live,limit,outputs=None):
    """Enumerate equation RHSs, not parameter vectors. Deduplicate directions."""
    if outputs is None:outputs=outputs_of(live,limit)
    C={r[0] for r in rows if fixed(r)};outcomes=set(outputs)-C
    seen=set()
    for a,*c in rows:
        g=gcd(*c)
        if not g:continue
        if next(x for x in c if x)<0:g=-g
        u=tuple(x//g for x in c)
        for v in sorted(outcomes,key=lambda v:(abs(v-a),v)):
            b=v-a
            if b%g:continue
            k=(u,b//g)
            if k not in seen:seen.add(k);yield k


def point_iter(rows,starts,targets,limit,state_cap=10000):
    """Constant-or-first-entry recursion on a supplied integer chart.

    Every admitted trace is covered by some yielded constant dictionary
    unless capped. A yielded dictionary has a legal witness using only
    its bounded constant labels; it need not have a bounded completion of
    its *unused* moving labels. This enlargement is sound for Santa
    synthesis, not a proof of membership in a particular chart.
    """
    seen=set();stats=dict(states=0,edges=0,complete=True,reachable=0)
    def visit(r,parent):
        sig=signature(r)
        if sig in seen:return
        if stats['states']>=state_cap:stats['complete']=False;return
        seen.add(sig);stats['states']+=1
        V,live,g=constant_closure(r,starts,limit,parent)
        if live is None:return
        if set(targets)<=live:
            stats['reachable']+=1;yield r,prune(g,targets),None
        if len(r[0])==1:return
        # Directly reuse actual attained parent recipes in the child closure.
        outputs=outputs_of(live,limit)
        for c,b in entry_equations(r,live,limit,outputs):
            if not stats['complete']:break
            if stats['edges']>=state_cap*8:stats['complete']=False;break
            stats['edges']+=1
            q=intersect(r,c,b)
            if q is not None:yield from visit(q,(live,g,outputs))
    yield from visit(rows,None)
    yield None,None,stats


def port_circuits(starts,targets,graph,max_ports=4):
    """Acquire low-order dependencies of actual target-response columns.

    Includes rank-one families of >=3 ports and fundamental column circuits
    with nonproportional columns. Ports need not be incomparable: the
    chart builder independently replaces them and rechecks the receiver.
    """
    derivatives={v:{} for v in starts}
    for v,(op,a,b) in graph.items():
        ca,cb={'+':(1,1),'-':(1,-1),'*':(b,a),'/':(Q(1,b),-Q(a,b*b))}[op]
        r={k:ca*w for k,w in derivatives[a].items()}
        for k,w in derivatives[b].items():r[k]=r.get(k,0)+cb*w
        r[v]=1;derivatives[v]={k:Q(w) for k,w in r.items() if w}
    M,I=ancestors(starts,graph);groups=defaultdict(list);cols={}
    for p in graph:
        if p in targets:continue
        c=tuple(derivatives[t].get(p,Q(0)) for t in targets);cols[p]=c
        pivot=next((v for v in c if v),None)
        if pivot is not None:groups[tuple(v/pivot for v in c)].append(p)
    out=set()
    for group in groups.values():
        group=group[:24]
        for n in range(min(max_ports,len(group)),2,-1):
            for P in combinations(group,n):
                if all(not (M[a]&I[b] or M[b]&I[a]) for a,b in combinations(P,2)):out.add(P)
                if len(out)>=2048:break
    pivots={}
    for p,c in cols.items():
        c=list(c);tag={p:Q(1)}
        for i,(row,witness) in sorted(pivots.items()):
            if not c[i]:continue
            a=c[i];c=[x-a*y for x,y in zip(c,row)]
            for q,w in witness.items():tag[q]=tag.get(q,0)-a*w
            tag={q:w for q,w in tag.items() if w}
        i=next((i for i,x in enumerate(c) if x),None)
        if i is None:
            if 3<=len(tag)<=max_ports:out.add(tuple(sorted(tag,key=lambda q:I[q])))
        else:
            a=c[i];pivots[i]=(tuple(x/a for x in c),{q:w/a for q,w in tag.items()})
    # Two source-discovered lines can interact through a common new value.
    # Their union need not have proportional individual response columns.
    lines=list(line_charts(starts,targets,graph))[:24];unions=[]
    for (P,a),(P2,b) in combinations(lines,2):
        ports=tuple(sorted(set(P)|set(P2),key=lambda q:I[q]))
        if 3<=len(ports)<=max_ports:
            overlap=len(set(a)&set(b));unions.append((ports,overlap,len(set(a)|set(b))))
    unions.sort(key=lambda z:(-z[1],-z[2],z[0]))
    merged=list(dict.fromkeys(p for p,_,_ in unions))
    return list(dict.fromkeys(merged[:64]+sorted(out,key=lambda P:(-len(P),tuple(I[p] for p in P)))))


def collision_slices(rows,limit):
    """Every collision of distinct origin labels imposes one affine equation."""
    seen=set()
    for i,j in combinations(range(len(rows)),2):
        a,*b=rows[i];c,*d=rows[j];e=tuple(x-y for x,y in zip(b,d))
        if not any(e):continue
        q=intersect(rows,e,c-a)
        if q is None:continue
        # Signature is only complete for *coordinate* restrictions. Collision
        # restrictions need a parameterization-invariant affine row space;
        # use exact normalized equation as a sufficient duplicate key here.
        g=gcd(*e,c-a)
        if next(x for x in e if x)<0:g=-g
        key=tuple(x//g for x in (*e,c-a))
        if key in seen:continue
        seen.add(key)
        if all(1<=r[0]<=limit for r in q if fixed(r)):yield q,(i,j)


def deletion_masks(rows,starts,targets,limit):
    """Actual reachability in every one-helper-deleted original dictionary."""
    vals=[r[0] for r in rows];S=set(starts);T=set(targets)
    if len(set(vals))!=len(vals):raise ValueError('source labels are not distinct')
    delete=[v for v in vals if v not in S|T];full=(1<<len(delete))-1
    omit={v:1<<i for i,v in enumerate(delete)}
    allowed={v:full^omit.get(v,0) for v in vals}
    live={v:full if v in S else 0 for v in vals};pool=concrete_recipes(vals,starts,limit)
    while True:
        change=False
        for v,rs in pool.items():
            x=live[v]
            for _,a,b in rs:x|=live[a]&live[b]&allowed[v]
            if x!=live[v]:live[v]=x;change=True
        if not change:break
    good=full
    for t in T:good&=live[t]
    return [live[v] for v in vals],[allowed[v] for v in vals],full^good,len(delete),good


def loss_equations(rows,starts,targets,limit,cap=1000000):
    """Acquire linear first-crossing equations of actual deletion cuts.

    In an injective chart, a program omitting an indispensable source label
    must first cross its original deletion closure using a new relation.
    The crossing is a sum/product incidence in one of three orientations.
    Nonlinear crossing conditions are counted, not excluded by this producer.
    """
    live,allowed,blocked,deleted,good=deletion_masks(rows,starts,targets,limit)
    n=len(rows);moving=[i for i,r in enumerate(rows) if not fixed(r)];m=set(moving)
    equations={};examined=nonlinear=0;complete=True
    def put(coeff,rhs,mask):
        g=gcd(*coeff)
        if not g or rhs%g:return
        if next(x for x in coeff if x)<0:g=-g
        k=(tuple(x//g for x in coeff),rhs//g)
        equations[k]=equations.get(k,0)|mask
    for i,j in combinations_with_replacement(range(n),2):
        a,*u=rows[i];b,*v=rows[j];both=i in m and j in m
        for k in (range(n) if i in m or j in m else moving):
            if examined>=cap:complete=False;break
            examined+=1
            cross=blocked&((live[i]&live[j]&~live[k]&allowed[k]) |
                           (live[k]&live[j]&~live[i]&allowed[i]) |
                           (live[k]&live[i]&~live[j]&allowed[j]))
            if not cross:continue
            c,*w=rows[k]
            if a+b!=c:put(tuple(x+y-z for x,y,z in zip(u,v,w)),c-a-b,cross)
            if a*b!=c:
                if both:nonlinear+=1
                else:put(tuple(b*x+a*y-z for x,y,z in zip(u,v,w)),c-a*b,cross)
        if not complete:break
    return equations,dict(deleted=deleted,indispensable=blocked.bit_count(),baseline_omittable=good.bit_count(),
                          linear_equations=len(equations),nonlinear_incidence_count=nonlinear,
                          relation_checks=examined,complete=complete)


def search(starts,targets,limit,capacity,graph,chart_cap=4,state_cap=1000):
    """Budgeted source-acquired multiport deformation and physical replay.

    Try collision-conditioned strata before general first-entry acquisition.
    Never equate an exhausted supplied stratum with the unrestricted optimum.
    """
    G=prune(graph,targets);best=None;log=[];P=port_circuits(starts,targets,G)
    candidates=[]
    seen_ports=set()
    for ports in P[:max(16,chart_cap*4)]:
        # Remove a cut port whose output has no downstream demand after
        # cutting the other ports. It is still an optional ordinary label.
        demand=needed(G,targets,ports);ports=tuple(p for p in ports if p in demand)
        if ports in seen_ports:continue
        seen_ports.add(ports)
        labels,charts,info=maximal_affine(starts,targets,G,ports)
        for r in charts:candidates.append((ports,labels,r,info))
    candidates.sort(key=lambda x:(-len(x[2][0]),sum(not fixed(r) for r in x[2]),x[0]))
    tested=set();support_calls=0
    for ports,labels,rows,info in candidates[:chart_cap]:
        rec=dict(ports=ports,dimension=len(rows[0])-1,moving=sum(not fixed(r) for r in rows),**info)
        # Collision branches may still have free coordinates. Process only a
        # bounded collection; the generic entry route remains exact if run
        # without a cap. Prefer fixing an expensive port to an attained value.
        slices=list(collision_slices(rows,limit));slices.sort(key=lambda s:(-sum(fixed(r) for r in s[0]),s[1]))
        rec['collision_strata']=len(slices);rec['runs']=[]
        # Necessary cost-loss conditions are ranked before numerical entry.
        # The ordinary chart root remains a separate complete (if uncapped)
        # source-directed route, including nonlinear crossings.
        eq,loss=loss_equations(rows,starts,targets,limit,cap=250000)
        rec['loss']=loss
        loss_slices=[]
        for (c,b),mask in sorted(eq.items(),key=lambda item:(-item[1].bit_count(),abs(item[0][1]),item[0]))[:32]:
            q=intersect(rows,c,b)
            if q is not None and all(1<=r[0]<=limit for r in q if fixed(r)):
                loss_slices.append(q)
            if len(loss_slices)>=2:break
        branches=[r for r,_ in slices[:min(2,state_cap//20)]]+loss_slices+[rows]
        budget=max(1,state_cap//len(branches))
        for r in branches:
            for q,g,stats in point_iter(r,starts,targets,limit,state_cap=budget):
                if stats is not None:rec['runs'].append(stats);continue
                V=frozenset(row[0] for row in q if fixed(row))
                if V in tested:continue
                tested.add(V)
                # Exact support can remove labels even without collisions.
                if V!=frozenset(labels) and support_calls<8:
                    support_calls+=1
                    pool=concrete_recipes(V,starts,limit)
                    try:support,*_=acquire(starts,targets,pool,node_cap=100000)
                    except (ResourceLimit,RecursionError):support=None
                    if support is not None:
                        live,gg=closure(starts,pool,support,{})
                        if set(targets)<=live and len(gg)<len(g):g=prune(gg,targets)
                if len(g)>=len(G) or (best is not None and len(g)>=len(best)):continue
                p=schedule(g,starts,targets,limit,capacity,list(G))
                if p is not None:best=p
        log.append(rec)
    if best is not None:replay(starts,targets,limit,capacity,best)
    return best,dict(port_circuits=len(P),charts_acquired=len(candidates),dictionaries_tested=len(tested),charts=log)


def paired_entries(starts,targets,limit,capacity,graph,state_cap=100000,line_cap=64):
    """Join two acquired lines at a common value, then replay actual closure.

    The one-write pool from the full dictionary is only a proposal relation.
    It is NOT an attained prefix: both moving supports are removed, and all
    admitted values are reconstructed from the real starts. The join avoids
    a Cartesian product of parameter lists. A shared value is a candidate
    instruction contraction, not an instruction until the replay succeeds.
    """
    from affine_fibers import interval
    from coordinate_optimizer import partners
    G=prune(graph,targets);D=set(starts)|set(G);S=set(starts);T=set(targets)
    fullout=defaultdict(list)
    for a,b in combinations_with_replacement(sorted(D),2):
        for v,r in results(a,b,limit):fullout[v].append(r)
    E=sorted(D|fullout.keys());Eset=set(E);lines=list(line_charts(starts,targets,G))[:line_cap]
    candidates=[];index=defaultdict(list);truncated=False
    for i,(ports,d) in enumerate(lines):
        lo,hi=interval([(v,s) for v,s in d.items()],limit)
        p,q=sorted(ports,key=lambda v:-abs(d[v]));a,b=d[p],d[q]
        for x in E:
            if (x-p)%a:continue
            k=(x-p)//a
            if not k or not lo<=k<=hi or q+b*k not in Eset:continue
            X={v:v+s*k for v,s in d.items()}
            if len(candidates)>=state_cap:truncated=True;break
            c=len(candidates);candidates.append((i,X))
            for v in set(X.values()):index[v].append(c)
        if truncated:break
    joined=defaultdict(set);count=0;join_truncated=False
    for items in index.values():
        for a,b in combinations(items,2):
            i,X=candidates[a];j,Y=candidates[b]
            if i==j or X.keys()&Y.keys():continue
            if i>j:i,j,a,b=j,i,b,a
            if (a,b) in joined[i,j]:continue
            if count>=state_cap:join_truncated=True;break
            joined[i,j].add((a,b));count+=1
        if join_truncated:break
    best=None;stats=dict(lines=len(lines),candidate_parameters=len(candidates),
                         join_pairs=count,join_groups=len(joined),tested=0,reachable=0,
                         complete=not (truncated or join_truncated),physical_wins=0)
    for (i,j),items in sorted(joined.items(),key=lambda item:(-len(item[1]),item[0])):
        B=D-set(lines[i][1])-set(lines[j][1])
        pool={v:[r for r in fullout[v] if set(r[1:])<=B] for v in B-S}
        root,g=closure(starts,pool,set(pool),{});lost=B-root;cache={}
        def root_recipe(v):
            if v not in cache:
                cache[v]=next((r for r in fullout.get(v,()) if r[1] in root and r[2] in root),None)
            return cache[v]
        for a,b in sorted(items):
            extra=set(candidates[a][1].values())|set(candidates[b][1].values())
            if len(B|extra)>=len(D):continue
            stats['tested']+=1;pending=lost|(extra-root);live=set(root);added={};front=[]
            for v in sorted(pending):
                r=root_recipe(v)
                if r is not None:pending.remove(v);live.add(v);front.append(v);added[v]=r
            for x in front:
                for v in sorted(pending):
                    r=next((r for z,r in partners(v,x,limit) if z in live),None)
                    if r is not None:pending.remove(v);live.add(v);front.append(v);added[v]=r
            if not T<=live:continue
            stats['reachable']+=1;candidate=prune({**g,**added},targets)
            if len(candidate)>=len(G) or (best is not None and len(candidate)>=len(best)):continue
            p=schedule(candidate,starts,targets,limit,capacity,list(candidate),trials=128)
            if p is not None:replay(starts,targets,limit,capacity,p);best=p;stats['physical_wins']+=1
    return best,stats
