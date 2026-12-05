"""Exact sign contraction and 3-adic cyclic symmetry of ternary tensions.
No polynomial bound on unrestricted residual rank. All caps refuse.
"""
from itertools import combinations
from color_syndrome import cycle_columns, integrate


def carrier(cols,t):
    t=tuple(t);C=tuple(tuple(v) for v in cols)
    if any(len(v)!=len(t) for v in C) or any(a not in (0,1,2) for v in C+(t,) for a in v):
        raise ValueError('ternary carrier')
    return C,t


def rref(C,t):
    """Canonical affine row space, None iff inconsistent; actual pivot columns."""
    n=len(C);A=[[v[i] for v in C]+[a] for i,a in enumerate(t)];P=[];k=0
    for j in range(n):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i];a=A[k][j];A[k]=[a*b%3 for b in A[k]]
        for i in range(len(A)):
            if i!=k and A[i][j]:
                a=A[i][j];A[i]=[(b-a*c)%3 for b,c in zip(A[i],A[k])]
        P.append(j);k+=1
    if any(a[-1] for a in A[k:]):return None
    return tuple(tuple(a) for a in A[:k]),tuple(P)


def compact(C,t):
    R=rref(C,t)
    if R is None:return None
    A,P=R
    return tuple(tuple(a[j] for a in A) for j in range(len(C))),tuple(a[-1] for a in A),P


def affine_forms(A,P,n):
    """Actual parameter forms (constant last) of an affine linear fibre."""
    F=tuple(i for i in range(n) if i not in P);pos={i:j for j,i in enumerate(P)}
    return tuple(tuple((-A[pos[i]][j])%3 for j in F)+(A[pos[i]][-1],) if i in pos else
        tuple(int(i==j) for j in F)+(0,) for i in range(n))


def mul(v,k):return tuple(a*k%3 for a in v)


def add(v,w,k=1):return tuple((a+k*b)%3 for a,b in zip(v,w))


def nz(v):return next((a for a in v if a),0)


def consequences(F):
    """All fixed/pair affine relations and homogeneous triples at a fixed point.
    eq entries (i,j,a) mean s_i=a*s_j. fixed entries (i,a) mean s_i=a.
    """
    fixed=[];eq=[];directions={};exact={}
    for i,f in enumerate(F):
        u=f[:-1];a=nz(u)
        if not a:
            if not f[-1]:return None
            fixed.append((i,f[-1]));continue
        key=mul(u,a)
        if key in directions:
            j,b=directions[key];k=a*b%3;d=(f[-1]-k*F[j][-1])%3
            if not d:eq.append((i,j,k))
            else:
                pairs=[(x,y) for x in (1,2) for y in (1,2) if (x-k*y)%3==d]
                assert len(pairs)==1
                fixed.extend(((i,pairs[0][0]),(j,pairs[0][1])))
        else:directions[key]=(i,a)
        exact.setdefault(f,i)
    # First close all affine unary/binary relations; if any remain this
    # round need not enumerate triples. Every strict step shrinks carrier.
    if fixed or eq:return fixed,eq
    for i,j in combinations(range(len(F)),2):
        for a in (1,2):
            g=add(F[i],F[j],a)
            for b in (1,2):
                k=exact.get(mul(g,b))
                if k is not None and k not in (i,j):
                    # f_i+a*f_j=b*f_k, so f_i=a*f_j=-b*f_k on signs.
                    eq.extend(((i,j,a),(i,k,-b%3)))
    return fixed,eq


def contract(C,t,fixed,eq):
    """Simultaneous signed partition, exact affine substitution and lift."""
    n=len(C);adj=[[] for _ in C];pins=[[] for _ in C]
    for i,a in fixed:pins[i].append(a)
    for i,j,a in eq:adj[i].append((j,a));adj[j].append((i,a))
    out=[];seen={};chart=[None]*n
    for root in range(n):
        if root in seen:continue
        seen[root]=1;Q=[root];pin=None
        for i in Q:
            a=seen[i]
            for x in pins[i]:
                b=x*a%3
                if pin is not None and b!=pin:return None
                pin=b
            for j,b in adj[i]:
                c=a*b%3
                if j in seen:
                    if seen[j]!=c:return None
                else:seen[j]=c;Q.append(j)
        v=(0,)*len(t)
        for i in Q:v=add(v,C[i],seen[i])
        if pin is None:
            j=len(out);out.append(v)
            for i in Q:chart[i]=(j,seen[i])
        else:
            t=add(t,v,-pin)
            for i in Q:chart[i]=(None,pin*seen[i]%3)
    return tuple(out),t,tuple(chart)


def lift(chart,s):return tuple(a if j is None else a*s[j]%3 for j,a in chart)


def closure(cols,target,initial=()):
    """Preserve the entire actual sign fibre bijectively, not its span.
    initial: source-certified homogeneous sign equalities, e.g. triangle rows.
    """
    C,t=carrier(cols,target);charts=[];rounds=0
    if initial:
        R=contract(C,t,(),initial)
        if R is None:return None
        C,t,H=R;charts.append(H)
    while True:
        R=rref(C,t)
        if R is None:return None
        A,P=R;C=tuple(tuple(a[j] for a in A) for j in range(len(C)));t=tuple(a[-1] for a in A)
        E=consequences(affine_forms(A,P,len(C)))
        if E is None:return None
        f,e=E
        if not(f or e):return C,t,P,tuple(charts),rounds
        R=contract(C,t,f,e)
        if R is None:return None
        D,t,H=R;assert len(D)<len(C);C=D;charts.append(H);rounds+=1


def components(C,t):
    """Use actual pivot columns as a basis; split independent normal blocks."""
    R=compact(C,t)
    if R is None:return None
    C,t,P=R;r=len(t);parent=list(range(r));support=[];free=[]
    def root(i):
        while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
        return i
    for j,c in enumerate(C):
        S=[i for i,a in enumerate(c) if a];support.append(S)
        if not S:free.append(j);continue
        for i in S[1:]:parent[root(i)]=root(S[0])
    groups={};columns={}
    for i in range(r):groups.setdefault(root(i),[]).append(i)
    for j,S in enumerate(support):
        if S:columns.setdefault(root(S[0]),[]).append(j)
    return tuple((tuple(columns[k]),tuple(tuple(C[j][i] for i in I) for j in columns[k]),tuple(t[i] for i in I)) for k,I in groups.items()),tuple(free)


def count_local(C,t,cap=None,mod=None):
    """Positive convolution, explicit reachable labels, exact integer or residue.
    Witness tags are actual, even when the modular coefficient is zero.
    """
    D={(0,)*len(t):(1,0)};peak=1
    if cap is not None and cap<1:raise RuntimeError('state cap')
    for j,c in enumerate(C):
        N={}
        for u,(a,h) in D.items():
            for s in (1,2):
                v=add(u,c,s);b,k=N.get(v,(0,h|((s==2)<<j)))
                z=a+b;N[v]=(z if mod is None else z%mod,k)
                if cap is not None and len(N)>cap:raise RuntimeError('state cap')
        D=N;peak=max(peak,len(D))
    if t not in D:return 0,None,peak
    a,h=D[t];return a,tuple(1+int(h>>j&1) for j in range(len(C))),peak


def solve(cols,target,cap=None,initial=(),precision=None):
    """Exact existence/count unless capped; precision affects counts only.
    The explicit support dictionary retains even zero-residue attained labels.
    """
    C,t=carrier(cols,target);M=None if precision is None else 3**precision
    if precision is not None and (type(precision) is not int or precision<1):raise ValueError('precision')
    R=closure(C,t,initial)
    if R is None:return dict(status='UNSAT',count=0)
    A,b,P,H,rounds=R;parts,free=components(A,b);s=[1]*len(A);count=2**len(free);peak=1
    stats=dict(residual_signs=len(A),residual_rank=len(b),component_rank=max((len(u) for _,_,u in parts),default=0),rounds=rounds)
    try:
        for I,V,u in parts:
            a,x,p=count_local(V,u,cap,M);peak=max(peak,p)
            if x is None:return dict(stats,status='UNSAT',count=0,peak=peak)
            for j,v in zip(I,x):s[j]=v
            count*=a
            if M is not None:count%=M
    except RuntimeError:return dict(stats,status='UNRESOLVED')
    for H0 in reversed(H):s=lift(H0,s)
    assert len(s)==len(C) and all(x in (1,2) for x in s)
    assert all(sum(x*c[i] for x,c in zip(s,C))%3==t[i] for i in range(len(t)))
    return dict(stats,status='SAT',count=count if M is None else count%M,witness=tuple(s),peak=peak)


def triangle_equalities(E,n):
    pos={e:i for i,e in enumerate(E)};adj=[set() for _ in range(n)];eq=[]
    for u,v in E:adj[u].add(v);adj[v].add(u)
    for u,v in E:
        for w in sorted(adj[u]&adj[v]):
            if w>v:
                i,j,k=pos[u,v],pos[v,w],pos[u,w]
                eq.extend(((i,j,1),(i,k,2)))
    return tuple(eq)


def solve_graph(a,cap=None,precision=None):
    E,T,C,r=cycle_columns(a);R=solve(C,(0,)*r,cap,triangle_equalities(E,len(a)),precision)
    if R['status']=='SAT':R['colors']=integrate(len(a),E,T,R['witness'])
    R['cycle_rank']=r
    return R


def signed_orbit_quotient(cols,target,perm,signs,precision=1):
    """Exact mod 3^e count reduction under a supplied signed 3-power symmetry.
    The fixed-sign chart is an attained subset, not the whole solution set.
    """
    C,t=carrier(cols,target);n=len(C);p=tuple(perm);a=tuple(signs)
    if sorted(p)!=list(range(n)) or len(a)!=n or any(x not in (1,2) for x in a) or type(precision) is not int or precision<1:raise ValueError('action')
    # C(P s)=t iff C s=t: compare exact affine row spaces.
    if rref(C,t)!=rref(tuple(mul(C[p[i]],a[i]) for i in range(n)),t):raise ValueError('not an affine symmetry')
    seen=set();cycles=[];exponent=0
    for i in range(n):
        if i in seen:continue
        Q=[];j=i;prod=1
        while j not in seen:
            seen.add(j);Q.append(j);prod=prod*a[j]%3;j=p[j]
        assert j==i
        k=len(Q);r=0
        while k%3==0:k//=3;r+=1
        if k!=1 or prod!=1:raise ValueError('not a signed 3-power action')
        cycles.append(Q);exponent=max(exponent,r)
    # Gauge each signed orbit to a plain permutation, then take tau=P^(3^(e-1)).
    D=[];chart=[None]*n
    for Q in cycles:
        L=len(Q);d=1
        for _ in range(min(precision-1,exponent)):
            if d>=L:break
            d*=3
        d=min(d,L);weights=[];w=1
        for i in Q:weights.append(w);w=w*a[i]%3
        assert w==1
        for h in range(d):
            v=(0,)*len(t);j=len(D)
            for k in range(h,L,d):
                i=Q[k];v=add(v,C[i],weights[k]);chart[i]=(j,weights[k])
            D.append(v)
    return tuple(D),t,tuple(chart),exponent


def symmetry_count(cols,target,perm,signs,precision=1,cap=None):
    D,t,H,e=signed_orbit_quotient(cols,target,perm,signs,precision)
    R=solve(D,t,cap,precision=precision)
    if R['status']=='UNRESOLVED':return R
    out=dict(residue=R['count'],fixed_signs=len(D),action_exponent=e,precision=precision,
             status='NONZERO' if R['count'] else 'ZERO_RESIDUE')
    if R['status']=='SAT':out['witness']=lift(H,R['witness'])
    return out


def edge_action(E,perm):
    pos={e:i for i,e in enumerate(E)};p=[];s=[]
    for u,v in E:
        x,y=perm[u],perm[v];p.append(pos[min(x,y),max(x,y)]);s.append(1 if x<y else 2)
    return tuple(p),tuple(s)


def decide(cols,target,initial=(),projection_cap=1024,search_cap=None):
    """Combine sign contraction, positive saturation and the read-twice
    anti-modular compiler. Use exact arbitrary guards only for the residue.
    """
    from color_syndrome import saturation,lift_saturation
    from color_affine_boundary import Form,Guard
    from color_sign_boundary import solve_framed
    C,t=carrier(cols,target);R=closure(C,t,initial)
    if R is None:return dict(status='UNSAT')
    A,b,_,H,rounds=R;parts,free=components(A,b);s=[1]*len(A)
    stats=dict(residual_signs=len(A),residual_rank=len(b),rounds=rounds,paired_directions=0,framed_signs=0,search_nodes=0,four_row_components=0)
    for I,V,u in parts:
        Q4=four_row_basis(V,u)
        if Q4 is not None:
            stats['four_row_components']+=1
            w=four_matching(len(V),Q4)
            if w is None:return dict(stats,status='UNSAT')
            for j,v in zip(I,w):s[j]=v
            continue
        S=saturation(V,u);stats['paired_directions']+=len(S['pairs'])
        X=tuple(S['projected']);y=S['projected_target'];Q=rref(X,y)
        if Q is None:return dict(stats,status='UNSAT')
        M,P=Q;F=[i for i in range(len(X)) if i not in P];forms=affine_forms(M,P,len(X));m=len(F)
        G=tuple(Guard(((Form.var(i),False),)) for i in range(m))
        G+=tuple(Guard(((Form(tuple((j,a) for j,a in enumerate(f[:-1]))+((-1,f[-1]),)),False),)) for i,f in enumerate(forms) if i in P)
        q=solve_framed(G,range(m),projection_cap=projection_cap,search_cap=search_cap)
        stats['framed_signs']+=q.get('sign_eliminated',0);stats['search_nodes']+=q.get('nodes',0)
        if q['status']!='SAT':return dict(stats,status=q['status'])
        x=[sum(a*q['witness'][j] for j,a in enumerate(f[:-1]))%3 for f in forms]
        x=[(a+f[-1])%3 for a,f in zip(x,forms)]
        z=lift_saturation(S,x)
        for j,v in zip(I,z):s[j]=v
    for H0 in reversed(H):s=lift(H0,s)
    assert all(x in (1,2) for x in s) and all(sum(x*c[i] for x,c in zip(s,C))%3==t[i] for i in range(len(t)))
    return dict(stats,status='SAT',witness=tuple(s))


def four_row_basis(C,t,cap=200000):
    """Try to acquire a weight-four basis with each sign used at most twice.
    Every candidate is an actual homogeneous equation from the affine fibre.
    Refusal is not a negative colouring certificate; greedy basis not optimal.
    """
    if any(t):return None
    R=rref(C,t)
    if R is None:return None
    A,P=R;n=len(C);F=affine_forms(A,P,n);buckets={};count=0;degree=[0]*n;rows=[];piv={}
    if not P:return ()
    def add_row(row):
        v=[0]*n
        for i,a in row:v[i]=a
        for i,w in sorted(piv.items()):
            if v[i]:v=[(x-v[i]*y)%3 for x,y in zip(v,w)]
        j=next((i for i,x in enumerate(v) if x),None)
        if j is None:return
        piv[j]=tuple(x*v[j]%3 for x in v);rows.append(row)
        for i,a in row:degree[i]+=1
    for i,j in combinations(range(n),2):
        for a in (1,2):
            g=add(F[i],F[j],a);b=nz(g)
            # A zero pair is a prior contraction obligation, not needed here.
            if not b:continue
            key=mul(g,b)
            for k,l,c,d in buckets.get(key,()):
                count+=1
                if cap is not None and count>cap:return None
                if len({i,j,k,l})!=4 or any(degree[h]>=2 for h in (i,j,k,l)):continue
                # b*(s_i+a*s_j)=d*(s_k+c*s_l).
                row=tuple(sorted(((i,b),(j,a*b%3),(k,-d%3),(l,-c*d%3))))
                add_row(row)
                if len(rows)==len(P):return tuple(rows)
            buckets.setdefault(key,[]).append((i,j,a,b))
    return None


def four_matching(n,rows):
    """Decision of signed 2-in-4 rows with at most two uses of each sign.
    Weight counts covered REQUIRED vertices. Singly used terminals can be
    unmatched, which means their signed contribution is +1.
    """
    import networkx as nx
    G=nx.Graph();required=set();occ=[[] for _ in range(n)]
    def node(req=True):
        j=len(G);G.add_node(j)
        if req:required.add(j)
        return j
    for row in rows:
        if len(row)!=4 or len({i for i,a in row})!=4 or any(not 0<=i<n or a not in (1,2) for i,a in row):raise ValueError('four-row carrier')
        T=[]
        for i,a in row:
            v=node();T.append(v);occ[i].append((v,a))
        for _ in range(2):
            z=node();G.add_edges_from((z,v) for v in T)
    if any(len(L)>2 for L in occ):raise ValueError('not read twice')
    indicators=[]
    for L in occ:
        if not L:indicators.append(None);continue
        u,a=L[0]
        if len(L)==1:
            required.remove(u);indicators.append((u,None,a));continue
        v,b=L[1]
        if a==b:G.add_edge(u,v);indicators.append((u,v,a))
        else:z=node();G.add_edge(u,z);G.add_edge(v,z);indicators.append((u,z,a))
    for u,v in G.edges:G[u][v]['weight']=int(u in required)+int(v in required)
    M=nx.max_weight_matching(G);mate={u:v for e in M for u,v in (e,e[::-1])}
    if not required<=set(mate):return None
    s=[]
    for I in indicators:
        if I is None:s.append(1);continue
        u,v,a=I;selected=mate.get(u)==v;s.append(a if selected else -a%3)
    assert all(sum(a*s[i] for i,a in row)%3==0 for row in rows)
    return tuple(s)
