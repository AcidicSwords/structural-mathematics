"""Acquire shared paid products by rank-tight intersections of actual returns.

For M=A B of rank r, col(A), row(B) carry the inverse pairing
    <y B, A x>_M = y.x.
A rank-two term H=u1*v1+u2*v2 removes two ranks from M iff its
column/row factors belong to these spaces and <vi,uj>_M=delta_ij.
For several M, acquire common columns and solve the row equalities jointly.
"""
from itertools import combinations
from receiver_span import packed_span


def basis(vectors):
    s=packed_span()
    for v in vectors:s.add(v)
    return tuple(s.generators)


def intersection(a,b):
    """Actual span intersection with original-generator provenance."""
    A=packed_span();R=packed_span();I=packed_span();orig=[]
    for v in a:A.add(v)
    for v in b:
        r,_=A.reduce(v);rem,tag=R.reduce(r)
        if rem:R.add(r);orig.append(v)
        else:
            w=v
            for i,x in enumerate(orig):
                if tag>>i&1:w^=x
            I.add(w)
    return tuple(I.generators)


def chart(vectors):
    s=packed_span()
    for v in vectors:
        if not s.add(v):raise ValueError('dependent factor basis')
    return s


def coords(s,v):
    r,t=s.reduce(v)
    if r:raise ValueError('factor outside actual space')
    return t


def lift(coefficients,values):
    v=0
    while coefficients:
        q=coefficients&-coefficients;coefficients^=q;v^=values[q.bit_length()-1]
    return v


def dual_pair(constraints,n):
    """Two right hand sides in one exact F2 elimination."""
    p={}
    for row,rhs in constraints:
        while row:
            k=row.bit_length()-1
            if k not in p:p[k]=(row,rhs);break
            v,w=p[k];row^=v;rhs^=w
        if not row and rhs:return None
    x=y=0
    for k,(row,rhs) in sorted(p.items()):
        if ((row&x).bit_count()^rhs)&1:x|=1<<k
        if ((row&y).bit_count()^(rhs>>1))&1:y|=1<<k
    return x,y


def common_spaces(factors):
    if not factors or any(len(f)<2 for f in factors):return (),()
    U,V=map(tuple,zip(*factors[0]))
    for f in factors[1:]:
        a,b=zip(*f);U=intersection(U,a);V=intersection(V,b)
        if min(len(U),len(V))<2:return (),()
    return U,V


def shared_atom(factors,pair_cap=256):
    """Return a rank-two atom tight for every supplied matrix, or None.

    Exhaustive over column pairs for dim(U)<=5, otherwise bounded proposal
    over basis/small-sum pairs. The row half is solved, not enumerated.
    A miss with a cap is not an exclusion certificate.
    """
    U,V=common_spaces(factors)
    if min(len(U),len(V))<2:return None
    C=[]
    for f in factors:
        a,b=zip(*f);ac,bc=chart(a),chart(b)
        ys=[coords(bc,v) for v in V]
        C.append(tuple(sum(((coords(ac,u)&y).bit_count()&1)<<j for j,y in enumerate(ys)) for u in U))
    # For a fixed 2-space of columns, the necessary and sufficient
    # constraints on rows are linear. We solve both dual rows together.
    vectors=[1<<i for i in range(len(U))]
    if len(U)<=5:vectors+= [x for x in range(1,1<<len(U)) if x.bit_count()>1]
    else:vectors += [a^b for a,b in combinations(vectors,2)][:32]
    functionals={x:tuple(lift(x,c) for c in C) for x in vectors}
    tried=0
    for x,y in combinations(vectors,2):
        if len(U)>5 and tried>=pair_cap:break
        tried+=1;A,B=functionals[x],functionals[y]
        if not A[0] or not B[0] or A[0]==B[0]:continue
        equations=[(a^A[0],0) for a in A[1:]]+[(b^B[0],0) for b in B[1:]]+[(A[0],1),(B[0],2)]
        w=dual_pair(equations,len(V))
        if w is not None:
            return ((lift(x,U),lift(w[0],V)),(lift(y,U),lift(w[1],V)))
    return None


def acquire(planes,h,l,pair_cap=256,max_atoms=None):
    """Monotone source-acquired shared rank reductions, then residual planes.

    Every returned product is actual, and every residual is checked against
    the expected exact rank drop. Group size selection is heuristic.
    """
    from joint_banked import factor,outer
    residual=list(planes);F=[factor(m,h,l) for m in residual];atoms=[]
    active=set(i for i,f in enumerate(F) if len(f)>=2)
    while len(active)>1 and (max_atoms is None or len(atoms)<max_atoms):
        i=min(active,key=lambda j:(-len(F[j]),j));group=[i];w=None
        for j in sorted(active-{i},key=lambda j:(-len(F[j]),j)):
            z=shared_atom([F[k] for k in (*group,j)],pair_cap)
            if z is not None:group.append(j);w=z
        if w is None:active.remove(i);continue
        H=0
        for a,b in w:H^=outer(a,b,l)
        assert len(factor(H,h,l))==2
        direction=0
        for j in group:
            old=len(F[j]);residual[j]^=H;F[j]=factor(residual[j],h,l)
            assert len(F[j])==old-2
            direction|=1<<j
            if len(F[j])<2:active.discard(j)
        atoms.append((w,direction))
    # Exact replay against the actual input, even when a proposal cap hit.
    for j,m in enumerate(planes):
        got=residual[j]
        for w,d in atoms:
            if d>>j&1:
                for a,b in w:got^=outer(a,b,l)
        assert got==m
    return tuple(atoms),tuple(residual)


def residual_products(planes,h,l):
    from joint_banked import mixed_generators
    old=mixed_generators(planes,h,l);common,R=acquire(planes,h,l)
    proposed=common+mixed_generators(R,h,l)
    return proposed if len(proposed)<len(old) else old


def mixed_planes(table,outputs,h,l):
    """Only complete banks enter this receiver. Return exact pure coordinates."""
    pure=[];planes=[]
    for o in range(outputs):
        a=sum(((table[i*l]>>o)&1)<<i for i in range(h))
        b=sum((((table[j]^table[0])>>o)&1)<<j for j in range(l))
        m=sum((((table[i*l+j]>>o)&1)^((a>>i)&1)^((b>>j)&1))<<(i*l+j)
              for i in range(h) for j in range(l))
        pure.append((a,b));planes.append(m)
    return tuple(pure),tuple(planes)


def extend_tail(table,outputs,complete,l,pure,products):
    """Acquire unobserved bank-factor bits only after complete-bank synthesis.

    The tail's receiver is the actual t valid cells, NOT the absent cells.
    For t<=8, minimize extra last-bank-only atoms exactly when the optimum
    is 0 or 1, and also for t<=3 (at most two nonzero mixed columns).
    More general residual rank minimization is not claimed.
    """
    from joint_banked import Plan, factor, outer
    t=len(table)-complete*l
    if not 0<t<l:raise ValueError('invalid partial bank')
    if any(b&1 for fs,_ in products for _,b in fs):raise ValueError('mixed factors must vanish at the anchor column')
    # Last-bank anchor value is already a free pure-bank coordinate.
    pure=tuple((a|(((table[complete*l]>>o)&1)<<complete),b) for o,(a,b) in enumerate(pure))
    rhs=sum((table[complete*l+j]^table[complete*l]^table[j]^table[0])<<(outputs*j) for j in range(t))
    columns=[]
    for fs,d in products:
        for _,b in fs:columns.append(sum(d<<(j*outputs) for j in range(t) if b>>j&1))
    s=packed_span();orig=[]
    for i,col in enumerate(columns):
        if s.add(col):orig.append(i)
    rem,tag=s.reduce(rhs)
    best=None
    if rem==0:best=(tag,(),0)
    elif t<=8:
        # One extra atom on the last bank has an arbitrary output direction
        # and a single low-address mask. Column 0 is zero by the anchor.
        for low in range(2,1<<t,2):
            z=packed_span();ids=[]
            for i,col in enumerate(s.generators):z.add(col);ids.append(i)
            for o in range(outputs):
                v=sum(1<<(j*outputs+o) for j in range(t) if low>>j&1)
                if z.add(v):ids.append(len(s.generators)+o)
            r,u=z.reduce(rhs)
            if r:continue
            x=0;d=0
            for k,i in enumerate(ids):
                if u>>k&1:
                    if i<len(s.generators):x|=1<<i
                    else:d|=1<<(i-len(s.generators))
            assert d
            best=(x,((((1<<complete,low),),d),),1);break
    if best is None:
        # Exact residual decomposition on the single actual last row.
        R=sum(((rem>>(j*outputs+o))&1)<<(o*t+j) for o in range(outputs) for j in range(t))
        fs=factor(R,outputs,t)
        best=(tag,tuple((((1<<complete,v),),d) for d,v in fs),len(fs))
    tag,extra,_=best;enabled={orig[i] for i in range(len(orig)) if tag>>i&1};out=[];k=0
    for fs,d in products:
        pairs=[]
        for a,b in fs:
            pairs.append((a|((k in enabled)<<complete),b));k+=1
        out.append((tuple(pairs),d))
    out.extend(extra);h=complete+1
    planes=[0]*outputs
    for fs,d in out:
        m=0
        for a,b in fs:m^=outer(a,b,l)
        for j in range(outputs):
            if d>>j&1:planes[j]^=m
    F=[factor(m,h,l) for m in planes]
    independent=sum((len(f)+1)//2 for f in F)
    if len(out)>independent:
        out=[(f[k:k+2],1<<j) for j,f in enumerate(F) for k in range(0,len(f),2)]
    return Plan(h,l,outputs,pure,tuple(out),independent)


def improve_plan(table,p):
    """Try source-acquired common products and receiver-sufficient tail lifts.

    The old plan remains an explicit fallback. Basis size and clean workspace
    are unchanged because only the choice of mixed terms changes.
    """
    from joint_banked import Plan, factor, outer, eval_plan, mixed_generators
    table=list(map(int,table));h,l,o=p.banks,p.columns,p.outputs
    planes=[0]*o
    for fs,d in p.products:
        m=0
        for a,b in fs:m^=outer(a,b,l)
        for j in range(o):
            if d>>j&1:planes[j]^=m
    common,R=acquire(planes,h,l)
    choices=[p,Plan(h,l,o,p.pure,common+mixed_generators(R,h,l),p.independent_products)]
    complete,t=divmod(len(table),l)
    if complete and t:
        pure,M=mixed_planes(table,o,complete,l)
        # The partial row is not an extra fixed equation in the shared rank
        # acquisition; it is restored in the actual receiver after it.
        products=residual_products(M,complete,l)
        choices.append(extend_tail(table,o,complete,l,pure,products))
    best=min(choices,key=lambda q:len(q.products))
    assert all(eval_plan(best,i)==v for i,v in enumerate(table))
    return best
