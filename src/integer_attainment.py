"""JP: target-relative integer holes and affine collision charts.

All counts are ordinary integers unless a modulus exponent is supplied.
A zero modular count is not an UNSAT certificate. All caps refuse.
"""
from fractions import Fraction
from itertools import combinations

HOLE = ((0,0,2),(0,1,0),(0,2,1),(1,1,1),(1,2,0),(2,0,0),(2,2,1),(2,2,2))
HOLE_FRACTION = tuple(Fraction(v,7) for v in (4,2,1,5,2,3,1,3))
HOLE_SIGNED = (0,0,1,1,0,1,-1,1)
HOLE2 = ((0,0,2),(0,1,0),(0,2,1),(0,2,2),(1,0,1),(1,2,0),(2,0,1),(2,1,2),(2,2,0))
HOLE2_FRACTION = tuple(Fraction(v,5) for v in (1,2,1,1,3,2,1,3,1))
HOLE2_SIGNED = (1,0,1,-1,0,1,0,1,0)
HOLE2_COVERS = ((0,1,0,1,2,0,0,1,1),(1,1,1,0,2,1,0,2,1))


def carrier(n, triples):
    T = tuple(tuple(e) for e in triples)
    if not isinstance(n,int) or n<1 or len(set(T))!=len(T):
        raise ValueError("3DM carrier")
    if any(len(e)!=3 or any(not isinstance(v,int) or not 0<=v<n for v in e) for e in T):
        raise ValueError("triple endpoint")
    return T


def rows(n,T):
    R=[[] for _ in range(3*n)]
    for j,e in enumerate(T):
        for a,v in enumerate(e): R[a*n+v].append(j)
    return R


def incidence(n,T,u):
    if len(T)!=len(u):raise ValueError("weight count")
    return tuple(sum(u[j] for j in L) for L in rows(n,T))


def single_defect(n,triples,conductor_two=False):
    """Parsimonious synchronized fallback reduction for arbitrary 3DM.
    On 3-regular sources also supplies a uniform positive fractional lift.
    All auxiliary coordinates are local to the indicated vertex class.
    """
    T=carrier(n,triples);N=3*n+3;off=3*n
    fallback=tuple(e for i in range(n) for e in
        ((i,n+i,n+i),(n+i,i,2*n+i),(2*n+i,2*n+i,i)))
    connectors=tuple((n+i,2*n+i,n+i) for i in range(1,n))+tuple(
        (2*n+i,n+(i+1)%n,2*n+(i+1)%n) for i in range(n))
    gate=HOLE2 if conductor_two else HOLE
    gate_fraction=HOLE2_FRACTION if conductor_two else HOLE_FRACTION
    gate_signed=HOLE2_SIGNED if conductor_two else HOLE_SIGNED
    pair=(0,5) if conductor_two else (0,4)
    H=tuple(tuple(off+j for j in e) for e in gate)
    bridge=((off+2,2*n,n),(n,off+1,off+1))
    E=T+fallback+connectors+H+bridge
    signed=(0,)*len(T)+(1,)*len(fallback)+(0,)*len(connectors)+gate_signed+(0,0)
    near=fallback+tuple(H[j] for j in pair)
    assert incidence(N,E,signed)==(1,)*(3*N)
    assert len(near)==N-1 and all(len({e[i] for e in near})==N-1 for i in range(3))
    fraction=None;dilations=()
    if conductor_two:
        dilations=tuple((0,)*len(T)+(k,)*len(fallback)+(0,)*len(connectors)+g+(0,0) for k,g in zip((2,3),HOLE2_COVERS))
        assert all(incidence(N,E,g)==(k,)*(3*N) for k,g in zip((2,3),dilations))
    if all(len(L)==3 for L in rows(n,T)):
        fraction=(Fraction(1,6),)*len(T)+(Fraction(1,2),)*(len(fallback)+len(connectors))
        fraction+=tuple(a/2+Fraction(int(j in pair),2) for j,a in enumerate(gate_fraction))+(Fraction(1,2),)*2
        assert incidence(N,E,fraction)==(1,)*(3*N) and min(fraction)>=Fraction(1,10 if conductor_two else 14)
        assert max(map(len,rows(N,E)))<=4
    return dict(n=N,edges=E,signed=signed,near=near,fraction=fraction,
                original_count=len(T),fallback_count=len(fallback),connector_count=len(connectors),
                gate_size=len(gate),gate_pair=pair,dilations=dilations)


def rref(eq,n):
    """Canonical augmented GF(2) equations, RHS at bit n, None inconsistent."""
    piv={};mask=(1<<n)-1
    for z in eq:
        for k,w in sorted(piv.items(),reverse=True):
            if z>>k&1:z^=w
        if not z&mask:
            if z:return None
            continue
        k=(z&mask).bit_length()-1
        for i,w in list(piv.items()):
            if w>>k&1:piv[i]=w^z
        piv[k]=z
    return tuple(piv[k] for k in sorted(piv,reverse=True))


def parametrization(eq,n):
    """(linear mask,constant) per coordinate on a full free binary cube."""
    P=rref(eq,n)
    if P is None:return None
    mask=(1<<n)-1;D={(v&mask).bit_length()-1:v for v in P}
    free=[j for j in range(n) if j not in D];pos={j:i for i,j in enumerate(free)}
    F=[]
    for j in range(n):
        if j in pos:F.append((1<<pos[j],0))
        else:
            v=D[j];F.append((sum(1<<i for a,i in pos.items() if v>>a&1),v>>n&1))
    return len(free),tuple(F)


def evaluate(forms,t):
    return tuple(((a&t).bit_count()&1)^b for a,b in forms)


def collision_chart(n,triples,propagate=True):
    """Acquire actual parity fiber, then remove directions invisible to
    every nonempty collision flat. Propagation checks all local unit choices.
    Returns a surjective linear quotient and exact fiber-lift multiplicity.
    """
    T=carrier(n,triples);R=rows(n,T);m=len(T);eq=rref([sum(1<<j for j in L)|(1<<m) for L in R],m)
    rounds=tests=0
    if eq is None:return None
    if propagate:
        while True:
            add=[];rounds+=1
            for L in R:
                good=[]
                for j in L:
                    tests+=1
                    if rref(eq+tuple((1<<i)|((1<<m) if i==j else 0) for i in L),m) is not None:
                        good.append(j)
                if not good:return None
                add.extend(1<<j for j in L if j not in good)
            nxt=rref(eq+tuple(add),m)
            if nxt is None:return None
            if nxt==eq:break
            eq=nxt
    d,F=parametrization(eq,m);flats=set()
    for L in R:
        for i,j in combinations(L,2):
            Q=rref(tuple(F[k][0]|((1^F[k][1])<<d) for k in (i,j)),d)
            if Q is not None:flats.add(Q)
    if () in flats:return None
    mask=(1<<d)-1
    B=[];piv={}
    def reduce_tag(v):
        c=0
        for i,(b,a) in sorted(piv.items(),reverse=True):
            if v>>i&1:v^=b;c^=a
        return v,c
    for v in sorted({v&mask for Q in flats for v in Q}):
        x,c=reduce_tag(v)
        if x:
            piv[x.bit_length()-1]=(x,c^(1<<len(B)))
            B.append(v)
    B=tuple(B);r=len(B)
    def coordinates(v):
        x,c=reduce_tag(v)
        assert not x
        return c
    Q=tuple(sorted({rref([coordinates(v&mask)|((v>>d&1)<<r) for v in L],r) for L in flats}))
    return dict(d=d,forms=F,basis=B,rank=r,flats=Q,rounds=rounds,tests=tests)


def arrangement_count(n,flats,base=(),precision=None,cap=None):
    """Count complement of affine flats on a supplied affine base.
    Combine equal intersections; at modulus 2**precision discard a state
    only when ALL its possible suffix intersections have large dimension.
    """
    if precision is not None and precision<1:raise ValueError("precision")
    modulus=None if precision is None else 1<<precision
    Q=rref(base,n)
    if Q is None:return 0,0
    D={Q:1};peak=1;mask=(1<<n)-1
    if cap is not None and cap<1:raise RuntimeError("chart cap")
    flats=tuple(flats)
    if any(F is None for F in flats):raise ValueError("inconsistent flat")
    suffix=[()]*(len(flats)+1)
    if precision is not None:
        for i in range(len(flats)-1,-1,-1):
            suffix[i]=rref(suffix[i+1]+tuple(z&mask for z in flats[i]),n)
    for i,F in enumerate(flats):
        N=dict(D)
        for X,c in D.items():
            Y=rref(X+F,n)
            if Y is not None:N[Y]=N.get(Y,0)-c
        D={}
        for X,c in N.items():
            if modulus is not None:
                c%=modulus
                bound=len(rref(tuple(z&mask for z in X)+suffix[i+1],n))
                if bound<=n-precision:continue
            if c:D[X]=c
        peak=max(peak,len(D))
        if cap is not None and len(D)>cap:raise RuntimeError("chart cap")
    z=sum(c*(1<<(n-len(X))) for X,c in D.items())
    return z if modulus is None else z%modulus,peak


def split_flats(r,flats):
    """Split independent linear-coordinate components of the quotient."""
    par=list(range(r))
    def root(i):
        while par[i]!=i:
            par[i]=par[par[i]];i=par[i]
        return i
    mask=(1<<r)-1;scopes=[]
    for F in flats:
        z=0
        for v in F:z|=v&mask
        S=[i for i in range(r) if z>>i&1]
        if not S:raise ValueError("whole space flat")
        for i in S[1:]:par[root(i)]=root(S[0])
        scopes.append(S)
    groups={}
    for i in range(r):groups.setdefault(root(i),[]).append(i)
    local={k:[] for k in groups}
    for S,F in zip(scopes,flats):
        k=root(S[0]);I=groups[k];n=len(I)
        local[k].append(rref([sum(((v>>j)&1)<<i for i,j in enumerate(I))|((v>>r&1)<<n) for v in F],n))
    return [(tuple(I),tuple(local[k])) for k,I in groups.items()]


def solve_collision(n,triples,cap=None,decision=False):
    """Exact count and actual lift, with polynomial affine preparation and
    an output-sensitive intersection dictionary on each independent block.
    Resource refusal remains unresolved.
    """
    T=carrier(n,triples);C=collision_chart(n,T)
    if C is None:return dict(status="UNSAT",count=0,affine_rejection=True)
    r=C["rank"];d=C["d"];blocks=split_flats(r,C["flats"]);count=1;peak=0;z=0;precisions=[]
    try:
        for I,F in blocks:
            k=len(I)
            if decision:
                # Nonzero residue is a certified YES; enough precision
                # (k+1 bits) certifies zero as an ordinary integer.
                e=1
                while True:
                    c,p=arrangement_count(k,F,precision=e,cap=cap);peak=max(peak,p)
                    if c or e==k+1:break
                    e=min(k+1,2*e)
                precisions.append(e)
            else:
                e=None;c,p=arrangement_count(k,F,cap=cap);peak=max(peak,p);count*=c
            if not c:return dict(status="UNSAT",count=0,rank=r,peak=peak)
            eq=()
            for i,j in enumerate(I):
                c,p=arrangement_count(k,F,eq+(1<<i,),precision=e,cap=cap);peak=max(peak,p)
                b=int(not c);eq+=((1<<i)|(b<<k),);z|=b<<j
    except RuntimeError:return dict(status="UNRESOLVED",rank=r)
    # Lift the surjective quotient by Gaussian elimination and free zeros.
    Q=tuple(v|(((z>>i)&1)<<d) for i,v in enumerate(C["basis"]))
    _,G=parametrization(Q,d)
    t=sum(b<<i for i,(_,b) in enumerate(G));u=evaluate(C["forms"],t)
    assert incidence(n,T,u)==(1,)*(3*n)
    R=dict(status="SAT",witness=u,rank=r,affine_dimension=d,
           component_rank=max((len(I) for I,_ in blocks),default=0),
           peak=peak,propagation_rounds=C["rounds"])
    if decision:R["precisions"]=tuple(precisions)
    else:R["count"]=count*(1<<(d-r))
    return R
