"""Exact ternary zero-receiver contraction.

A squarefree ternary monomial is (mask for exponent 1, mask for exponent 2)
in the function ring x**3=x. Coefficients are actual vectors over F3, or
packed into a deterministic quadratic field tower. Saturation is a linear
quotient; all support coefficients in the eliminated line disappear at once.
The fallback field norm never increases the admitted coefficient dimension
beyond the original next power of two. Polynomial support can still grow.
"""
from functools import lru_cache
from itertools import product
from color_affine_boundary import coeff

UNIT=(0,0)


def addv(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def scalev(a,k):return tuple(k*x%3 for x in a)

def mulmon(a,b):
    odd=a[0]^b[0];return odd,(a[0]|a[1]|b[0]|b[1])&~odd


class Limit(Exception):pass


def put(P,m,c,cap=None):
    if m in P:c=addv(P[m],c)
    if any(c):P[m]=c
    else:P.pop(m,None)
    if cap is not None and len(P)>cap:raise Limit


def add(P,Q,cap=None):
    R=dict(P)
    for m,c in Q.items():put(R,m,c,cap)
    return R


def scale(P,k):return {m:scalev(c,k) for m,c in P.items() if k%3}


class Tower:
    """F_(3^d), d a power of two. Nonsquares are constructed by norms,
    not random search: -1, then 1+i, then each new quadratic generator.
    """
    def __init__(self,d):
        if d<1 or d&(d-1):raise ValueError('tower degree')
        self.d=d;self.zero=(0,)*d;self.one=(1,)+(0,)*(d-1)
        self.sub=Tower(d//2) if d>1 else None
        self.ns=(2,) if d==1 else (1,1) if d==2 else (0,)*(d//2)+(1,)+(0,)*(d//2-1)
        self.cache={}
    def mul(self,a,b):
        if not any(a) or not any(b):return self.zero
        if a==self.one:return b
        if b==self.one:return a
        if self.d==1:return (a[0]*b[0]%3,)
        k=(a,b) if a<=b else (b,a)
        if k not in self.cache:
            h=self.d//2;u,v=a[:h],a[h:];w,z=b[:h],b[h:];M=self.sub.mul
            # Three products plus fixed nonsquare multiplication.
            uw,vz=M(u,w),M(v,z);cross=addv(M(addv(u,v),addv(w,z)),scalev(addv(uw,vz),2))
            self.cache[k]=addv(uw,M(self.sub.ns,vz))+cross
        return self.cache[k]
    def cube(self,a):return self.mul(self.mul(a,a),a)


def mul(P,Q,E,cap=None):
    R={}
    for a,u in P.items():
        for b,v in Q.items():put(R,mulmon(a,b),E.mul(u,v),cap)
    return R


def split(P,i):
    q=1<<i;A,B,C={},{},{}
    for (a,b),v in P.items():
        if a&q:B[(a^q,b)]=v
        elif b&q:C[(a,b^q)]=v
        else:A[a,b]=v
    return A,B,C


def fibre_norm(P,i,E,cap=None):
    A,B,C=split(P,i)
    # (A+B+C) A (A-B+C). In characteristic 3, cubing is
    # coefficientwise because all original coordinates satisfy x**3=x.
    if not C:
        Acube={m:E.cube(v) for m,v in A.items()}
        return add(Acube,scale(mul(A,mul(B,B,E,cap),E,cap),2),cap)
    D=add(A,C,cap)
    return mul(A,add(mul(D,D,E,cap),scale(mul(B,B,E,cap),2),cap),E,cap)


def evaluate(P,x,d):
    z=(0,)*d
    for (a,b),v in P.items():
        k=1;q=a|b
        while q and k:
            t=q&-q;q^=t;u=x[t.bit_length()-1];k=k*(u if a&t else u*u)%3
        if k:z=addv(z,scalev(v,k))
    return z


def pack_rows(rows,n=None):
    rows=tuple(rows);d=len(rows);P={}
    for i,R in enumerate(rows):
        for m,v in R.items():
            if len(m)!=2 or min(m)<0 or m[0]&m[1] or (n is not None and (m[0]|m[1])>>n):raise ValueError("monomial carrier")
            if len(v)!=1:raise ValueError('scalar base row')
            c=list(P.get(m,(0,)*d));c[i]=v[0]%3;P[m]=tuple(c)
    return {m:v for m,v in P.items() if any(v)},d


def compress(P,d):
    """Acquire actual independent coefficient vectors. Return coordinates
    of every original vector in that basis, preserving its zero status.
    """
    piv={};base=[]
    def reduce(v):
        v=list(v);c=[0]*len(base)
        for i,(w,t) in sorted(piv.items()):
            a=v[i]
            if a:
                v=[(x-a*y)%3 for x,y in zip(v,w)]
                for j,u in enumerate(t):c[j]=(c[j]+a*u)%3
        return v,c
    for v in P.values():
        w,c=reduce(v);i=next((i for i,a in enumerate(w) if a),None)
        if i is not None:
            a=w[i];piv[i]=(tuple(a*b%3 for b in w),tuple(-a*b%3 for b in c)+(a,));base.append(v)
    R={}
    for m,v in P.items():
        w,c=reduce(v);assert not any(w)
        if any(c):R[m]=tuple(c)
    return R,len(base)


def variable_line(P,i,d):
    """All coefficients through i must lie on ONE actual line. Return
    that normalized line and whether a constant nonzero affine pivot exists.
    Nonlinear linear terms in other variables are allowed by the pair test.
    """
    _,B,C=split(P,i);values=list(B.values())+list(C.values())
    if not values:return None
    v=values[0];p=next(j for j,a in enumerate(v) if a);v=scalev(v,v[p])
    if any(scalev(v,w[p])!=w for w in values):return None
    return v,not C and set(B)=={UNIT}


def quadratic_pair(P,i,j,v):
    """Recognize a constant nonsingular quadratic form in i,j with
    arbitrary exterior-dependent linear terms, all on the same line.
    Return its determinant in F3, or 0 when not certified.
    """
    p=next(k for k,a in enumerate(v) if a);u,w=1<<i,1<<j;mask=u|w
    b=c=d=0
    for (a,h),z in P.items():
        deg=(a&mask).bit_count()+2*(h&mask).bit_count()
        if deg<2:continue
        if deg>2 or (a|h)&~mask:return 0
        if h==u:b=z[p]
        elif h==w:d=z[p]
        else:
            assert a==mask;c=z[p]
    return (b*d-c*c)%3


def saturation(P,remaining,d):
    """An affine pivot has one lift per value. A nondegenerate two-variable
    quadratic on one actual line has all three values, with count modulo
    3 equal to its nonzero determinant. The pair need not be isolated from
    exterior variables: arbitrary nonlinear linear terms are allowed.
    """
    groups={}
    for i in sorted(remaining):
        s=variable_line(P,i,d)
        if s is None:continue
        v,affine=s
        if affine:return (i,),v,1
        for j in groups.get(v,()):
            det=quadratic_pair(P,i,j,v)
            if det:return (j,i),v,det
        groups.setdefault(v,[]).append(i)
    return None


def quotient_line(P,vs,v):
    p=next(i for i,a in enumerate(v) if a);assert v[p]==1
    mask=sum(1<<i for i in vs);R={}
    for m,c in P.items():
        z=tuple((a-c[p]*b)%3 for i,(a,b) in enumerate(zip(c,v)) if i!=p)
        if (m[0]|m[1])&mask:assert not any(z)
        if any(z):R[m]=z
    return R,len(v)-1


def solve_polynomials(rows,n,cap=100000,use_saturation=True):
    """Exact zero/nonzero decision and actual witness. The row-space
    dimension never exceeds the next power of two above the input rank.
    Source and live support caps are refusal, not negative answers.
    """
    P,d=pack_rows(rows,n);P,d=compress(P,d);initial=d;D=1<<max(0,(max(1,d)-1).bit_length())
    peak=len(P);maxd=d;left=set(range(n));trace=[];norms=lines=pairs=bilinear_pairs=0;fields={}
    def stats():return dict(norms=norms,line_steps=lines,pair_steps=pairs,bilinear_pairs=bilinear_pairs,initial_rank=initial,peak_dimension=maxd,dimension_bound=D,peak_support=peak)
    try:
        if cap is not None and peak>cap:raise Limit
        while True:
            active=0
            for a,b in P:active|=a|b
            if not active:break
            # Unused coordinates will be assigned zero on the final lift.
            left={i for i in left if active>>i&1}
            if not left:raise ValueError('source coordinate outside carrier')
            block=saturation(P,left,d) if use_saturation else None
            if block is not None:
                vs,v,_=block;trace.append((P,d,vs,None));P,d=quotient_line(P,vs,v)
                lines+=1;pairs+=len(vs)==2;left.difference_update(vs)
            else:
                chart=acquire_bilinear(P,left,d) if use_saturation else None
                if chart is not None:
                    trace.append((P,d,tuple(left),chart));P=chart["quotient"];bilinear_pairs+=len(chart["pairs"]);left.clear()
                    continue
                i=min(left,key=lambda i:(sum(((a|b)>>i)&1 for a,b in P),i))
                trace.append((P,d,(i,),None));q=1<<max(0,(max(1,d)-1).bit_length());assert q<=D
                if q not in fields:fields[q]=Tower(q)
                E=fields[q];Q={m:v+(0,)*(q-d) for m,v in P.items()}
                P=fibre_norm(Q,i,E,cap);d=q;norms+=1;left.remove(i);maxd=max(maxd,d)
            peak=max(peak,len(P));P,d=compress(P,d)
            if cap is not None and len(P)>cap:raise Limit
        if P:return dict(status='UNSAT',**stats())
    except Limit:return dict(status='UNKNOWN',**stats())
    x={i:0 for i in range(n)}
    for P,d,vs,chart in reversed(trace):
        if chart is not None:
            x.update(lift_bilinear(chart,x));assert not any(evaluate(P,x,d));continue
        for a in product(range(3),repeat=len(vs)):
            x.update(zip(vs,a))
            if not any(evaluate(P,x,d)):break
        else:raise AssertionError('exact projection lift failed')
    return dict(status='SAT',witness=x,**stats())


def guard_rows(guards,n,cap=100000):
    """Translate explicit affine guards to F3-valued indicator equations.
    This reference expands individual guard factors only within its cap.
    """
    E=Tower(1);one={UNIT:(1,)};out=[]
    for g in guards:
        if not g.possible:continue
        P=one
        for f,nz in g.tests:
            Q={}
            for i,c in f.terms:
                if i==-1:m=UNIT
                elif 0<=i<n:m=(1<<i,0)
                else:raise ValueError('unbound variable')
                put(Q,m,(c,),cap)
            Q=mul(Q,Q,E,cap)
            if not nz:Q=add(one,scale(Q,2),cap)
            P=mul(P,Q,E,cap)
        out.append(P)
    return tuple(out)


def solve_guards(guards,n,cap=100000,use_saturation=True):
    guards=tuple(guards)
    try:rows=guard_rows(guards,n,cap)
    except Limit:return {'status':'UNKNOWN','reason':'source support cap'}
    R=solve_polynomials(rows,n,cap,use_saturation)
    if R['status']=='SAT':assert all(not g.eval(R['witness']) for g in guards)
    return R


def count_mod3(rows,n,cap=100000,enumeration_cap=4096):
    """Exact modulo-three evaluation via attained-line quotient. When
    contraction stalls, bounded direct enumeration is a separate fallback.
    A zero residue is NOT an UNSAT claim.
    """
    P,d=pack_rows(rows,n);P,d=compress(P,d);left=set(range(n));factor=1;steps=pairs=0;peak=len(P)
    if cap is not None and peak>cap:return {'status':'UNKNOWN'}
    while True:
        active=0
        for a,b in P:active|=a|b
        if any(not active>>i&1 for i in left):
            return dict(status='EXACT',residue=0,steps=steps,pairs=pairs,peak_support=peak,reason='free ternary factor')
        if not left:
            return dict(status='EXACT',residue=0 if P else factor,steps=steps,pairs=pairs,peak_support=peak)
        block=saturation(P,left,d)
        if block is None:
            chart=acquire_bilinear(P,left,d)
            if chart is not None:
                return dict(status="EXACT",residue=0 if chart["quotient"] else factor*pow(2,len(chart["pairs"]),3)%3,steps=steps,pairs=pairs,bilinear_pairs=len(chart["pairs"]),peak_support=peak)
            break
        vs,v,det=block;factor=factor*det%3;P,d=quotient_line(P,vs,v);left.difference_update(vs)
        steps+=1;pairs+=len(vs)==2;P,d=compress(P,d)
    if enumeration_cap is not None and 3**len(left)>enumeration_cap:
        return dict(status='UNKNOWN',steps=steps,pairs=pairs,residual=len(left))
    total=sum(not any(evaluate(P,dict(zip(sorted(left),a)),d)) for a in product(range(3),repeat=len(left)))
    return dict(status='EXACT',residue=factor*total%3,steps=steps,pairs=pairs,peak_support=peak,residual=len(left))


def acquire_bilinear(P,private,d):
    """Acquire independent response columns from ACTUAL source terms.
    A response variable z has degree one; its only private interaction is
    x*z for one control x, with constant coefficient vector. Controls may
    occur in ARBITRARY nonlinear terms not containing a response. All
    private-containing coefficients must lie in the acquired pair span.
    """
    private=tuple(sorted(private))
    if len(set(private))!=len(private) or any(i<0 for i in private):raise ValueError('private set')
    mask=sum(1<<i for i in private);candidate={};links={i:set() for i in private}
    for z in private:
        q=1<<z;partners=set();ok=True
        for a,b in P:
            if not (a|b)&q:continue
            if b&q:ok=False;break
            v=(a|b)&mask&~q
            if not v:continue
            if v.bit_count()!=1 or b&v or (a|b)&~mask:ok=False;break
            partners.add(v.bit_length()-1)
        if ok and len(partners)==1:
            x=next(iter(partners));candidate[z]=x;links[z].add(x);links[x].add(z)
    # Eligible response nodes have only one possible partner; a node
    # adjacent to more than one eligible response cannot itself be one.
    # The candidate components are stars, so full pairing is exact here.
    if not private or any(len(L)!=1 for L in links.values()):return None
    pairs=[];directions=[];seen=set()
    for i in private:
        if i in seen:continue
        j=next(iter(links[i]));seen.update((i,j))
        x,z=(i,j) if candidate.get(j)==i else (j,i)
        assert candidate.get(z)==x
        pairs.append((x,z));directions.append(P[(1<<x)|(1<<z),0])
    k=len(pairs);piv={};base=[]
    def red(v):
        v=list(v);c=[0]*len(base)
        for p,(w,t) in sorted(piv.items()):
            a=v[p]
            if a:
                v=[(x-a*y)%3 for x,y in zip(v,w)]
                for j,u in enumerate(t):c[j]=(c[j]+a*u)%3
        return v,c
    for v in directions:
        r,c=red(v);p=next((p for p,a in enumerate(r) if a),None)
        if p is None:return None
        z=r[p];piv[p]=(tuple(a*z%3 for a in r),tuple(-a*z%3 for a in c)+(z,));base.append(v)
    # Every private-containing coefficient lies in this actual span.
    parts={};quotient={}
    for m,v in P.items():
        r,c=red(v);a,b=m
        if (a|b)&mask and any(r):return None
        if any(c):parts[m]=tuple(c)
        if any(r):quotient[m]=tuple(r)
    assert all(not ((a|b)&mask) for a,b in quotient)
    return dict(pairs=tuple(pairs),parts=parts,quotient=quotient,dimension=k)


def complete_diagonal(B):
    """Choose x so B+diag(x) is invertible, using actual Schur pivots.
    Over F3 this is deterministic O(k^3), without determinant search.
    """
    A=[list(r) for r in B];k=len(A);x=[]
    for i in range(k):
        z=0 if A[i][i] else 1;x.append(z);A[i][i]=(A[i][i]+z)%3
        inv=A[i][i]
        for j in range(i+1,k):
            q=A[j][i]*inv%3
            for l in range(i+1,k):A[j][l]=(A[j][l]-q*A[i][l])%3
            A[j][i]=0
    return tuple(x)


def linear_solve(A,b):
    M=[list(r)+[v%3] for r,v in zip(A,b)];k=len(M)
    for i in range(k):
        j=next(j for j in range(i,k) if M[j][i]);M[i],M[j]=M[j],M[i]
        a=M[i][i];M[i]=[a*v%3 for v in M[i]]
        for j in range(k):
            if i!=j:
                a=M[j][i];M[j]=[(u-a*v)%3 for u,v in zip(M[j],M[i])]
    return tuple(r[-1] for r in M)


def lift_bilinear(chart,exterior):
    """Given zero in the projected quotient, lift the entire response
    block. The control-only receiver can be arbitrary nonlinear. Choose
    the diagonal controls BEFORE evaluating its right-hand side.
    """
    pairs=chart['pairs'];k=len(pairs);P=chart['parts'];controls=sum(1<<i for i,j in pairs);responses=sum(1<<j for i,j in pairs)
    Q={j:{} for i,j in pairs};A={}
    for (a,b),c in P.items():
        q=a&responses
        if q:
            assert q.bit_count()==1 and not b&responses
            if not (a|b)&controls:Q[q.bit_length()-1][(a^q,b)]=c
        else:A[a,b]=c
    M=[evaluate(Q[j],exterior,k) for i,j in pairs]
    B=[[M[j][i] for j in range(k)] for i in range(k)];x=complete_diagonal(B)
    control={i:a for (i,j),a in zip(pairs,x)};h=evaluate(A,dict(exterior)|control,k)
    C=[[ (B[i][j]+(x[i] if i==j else 0))%3 for j in range(k)] for i in range(k)]
    z=linear_solve(C,[-a%3 for a in h]);return control|{j:a for (i,j),a in zip(pairs,z)}


def solve_bilinear(rows,n,private=None,cap=100000):
    """Eliminate an admitted dense bilinear block; solve any residual by
    the existing exact norm compiler. If no block is found, refuse.
    """
    P,d=pack_rows(rows,n);private=tuple(range(n)) if private is None else tuple(private)
    C=acquire_bilinear(P,private,d)
    if C is None:return {'status':'UNKNOWN','reason':'no admitted block'}
    rest=sorted(set(range(n))-set(private));pos={v:i for i,v in enumerate(rest)}
    def rename(m):return tuple(sum(1<<pos[v] for v in rest if q>>v&1) for q in m)
    reduced=[{rename(m):(v[j],) for m,v in C['quotient'].items() if v[j]} for j in range(d)]
    R=solve_polynomials(reduced,len(rest),cap);R['bilinear_pairs']=len(C['pairs']);R['residual_variables']=len(rest)
    if R['status']!='SAT':return R
    z={v:R['witness'][i] for i,v in enumerate(rest)};z.update(lift_bilinear(C,z));assert not any(evaluate(P,z,d));R['witness']=z
    return R
