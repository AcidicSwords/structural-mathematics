"""Exact composite-base lifting. Acquisition accepts N, precision and source data.
The algorithms never receive a list of prime divisors.
"""
from math import gcd,lcm


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mm(A,B,Q):
    return [[sum(x*y for x,y in zip(row,col))%Q for col in zip(*B)] for row in A]


def mv(A,x,Q):
    return [sum(a*b for a,b in zip(row,x))%Q for row in A]


def chart(A,N,L):
    """Invertible row and column operations give a base-N diagonal or a factor."""
    if N<2 or L<1 or not A or not A[0] or any(len(row)!=len(A[0]) for row in A):
        raise ValueError("invalid precision or matrix")
    Q=N**L
    m,n=len(A),len(A[0])
    B=[[x%Q for x in row] for row in A]
    U,V=eye(m),eye(n)
    diag=[]
    j=0
    while j<L and len(diag)<min(m,n):
        k=len(diag)
        s=N**j
        i0=next(((i,h) for i in range(k,m) for h in range(k,n) if B[i][h]%(s*N)),None)
        if i0 is None:
            j+=1
            continue
        i,h=i0
        a=B[i][h]//s
        d=gcd(a,N)
        if d!=1:
            assert 1<d<N
            left=U[i]
            right=[row[h] for row in V]
            witness=sum(x*y for x,y in zip(left,mv(A,right,Q)))%Q
            assert witness==B[i][h]==s*a
            return dict(kind="factor",factor=d,depth=j+1,partial_diagonal=diag,
                        left=left,right=right,residual=witness,divided=a)
        for M in (B,U):
            M[k],M[i]=M[i],M[k]
        for M in (B,V):
            for row in M:
                row[k],row[h]=row[h],row[k]
        inv=pow(a,-1,Q)
        for M in (B,U):
            M[k]=[(x*inv)%Q for x in M[k]]
        for i in range(k+1,m):
            t=B[i][k]//s
            for M in (B,U):
                M[i]=[(x-t*y)%Q for x,y in zip(M[i],M[k])]
        for h in range(k+1,n):
            t=B[k][h]//s
            for M in (B,V):
                for row in M:
                    row[h]=(row[h]-t*row[k])%Q
        diag.append(j)
    assert B==mm(mm(U,A,Q),V,Q)
    assert all(B[i][h]==(N**diag[i] if i==h and i<len(diag) else 0)
               for i in range(m) for h in range(n))
    return dict(kind="diagonal",diagonal=diag,U=U,V=V,modulus=Q)


def solve_window(A,y,N,L,b):
    """Recover the unique unknown mod N**b or return a factor or a kernel witness.
    A consistent response is promised. The no-factor branch checks consistency.
    """
    r=len(A)
    if not 1<=b<=L or len(y)!=r or any(len(row)!=r for row in A):
        raise ValueError("expected a square window and 1 <= b <= L")
    result=chart(A,N,L)
    if result["kind"]=="factor":
        return result
    Q=N**L
    u=mv(result["U"],y,Q)
    d=result["diagonal"]+[L]*(r-len(result["diagonal"]))
    if any(a%(N**j) for a,j in zip(u,d)):
        raise ValueError("response fails divisibility check")
    if max(d)>L-b:
        k=d.index(max(d))
        z=[(row[k]*N**(L-d[k]))%Q for row in result["V"]]
        assert not any(mv(A,z,Q)) and any(a%(N**b) for a in z)
        return dict(kind="ambiguous",kernel=z,diagonal=d)
    c=mv(result["V"],[a//N**j for a,j in zip(u,d)],Q)
    assert mv(A,c,Q)==[a%Q for a in y]
    return dict(kind="recovered",value=[a%(N**b) for a in c],
                diagonal=d,guard_digits=max(d))


def recover_recurrence(h,r,N,L,b):
    """Assumes the source is known to satisfy an order-r monic integral law."""
    if len(h)<2*r:
        raise ValueError("need 2r samples")
    A=[h[i:i+r] for i in range(r)]
    return solve_window(A,h[r:2*r],N,L,b)


def stream(initial,c,count,Q=None):
    h=list(initial)
    while len(h)<count:
        a=sum(x*y for x,y in zip(c,h[-len(c):]))
        h.append(a if Q is None else a%Q)
    return h[:count]


def return_filter(P,M,Q):
    """x^M-1 in (Z/Q)[x]/(x²-Px+1) with ascending coefficients."""
    def mul(a,b):
        x,y=a
        u,v=b
        return ((x*u-y*v)%Q,(x*v+y*u+P*y*v)%Q)
    if M<=0:
        raise ValueError("positive exponent required")
    r,z=(1,0),(0,1)
    while M:
        if M&1:
            r=mul(r,z)
        M>>=1
        if M:
            z=mul(z,z)
    return [(r[0]-1)%Q,r[1]]


def lift_return(N,P,M,L=2):
    """A normalized return and gcd at the first unsaturated base-N digit."""
    Q=N**L
    w=return_filter(P,M,Q)
    for j in range(L):
        d=N**j
        if any(a%(N*d) for a in w):
            u=[(a//d)%N for a in w]
            g=gcd(N,*u)
            return dict(kind=("factor" if 1<g<N else "nonzero"),depth=j+1,
                        response=w,digit=u,gcd=g)
    return dict(kind="saturated",through=L,response=w)


def scan(N,P,max_B):
    """Search a prescribed smooth exponent chain with one higher lift on saturation."""
    M=1
    tried=[]
    for B in range(2,max_B+1):
        M1=lcm(M,B)
        if M==M1:
            continue
        M=M1
        r=lift_return(N,P,M,1)
        tried.append([B,M,r["kind"]])
        if r["kind"]=="saturated":
            return dict(trials=tried,lift=lift_return(N,P,M,2))
        if r["kind"]=="factor":
            return dict(trials=tried,lift=r)
    return dict(trials=tried,lift=None)
