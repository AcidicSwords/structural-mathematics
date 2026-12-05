"""Exact adaptive image acquisition over Z/(p^e).

An oracle query (j,f) observes f applied to the j-th actual input column.
The producer never reads a full operator or reconstructs its entries.
It acquires exact column cosets modulo the already acquired image.

The Smith chart is an output coordinate change U with
U(image)=sum_i p^a_i R e_i. A certificate/replay has an independent
source oracle; a chart alone does not warrant source provenance.
"""
from math import isqrt
from operator import index


def modulus(p,e):
    p=index(p);e=index(e)
    if p<2 or e<1 or any(p%j==0 for j in range(2,isqrt(p)+1)):
        raise ValueError("prime-power parameters")
    return p**e


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def valuation(x,p,e):
    x%=p**e
    if not x:return e
    v=0
    while x%p==0:
        x//=p;v+=1
    return v


def multiply(A,B,m):
    return [[sum(a*b for a,b in zip(row,col))%m for col in zip(*B)]
            for row in A]


def smith_frame(A,p,e):
    """Exact modular pivoting; return U and diagonal exponents of U im A.

    This implementation is for a nonempty output dimension. A may have
    zero columns. Only invertible row/column operations are used.
    """
    m=modulus(p,e);r=len(A)
    if not r:raise ValueError("empty output frame")
    k=len(A[0])
    if any(len(row)!=k for row in A):raise ValueError("ragged matrix")
    A=[[index(x)%m for x in row] for row in A];U=eye(r)
    a=[e]*r
    for s in range(min(r,k)):
        v,i,j=min((valuation(A[i][j],p,e),i,j)
                  for i in range(s,r) for j in range(s,k))
        if v==e:break
        A[s],A[i]=A[i],A[s];U[s],U[i]=U[i],U[s]
        for row in A:row[s],row[j]=row[j],row[s]
        q=p**v
        inv=pow(A[s][s]//q,-1,m)
        A[s]=[x*inv%m for x in A[s]]
        U[s]=[x*inv%m for x in U[s]]
        assert A[s][s]==q
        for i in range(s+1,r):
            assert A[i][s]%q==0
            c=A[i][s]//q
            A[i]=[(x-c*y)%m for x,y in zip(A[i],A[s])]
            U[i]=[(x-c*y)%m for x,y in zip(U[i],U[s])]
        for j in range(s+1,k):
            assert A[s][j]%q==0
            c=A[s][j]//q
            for i in range(r):A[i][j]=(A[i][j]-c*A[i][s])%m
        a[s]=v
    assert all(A[i][j]==(p**a[i]%m if i==j else 0)
               for i in range(r) for j in range(k))
    return U,a


def extend_frame(U,a,y,p,e):
    """y is a representative in CURRENT U coordinates, not physical space."""
    m=p**e;r=len(a)
    A=[[int(i==j)*(p**a[i]%m) for j in range(r)]+[y[i]]
       for i in range(r)]
    W,b=smith_frame(A,p,e)
    return multiply(W,U,m),b


def contains(U,a,x,p,e):
    m=p**e
    if len(x)!=len(a):raise ValueError("vector dimension")
    return all((sum(v*index(w) for v,w in zip(row,x))%m)%p**b==0
               for row,b in zip(U,a))


def _run(k,r,p,e,oracle,receipt=None,initial=None):
    m=modulus(p,e)
    if k<0 or r<1:raise ValueError("invalid dimensions")
    if initial is None:
        U=eye(r);a=[e]*r
    else:
        U,a=initial
        U=[[index(x)%m for x in row] for row in U];a=[index(b) for b in a]
        if len(U)!=r or len(a)!=r or not invertible(U,p) or list(a)!=sorted(a) or any(not 0<=b<=e for b in a):
            raise ValueError("invalid initial Smith chart")
    steps=[];queries=digits=0
    unit_pivots=[];length_gains=[]
    if receipt is not None and len(receipt)!=k:
        raise ValueError("incorrect stage count")
    for j in range(k):
        fs=[(i,tuple(p**(e-b)*x%m for x in U[i]))
            for i,b in enumerate(a) if b>0]
        y=[0]*r;returns=[]
        if receipt is not None and len(receipt[j])!=len(fs):
            raise ValueError("incomplete probe stage")
        for h,(i,f) in enumerate(fs):
            z=index(oracle(j,f))%m
            if receipt is not None:
                ff,zz=receipt[j][h]
                if tuple(ff)!=f or index(zz)!=z:
                    raise ValueError("incorrect probe or source return")
            b=a[i];factor=p**(e-b)
            if z%factor:raise ValueError("nonlinear/inconsistent residue return")
            y[i]=z//factor
            returns.append((f,z));queries+=1;digits+=b
        old_u=sum(b==0 for b in a);old_len=e*r-sum(a)
        if any(y):U,a=extend_frame(U,a,y,p,e)
        new_u=sum(b==0 for b in a);new_len=e*r-sum(a)
        assert new_u-old_u in (0,1)
        if new_u>old_u:unit_pivots.append(j+1)
        length_gains.append(new_len-old_len);steps.append(returns)
    u=sum(b==0 for b in a)
    assert queries==k*(r-u)+sum(unit_pivots)
    assert digits==k*sum(a)+sum(j*g for j,g in enumerate(length_gains,1))
    return U,a,{"queries":queries,"digits":digits,"unit_pivots":unit_pivots,
                "length_gains":length_gains,"receipt":steps}


def acquire(k,r,p,e,oracle):
    return _run(k,r,p,e,oracle)


def replay(k,r,p,e,oracle,receipt):
    return _run(k,r,p,e,oracle,receipt)


def certificate_prices(a,k,p,e):
    """Pointwise optimal certificate prices; not discovery prices."""
    modulus(p,e)
    if any(not 0<=b<=e for b in a):raise ValueError("invalid Smith exponent")
    t=sum(b<e for b in a);u=sum(b==0 for b in a)
    if t>k:raise ValueError("image cannot be generated by k inputs")
    return k*(len(a)-u)+u*(u+1)//2,k*sum(a)+t*(t+1)//2


def invertible(A,p):
    """Test a square frame over the residue field; the empty frame is valid."""
    n=len(A)
    if any(len(row)!=n for row in A):return False
    B=[[index(x)%p for x in row] for row in A]
    for j in range(n):
        i=next((i for i in range(j,n) if B[i][j]),None)
        if i is None:return False
        B[j],B[i]=B[i],B[j]
        c=pow(B[j][j],-1,p);B[j]=[x*c%p for x in B[j]]
        for i in range(j+1,n):
            c=B[i][j];B[i]=[(x-c*y)%p for x,y in zip(B[i],B[j])]
    return True


def input_frame(B,k,p):
    """Find P with B P=[I|0] for a full-row-rank residue matrix B."""
    t=len(B)
    B=[[index(x)%p for x in row] for row in B];P=eye(k)
    if t>k or any(len(row)!=k for row in B):
        raise ValueError("invalid normalized matrix")
    for i in range(t):
        j=next((j for j in range(i,k) if B[i][j]),None)
        if j is None:raise ValueError("normalized rows not independent")
        for row in B+P:row[i],row[j]=row[j],row[i]
        q=pow(B[i][i],-1,p)
        for row in B+P:row[i]=row[i]*q%p
        for j in range(k):
            if j==i:continue
            q=B[i][j]
            for row in B+P:row[j]=(row[j]-q*row[i])%p
    assert all(B[i][j]==int(i==j) for i in range(t) for j in range(k))
    return P


def certificate_plan(A,p,e):
    """Construct optimal frames from a supplied actual map, NOT a hidden oracle."""
    U,a=smith_frame(A,p,e);k=len(A[0]);m=p**e
    D=multiply(U,A,m)
    B=[[x//p**b%p for x in D[i]] for i,b in enumerate(a) if b<e]
    P=input_frame(B,k,p)
    return U,a,P


def certificate_queries(U,a,P,p,e):
    """Rank-one query plan, with expected values, for the supplied image chart.

    The output frame must order the Smith exponents nondecreasingly. No
    correctness of the claimed image is assumed. P is a full input frame.
    """
    m=modulus(p,e);r=len(a);k=len(P)
    if r<1 or len(U)!=r or not invertible(U,p) or not invertible(P,p):
        raise ValueError("noninvertible certificate frame")
    if list(a)!=sorted(a):
        raise ValueError("unordered exponents")
    expected_q,expected_digits=certificate_prices(a,k,p,e)
    t=sum(b<e for b in a);out=[];digits=0
    for i,b in enumerate(a):
        for j in range(k):
            tri=i<t and j<=i
            if b==0 and not tri:continue
            power=e-b-int(tri)
            f=tuple(p**power*index(x)%m for x in U[i])
            x=tuple(index(row[j])%m for row in P)
            z=p**(e-1) if tri and i==j else 0
            out.append((x,f,z));digits+=e-power
    assert len(out)==expected_q and digits==expected_digits
    return out


def verify_certificate(U,a,P,p,e,oracle):
    """Replay the exact optimum certificate against independent source access."""
    m=modulus(p,e)
    return all(index(oracle(x,f))%m==z
               for x,f,z in certificate_queries(U,a,P,p,e))



def inverse_frame(U,p,e):
    m=modulus(p,e);d=len(U)
    if not invertible(U,p):raise ValueError("singular frame")
    B=[[index(x)%m for x in row]+[int(i==j) for j in range(d)]
       for i,row in enumerate(U)]
    for j in range(d):
        i=next(i for i in range(j,d) if B[i][j]%p)
        B[j],B[i]=B[i],B[j]
        c=pow(B[j][j],-1,m);B[j]=[x*c%m for x in B[j]]
        for i in range(d):
            if i==j:continue
            c=B[i][j];B[i]=[(x-c*y)%m for x,y in zip(B[i],B[j])]
    return [row[d:] for row in B]


def frame_generators(U,a,p,e):
    W=inverse_frame(U,p,e);m=p**e
    return [tuple(p**b*row[i]%m for row in W)
            for i,b in enumerate(a) if b<e]


def acquire_closure(d,seeds,oracles,p,e,receipt=None):
    """Least common invariant additive module from relative image acquisition.

    Each oracle(x,f) is the actual scalar evaluation f(T_a x). In one
    stage, the input generators are frozen to the current module. The
    output frontier may grow while those generators are being processed.
    This uses no prior-transcript reuse; it is a separate dense-free-of-
    operator-coordinate-chart acquisition route. Replay recomputes each
    deterministic stage using the named source. It is not a word-tag proof.
    """
    m=modulus(p,e);seeds=[tuple(index(x)%m for x in v) for v in seeds]
    if d<1 or any(len(v)!=d for v in seeds):raise ValueError("seed dimensions")
    oracles=tuple(oracles)
    U,a=smith_frame([[v[i] for v in seeds] for i in range(d)],p,e)
    stages=[];queries=digits=0;lengths=[e*d-sum(a)]
    while True:
        G=frame_generators(U,a,p,e)
        inputs=[(op,x) for op in oracles for x in G]
        def scalar(j,f):
            op,x=inputs[j]
            return op(x,f)
        j=len(stages)
        if receipt is not None and j>=len(receipt):
            raise ValueError("closure receipt ends early")
        V,b,info=_run(len(inputs),d,p,e,scalar,
            receipt=None if receipt is None else receipt[j],initial=(U,a))
        stages.append(info["receipt"])
        queries+=info["queries"];digits+=info["digits"]
        lengths.append(e*d-sum(b))
        if sum(b)==sum(a):
            if receipt is not None and len(receipt)!=len(stages):
                raise ValueError("trailing closure stages")
            return V,b,{"queries":queries,"digits":digits,"lengths":lengths,
                         "receipt":stages}
        U,a=V,b
