"""Independent exact small-matrix and recurrence checks. Python standard library."""
from itertools import combinations,product,permutations
from math import gcd
from pathlib import Path
import json,random
from precision import chart,recover_recurrence,solve_window,return_filter,lift_return,scan,stream,mv,mm


def det(A):
    n=len(A)
    out=0
    for perm in permutations(range(n)):
        v=(-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        for i,j in enumerate(perm):
            v*=A[i][j]
        out+=v
    return out


def smith_from_minors(A):
    m,n=len(A),len(A[0])
    prev=1
    data=[]
    for j in range(1,min(m,n)+1):
        d=0
        for I in combinations(range(m),j):
            for J in combinations(range(n),j):
                d=gcd(d,det([[A[i][k] for k in J] for i in I]))
        if d==0:break
        assert d%prev==0
        data.append(d//prev)
        prev=d
    return data


def profile_at_depth(smith,N,L):
    diag=[]
    for d in smith:
        j=0
        while j<L and d%N==0:
            d//=N
            j+=1
        if j==L:break
        if gcd(d,N)!=1:return None
        diag.append(j)
    return diag


def matrix_checks():
    rng=random.Random(191)
    result=dict(tested=0,required_factors=0,incidental_factors=0,diagonal=0)
    for N in [4,6,8,9,10,12,15,25,35,77]:
        for _ in range(55):
            m,n=rng.randint(1,4),rng.randint(1,4)
            A=[[rng.randint(-10,10)*N**rng.randint(0,3) for _ in range(n)] for _ in range(m)]
            smith=smith_from_minors(A)
            for L in range(1,5):
                r=chart(A,N,L)
                d=profile_at_depth(smith,N,L)
                result['tested']+=1
                if r['kind']=='factor':
                    assert r['depth']<=L and 1<r['factor']<N and N%r['factor']==0
                    z=sum(x*y for x,y in zip(r['left'],mv(A,r['right'],N**L)))
                    scale=N**(r['depth']-1)
                    assert z%scale==0 and gcd(z//scale,N)==r['factor']
                    result['required_factors' if d is None else 'incidental_factors']+=1
                else:
                    assert d==r['diagonal'] and gcd(det(r['U'])*det(r['V']),N)==1
                    result['diagonal']+=1
    return result


def direct_recovery_checks():
    # Exhaust every matrix in the stated ranges and all kernel vectors
    # modulo 4,8,9, or 16. Verify which compatible vectors survive projection.
    tested=0
    for N,L in [(2,2),(2,3),(2,4),(3,2)]:
        Q=N**L
        all_x=list(product(range(Q),repeat=2))
        for a,b,c in product(range(5),repeat=3):
            A=[[a,b],[b,c]]
            hidden=(1,2)
            y=mv(A,hidden,Q)
            kernel=[z for z in all_x if not any(mv(A,z,Q))]
            for b0 in range(1,L+1):
                r=solve_window(A,y,N,L,b0)
                unique=all(not any(t%(N**b0) for t in z) for z in kernel)
                assert unique==(r['kind']=='recovered')
                if unique:assert r['value']==[t%N**b0 for t in hidden]
                tested+=1
    return tested


def moment_fixture():
    N=77
    h=[N**2*2**k+N**3*3**k for k in range(4)]
    lo=recover_recurrence(h,2,N,3,1)
    hi=recover_recurrence(h,2,N,4,1)
    assert lo['kind']=='ambiguous' and hi['value']==[71,5]
    # Equivalent to taking a centered representative of the returned kernel.
    delta=[x-N**3 if x>N**3//2 else x for x in lo['kernel']]
    assert delta==[-2,1]
    c=[-6,5]
    alt=[x+y for x,y in zip(c,delta)]
    u=stream(h[:2],c,120)
    w=stream(h[:2],alt,120)
    assert all((x-y)%N**3==0 for x,y in zip(u,w))
    assert (u[2]-w[2])%N**4!=0
    assert all(z[0]*z[2]-z[1]**2!=0 for z in (u,w))
    return dict(N=N,prefix=h,original=c,alternative=alt,
                at_three=lo,at_four=hi,ranks=[2,2],checked_terms=len(u))


def direct_matrix_power(P,M,Q):
    A=[[0,-1],[1,P]]
    I=[[1,0],[0,1]]
    arr=I
    for _ in range(M):
        arr=mm(arr,A,Q)
    return [(arr[0][0]-1)%Q,arr[1][0]]


def returns():
    out=[]
    for N,P,M in [(195196843,38,19),(1079,6,420),(8119,6,11)]:
        a=lift_return(N,P,M)
        assert a['response']==direct_matrix_power(P,M,N**2)
        assert lift_return(N,P,M,1)['kind']=='saturated'
        row=dict(N=N,P=P,M=M,direct=a,smooth_scan=scan(N,P,19))
        if N==1079:assert a['gcd']==13
        else:
            assert a['gcd']==(191 if P==38 else 1)
            # Check all residues modulo the common order, including minus returns.
            assert all(gcd(N,*return_filter(P,j,N))==1 for j in range(1,M))
            for j in range(1,M+1):
                u,v=return_filter(P,j,N)
                assert gcd(N,u+2,v)==1
                assert all(gcd(z,N) in (1,N) for z in [u,v,u+2])
            assert gcd(N,P*P-4)==1
            row['signed_return_residues_checked']=M
        out.append(row)
    return out


if __name__=='__main__':
    checks={'matrix_checks':matrix_checks(),'exhaustive_response_checks':direct_recovery_checks(),
            'recurrence':moment_fixture(),'returns':returns()}
    print(checks['matrix_checks'],checks['exhaustive_response_checks'],checks['recurrence'])
    (Path(__file__).resolve().parent/'evidence/precision_checks.json').write_text(json.dumps(checks,indent=2)+'\n')
