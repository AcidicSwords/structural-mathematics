"""Independent direct augmented-family comparisons and exact scope breakers."""
import sys,random,itertools,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from operator_ports import *
from collections import Counter
R=random.Random(9371);counts=Counter()
def tick(k,n=1):counts[k]+=n
def check(x):
    if not x:raise AssertionError('comparison failed')
def expect_fail(fn):
    try:fn()
    except (ValueError,KeyError,IndexError,TypeError):tick('refused_certificates');return
    raise AssertionError('accepted bad certificate')
def brute_layer(A,q,p,k,nominal_count):
    # independent full-dimensional exact row-module recurrence with arbitrary nominal
    # closures; uses rational coordinate HNF on explicit integer-power scales.
    from spectral import rational_lattice
    need(all(F(x).denominator==1 for x in q),'integer brute rates')
    B=eye(A[0].rows);d=B.rows;V=[A[i]*F(p)**(-q[i]) for i in range(len(A))]
    # rational_lattice is Z-span; p-local use select? independent: saturation at all
    # other primes is not needed for min valuations. Inputs integral away from p.
    def close(B):
        for _ in range(d-1):
            B=rational_lattice(B.tolist()+[row for a in V[:nominal_count] for row in (B*a).tolist()],d)
        return B
    B=close(B)
    for _ in range(k):
        B=rational_lattice([row for a in V[nominal_count:] for row in (B*a).tolist()],d)
        if not B.rows:return None
        B=close(B)
    return val(B,p)

def random_cases():
    for trial in range(36):
        d=R.choice([2,3,4]);r=R.randint(1,d);p=R.choice([2,3,5]);T=[Matrix(d,d,lambda i,j:R.randrange(-1,2)) for _ in range(2)]
        # Occasionally use singular nominal basis conjugation with nonzero transient.
        if trial%4==0:
            S=eye(d);S[0,0]=p**2;T=[S*A*S.inv() for A in T]
        B=Matrix.vstack(eye(r),zeros(d-r,r));E=[B*Matrix(r,d,lambda i,j:R.randrange(-2,3)) for _ in range(2)]
        if not all(any(A) for A in E):continue
        ports=list(enumerate(E));q=[0,0];cert=compile_chart(T,q,p,ports);P=CheckedChart(T,q,p,ports,cert);tick('checked_operator_charts')
        for _ in range(3):
            M=[R.randrange(-2,4) for A in E];A=P.actual_matrices(M);rates=P.actual_rates();b=weighted_rates(A,rates,p);z=P.query(M)
            check((z['status']=='BOUNDED')==b['admitted']);tick('ambient_boundedness')
            if b['admitted']:
                check(z['constant']==b['constant']);check(P.replay_bounded(M,z));tick('sharp_intercept_replay')
                _,v=P.actual_variant(M,z['word']);check(v==z['constant']);tick('actual_uncertainty_attainment')
            elif trial<8:
                c=P.critical(M,True);check(c['gain']<0 and P.replay_critical(M,c));tick('unbounded_cycle_replay')
            seen=[]
            for k in range(4):
                x=P.count_min(M,k);check(x==P.count_min(M,k,False));check(x==brute_layer(A,rates,p,k,len(T)));tick('error_count_exact_profiles');seen.append(x);check(P.count_min(M,k,at_most=True)==min(v for v in seen if v is not None));tick('finite_edit_budget_profiles')
        if trial<10:
            M=[R.randrange(-1,3) for A in E];v=P.critical(M)['gain'];tick('critical_rate_queries')
            if v is not None:
                # independent full ambient oracle with only error rates shifted; boundary
                # should admit, any strictly stronger error rate should not.
                A=P.actual_matrices(M);base=P.actual_rates();q0=base[:len(T)]+tuple(x+v for x in base[len(T):]);q1=q0[:len(T)]+tuple(x+F(1,101) for x in q0[len(T):]);check(weighted_rates(A,q0,p)['admitted'] and not weighted_rates(A,q1,p)['admitted']);tick('critical_boundary_comparisons')
            else:
                check(P.count_min(M,P.r+1) is None);tick('nilpotent_profiles')
    
def trace_checks():
    from spectral import rational_lattice
    for trial in range(10):
        d=3;r=2;p=2;T=[Matrix(d,d,lambda i,j:R.randrange(-1,2)) for _ in range(2)];B=Matrix.vstack(eye(r),zeros(d-r,r));E=B*Matrix(r,d,lambda i,j:R.randrange(-2,3));D=Matrix(d,d,lambda i,j:R.randrange(-2,3))
        if not any(E):continue
        P=CheckedChart(T,[0,0],p,[(0,E)],compile_chart(T,[0,0],p,[(0,E)]));Z=TraceChart(P,D);W=TraceChart(P,D,Z.cert);M=[R.randrange(-2,3)];A=P.actual_matrices(M);n=d*d
        def close(L):
            for _ in range(n-1):
                V=rational_lattice(L.tolist()+[list(Matrix(d,d,v)*a) for v in L.tolist() for a in T],n)
                if V==L:break
                L=V
            return L
        L=close(Matrix([list(eye(d))]));seen=[]
        for k in range(1,5):
            L=close(rational_lattice([list(Matrix(d,d,v)*A[-1]) for v in L.tolist()],n)) if L.rows else zeros(0,n)
            want=min((vp(z,p) for v in L.tolist() if (z:=(D*Matrix(d,d,v)).trace())),default=None)
            check(Z.count_min(M,k)==want==W.count_min(M,k));seen.append(want);check(Z.count_min(M,k,True)==min((x for x in seen if x is not None),default=None));tick('full_operator_trace_profiles')

def breakers():
    # Scalar graph says unbounded; genuine rank-two interface has square-zero return.
    B=Matrix.vstack(eye(2),zeros(2));E=B*Matrix([[1,1,1,0],[-1,-1,0,1]]);T=[eye(4)];ports=[(0,E)];P=CheckedChart(T,[0],2,ports,compile_chart(T,[0],2,ports));M=[-100]
    z=P.query(M);check(z['constant']==200 and P.replay_bounded(M,z));check(P.critical(M,True)['nilpotent']);check(P.count_min(M,3) is None);tick('scalarization_breaker')
    # One correlated matrix generator E is NOT independent uncertainty in its columns.
    # A single unscaled nilpotent is bounded at any negative scale; split rank-one
    # errors independently permit persistent cycle.
    E1=E[:,0]*eye(4)[0,:];E2=E[:,1]*eye(4)[1,:];check(not weighted_rates([eye(4),E1,E2],[0,100,100],2)['admitted']);tick('correlated_error_breaker')
    # All full operator words can need longer than the single-vector horizon.
    A=Matrix([[0,1],[0,0]]);D=A.T;span=Matrix([list(eye(2)),list(A),list(D)]);check(span.rank()==3 and Matrix.vstack(span,Matrix([list(A*D)])).rank()==4);tick('operator_horizon_breaker')
    # Short context suffices for each k-probe module even though it does not span
    # all operators for k=1. Compare actual word-generated modules and closures.
    for k in (1,2):
        for x in itertools.product(range(2),repeat=k*2):
            X=Matrix(k,2,x);S=[A,D];short=[tagged(X*word(S,w),0,None) for n in range(2*k) for w in itertools.product(range(2),repeat=n)]
            L=select(short,2,2*k);contains=membership(L,2,2*k)
            check(all(contains(flat(Matrix(k,2,v)*a),s) for v,s,t in L for a in S));tick('amplified_context_closure')
    # Multiplication in the unramified quadratic extension: I,J act like full
    # Mat_2(O) on each single vector, but not on a pair with one shared operator.
    J=Matrix([[0,1],[1,1]])
    for pwr in (2,4,8,16):
        for x in itertools.product(range(pwr),repeat=2):
            X=Matrix([x]);L=Matrix.vstack(X,X*J);g=__import__('math').gcd(*x,pwr)
            if g==1:check(int(L.det())%2==1)
            full={(a*g%pwr,b*g%pwr) for a,b in itertools.product(range(pwr//g),repeat=2)}
            image={tuple(int(v)%pwr for v in Matrix([[a,b]])*L) for a,b in itertools.product(range(pwr//g),repeat=2)}
            check(full==image);tick('single_probe_equivalence')
        # shared coefficients cannot reproduce E12 on both coordinate rows
        check(not any((a*eye(2)+b*J-A).applyfunc(lambda x:int(x)%pwr)==zeros(2) for a,b in itertools.product(range(pwr),repeat=2)));tick('two_probe_breaker')
    # Huge exact count, no evaluation of p^k: formal strength tags only.
    E=B*Matrix.hstack(eye(2),zeros(2));P=CheckedChart(T,[0],2,[(0,E)],compile_chart(T,[0],2,[(0,E)]));k=10**100+1
    check(P.count_min([-7],k)==-7*k);tick('huge_error_count')
    # Reuse the nominal operator chart after editing entire error operators.
    ports2=[(0,B*Matrix([[2,1,2,0],[-3,1,0,1]]))];N=P.retarget(ports2);fresh=CheckedChart(T,[0],2,ports2,N.cert)
    for M in ([-2],[0],[3]):
        z=N.query(M);check(z==fresh.query(M));check((z['status']=='BOUNDED')==weighted_rates(N.actual_matrices(M),N.actual_rates(),2)['admitted']);tick('retargeted_operator_queries')
    expect_fail(lambda:P.retarget([(0,eye(4))]))
    # Fractional nominal rates and fractional critical gain (2-cycle).
    A=Matrix([[0,1],[2,0]]);T=[A];E=eye(2);P=CheckedChart(T,[F(1,2)],2,[(0,E)],compile_chart(T,[F(1,2)],2,[(0,E)]));M=[0];z=P.critical(M,True);check(z['gain']==F(-1,2) and P.replay_critical(M,z));tick('fractional_rate_replay')
    # Missing context / false claimed bound rejected.
    c=compile_chart(T,[F(1,2)],2,[(0,E)]);bad=dict(c);bad['operator']=[];expect_fail(lambda:CheckedChart(T,[F(1,2)],2,[(0,E)],bad))
    z=P.query([1]);bad=dict(z);bad['constant']=z['constant']+1;expect_fail(lambda:P.replay_bounded([1],bad));bad=dict(z);bad['basis']=[];expect_fail(lambda:P.replay_bounded([1],bad))
    # Rank-one detector sharp bound: independently compare all marked counts
    # through the full r² operator horizon on a bounded signed system.
    Z=TraceChart(P,Matrix([[1,1],[0,0]]));M=[1]
    check(Z.sharp_min(M)==Z.count_min(M,P.r*P.r,True));tick('sharp_rank_sensitive_trace')
    # Local diagonal block stability at boundary, large nilpotent transient.
    A=Matrix([[1,F(1,2**50)],[0,1]]);z=weighted_rates([A],[0],2);check(z['admitted'] and z['constant']==50);tick('radical_transient_breaker')

if __name__=='__main__':
    random_cases();trace_checks();breakers();out={'status':'PASS','counts':dict(counts)};(ROOT/'evidence/interfaces_results.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
