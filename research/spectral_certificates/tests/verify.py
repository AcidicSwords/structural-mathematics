import sys,json,random,itertools,time
from pathlib import Path
from collections import Counter
from functools import reduce
from math import gcd
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from spectral import *
from inherited_rr import weighted_rates
ROOT=Path(__file__).resolve().parents[1]
counts=Counter();rng=random.Random(11973)
def ck(x,key):
    if not x:raise AssertionError(key)
    counts[key]+=1

def exact_words(T):
    d=T[0].rows;S=[]
    for h in range(1,d*d+1):
        for w in itertools.product(range(len(T)),repeat=h):
            A=word(T,w);co=A.charpoly().all_coeffs();S.append((w,tuple(w.count(i) for i in range(len(T))),co[1:]))
    return S

def rhs(co,p):return min((F(vp(x,p),i+1) for i,x in enumerate(co) if x),default=None)

def brute(S,q,p):
    vals=[(sum(a*b for a,b in zip(q,n))-r)/len(w) for w,n,c in S if (r:=rhs(c,p)) is not None]
    return max(vals,default=None)

def run():
    T=[Matrix([[0,1],[0,0]]),Matrix([[0,0],[8,0]])]
    fixtures=[T,[eye(2)*2,eye(2)/2],[zeros(2),Matrix([[0,1],[0,0]])],[Matrix([[1,1],[-1,-1]]),zeros(2)], [eye(2),eye(2)], [Matrix([[1,1],[1,0]]),eye(2)]]
    for _ in range(10):fixtures.append([Matrix(2,2,[F(rng.randrange(-3,4),rng.choice([1,2,3])) for _ in range(4)]) for a in range(2)])
    for T in fixtures:
        d=T[0].rows;S=exact_words(T);C=PrimeChart(T,True)
        # independently evaluate each count-graded trace gcd from actual words
        for k,G in C.g.items():
            G0={n:0 for n in G}
            for w,n,co in S:
                v=co[k-1]*prod_den(C.den,n,k);G0[n]=gcd(G0[n],abs(int(v)))
            ck(G==G0,'count_graded_gcd_oracles')
        for p in (2,3,5,7):
            for _ in range(2):
                q=tuple(F(rng.randrange(-4,5),rng.choice([1,2,3,7])) for A in T);f=brute(S,q,p);valid=f is None or f<=0
                ck(C.query(p,q)['admitted']==valid,'all_prime_chart_queries')
                ck(separation(T,q,p,True)['admitted']==valid,'exterior_separation_queries')
                ck(weighted_rates(T,q,p)['admitted']==valid,'inherited_rate_comparisons')
                if p>d:ck(separation(T,q,p)['admitted']==valid,'trace_only_separation_queries')
                O=CriticalOracle(T,p);z=O.facet(q)
                ck(z['admitted']==valid and (z.get('value')==f),'critical_facet_values')
                if f is not None:
                    a=z['normal'];b=z['rhs'];ck(any(tuple(F(x,len(w)) for x in n)==a and rhs(co,p)==b*len(w) for w,n,co in S),'actual_facet_attainment')
                    r=critical_word(T,q,p);ck(check_critical(T,q,p,r),'independent_critical_certificate_replay');ck(r['value']==f and r['admitted']==valid,'critical_word_values')
                    ck(len(r['word'])<=d*d and (sum(a*b for a,b in zip(q,r['counts']))-r['rhs'])/len(r['word'])==f,'actual_critical_word_replay')
            ck(integral_trace_test(T,p)['admitted']==(brute(S,[0,0],p) is None or brute(S,[0,0],p)<=0),'all_prime_integrality_trace')
        env=integral_envelope(T);primes=(2,3) # denominators of all fixtures restricted to these primes
        ck(env['bounded_all_primes']==all(weighted_rates(T,[0,0],p)['admitted'] for p in primes),'global_integral_envelopes')
        if env['bounded_all_primes']:
            D=env['denominator'];target=1
            for h in range(d):
                for w in itertools.product(range(len(T)),repeat=h):target=lcm(target,*(F(x).denominator for x in word(T,w)))
            ck(D==target,'sharp_global_denominator')
    # random residue families and small-char trace-invisible persistent modes.
    for p,d in [(2,3),(3,3),(2,4)]:
        for j in range(8):
            T=tuple(Matrix(d,d,[rng.randrange(p) for _ in range(d*d)]) for _ in range(2));w,st=residue_word(T,p)
            B=eye(d)
            for _ in range(d):
                rows0,_=mod_basis([list(Matrix([v])*A) for v in B.tolist() for A in T],d,p);B=Matrix(rows0) if rows0 else zeros(0,d)
            ck((w is None)==(B.rows==0),'residue_nilpotency_comparisons')
    for p in (2,3,5):
        T=[p*eye(p)];r=critical_word(T,[F(3,2)],p)
        ck(r['rhs']==1 and r['residue_stats']['splits']>=1,'small_characteristic_trace_cancellation')
    # Observable horizon: fixed source matrix family, all accepted q, brute scalar comparisons
    T=[Matrix([[0,1],[0,0]]),Matrix([[0,0],[8,0]])]
    for c,b in [([1,0],[1,0]),([1,1],[1,1]),([3,1],[1,2])]:
        for q in [(2,1),(1,2),(-2,4),(0,0)]:
            z=observable(T,c,b,q,2);ck(z['admitted'],'observable_acceptance')
            vals=[]
            for n in range(8):
                for w in itertools.product(range(2),repeat=n):
                    v=(Matrix([c])*word(T,w)*Matrix(b))[0]
                    if v:vals.append(sum(q[a] for a in w)-vp(v,2))
            ck(z['constant']==max(vals) and len(z['word'])<2,'observable_sharp_intercept')
    for c,b in [([1,0],[1,0]),([1,1],[1,1]),([3,1],[1,2])]:
        z=observable_lasso(T,c,b,[2,2],2);ck(not z['admitted'],'observable_lasso_acquisition')
        for C0 in (0,1,9,20,100):
            n=lasso_index(z,C0);vals=[]
            for j in range(z['block']):
                w=z['prefix']+z['middle']*(n+j)+z['suffix'];v=(Matrix([c])*word(T,w)*Matrix(b))[0]
                if v:vals.append(2*len(w)-vp(v,2))
            ck(max(vals)>C0,'observable_lasso_threshold_replay')
    # Exact tie decoding and huge denominator near a genuine boundary.
    T=[Matrix([[2,0],[0,1]]),Matrix([[1,0],[0,2]])]
    z=CriticalOracle(T,2).facet([0,0]);ck(z['normal'] in [(1,0),(0,1)] and z['rhs']==0,'tie_decode')
    q=(F(1,10**30),0);z=CriticalOracle(T,2).facet(q);ck(z['value']==q[0] and z['normal']==(1,0),'tiny_exact_separation')
    from copy import deepcopy
    T=[Matrix([[0,1],[0,0]]),Matrix([[0,0],[8,0]])];q=[2,2];z=critical_word(T,q,2)
    for key in ('value','coefficient','counts','word','degree'):
        bad=deepcopy(z);bad[key]={'value':F(0),'coefficient':'9','counts':(2,0),'word':(0,),'degree':2}[key]
        try:check_critical(T,q,2,bad);raise AssertionError('false certificate accepted')
        except ValueError:counts['corrupted_certificate_refusals']+=1
    bad=deepcopy(z);bad['lattice']['basis'][0]=(0,[],'1')
    try:check_critical(T,q,2,bad);raise AssertionError('false scaling accepted')
    except ValueError:counts['corrupted_certificate_refusals']+=1
    # Exact reuse after residue-preserving changes and finite-box region stability.
    T=[Matrix([[0,1],[0,0]]),Matrix([[0,0],[8,0]])];q=[2,2];z=critical_word(T,q,2)
    for h in (10,20,30):
        U=[A+2**h*Matrix(2,2,[rng.randrange(-3,4) for _ in range(4)]) for A in T]
        ck(transfer_critical(T,U,q,2,z)['transferred'],'critical_transfer_admission')
        ck(critical_word(U,q,2)['value']==z['value'],'critical_transfer_reacquisition')
        if h>=20:
            ck(region_transfer(T,U,2,2)['transferred'],'region_transfer_admission')
            for a,b in itertools.product(range(-1,3),repeat=2):
                ck(weighted_rates(T,[a,b],2)['admitted']==weighted_rates(U,[a,b],2)['admitted'],'region_transfer_comparisons')
    U=[zeros(2),T[1]];ck(not transfer_critical(T,U,q,2,z)['transferred'],'residue_edit_refused')
    # A tiny perturbation can change the unbounded portion of the rate region.
    T=[zeros(1)];U=[Matrix([[2**20]])]
    ck(region_transfer(T,U,2,10)['transferred'] and not weighted_rates(U,[21],2)['admitted'] and weighted_rates(T,[21],2)['admitted'],'global_region_breaker')
    # Generic prime chart can omit zero traces; nilpotent has no inequalities.
    C=PrimeChart([Matrix([[0,1],[0,0]]),Matrix([[0,0],[8,0]])]);E,N=C.generic();ck(E==64 and (1,1) in N,'generic_prime_code')
    try:separation([eye(2)],[1],2);raise AssertionError('small prime route accepted')
    except ValueError:counts['small_prime_guard']+=1
    out={'status':'PASS','counts':dict(counts),'scope':'exact reference comparisons; no Lean kernel execution'}
    (ROOT/'evidence/results.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))

def prod_den(D,n,k):
    v=1
    for a,b in zip(D,n):v*=a**(b*k)
    return v
if __name__=='__main__':run()
