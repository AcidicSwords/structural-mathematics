from cubic_ports import acquire, verify, signed_sum, count, prod, ev
import random,json
from cubic_ports import exact_slice, codimension_spaces, polar, parity, cnf_system, verifier_phase
from itertools import combinations
from pathlib import Path
def run():
    rng=random.Random(6681)
    counts={'small_exact':0,'quadratic_systems':0,'rejected_slices':0}
    for n in range(1,10):
        for _ in range(10):
            f={m for m in range(1<<n) if m.bit_count()<=3 and rng.randrange(4)==0}
            for k in range(n+1):
                r=acquire(f,n,k)
                assert verify(f,n,k,r)
                if 'basis' in r:break
            assert signed_sum(f,n,r['basis'])==sum((-1)**ev(f,t) for t in range(1<<n))
            counts['small_exact']+=1
            if any(m.bit_count()==3 for m in f):
                try:signed_sum(f,n,[1<<i for i in range(n)])
                except ValueError: counts['rejected_slices']+=1
                else:raise AssertionError('accepted cubic')
    for n in range(1,7):
        for _ in range(9):
            eq=[{m for m in range(1<<n) if m.bit_count()<=2 and rng.randrange(4)==0}
                for _ in range(3)]
            actual,r=count(eq,n,3)
            assert actual==sum(all(not ev(q,x) for q in eq) for x in range(1<<n))
            counts['quadratic_systems']+=1
    n=24
    h={1<<i for i in range(n)}
    eq=[prod(h,{1<<j}) for j in range(n)]
    total,cert=count(eq,n,1)
    assert total==1<<(n-1) and cert['upper']==1
    # Direct sum of four cubic volumes: explicit codimension-four upper bound.
    f={7<<(3*j) for j in range(4)}
    lo=acquire(f,12,3)
    assert verify(f,12,3,lo) and lo.get('lower')==4
    assert signed_sum(f,12,[1<<j for j in range(12) if j%3])==6**4
    bad=acquire({7},3,0)
    assert verify({7},3,0,bad) and bad.get('obstruction')=='high_rank'
    # Invertible mixed coordinates t_i -> t_i + t_{i+1} (except the last).
    n=16
    X=[{1<<j}|({1<<(j+1)} if j+1<n else set()) for j in range(n)]
    f=set()
    for j in range(3,n-1,2):f ^= prod(X[0]^X[2],prod(X[j],X[j+1]))
    r=acquire(f,n,1)
    assert verify(f,n,1,r) and 'basis' in r
    assert signed_sum(f,n,r['basis'])==sum((-1)**ev(f,t) for t in range(1<<n))
    opt_checks=0
    for n in range(3,8):
        for _ in range(8):
            source={a for a in range(1<<n) if a.bit_count()==3 and rng.randrange(2)}
            R=polar(source)
            for k in range(n+1):
                exact=exact_slice(source,n,k)
                possible=any(not any(parity(R(a,b)&c) for a,b,c in combinations(B,3))
                             for B in codimension_spaces([1<<i for i in range(n)],k))
                assert (exact is not None)==possible
                opt_checks+=1
                if possible:
                    assert len(exact)==n-k
                    assert signed_sum(source,n,exact)==sum((-1)**ev(source,t) for t in range(1<<n))
                    break
    examples=[]
    for clauses in ([[1,-2,3],[-1,2],[1,3]],[[1],[-1]],[[]],[],[[1,-1]]):
        eq,n=cnf_system(clauses,3)
        f=verifier_phase(eq,n)
        for k in range(1+n+len(eq)):
            B=exact_slice(f,n+len(eq),k)
            if B is not None:break
        answer=signed_sum(f,n+len(eq),B)//(1<<len(eq))
        assert answer==sum(all(any(bool(x&(1<<(abs(j)-1)))==(j>0) for j in c)
                               for c in clauses) for x in range(8))
        examples.append({'clauses':clauses,'count':answer,'optimal_codimension':k})
    result={**counts,'exact_threshold_tests':opt_checks,'cnf':examples,
            'mixed':r,'parity_family':{'solutions':total,'variables':24,'certificate':cert},
            'four_volume_witness':lo,'rank_obstruction':bad}
    p=Path(__file__).resolve().parent/'evidence/cubic_checks.json'
    p.parent.mkdir(exist_ok=True)
    p.write_text(json.dumps(result,indent=2)+'\n')
    print(counts,total,cert['upper'],lo['lower'])
if __name__=='__main__':run()
