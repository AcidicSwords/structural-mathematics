"""Exact independent checks; Python standard library, no supplied factors."""
from itertools import combinations,product
from math import gcd
from pathlib import Path
import random,json
from residual_ideals import *
from verifier_interfaces import compile_frontier,grid,grid_cut_certificate


def minor_profile(A,N):
    m,n=len(A),len(A[0])
    profile=[]; witnesses=[]
    for k in range(1,min(m,n)+1):
        d=N; first=None
        for I in combinations(range(m),k):
            for J in combinations(range(n),k):
                det=bareiss_det([[A[i][j] for j in J] for i in I])
                d=gcd(d,det)
                if first is None and 1<gcd(N,det)<N:
                    first={'rows':I,'columns':J,'minor_mod_N':det%N,'gcd':gcd(N,det)}
        profile.append(d);witnesses.append(first)
    return {'gcds':profile,'individual_witnesses':witnesses}


def dense_source(N):
    return ModularSource.from_data(N,[[2,0,0],[0,3,0],[0,0,5]],[1,1,1],[1,1,1])


def independent_principal_check(N,mu,filters):
    """Enumerate the full annihilator and all monic principal possibilities.

    Degree 2 only. No gcd routine used. Multiplication below uses the identity
    x^2 = -mu[0] - mu[1]*x; all possible test polynomials are enumerated.
    """
    a,b,_=mu
    silent=set()
    for u,v in product(range(N),repeat=2):
        if all((u*c-a*v*d)%N==0 and (u*d+v*c-b*v*d)%N==0 for c,d in filters):
            silent.add((u,v))
    if len(silent)==N*N:
        return (1,)
    if len(silent)==1:
        return tuple(mu)
    for t in range(N):
        if (t*t-b*t+a)%N==0 and {(t*j%N,j) for j in range(N)}==silent:
            return (t,1)
    return None


def summarize_attempt(r):
    return {k:v for k,v in r.items() if k not in ('receipt','attempts')}|{
        'attempt_count':len(r['attempts']),'last':r['attempts'][-1]}


def main():
    rng=random.Random(149721)
    findings={}
    mu=(-30,31,-10,1)
    for N,bases,M in [(77,[0],15),(527,[0,1],24)]:
        source=dense_source(N) if N==77 else ModularSource.from_data(
            N,[[2,0,0],[0,3,0],[0,0,5]],[1,1,6],[1,1,1])
        m=trim(mu,N)
        filters=[sub(pow_remainder((b,1),M,m,N)[0],(1,),N) for b in bases]
        result=family_filter(source,m,filters)
        result['profile']=minor_profile(result['joint_hankel'],N)
        assert result['kind']=='factor'
        singles=[]
        for c in filters:
            s=family_filter(source,m,[c]);s['profile']=minor_profile(s['joint_hankel'],N)
            singles.append(s)
        if N==77:
            assert result['profile']['gcds']==[1,11,77]
            assert result['factor']==11 and result['witness']==[22,66]
        else:
            assert all(s['profile']['gcds']==[1,1,N] for s in singles)
            assert all(s['kind']=='regular' for s in singles)
            assert all(not any(s['profile']['individual_witnesses']) for s in singles)
            assert not any(minor_profile(result['source_certificate']['hankel'],N)['individual_witnesses'])
            assert result['profile']['gcds']==[1,1,31]
            assert result['factor']==31 and result['witness']==[372]
        focus=focus_scan(source,m,filters)
        assert focus['kind']=='factor'
        if N==527:
            assert focus['t']==1 and focus['factor']==31 and focus['attempts'][1]['det']==403
        findings[str(N)]={'joint':result,'single_ports':singles,'focusing':focus}
    findings['pell_scans']={}
    for N in (121,253,8051,10403,100160063):
        r=factor_pell_scan(N,max_B=50)
        if r['kind']=='factor':
            assert 1<r['factor']<N and N%r['factor']==0
        findings['pell_scans'][str(N)]=summarize_attempt(r)
    assert findings['pell_scans']['10403']['kind']=='saturated'
    assert findings['pell_scans']['100160063']['kind']=='budget_exhausted'
    findings['cayley_retarget']={}
    for D in (2,3):
        r=factor_cayley_trials(10403,range(2,12),30,D)
        findings['cayley_retarget'][str(D)]=summarize_attempt(r)
    assert findings['cayley_retarget']['2']['kind']=='budget_exhausted'
    assert findings['cayley_retarget']['3']['factor']==103
    pell=source_filter(pell_source(121),(1,-6,1),12)
    assert pell['residual_window']==[0,77] and pell['filter_remainder']==[77,55]
    P=family_filter(pell_source(121),(1,-6,1),[pell['filter_remainder']])
    assert minor_profile(P['joint_hankel'],121)['gcds']==[11,121]
    findings['pell_prime_power']={'receipt':pell,'profile':minor_profile(P['joint_hankel'],121)}
    for N,c in [(8,(4,)),(15,(1,3))]:
        source=ModularSource.from_data(N,[[0,1],[1,0]],[1,0],[1,0])
        r=family_filter(source,(-1,0,1),[c])
        r['profile']=minor_profile(r['joint_hankel'],N)
        if N==8:
            assert r['profile']['gcds']==[4,8]
        else:
            assert r['profile']['gcds']==[1,1] and r['kind']=='factor'
        findings[f'edge_{N}']=r
    counts={'fixtures':0,'nonregular':0,'regular':0,'regular_but_pivot_factor':0}
    for N in (4,6,8,9,10,12,15,16,18,25):
        for _ in range(80):
            a,b=rng.randrange(N),rng.randrange(N)
            m=(a,b,1)
            source=ModularSource.from_data(N,[[0,1],[-a,-b]],[1,0],[0,1])
            filters=[(rng.randrange(N),rng.randrange(N)) for j in range(rng.randrange(1,4))]
            r=family_filter(source,m,filters)
            assert r['source_certificate']['free_observable_certificate']
            profile=minor_profile(r['joint_hankel'],N)['gcds']
            regular=all(d in (1,N) for d in profile)
            nu=independent_principal_check(N,m,filters)
            assert regular == (nu is not None)
            if r['kind']=='regular':
                assert tuple(r['exact_common_annihilator'])==nu
            else:
                assert 1<r['factor']<N and N%r['factor']==0
            if not regular:
                assert r['kind']=='factor'
            counts['fixtures']+=1
            counts['regular' if regular else 'nonregular']+=1
            counts['regular_but_pivot_factor']+=int(regular and r['kind']=='factor')
    findings['structural_crosschecks']=counts
    focus_count=0
    # Tiny-prime factorization is used only for independent post-verification
    # of rank differences; the algorithm itself receives N, mu, and filters.
    for p,q in [(5,7),(11,13),(17,19),(23,29)]:
        N=p*q
        for i in range(100):
            m=trim(mu,N)
            cs=[tuple(rng.randrange(N) for _ in range(3)) for j in range(2)]
            def rank(prime):
                return sum(any(sum(z*pow(a,j,prime) for j,z in enumerate(c))%prime for c in cs)
                           for a in (2,3,5))
            if rank(p)==rank(q):continue
            focused=focus_scan(dense_source(N),m,cs)
            assert focused['kind']=='factor'
            assert 1<focused['factor']<N and N%focused['factor']==0
            focus_count+=1
    findings['rank_separated_focusing_crosschecks']=focus_count
    cnf_count=0
    for n in range(1,9):
        for _ in range(20):
            order=list(range(1,n+1));rng.shuffle(order)
            clauses=[[rng.choice((-1,1))*rng.choice(order) for j in range(rng.randrange(1,5))]
                     for i in range(rng.randrange(1,15))]
            r=compile_frontier(order,clauses)
            count=sum(all(any(vals[abs(x)-1]==(x>0) for x in c) for c in clauses)
                      for vals in product((0,1),repeat=n))
            assert count==r['count'] and ((count==0)==(r['witness'] is None))
            cnf_count+=1
    findings['cnf_brute_force_crosschecks']=cnf_count
    grids=[]
    for k in (2,4,6,8,10,12):
        order,edges=grid(k)
        r=compile_frontier(order,[(-u,-v) for u,v in edges])
        sample=grid_cut_certificate(k,order)
        assert sample['forced_ordered_width']<=r['max_width']
        for i in range(20):
            perm=list(order);rng.shuffle(perm);grid_cut_certificate(k,perm)
        grids.append({'k':k,'max_live':r['max_live'],'max_width':r['max_width'],
                      'exact_count':r['count'],'row_order_cut':sample,'other_orders_checked':20})
    findings['grid_examples']=grids
    (Path(__file__).resolve().parent/'evidence/integer_checks.json').write_text(json.dumps(findings,indent=2)+'\n')
    print('All exact checks passed.',counts,'CNFs:',cnf_count)
    print('Selected grid:',grids[-1])

if __name__=='__main__':
    main()
