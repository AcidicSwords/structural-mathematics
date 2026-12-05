import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from consequence_moments import moments, rank, classify
from itertools import product
from random import Random
rng=Random(20261205);tests=0;decisions=0
for _ in range(100):
    n=rng.randrange(1,7);m=rng.randrange(0,7)
    cs=[tuple(rng.choice((-1,1))*rng.randrange(1,n+1) for _ in range(rng.randrange(0,4))) for _ in range(m)]
    E=[sum(not any(w[abs(a)-1]==int(a>0) for a in c) for c in cs) for w in product((0,1),repeat=n)]
    mu=moments(n,cs,2*m+1)
    assert mu==[sum(x**j for x in E) for j in range(2*m+2)]
    h=len(set(E)-{0})
    for d in range(m+1):
        out=classify(mu,d)
        assert out['positive_rank']==min(h,d+1)
        assert out['status']==('UNRESOLVED' if d<h else ('SAT' if 0 in E else 'UNSAT'));decisions+=1
    if m:
        # Padding ensures every positive energy value is attained, without
        # creating a new zero. Build exact padded distribution by histograms.
        hist={s:E.count(s)*(1<<(m-1)) for s in set(E)}
        from math import comb
        for s in range(1,m+1):hist[s]=hist.get(s,0)+(1<<n)*comb(m-1,s-1)
        pmu=[sum(c*s**j for s,c in hist.items()) for j in range(2*m+1)]
        assert rank([[pmu[i+j] for j in range(m+1)] for i in range(m+1)])==m+int(0 in E)
    tests+=1
print('moment systems',tests,'rank plateau decisions',decisions)
