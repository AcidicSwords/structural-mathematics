import sys,json,time,itertools,statistics
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from spectral import *
ROOT=Path(__file__).resolve().parents[1]
def brute(T,q,p):
    d=T[0].rows;B=[(eye(d),())];best=None;words=0
    for j in range(1,d*d+1):
        B=[(A*S,w+(i,)) for A,w in B for i,S in enumerate(T)]
        for A,w in B:
            words+=1;co=A.charpoly().all_coeffs();r=min((F(vp(x,p),k) for k,x in enumerate(co) if k and x),default=None)
            if r is None:continue
            f=(sum(q[i] for i in w)-r)/len(w)
            if best is None or f>best:best=f
    return best,words
rows=[]
for d in (2,3):
    # dense rational input, noncommuting with exact cancellation.
    T=[Matrix(d,d,lambda i,j:F((2*i+3*j+1)%7-3,2)),Matrix(d,d,lambda i,j:F((3*i+2*j+4)%5-2,3))]
    q=[F(4,3),F(5,7)];p=2;tim=[[],[]]
    for _ in range(3):
        t=time.perf_counter_ns();f,n=brute(T,q,p);tim[0].append((time.perf_counter_ns()-t)/1e6)
        t=time.perf_counter_ns();r=critical_word(T,q,p);tim[1].append((time.perf_counter_ns()-t)/1e6)
        assert r['value']==f
    rows.append({'dimension':d,'alphabet':2,'brute_words':n,'critical_word_length':len(r['word']),'value':str(f),'brute_ms':statistics.median(tim[0]),'critical_ms':statistics.median(tim[1]),'ratio':statistics.median(tim[0])/statistics.median(tim[1])})
# prime-independent chart reuses exact acquisition for multiple prime/rate queries;
# compare candidate counts, not direct timing against unrelated optimized solver.
T=[Matrix([[0,1],[0,0]]),Matrix([[0,0],[8,0]])]
t=time.perf_counter_ns();C=PrimeChart(T,True);build=(time.perf_counter_ns()-t)/1e6
qs=[(p,(F(i,3),F(j,2))) for p in (2,3,5,7,11,13,17,19) for i,j in itertools.product(range(-2,3),repeat=2)]
t=time.perf_counter_ns();ans=[C.query(p,q)['admitted'] for p,q in qs];query=(time.perf_counter_ns()-t)/1e6
from inherited_rr import weighted_rates
t=time.perf_counter_ns();base=[weighted_rates(T,q,p)['admitted'] for p,q in qs];local=(time.perf_counter_ns()-t)/1e6
assert base==ans
res={'scope':'CPU exact Python, full critical slope and actual short word versus enumeration of all short characteristic polynomials; no universal performance claim','rows':rows,'chart':{'queries':len(qs),'acquisition_ms':build,'query_with_witness_ms':query,'inherited_membership_only_ms':local,'note':'different output contracts; chart rejects with actual word, RR membership only. Timings descriptive.'}}
(ROOT/'evidence/benchmark.json').write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res,indent=2))
