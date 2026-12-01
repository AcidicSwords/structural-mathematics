from pathlib import Path
import sys,time,random,statistics,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from robust import *
ROOT=Path(__file__).resolve().parents[1]
def main():
    rng=random.Random(51);out=[]
    for d in (3,6,8):
        T=[Matrix(d,d,lambda i,j:1 if j==i+1 else 0),Matrix(d,d,lambda i,j:2 if j==i+2 else 0)];q=[F(1),F(1)];p=2
        h=4;ports=[]
        for k in range(h):
            b=[int(i==(d-1-k%d)) for i in range(d)];c=[int(i==k%d) for i in range(d)];ports.append((k%2,b,c))
        orders=[tuple(rng.randrange(0,2*d+2) for k in range(h)) for _ in range(30)]
        times=[];allvals=[]
        for _ in range(3):
            t=time.perf_counter();C=PortChart(T,q,p,ports);t1=time.perf_counter();z=[C.query(M) for M in orders];t2=time.perf_counter()
            V=[]
            for M in orders:
                U=T+[p**m*Matrix(b)*Matrix([c]) for m,(a,b,c) in zip(M,ports)];Q=q+[q[a] for a,b,c in ports]
                v=weighted_rates(U,Q,p);V.append((v['admitted'],v.get('constant')))
            t3=time.perf_counter();checker=CheckedPortChart(T,q,p,ports,C.cert);t4=time.perf_counter();assert all(checker.check(M,r) for M,r in zip(orders,z));t5=time.perf_counter();W=[(r['status']=='BOUNDED',r.get('constant')) for r in z];assert V==W
            times.append(((t1-t)*1000,(t2-t1)*1000,(t3-t2)*1000,(t4-t3)*1000,(t5-t4)*1000))
        # Independently replay all returned graph records once; this is reported separately.
        t=time.perf_counter()
        for M,r in zip(orders,z):assert replay(T,q,p,[(a,m,b,c) for m,(a,b,c) in zip(M,ports)],r)
        replay_ms=(time.perf_counter()-t)*1000
        a,b,c,e,f=[statistics.median(t[i] for t in times) for i in range(5)]
        out.append({'dimension':d,'ports':h,'queries':len(orders),'acquisition_ms':a,'cached_queries_ms':b,'generic_lattice_ms':c,'ratio_including_acquisition':c/(a+b),'independent_full_replay_all_ms':replay_ms,'ratio_including_full_replay':c/(a+b+replay_ms),'cached_checker_acquisition_ms':e,'cached_checker_query_ms':f,'ratio_including_cached_checker':c/(a+b+e+f)})
    r={'scope':'matched exact boundedness and sharp intercept on fixed nominal sparse shift family, changing only port strengths. Cached producer vs generic lattice per query; both exact, additional independent full replay reported separately. Not a universal speedup.','fixtures':out};(ROOT/'evidence'/'benchmark.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
if __name__=='__main__':main()
