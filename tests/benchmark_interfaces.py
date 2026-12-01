"""Matched exact CPU benchmark. Source acquisition and all query costs retained."""
import sys,time,json,statistics,random
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from operator_ports import *

def ms(fn):
    t=time.perf_counter_ns();v=fn();return v,(time.perf_counter_ns()-t)/1e6

def main():
    rng=random.Random(442);rows=[]
    for d in (4,8,12):
        r=2;p=3;S=zeros(d)
        for i in range(d):S[i,(i+1)%d]=1
        T=[S,Matrix.diag(*[(-1)**i for i in range(d)])];q=[0,0]
        B=Matrix.vstack(eye(r),zeros(d-r,r));E=[B*Matrix(r,d,lambda i,j:rng.randrange(-1,2)) for _ in range(2)];ports=list(enumerate(E));queries=[(rng.randrange(-1,3),rng.randrange(-1,3)) for _ in range(12)]
        times=[];stats={}
        for run in range(3):
            cert,acq=ms(lambda:compile_chart(T,q,p,ports));C,setup=ms(lambda:CheckedChart(T,q,p,ports,cert));stats={'rank':C.r,'operator_rank':C.operator_rank,'return_generators':sum(map(len,C.H))}
            def base():return [weighted_rates(C.actual_matrices(M),C.actual_rates(),p) for M in queries]
            def small():return [C.query(M,attain=False) for M in queries]
            b,tb=ms(base);z,tz=ms(small)
            def replay():return [C.replay_bounded(M,a) for M,a in zip(queries,z) if a['status']=='BOUNDED']
            checks,tr=ms(replay)
            for a,v in zip(b,z):assert a['admitted']==(v['status']=='BOUNDED') and (not a['admitted'] or a['constant']==v['constant'])
            times.append((acq,setup,tb,tz,tr,len(checks)))
        vals=[statistics.median(t[i] for t in times) for i in range(6)];rows.append(dict(dimension=d,queries=len(queries),**stats,compile_ms=vals[0],check_ms=vals[1],generic_ms=vals[2],cached_query_ms=vals[3],bounded_replay_ms=vals[4],bounded_queries=vals[5]))
    # Formal strength tags avoid constructing p^k. Here identity return matrices make
    # the arithmetic query cheap; not a general log-bit-complexity claim.
    C=CheckedChart([eye(4)],[0],2,[(0,Matrix.diag(1,1,0,0))],compile_chart([eye(4)],[0],2,[(0,Matrix.diag(1,1,0,0))]))
    count=[]
    for k in (32,256,1024):
        a,ta=ms(lambda:C.count_min([-7],k,False));b,tb=ms(lambda:C.count_min([-7],k));assert a==b==-7*k;count.append(dict(errors=k,sequential_ms=ta,binary_ms=tb))
    out={'scope':'Python SymPy CPU, medians of 3 runs for stability; same decisions and sharp intercepts. Generic producer vs cached producer (reduced invariant check included); independent bounded-only replay cost separately, no unbounded witness acquisition timed. Source acquisition and checker setup both charged. Count timing single run, structured identity returns, formal scalar exponents.','rows':rows,'counts':count};(ROOT/'evidence/interfaces_benchmark.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
