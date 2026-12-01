"""Compare actual generic exact lattice routes, including acquisition.
Analytic RS.04 is an additional stronger baseline, not hidden.
"""
import sys,time,json,statistics,random
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path[:0]=[str(ROOT/'src'),str(ROOT/'tests')]
from probe_compression import optimal_full,full_basis
from verify_compression import poly
from robust import weighted_rates,full_entry,Matrix,F

def timed(fn):
    t=time.perf_counter();r=fn();return (time.perf_counter()-t)*1000,r

def main():
    R=random.Random(2308);out=[];p=2
    for d in (2,4,6):
        f=poly(p,d);T=[Matrix(d,d,lambda i,j:R.randrange(-2,3)) for _ in range(2)]
        B=Matrix.eye(d);B[0,0]=4;T=[B*A*B.inv() for A in T];q=[0,0]
        full=[Matrix(d,d,z) for z in full_basis(d*d)];acq,small=timed(lambda:[Matrix(d,d,z) for z in optimal_full(p,d,d,1,f)])
        def run(D):
            ans=[]
            for M in (0,1,2,3):
                A=T+[F(p)**M*x for x in D];z=weighted_rates(A,q+[0]*len(D),p);ans.append((z['admitted'],str(z['constant']) if z['admitted'] else None))
            return ans
        def analytic():
            ans=[]
            for M in (0,1,2,3):
                z=full_entry(T,q,p,[M,M]);ans.append((z['status']=='BOUNDED',str(z['constant']) if z['status']=='BOUNDED' else None))
            return ans
        rows=[timed(lambda:run(full)) for _ in range(3)];cols=[timed(lambda:run(small)) for _ in range(3)];ana=[timed(analytic) for _ in range(3)]
        assert all(x[1]==rows[0][1] for x in rows+cols+ana)
        out.append({'dimension':d,'queries':4,'full_directions':len(full),'compressed_directions':len(small),'full_ms':statistics.median(x[0] for x in rows),'compressed_ms':statistics.median(x[0] for x in cols),'code_construction_ms_given_irreducible':acq,'analytic_RS04_ms':statistics.median(x[0] for x in ana),'outcomes':rows[0][1]})
    (ROOT/'evidence/compression_benchmark.json').write_text(json.dumps({'scope':'three-run median CPU, explicit matrices, exact boundedness and intercept, polynomial selection outside timer; certificate replay not timed, analytic RS.04 retained','cases':out},indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
