from pathlib import Path
import sys,time,statistics,json,math
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from reconstruct import *
ROOT=Path(__file__).resolve().parents[1]
def timed(fn):
    v=[];t=[]
    for _ in range(3):
        s=time.perf_counter();v.append(fn());t.append((time.perf_counter()-s)*1000)
    assert all(x==v[0] for x in v);return v[0],statistics.median(t)
def dp(T):
    T=list(map(Matrix,T));n=len(T);d=T[0].rows;A=[eye(d)]+[None]*((1<<n)-1)
    for m in range(1,1<<n):
        S=zeros(d);k=m
        while k:
            b=k&-k;k-=b;S+=A[m^b]*T[b.bit_length()-1]
        A[m]=S
    return A[-1]/factorial(n)
def main():
    C=Chart([[[0,0],[0,1]],[[0,1],[2,0]]],[1,0],[0,1]);D=[]
    for j in (16,64,256):
        a,ta=timed(lambda:C.degree(2**j));b,tb=timed(lambda:fast_degree(C,2**j));assert a==b[0]==2*j-1;D.append(dict(precision=j,degree=a,linear_ms=ta,power_ms=tb,ratio=ta/tb,products=b[1],actions=b[2]))
    A=[];L=[]
    def make(n):return [[[1,i%7-3,i%5],[0,1,i%11-5],[0,0,1]] for i in range(n)]
    for n in (6,8,10,12):
        T=make(n);a,ta=timed(lambda:dp(T));b,tb=timed(lambda:average(T));assert a==b[0];A.append(dict(n=n,permutations=str(factorial(n)),subset_states=2**n,updates=b[1]['updates'],subset_ms=ta,aggregate_ms=tb,ratio=ta/tb))
    for n in (100,1000,10000):
        T=make(n);b,tb=timed(lambda:average(T));x=sum(M[0][1] for M in T);y=sum(M[1][2] for M in T);z=sum(M[0][2] for M in T);a=z+F(x*y-sum(M[0][1]*M[1][2] for M in T),2);assert b[0][0,2]==a;L.append(dict(n=n,log10_permutations=math.lgamma(n+1)/math.log(10),ms=tb,updates=b[1]['updates'],mean_13=str(a)))
    out=dict(scope='three-run median; exact CPU arithmetic; shared chart excluded from both degree queries; ideal acquisition included; generic subset DP baseline, large n independently checked by specialized formula',degree=D,aggregate=A,large=L);(ROOT/'evidence/benchmark.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
if __name__=='__main__':main()
