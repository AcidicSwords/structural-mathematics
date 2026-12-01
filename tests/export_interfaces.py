"""Export new deterministic exact source certificates (does not alter old evidence)."""
from pathlib import Path
import sys,json,random
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from operator_ports import *
def matrix(A):return [[str(x) for x in row] for row in A.tolist()]
def enc(x):
    if isinstance(x,F):return str(x)
    if isinstance(x,Matrix):return matrix(x)
    if isinstance(x,dict):return {k:enc(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [enc(v) for v in x]
    return x
R=[]
B=Matrix.vstack(eye(2),zeros(2));E=B*Matrix([[1,1,1,0],[-1,-1,0,1]])
cases=[([eye(4)],[0],2,[(0,E)],[-100]),([eye(4)],[0],2,[(0,Matrix.diag(1,1,0,0))],[-7]),([Matrix([[0,1],[2,0]])],[F(1,2)],2,[(0,eye(2))],[0]),([Matrix([[0,1],[2,0]])],[F(1,2)],2,[(0,eye(2))],[1])]
rng=random.Random(118)
for i in range(8):
    T=[Matrix(3,3,lambda a,b:rng.randrange(-1,2)) for _ in range(2)];E=Matrix.vstack(eye(2),zeros(1,2))*Matrix(2,3,lambda a,b:rng.randrange(-2,3));cases.append((T,[0,0],3,[(0,E)],[i%4-1]))
for T,q,p,ports,M in cases:
    chart=compile_chart(T,q,p,ports);C=CheckedChart(T,q,p,ports,chart);z={'T':[matrix(a) for a in T],'q':q,'p':p,'ports':[(a,matrix(E)) for a,E in ports],'strengths':M,'chart':chart};v=C.query(M)
    if v['status']=='BOUNDED':z['bounded']=v
    z['critical']=C.critical(M,True);D=eye(C.d);H=TraceChart(C,D);z['trace']={'detector':matrix(D),'chart':H.cert,'profiles':[(k,H.count_min(M,k)) for k in range(1,5)]};R.append(z)
(ROOT/'evidence/interfaces_certificates.json').write_text(json.dumps(enc(R),indent=2)+'\n');print(len(R),'exported')
