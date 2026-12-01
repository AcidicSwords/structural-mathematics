import sys,json
from pathlib import Path
from fractions import Fraction
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from spectral import *
ROOT=Path(__file__).resolve().parents[1]
fixtures=[('cycle',[[[0,1],[0,0]],[[0,0],[8,0]]],[2,2],2),('trace_hidden',[2*eye(2)],[F(3,2)],2),('tiny_gap',[eye(2)],[F(1,10**30)],2),('nilpotent',[Matrix([[0,1],[0,0]])],[100],2)]
def enc(x):
    if isinstance(x,(F,)):return str(x)
    if getattr(x,'is_Rational',False):return str(x)
    raise TypeError(str(type(x)))
records=[]
for name,T,q,p in fixtures:
    z=critical_word(T,q,p);check_critical(T,q,p,z)
    records.append({'name':name,'T':[[[str(x) for x in row] for row in Matrix(A).tolist()] for A in T],'q':[str(x) for x in q],'p':p,'certificate':z})
path=ROOT/'evidence/certificates.json';path.write_text(json.dumps(records,indent=2,default=enc)+'\n')
# Replay serialized data, not only in-memory source objects.
for r in json.loads(path.read_text()):
    T=[[[F(x) for x in row] for row in A] for A in r['T']];assert check_critical(T,r['q'],r['p'],r['certificate'])
print('4 serialized certificates replayed')
