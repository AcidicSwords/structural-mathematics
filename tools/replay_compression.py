"""Replay stored small certificates; no reliance on a numerical optimizer.
Uses independent residue enumeration for dual and hull checks. Not a kernel proof.
"""
import sys,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1];sys.path[:0]=[str(ROOT/'tests'),str(ROOT/'src')]
from verify_compression import independent_directions,image_residues,transitive
from probe_compression import *

def check(c):
    p,a,b,k=(c[x] for x in ('p','a','b','k'));prime(p);n=a*b
    if c['kind']=='full':
        B=c['basis'];need(len(B)==k*max(a,b),'generator count');need(B==[list(x) for x in optimal_full(p,a,b,k,c['f'])],'source basis mismatch');transitive(B,a,b,k,p);return
    need(c['kind']=='anisotropic' and k==1,'certificate kind');e=c['e'];S=c['source'];sandwich(S,p,a,b,e)
    need(p**((e+1)*n)<=2_000_000 and p**(e*n)<=2_000_000,'independent replay cap')
    D=independent_directions(S,p,a,b,e);need(D==set(map(tuple,c['directions'])),'incomplete directions')
    U=c['inside'];need(avoids(U,D,p) and len(rref(U,p,n)[0])==len(U),'inside candidate')
    for t in range(len(U)):need(not any(avoids(B,D,p) for B in subspaces(n,t,p)),'not minimum inside')
    G=c['hull'];sandwich(G,p,a,b,e);q=p**e
    need(q**n<=2_000_000,'hull check cap')
    R={tuple(sum(t*A[j] for t,A in zip(cs,G))%q for j in range(n)) for cs in product(range(q),repeat=n)}
    need(R==image_residues(S,p,a,b,e),'hull residue mismatch')
    E=independent_directions(G,p,a,b,e);W=c['global'];need(avoids(W,E,p) and len(rref(W,p,n)[0])==len(W),'global candidate')
    for t in range(len(W)):need(not any(avoids(B,E,p) for B in subspaces(n,t,p)),'not global minimum')
if __name__=='__main__':
    C=json.loads((ROOT/'evidence/compression_certificates.json').read_text())
    for c in C:check(c)
    from copy import deepcopy
    bad=[]
    z=deepcopy(C[0]);z['basis'].pop();bad.append(z)
    z=deepcopy(C[8]);z['directions'].pop();bad.append(z)
    z=deepcopy(C[8]);z['e']=0;bad.append(z)
    z=deepcopy(C[8]);z['global']=[list([0]*4)];bad.append(z)
    for c in bad:
        try:check(c);raise AssertionError('invalid certificate accepted')
        except ValueError:pass
    print(json.dumps({'status':'PASS','replayed':len(C),'corruptions_refused':len(bad)}))
