"""Replay selected source-bound findings. Python 3, scipy, numpy, sympy, mpmath.
Usage: python verify_findings.py /path/to/singular_structure_final_v3.zip
No Lean compilation or full original suite is performed.
"""
import sys, zipfile, tempfile, hashlib, json
from pathlib import Path
from fractions import Fraction as F
import sympy as sp
src=Path(sys.argv[1])
root="singular_structure_final_v3/"
result={"source_sha256":hashlib.sha256(src.read_bytes()).hexdigest()}
with tempfile.TemporaryDirectory() as td,zipfile.ZipFile(src) as z:
    manifest=z.read(root+"MANIFEST.sha256").decode().splitlines()
    for line in manifest:
        h,n=line.split(None,1)
        assert hashlib.sha256(z.read(root+n.strip().removeprefix("./"))).hexdigest()==h
    result["manifest_entries"]=len(manifest)
    for n in ("singular_core.py","extensions.py"):
        Path(td,n).write_bytes(z.read(root+"python/"+n))
    sys.path.insert(0,td)
    import singular_core as sc
    import extensions as ex
    V=sc.VectorMonomial
    def vm(e,a=1):return V(tuple(e),F(a))
    M=10**9
    report=ex.path_surgery_certificate(2,{(0,1):vm((0,M))},
        [vm((M+1,0)),vm((0,0))],[vm((1,M-1)),vm((0,0),0)],
        [vm((0,0)),vm((0,0),0)])
    # Exact contradiction: flow requires p>=1/M AND p<=1/(M+1).
    assert F(1,M)>F(1,M+1)
    assert M+(M-1)*(M+1)==M*(M+1)-1
    result["path_surgery"]={"reported":report,"exact":"J(t^M,t^(M+1))=1/(2t)",
        "false_certification_reproduced":bool(report["certified"])}
    # The signed-exponent carrier permits this, but the dual implementation
    # drops negative singleton contributions.
    alpha,duals=ex.chu_liu_edmonds_duals(1,{},[sc.Lead(-1,F(1))])
    result["negative_exponent_dual"]={"reported":alpha,"true_minimum":-1}
    assert alpha==0
    count=0
    for m in range(2,7):
        H=2**m+1
        for t in (F(1,2),F(2,3)):
            mat=ex.two_term_no_pivot_breaker(m,H)
            A=sp.Matrix([[sum(sp.Rational(v.numerator,v.denominator)*
                sp.Rational(t.numerator,t.denominator)**k for k,v in p.items())
                for p in row] for row in mat])
            val=(1-t**(2**(m-1)))*((1+t**H)**m-1+7*t**H)
            assert A.det()==sp.Rational(val.numerator,val.denominator)
            count+=1
    result["two_term_determinant_exact_checks"]=count
# Weighted contraction, exact rational candidate/box; no floating arithmetic.
h=(12,1)
assert max(F(8*h[1],h[0]),F(h[0],16*h[1]))==F(3,4)
nu=(F(5),F(1,2))
assert nu[0]==min(F(5),1+8*nu[1]) and 16*nu[1]==min(F(16),3+nu[0])
a=(F(261803398874989484820458683437,10**29),
   F(13274967546815805800453404933,12500000000000000000000000000))
eps=F(1,10**25)
L=(a[0],a[1]**16); R=(1+a[1]**8,a[0]); tail=(0,F(1))
assert all((1+eps)**4>=max(l/r,r/l) for l,r in zip(L,R))
for j in range(1,7):
    t=F(1,10**(2*j)); lam=1+eps+t**8
    assert all(lam**4>=max(l/r,(r+v*t**8)/l) for l,r,v in zip(L,R,tail))
    center=(a[0]*t**5,a[1]*F(1,10**j))
    lo=tuple(x*lam**(-w) for x,w in zip(center,h))
    hi=tuple(x*lam**w for x,w in zip(center,h))
    def res(x):return (x[0]-t**5-t*x[1]**8,x[1]**16-t**16-t**3*x[0])
    assert all(v<=0 for v in res(lo)) and all(v>=0 for v in res(hi))
result["weighted_nonlinear"]={"kappa":"3/4","orders":["5","1/2"],"exact_box_checks":6}
# Spectral face polynomial identities, exact contour tail inequalities.
t,z=sp.symbols("t z")
A=sp.Matrix([[t**2+t**5,-t**2],[-t**2,t**2+t**5]])
for lam,order,face,rem in [(5,7,2*(z+1),t**3*(z+1)**2),
                            (2,4,z*(z+2),2*t**3*(z+1)+t**6)]:
    assert sp.expand((A+t**lam*z*sp.eye(2)).det()-t**order*(face+rem))==0
assert F(25,4)*F(1,4)**3<1
assert 7*F(1,4)**3+F(1,4)**6<F(3,4)
result["spectral_face"]={"exact_identities":2,"contour_inequalities":2,"scope":"fixed example, general theorem written not kernel checked"}
print(json.dumps(result,indent=2))
