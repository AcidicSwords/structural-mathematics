#!/usr/bin/env python3
"""Exact checks for the polynomial-geometry/arithmetic audit.
Self-contained finite checks; these do not claim formal kernel certification.
"""
from math import factorial, comb
from fractions import Fraction
from pathlib import Path
import json
import sympy as s
import mpmath as mp

out={}
y,n=s.symbols('y n',real=True)
c2,c4,c6=s.symbols('c2 c4 c6',real=True)
delta=c2*y**2+c4*y**4+c6*y**6+s.I*y
expr=s.expand(sum(s.prod(n-j for j in range(k))/s.factorial(k)*delta**k for k in range(7)))
re=s.re(expr)
sol={}
for deg,c in [(2,c2),(4,c4),(6,c6)]:
    val=s.factor(s.solve(re.coeff(y,deg).subs(sol),c)[0])
    sol[c]=val
R=1/(n-1)
osc2=(n-1)/2
osc4=(n-1)**3/8
osc6=(n-1)**5/16
out['contact']={str(k):str(v) for k,v in sol.items()}
out['contact']['difference_y4']=str(s.factor(sol[c4]-osc4))
out['contact']['difference_y6']=str(s.factor(sol[c6]-osc6))
assert s.simplify(sol[c2]-osc2)==0
assert s.simplify(sol[c4]-osc4+n*(n-1)*(n+1)/24)==0

mp.mp.dps=40
out['geometry']=[]
for degree in [2,3,4,8,16,32,64]:
    A=4*mp.quad(lambda u: mp.cos(u)**(-mp.mpf(2)/degree),[0,mp.pi/4])
    petal=mp.beta(mp.mpf(1)/(2*degree),mp.mpf('0.5'))/degree
    ratio=degree*mp.sin(mp.pi/(4*degree))
    out['geometry'].append(dict(n=degree,area=float(A),petal_length=float(petal),overlap_ratio=float(ratio),intersection_angle_degrees=float(2*mp.asin(ratio)*180/mp.pi)))
out['area_first_coefficient']=float(2*mp.pi*mp.log(2)-4*mp.catalan)
out['area_pell']=float(4*mp.log(1+mp.sqrt(2)))

x=s.symbols('x')
f=(x*x-1)/(2*s.I*x)
F=(x*x+1)**2/(4*x*(x*x-1))
assert s.factor(f.subs(x,f)+F)==0
out['lattes']={'f_1_plus_i':str(f),'duplication':str(F),'f_comp_f_plus_F':str(s.factor(f.subs(x,f)+F)),'duplication_derivative':str(s.factor(s.diff(F,x)))}
D=(x+9)**3*(x+1)
assert s.expand(D-64*x**3-(x*x-18*x-27)**2)==0
out['belyi_rational']=[]
for val in [s.Rational(1),s.Rational(5,3)]:
    beta=s.cancel(64*x**3/D).subs(x,val)
    a,c=map(int,s.fraction(beta)); b=c-a
    rad=1
    for p in s.factorint(a*b*c):rad*=int(p)
    out['belyi_rational'].append({'x':str(val),'triple':[a,b,c],'radical':rad,'quality':float(mp.log(c)/mp.log(rad))})
for degree in range(1,30):
    assert s.expand(s.chebyshevt(degree,x)**2+(1-x*x)*s.chebyshevu(degree-1,x)**2-1)==0
out['chebyshev_checked_n']=list(range(1,30))

RR=s.Matrix([[1,1],[0,1]]); LL=s.Matrix([[1,0],[1,1]])
M=RR*LL*LL*RR*RR*LL
U=s.Matrix([[3,4],[2,3]])
assert RR.inv()*U*RR==LL**2*RR**2
out['pell']={'word_RLLRRL':str(M),'inverse_endpoint':str(M.inv()*s.Matrix([17,12])),'U':str(U),'L2R2':str(LL**2*RR**2),'exact_conjugacy':True}

# sl''=-2sl^3. Derivatives A_n=sl^(n)(0); only n=1 mod4 nonzero.
N=401
A=[0]*(N+1);A[1]=1
facts=[factorial(i) for i in range(N+1)]
for nn in range(N-1):
    if (nn+2)%4!=1:continue
    accum=0
    for i in range(1,nn+1,4):
        for j in range(1,nn-i+1,4):
            k=nn-i-j
            if k<1 or k%4!=1:continue
            accum+=facts[nn]//(facts[i]*facts[j]*facts[k])*A[i]*A[j]*A[k]
    A[nn+2]=-2*accum
out['lemniscate_derivatives_first']={str(nn):str(A[nn]) for nn in range(1,30,4)}
def valuation(v,p):
    if not v:return None
    v=abs(v);k=0
    while v%p==0:v//=p;k+=1
    return k
out['lemniscate_valuations']={str(p):[[nn,valuation(A[nn],p)] for nn in range(1,N+1,4)] for p in [3,5,7,11,13,17,29]}
examples=[]
for p in list(s.primerange(5,500)):
    if p%4!=1:continue
    for nn in range(1,min(N,p)+1,4):
        if A[nn]%p==0:
            examples.append({'prime':int(p),'index':nn,'valuation':valuation(A[nn],int(p)),'A_n':str(A[nn])});break
out['split_prime_counterexamples']=examples[:12]
assert valuation(A[101],157)==1
# Independent recurrence on Q[x,y]/(y^2-(1-x^4)):
# D(A+yB)=((1-x^4)B'-2x^3 B)+y A'.
def deriv(poly,mod):
    return [(j*poly[j])%mod for j in range(1,len(poly))] or [0]
def elliptic_derivative_index(index,mod):
    aa=[0,1];bb=[0]
    for _ in range(index):
        db=deriv(bb,mod); nb=deriv(aa,mod)
        na=[0]*max(len(db)+4,len(bb)+3)
        for j,v in enumerate(db):
            na[j]=(na[j]+v)%mod;na[j+4]=(na[j+4]-v)%mod
        for j,v in enumerate(bb):na[j+3]=(na[j+3]-2*v)%mod
        while len(na)>1 and not na[-1]:na.pop()
        aa,bb=na,nb
    return (aa[0]+bb[0])%mod
independent_residue=elliptic_derivative_index(101,157**2)
assert independent_residue==A[101]%(157**2)
assert independent_residue%157==0 and independent_residue!=0
out['split_prime_independent_verification']={'p':157,'index':101,'modulus':157**2,'A_n_mod_p_squared':independent_residue,'two_recurrences_agree':True}
# Finite evidence only, not a universal divisibility theorem.

path=Path(__file__).with_suffix('.json')
path.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='lemniscate_valuations'},indent=2))
