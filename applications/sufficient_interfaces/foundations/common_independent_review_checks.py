#!/usr/bin/env python3
"""Independent exact checks of the root's defect frame and the gauge certificate."""
import hashlib
import itertools
import json
import math
from pathlib import Path
import sympy as s

HERE=Path(__file__).resolve().parent
passed=[]

def check(name, condition):
    assert bool(condition), name
    passed.append(name)

b,D,x,y,z,a=s.symbols("b D x y z a", real=True)
K=s.Matrix([[0,D],[1,0]])
B=a*s.eye(2)+b*K
S=s.Matrix([[1,1],[0,1]])
X=s.Matrix([[x,y],[z,-x]])
CB=B*X-X*B
CS=S*X-X*S
actual=sum(v*v for v in CB)+sum(v*v for v in CS)
claimed=4*(1+b*b*(D*D+1))*x*x+2*z*z+2*b*b*(D*z-y)**2
check("exact_commutator_norm",s.expand(actual-claimed)==0)
frame=s.Matrix(list(CB)+list(CS)).jacobian(s.Matrix([x,y,z]))
k=1+(D**2+1)*b**2
ell=2*b**2/k
yz=s.Matrix([[2*b*b,-2*D*b*b],[-2*D*b*b,2+2*D*D*b*b]])
lower=yz-ell*s.eye(2)
check("coercivity_first_principal_minor",s.cancel(lower[0,0]-2*(D**2+1)*b**4/k)==0)
check("coercivity_determinant",s.cancel(lower.det()-4*b**4/k**2)==0)
check("coercivity_x_positive_polynomial",s.expand(k*k-b*b-((D*D+1)**2*b**4+(2*D*D+1)*b*b+1))==0)

def rank_mod(M,p):
    rows=[[int(x)%p for x in M.row(i)] for i in range(M.rows)]
    rank=0
    for j in range(M.cols):
        pivot=next((i for i in range(rank,M.rows) if rows[i][j]),None)
        if pivot is None: continue
        rows[rank],rows[pivot]=rows[pivot],rows[rank]
        inv=pow(rows[rank][j],-1,p)
        rows[rank]=[(v*inv)%p for v in rows[rank]]
        for i in range(M.rows):
            if i!=rank:
                c=rows[i][j]
                rows[i]=[(v-c*w)%p for v,w in zip(rows[i],rows[rank])]
        rank+=1
    return rank

numerical_frame=frame.subs({b:55,D:2})
check("pell_centralizer_rank_mod_11",rank_mod(numerical_frame,11)==2)
check("pell_centralizer_rank_mod_23",rank_mod(numerical_frame,23)==3)
minors=[int(numerical_frame[list(J),:].det()) for J in itertools.combinations(range(frame.rows),3)]
gcd_minor=math.gcd(253,*minors)
check("determinantal_ideal_exposes_11",gcd_minor==11)

# Recompute endpoint inertia from independently calculated leading determinants,
# rather than the author's LDL recurrence.
E=s.Rational(97,5)
H=s.diag(*[j*(j+2)+20 for j in range(7)])
for j in range(6): H[j,j+1]=H[j+1,j]=-10
endpoint=[]
for sigma in [s.Rational(0),s.Rational(250,209),s.Rational(250,109)]:
    M=H-E*s.eye(7)
    M[6,6]-=sigma
    determinants=[s.Rational(1)]+[M[:j,:j].det() for j in range(1,8)]
    pivots=[determinants[j+1]/determinants[j] for j in range(7)]
    check(f"infinite_tail_endpoint_{sigma}",sum(int(bool(v<0)) for v in pivots)==1 and all(v!=0 for v in pivots))
    endpoint.append({"sigma":str(sigma),"determinants":[str(t) for t in determinants],"pivots":[str(t) for t in pivots]})

v=s.Matrix([100,118,76,32,9,2,0])
energy=(v.T*H*v)[0]/(v.T*v)[0]
check("trial_energy_recomputed_matrix",energy==s.Rational(251484,30809))
check("strict_gap_rational_difference",E-energy==s.Rational(1731053,154045))
check("kinetic_tail_upper",s.Rational(100)/(63-E)==s.Rational(250,109))
check("kinetic_tail_lower",s.Rational(100)/(63+40-E)==s.Rational(250,209))

ee,dd,bb,aa=s.symbols("E d b a",real=True)
F=aa-ee-bb**2/(dd-ee)
check("derivative_metric_sign",s.simplify(-s.diff(F,ee)-(1+bb**2/(dd-ee)**2))==0)

receipt={"checks":len(passed),"passed":passed,"scope":"Independent exact algebra and endpoint calculations; the infinite-tail argument is reviewed in common_independent_review.md.",
         "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
         "determinantal_frame_gcd":gcd_minor,"endpoint_recomputations":endpoint,
         "strict_gap_lower":str(E-energy)}
(HERE/"common_independent_review_checks.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps({"checks":len(passed),"passed":True}))
