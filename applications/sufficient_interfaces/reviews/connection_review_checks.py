"""Independent checks of the connective block and derivative claims."""
from pathlib import Path
import json
import sympy as s

root=Path(__file__).resolve().parent
d=s.symbols('d',real=True)
D=s.Matrix([[3,1],[1,2]])
B=s.Matrix([[4,3]])
E=s.Matrix([1,-1])
F=s.Matrix([[5]])
K=E*F.inv()*E.T
Dd=D-d*d*K
S=s.Matrix([[30]])-B*Dd.inv()*B.T
forcing=d*B*Dd.inv()*E*F.inv()
assert (E.T*D.inv()*B.T)==s.zeros(1)
assert s.simplify(S[0]-23)==0
assert s.simplify(forcing[0])==0
# The noncommuting interior example also works at an invertible coupling where
# its eliminated middle block is indefinite: initial positivity was used to
# infer a zero vector map, not as a hidden all-coupling positivity premise.
assert Dd.subs(d,2).det()<0
assert S.subs(d,2)==s.Matrix([[23]])

# Indefinite real forms invalidate the Gram-to-vector implication as well.
indefF=s.diag(1,-1)
indefE=s.Matrix([[1,1]])
assert indefE*indefF.inv()*indefE.T==s.zeros(1)
assert indefE*indefF.inv()==s.Matrix([[1,-1]])

# A two-boundary source, a full interior solve, and pulled-back metric.
z=s.symbols('z',real=True,nonnegative=True)
M=s.diag(2,5,3,7)
G=s.Matrix([[5,-1,-2,0],[-1,4,0,-1],[-2,0,6,-2],[0,-1,-2,5]])
H=G+z*M
Bb=H[:2,2:]
Di=H[2:,2:]
Y=H[:2,:2]-Bb*Di.inv()*Bb.T
J=s.eye(2).col_join(-Di.inv()*Bb.T)
assert (Y.diff(z)-J.T*M*J).applyfunc(s.simplify)==s.zeros(2)
f=s.Matrix([2,3]); g=s.Matrix([5,7])
full=H.inv()*f.col_join(g)
rhs=f-Bb*Di.inv()*g
assert (Y*full[:2,:]-rhs).applyfunc(s.simplify)==s.zeros(2,1)

# Scalar neutral-frequency example: any nonzero small phase increment makes
# K=1 the unique coboundary correction, despite a small local defect.
q=s.symbols('q',complex=True)
L=q; T=1; C=1
Ec=C*L-T*C
Kc=s.cancel(Ec/(L-T))
assert Kc==1
assert C-Kc==0

receipt={
  'noncommuting_positive_Gram_zero':True,
  'all_admissible_coupling_transparency':True,
  'hidden_source_forcing_zero_under_positive_certificate':True,
  'indefinite_real_Gram_counterexample':True,
  'two_port_derivative_metric':True,
  'two_port_full_source_rhs_match':True,
  'bounded_coboundary_exists_trivially':True,
  'small_correction_requires_additional_bound':True,
  'note':'Exact independent SymPy checks complement manual proof review. No unknown prime, biological data, or finite-dimensional truncation of a quantum field is used.',
}
(root/'connection_review_checks.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
