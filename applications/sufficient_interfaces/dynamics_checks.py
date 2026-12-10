#!/usr/bin/env python3
"""Exact identities for dynamic sufficient interfaces; no biological data fit."""
from __future__ import annotations

import json
from pathlib import Path
import sympy as s

HERE = Path(__file__).resolve().parent / 'evidence'
HERE.mkdir(exist_ok=True)
checks = []


def zero(name, value):
    if isinstance(value, s.MatrixBase):
        ok = all(s.simplify(x) == 0 for x in value)
    else:
        ok = s.simplify(value) == 0
    assert ok, (name, value)
    checks.append(name)


Cs, C, gs, g, a = s.symbols('Cs C gs g a', positive=True)
z, delta = s.symbols('z delta')
d = g + a
M = s.diag(Cs, C, C)
G = s.Matrix([[gs+2*a, -a, -a], [-a, d, 0], [-a, 0, d]])
A = -M.inv()*G
P = s.Matrix([[1,0,0], [0,s.Rational(1,2),s.Rational(1,2)]])
Abar = s.Matrix([[-(gs+2*a)/Cs, 2*a/Cs], [a/C, -d/C]])
zero('symmetric_soma_sum_intertwining', P*A - Abar*P)
n = s.Matrix([0,1,-1])
zero('symmetric_kernel_invariance', A*n + d/C*n)
zero('symmetric_reduced_energy_metric', s.diag(Cs,2*C)*Abar -
     s.Matrix([[-(gs+2*a),2*a],[2*a,-2*d]]))

Gdelta = G+s.diag(0,delta,-delta)
Adelta = -M.inv()*Gdelta
R = s.Matrix([[1,0,0],[0,s.Rational(1,2),s.Rational(1,2)],
              [0,s.Rational(1,2),-s.Rational(1,2)]])
At = s.Matrix([[-(gs+2*a)/Cs,2*a/Cs,0],
               [a/C,-d/C,-delta/C],[0,-delta/C,-d/C]])
zero('source_transformed_asymmetric_generator', R*Adelta*R.inv()-At)
W = s.Matrix([[1,0,0]])
O = s.Matrix.vstack(W, W*At, W*At**2)
zero('literal_observability_determinant', O.det()+4*a*a*delta/(Cs*Cs*C))
zero('antisymmetric_delayed_second_derivative', (W*At**2)[2]+2*a*delta/(Cs*C))
zero('symmetric_closure_defect', P*Adelta-Abar*P -
     s.Matrix([[0,0,0],[0,-delta/(2*C),delta/(2*C)]]))

Y = z*M+G
D = Y[1:,1:]
B = Y[:1,1:]
J = s.Matrix.vstack(s.eye(1),-D.inv()*B.T)
Yeff = Y[:1,:1]-B*D.inv()*B.T
expected = Cs*z+gs+2*a-2*a*a/(d+C*z)
zero('full_source_schur_admittance', Yeff[0]-expected)
zero('Schur_derivative_physical_capacitance', s.diff(Yeff,z)-J.T*M*J)
zero('full_inverse_soma_response', Y.inv()[0,0]-1/Yeff[0])
zero('DC_effective_conductance', Yeff[0].subs(z,0)-gs-2*a*g/d)
zero('first_derivative_effective_capacitance', s.diff(Yeff[0],z).subs(z,0)-Cs-2*a*a*C/d**2)
zero('second_order_low_frequency_remainder', Yeff[0]-Yeff[0].subs(z,0)-
     z*s.diff(Yeff[0],z).subs(z,0)+2*a*a*C*C*z*z/(d*d*(d+C*z)))

Ydelta = z*M+Gdelta
Ydeff = (Ydelta[:1,:1]-Ydelta[:1,1:]*Ydelta[1:,1:].inv()*Ydelta[1:,:1])[0]
ds = d+C*z
zero('same_symmetric_ports_quadratic_defect', Ydeff-expected+
     2*a*a*delta**2/(ds*(ds**2-delta**2)))
ip, im = s.symbols('ip im')
Ifull = s.Matrix([ip+im,ip-im])
Ieff = (s.Matrix([[a,a]])*Ydelta[1:,1:].inv()*Ifull)[0]
zero('asymmetric_input_ports', Ieff-2*a*(ds*ip-delta*im)/(ds**2-delta**2))

# Every odd marked layer vanishes when both endpoint ports are symmetric.
A0 = At.subs(delta,0)
E = At.diff(delta)
sym_cols = s.Matrix([[1,0],[0,1],[0,0]])
for k in range(1,7,2):
    for context in range(4):
        zero(f'odd_marked_layer_{k}_context_{context}',
             W*A0**context*E**k*A0**(3-context)*sym_cols)
# First generic surviving route requires two marked moves and one readout step.
zero('second_marked_layer_is_detected', (W*A0*E*E*sym_cols)[1]-2*a/(Cs*C*C))

# Independent numerical-rational all-input full-source versus reduced solve.
fixtures = []
for idx,(cs,cc,gss,gg,aa,dd,zz) in enumerate([
    (1,1,1,1,1,0,1),(2,3,1,2,2,s.Rational(1,2),2),
    (3,2,2,3,1,s.Rational(2,3),s.Rational(1,5)),
    (1,4,3,2,3,s.Rational(-1,2),s.Rational(3,7)),
]):
    sub={Cs:cs,C:cc,gs:gss,g:gg,a:aa,delta:dd,z:zz}
    exactY=Ydelta.subs(sub)
    full_rhs=s.Matrix([3,5,7])
    full=exactY.inv()*full_rhs
    interior=exactY[1:,1:]
    bb=exactY[:1,1:]
    schur=exactY[0,0]-(bb*interior.inv()*bb.T)[0]
    rhs=full_rhs[0]-(bb*interior.inv()*full_rhs[1:,0])[0]
    zero(f'full_rational_port_solve_{idx}',full[0]-rhs/schur)
    fixtures.append({'parameters':[str(x) for x in (cs,cc,gss,gg,aa,dd,zz)],
                     'soma_response':str(full[0])})

# A source edit exposes a formerly hidden state: simple numerical-rational witness.
sub0={Cs:1,C:1,gs:1,g:1,a:1,delta:s.Rational(1,2)}
on = O.subs(sub0)
assert on.rank()==3
checks.append('edited_source_rank_three')
assert O.subs({**sub0,delta:0}).rank()==2
checks.append('unedited_source_rank_two')
zero('edited_source_second_derivative_minus_one', (W*At.subs(sub0)**2)[2]+1)

# Full allowed-port feedback preserves an acquired quotient.
u1,u2,k1,k2 = s.symbols('u1 u2 k1 k2')
U = s.Matrix([u1,u2,u2])
V = s.Matrix([[k1,k2,k2]])
Ubar=P*U
Vbar=s.Matrix([[k1,2*k2]])
zero('ports_factor_through_quotient',V-Vbar*P)
zero('feedback_gluing_intertwines',P*(A+U*V)-(Abar+Ubar*Vbar)*P)

# An independent passive chain gives a nontrivial two-port derivative metric.
Mp=s.diag(2,3,5,7)
Gp=s.Matrix([[3,-1,0,-1],[-1,4,-2,0],[0,-2,5,-1],[-1,0,-1,4]])
# Boundary indices 0,1; interior indices 2,3.
Yp=Gp+z*Mp
Dp=Yp[2:,2:]
Bp=Yp[:2,2:]
Jp=s.Matrix.vstack(s.eye(2),-Dp.inv()*Bp.T)
Fp=Yp[:2,:2]-Bp*Dp.inv()*Bp.T
zero('two_port_derivative_metric',Fp.diff(z)-Jp.T*Mp*Jp)
zero('two_port_inverse_identity',Yp.inv()[:2,:2]-Fp.inv())

# Rotational preparatory buffer: current silence differs from all-future silence.
t,lam,omega = s.symbols('t lam omega',positive=True)
c = s.symbols('c')
Ar = s.Matrix([[0,omega,0],[-omega,0,0],[0,0,-lam]])
Wr = s.Matrix([[1,0,0]])
E13 = s.zeros(3); E13[0,2] = 1
zero('rotational_future_observer',Wr*Ar-s.Matrix([[0,omega,0]]))
zero('rotational_observer_closure',Wr*Ar**2+omega**2*Wr)
zero('rotational_hidden_kernel',Ar*s.Matrix([0,0,1])+lam*s.Matrix([0,0,1]))
zero('new_action_exposes_hidden_coordinate',Wr*E13-s.Matrix([[0,0,1]]))
zero('expanded_grammar_observer_determinant',s.Matrix.vstack(Wr,Wr*Ar,Wr*E13).det()-omega)
trajectory=s.Matrix([s.sin(omega*t),s.cos(omega*t),c*s.exp(-lam*t)])
zero('preparatory_source_trajectory',trajectory.diff(t)-Ar*trajectory)
zero('preparatory_initial_state',trajectory.subs(t,0)-s.Matrix([0,1,c]))

# Stable transverse mode with a neutral phase: exact additive-forcing example.
t,lam,eps,omega = s.symbols('t lam eps omega',positive=True)
rad = eps/lam*(1-s.exp(-lam*t))
phase = omega*t-eps**2/lam*(t-(1-s.exp(-lam*t))/lam)
zero('forced_amplitude_ODE',s.diff(rad,t)+lam*rad-eps)
zero('exact_forced_asymptotic_phase_ODE',s.diff(phase,t)-omega+eps*rad)
theta = phase+rad**2/2
zero('source_additive_forcing_theta_ODE',s.diff(theta,t)-omega+lam*rad**2)
zero('exact_frequency_renormalization',phase-(omega-eps**2/lam)*t-
     eps**2/lam**2*(1-s.exp(-lam*t)))
assert s.limit(phase/t-omega,t,s.oo)==-eps**2/lam
checks.append('nonzero_secular_phase_error_rate')

# The controlled lifted state (phase, amplitude, 1) closes under both generators.
F0=s.Matrix([[0,0,omega],[0,-lam,0],[0,0,0]])
F1=s.Matrix([[0,-1,0],[0,0,1],[0,0,0]])
q=s.Matrix([[1,0,0]])
zero('phase_observer_first_forcing_reveals_amplitude',q*F1-s.Matrix([[0,-1,0]]))
zero('phase_observer_second_forcing_reveals_constant',q*F1**2-s.Matrix([[0,0,-1]]))

result={
 'check_count':len(checks),'checks':checks,'rational_source_fixtures':fixtures,
 'exact_symbols':{'observation_determinant':str(s.factor(O.det())),
                  'quadratic_symmetric_response_defect':str(s.factor(Ydeff-expected)),
                  'effective_capacitance':str(s.diff(Yeff[0],z).subs(z,0)),
                  'phase_error_rate':str(-eps**2/lam)},
 'scope':'Symbolic and rational identities for the stated models. Analytic bounds and gluing theorems are proved in dynamics.md; no empirical claim about neural circuits.'
}
(HERE/'dynamics_checks.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'status':'passed','output':str(HERE/'dynamics_checks.json')}))
