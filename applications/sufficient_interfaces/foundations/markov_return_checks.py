"""Exact source checks for Markov return/escape elimination."""
from fractions import Fraction as F
from pathlib import Path
import json
import sympy as s


def run():
    A=s.Matrix([[s.Rational(1,6)]])
    B=s.Matrix([[s.Rational(1,3),s.Rational(1,6)]])
    C=s.Matrix([s.Rational(1,2),0])
    D=s.diag(s.Rational(1,4),1)
    a=s.Matrix([s.Rational(1,3)])
    d=s.Matrix([s.Rational(1,4),0])
    one=s.ones(2,1)
    assert A*s.ones(1,1)+B*one+a==s.ones(1,1)
    assert C+D*one+d==one
    assert (s.eye(2)-D).det()==0
    # Inverses are taken only at 0<=z<1. The requested sandwiches have
    # removable singularities at z=1, while the whole inverse does not.
    z=s.symbols('z')
    R=s.simplify((z*A+z**2*B*(s.eye(2)-z*D).inv()*C)[0])
    r=s.simplify((z*a+z**2*B*(s.eye(2)-z*D).inv()*d)[0])
    R1=s.limit(R,z,1,dir='-')
    r1=s.limit(r,z,1,dir='-')
    e=(B*s.Matrix([0,1]))[0]
    assert R1==s.Rational(7,18)
    assert r1==s.Rational(4,9)
    assert e==s.Rational(1,6)
    assert R1+r1+e==1
    assert r1/(1-R1)==s.Rational(8,11)
    # Check the unreduced least absorption solution explicitly.
    u=s.Matrix([s.Rational(8,11),s.Rational(9,11),0])
    P=A.row_join(B).col_join(C.row_join(D))
    target=a.col_join(d)
    assert P*u+target==u
    # Minimality: the trap coordinate is zero; the remaining transient
    # subsystem has invertible I-P and the displayed nonnegative solution.
    assert (s.eye(2)-P[:2,:2]).det()!=0
    # Finite gambler's-ruin recurrence and boundary identities.
    recurrence_checks=0
    for p in (F(1,3),F(1,2),F(2,3)):
        q=1-p
        for L in range(2,15):
            if p==q:
                h=[F(L-i,L) for i in range(L+1)]
            else:
                t=q/p
                h=[(t**i-t**L)/(1-t**L) for i in range(L+1)]
            assert h[0]==1 and h[L]==0
            for i in range(1,L):
                assert h[i]==p*h[i+1]+q*h[i-1]
                recurrence_checks+=1
    result={
        'singular_residual_example':{'R':str(R1),'target_before_return':str(r1),
                                     'escape_before_return':str(e),'absorption':str(u[0])},
        'half_line_absorption':{'symmetric':'1','p_2_over_3':'2/3'},
        'finite_gamblers_ruin_recurrence_checks':recurrence_checks,
        'scope':'Exact finite identities; infinite limits and minimality proved in markov_returns.md.'
    }
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))


if __name__=='__main__':
    run()
