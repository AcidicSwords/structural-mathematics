"""Independent exact checks for certified_recurrence.py and the written theory."""
from fractions import Fraction as Q
import json
from pathlib import Path
import random
import sympy as sp

from certified_recurrence import (
    LinearSource, Proposal, AcceptedRecurrence, propose_from_prefix,
    certify_source, minimal_recurrence_from_dimension_bound, recurrence_term_mod,
)

ROOT = Path(__file__).resolve().parent / 'evidence'
ROOT.mkdir(exist_ok=True)
x = sp.Symbol('x')


def poly_of(proposal):
    return sp.Poly(sum(sp.Rational(c.numerator,c.denominator)*x**i for i,c in enumerate(proposal.polynomial)), x)


def encoded(value):
    if isinstance(value,Q): return str(value)
    if isinstance(value,dict): return {k: encoded(v) for k,v in value.items()}
    if isinstance(value,(list,tuple)): return [encoded(v) for v in value]
    return value


def companion(poly):
    cc = list(reversed(poly.all_coeffs()))
    n = poly.degree()
    a = [[0]*n for _ in range(n)]
    for j in range(n-1): a[j+1][j] = 1
    for i in range(n): a[i][n-1] = -cc[i]
    return a


def independent_matrix_mod(coeff, initial, k, mod):
    # Column-window realization, independent of polynomial-remainder code.
    r=len(coeff)
    A=sp.zeros(r)
    for i in range(r-1): A[i,i+1]=1
    for j in range(r): A[r-1,j]=coeff[j]
    B=sp.eye(r)
    while k:
        if k&1: B=(B*A).applyfunc(lambda z: int(z)%mod)
        A=(A*A).applyfunc(lambda z: int(z)%mod)
        k//=2
    return int((B*sp.Matrix(initial))[0])%mod


def run():
    pell = LinearSource.from_data([[0,1],[1,2]], [1,2], [1,0])
    h=pell.observations(12)
    proposal=propose_from_prefix(h[:6])
    assert proposal.coefficients == (1,2)
    accepted=certify_source(pell,proposal)
    assert isinstance(accepted,AcceptedRecurrence)
    H=sp.Matrix([[h[0],h[1]],[h[1],h[2]]])
    H1=sp.Matrix([[h[1],h[2]],[h[2],h[3]]])
    assert H.inv()*H1 == sp.Matrix([[0,1],[1,2]])

    # The same six observations have a finite-dimensional later alternative.
    L=6
    A=sp.diag(sp.Matrix([[0,1],[1,2]]),sp.zeros(L+1))
    for j in range(L): A[2+j+1,2+j]=1
    v=[1,0]+[1]+[0]*L
    q=[1,2]+[0]*L+[1]
    delayed=LinearSource.from_data(A.tolist(),q,v)
    dh=delayed.observations(12)
    assert h[:L] == dh[:L] and dh[L] == h[L]+1
    assert sp.Matrix([[dh[i+j] for j in range(3)] for i in range(3)]).rank()==2
    rejected=certify_source(delayed,proposal)
    assert rejected['status']=='counterexample' and rejected['time']==6

    # The source has a literal nonzero filtered vector, but the receiver hides
    # it forever. Scalar certificates do not demand full state annihilation.
    dark=LinearSource.from_data(sp.diag(2,3,7,11).tolist(),[1,1,0,0],[1,1,1,1])
    dark_proposal=Proposal((-6,5),4)
    dark_certificate=certify_source(dark,dark_proposal)
    assert isinstance(dark_certificate,AcceptedRecurrence)
    assert any(dark_certificate.certificate['source_polynomial_vector'])
    assert dark_certificate.certificate['source_polynomial_vector']==(0,0,20,72)

    # Residual isolates the one missing mode, with a literal source certificate.
    source=LinearSource.from_data(sp.diag(2,3,5).tolist(),[1,1,1],[1,1,1])
    f=Proposal((-6,5),4) # (x-2)(x-3)
    residual_v=source.polynomial_vector(f.polynomial)
    assert residual_v==(0,0,6)
    residual_source=LinearSource.from_data(source.A,source.q,residual_v)
    eh=residual_source.observations(8)
    assert eh==tuple(Q(6*5**k) for k in range(8))
    # Source-derived rank-one closure, checked on the actual vector.
    assert sp.Matrix(source.A)*sp.Matrix(residual_v)==5*sp.Matrix(residual_v)
    new_factor=Proposal((5,),2)
    assert isinstance(certify_source(residual_source,new_factor),AcceptedRecurrence)
    product=poly_of(f)*poly_of(new_factor)
    completed=Proposal((30,-31,10),6)
    assert product==poly_of(completed)
    assert isinstance(certify_source(source,completed),AcceptedRecurrence)

    # Repeated poles retain multiplicity under gcd cancellation.
    mu=sp.Poly((x-2)**3*(x-3)**2,x)
    src=LinearSource.from_data(companion(mu),[0,0,0,0,1],[1,0,0,0,0])
    filter_poly=sp.Poly((x-2)**2*(x-7),x)
    fp=tuple(Q(c) for c in reversed(filter_poly.all_coeffs()))
    res=LinearSource.from_data(src.A,src.q,src.polynomial_vector(fp))
    actual=minimal_recurrence_from_dimension_bound(res.observations(10),5)
    expected=mu.exquo(sp.gcd(mu,filter_poly)).monic()
    assert poly_of(actual).as_expr()==expected.as_expr()==sp.expand((x-2)*(x-3)**2)

    # Independent exact random verification of the observable gcd law.
    rng=random.Random(20261209)
    gcd_checks=0
    for d in range(1,6):
        for _ in range(20):
            source=LinearSource.from_data(
                [[rng.randrange(-2,3) for _ in range(d)] for _ in range(d)],
                [rng.randrange(-2,3) for _ in range(d)],
                [rng.randrange(-2,3) for _ in range(d)],
            )
            minimal=minimal_recurrence_from_dimension_bound(source.observations(2*d),d)
            ftuple=tuple(Q(rng.randrange(-3,4)) for _ in range(rng.randrange(0,5)))+(Q(1),)
            fpoly=sp.Poly(sum(sp.Rational(c)*x**i for i,c in enumerate(ftuple)),x)
            residual=LinearSource.from_data(source.A,source.q,source.polynomial_vector(ftuple))
            residual_minimal=minimal_recurrence_from_dimension_bound(residual.observations(2*d),d)
            m=poly_of(minimal)
            expected=m.exquo(sp.gcd(m,fpoly)).monic()
            assert poly_of(residual_minimal).as_expr()==expected.as_expr()
            assert isinstance(certify_source(source,minimal),AcceptedRecurrence)
            assert isinstance(certify_source(residual,residual_minimal),AcceptedRecurrence)
            gcd_checks+=1

    modular_checks=0
    for modulus in [8,25,77,121,253,1009,1_000_000_007]:
        for k in [0,1,2,3,5,20,61,1000,10**18]:
            ans=accepted.term_mod(k,modulus)
            assert ans['value']==independent_matrix_mod([1,2],[1,2],k,modulus)
            modular_checks+=1
    huge=accepted.term_mod(10**18,1_000_000_007)
    assert huge['squarings']==59 and huge['index_bits']==60
    lower_bounds=[2**k<=h[k] for k in range(len(h))]
    assert all(lower_bounds)

    # Geometrically certified C4/C2 inclusion removes an inherited even-time
    # Frobenius factor. No finite-field point-count oracle is assumed here:
    # these are the previously acquired polynomial and checked first values.
    even_traces=[6,-2,-10,-146]
    even_coeff=[-27,-3,-1]  # (x+3)(x*x-2*x+9)
    assert even_traces[3]==sum(a*b for a,b in zip(even_coeff,even_traces[:3]))
    residual_even=[even_traces[k+1]+3*even_traces[k] for k in range(3)]
    assert residual_even==[16,-16,-176]
    assert residual_even[2]==2*residual_even[1]-9*residual_even[0]
    modulus=1_000_000_007
    index=10**18
    curve_trace=recurrence_term_mod(even_coeff,even_traces[:3],index,modulus)
    # Independent multiplication in (Z/modulus)[sqrt(-2)].
    def pair_mul(a,b):
        return ((a[0]*b[0]-2*a[1]*b[1])%modulus,
                (a[0]*b[1]+a[1]*b[0])%modulus)
    out,base,k=(1,0),(1,2),index
    while k:
        if k&1: out=pair_mul(out,base)
        base=pair_mul(base,base); k//=2
    direct_trace=(2*pow(-3,index,modulus)+4*out[0])%modulus
    assert curve_trace['value']==direct_trace
    curve_count=(pow(3,2*index,modulus)+1-curve_trace['value'])%modulus
    f_poly=sp.Poly(x*x+3,x)
    g_poly=sp.Poly(x**4-2*x*x+9,x)
    char_poly=f_poly*g_poly
    assert g_poly-sp.Poly(x*x-5,x)*f_poly==sp.Poly(24,x)
    e_old=g_poly/24
    e_new=-(sp.Poly(x*x-5,x)*f_poly)/24
    assert sp.expand(e_old+e_new-1)==0
    assert sp.rem(sp.Poly(e_old*e_old-e_old,x),char_poly)==0
    assert sp.rem(sp.Poly(e_new*e_new-e_new,x),char_poly)==0
    assert sp.rem(sp.Poly(e_old*e_new,x),char_poly)==0

    result={
        'scope':'Exact source-conditioned arithmetic; no rank certification from finite prefix alone.',
        'pell': {'prefix':h[:6], 'hankel':H.tolist(), 'operator':(H.inv()*H1).tolist(),
                 'proposal_order':2, 'certificate':accepted.certificate},
        'delayed_counterexample':{'source_dimension':delayed.dimension,'prefix_length':6,
                                  'first_difference':6,'witness':rejected},
        'receiver_only_certificate':dark_certificate.certificate,
        'residual_isolation':{'full_annihilator':str(product.as_expr()),
                              'candidate_filter':str(poly_of(f).as_expr()),
                              'residual_initial':eh[:4], 'source_vector':residual_v,
                              'residual_annihilator':'x - 5'},
        'multiplicity_example':{'mu':str(mu.as_expr()),'filter':str(filter_poly.as_expr()),
                               'residual_annihilator':'x**3 - 8*x**2 + 21*x - 18'},
        'random_exact_gcd_checks':gcd_checks,
        'independent_modular_evaluations':modular_checks,
        'huge_index_modular_consequence': {'index':10**18,'modulus':1_000_000_007,**huge},
        'expanded_integer_output_lower_bound_bits':10**18+1,
        'C4_even_frobenius':{
            'certified_even_annihilator':'(x + 3)*(x**2 - 2*x + 9)',
            'elliptic_filter':'x + 3',
            'residual_annihilator':'x**2 - 2*x + 9',
            'even_traces':even_traces,
            'filtered_even_traces':residual_even,
            'index':index,'modulus':modulus,
            'trace_mod':curve_trace['value'],
            'point_count_over_F3_power_2index_mod':curve_count,
            'independent_quadratic_algebra_check':True,
            'spectral_projector_denominator':24,
            'generic_2adic_spectral_precision_overhead':3,
            'geometric_degree_2_projector_precision_overhead':1,
            'precision_scope':'Formula budgets; actual optimal lattice precision may be lower.',
        },
    }
    # Convert SymPy integers/rationals without relying on inexact JSON floats.
    result=encoded(result)
    def fallback(v): return str(v)
    (ROOT/'acquisition_checks.json').write_text(json.dumps(result,indent=2,default=fallback)+'\n')
    print(json.dumps({'gcd_checks':gcd_checks,'modular_checks':modular_checks,'huge':huge},indent=2))


if __name__=='__main__': run()
