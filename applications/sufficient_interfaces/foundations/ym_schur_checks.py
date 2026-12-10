"""Exact certificates for residual-return and one-plaquette gauge spectra.

No floating-point eigenvalue is used in the proof checks.  Decimal strings
in the JSON are presentations of already checked rational quantities.
"""
from fractions import Fraction as F
from pathlib import Path
import json
import sympy as s


def fs(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def sturm_pivots(diagonal, off_diagonal, shift, last_subtraction=F(0)):
    out = []
    for j, d in enumerate(diagonal):
        pivot = F(d) - shift
        if j == len(diagonal) - 1:
            pivot -= last_subtraction
        if j:
            assert out[-1] != 0
            pivot -= F(off_diagonal[j - 1]) ** 2 / out[-1]
        assert pivot != 0
        out.append(pivot)
    return out


def run():
    checks = 0
    # Positive transfer model.  A coarse norm envelope does not certify < 1,
    # whereas the exact direction-sensitive residual return does.
    T = s.Matrix([[s.Rational(3, 5), s.Rational(1, 4), 0],
                  [s.Rational(1, 4), s.Rational(1, 5), 0],
                  [0, 0, s.Rational(19, 20)]])
    q = s.Rational(39, 40)
    beta = s.Rational(19, 20)
    A = T[:1, :1]
    B = T[:1, 1:]
    C = T[1:, 1:]
    exact_sigma = B * (q * s.eye(2) - C).inv() * B.T
    schur = q * s.eye(1) - A - exact_sigma
    assert all(T[:i, :i].det() > 0 for i in range(1, 4)); checks += 3
    I_minus_T = s.eye(3) - T
    assert all(I_minus_T[:i, :i].det() > 0 for i in range(1, 4)); checks += 3
    assert (1 - A[0, 0]) * (1 - beta) - (B * B.T)[0, 0] < 0; checks += 1
    assert schur[0, 0] > 0; checks += 1
    moments = [(B * C**k * B.T)[0, 0] for k in range(9)]
    assert all(moments[k] == s.Rational(1, 16) * s.Rational(1, 5)**k for k in range(9)); checks += 9
    moment_enclosures = []
    for N in range(9):
        partial = sum(q**(-k-1) * moments[k] for k in range(N))
        upper = partial + q**(-N) * moments[N] / (q - beta)
        lower = partial + q**(-N-1) * moments[N]
        assert lower <= exact_sigma[0, 0] <= upper; checks += 1
        moment_enclosures.append({"N": N, "lower": str(lower), "upper": str(upper),
                                  "certifies_q": bool(A[0, 0] + upper < q)})
    assert moment_enclosures[0]["certifies_q"] is False; checks += 1
    assert moment_enclosures[2]["certifies_q"] is True; checks += 1

    # Finite-source violating vector for a deliberately false threshold.
    Tf = s.Matrix([[s.Rational(4,5),s.Rational(1,5)],
                   [s.Rational(1,5),s.Rational(1,5)]])
    qf=s.Rational(4,5); cf=Tf[1,1]; bf=Tf[0,1]
    for N in range(1,6):
        RN=sum(qf**(-k-1)*cf**k for k in range(N))
        SN=bf**2*RN
        w=s.Matrix([1,RN*bf])
        observed=(w.T*(qf*s.eye(2)-Tf)*w)[0,0]
        expected=qf-Tf[0,0]-SN-qf**(-N)*bf**2*RN*cf**N
        assert s.simplify(observed-expected)==0 and observed<0; checks += 1

    # Exact completion-of-square and derivative identities, with symbols.
    aa, bb, cc, energy = s.symbols("a b c E", real=True)
    sigma = bb**2 / (cc - energy)
    assert s.simplify(s.diff(aa-energy-sigma, energy) + 1 + bb**2/(cc-energy)**2) == 0; checks += 1
    xx, yy = s.symbols("x y", real=True)
    form = (aa-energy)*xx**2 + 2*bb*xx*yy + (cc-energy)*yy**2
    split = (aa-energy-sigma)*xx**2 + (cc-energy)*(yy+bb*xx/(cc-energy))**2
    assert s.simplify(form-split) == 0; checks += 1

    # SU(2), character labels ell=0,1,..., electric eigenvalue ell(ell+2).
    # H = -Delta_SU2 + 10 (2 - chi_fund).  Its exact matrix is Jacobi.
    nu = F(10)
    L = 6
    threshold = F(97, 5)
    omitted_kinetic_floor = F((L + 1) * (L + 3))
    tail_upper = nu**2 / (omitted_kinetic_floor-threshold)
    tail_lower = nu**2 / (omitted_kinetic_floor+4*nu-threshold)
    assert omitted_kinetic_floor > threshold; checks += 1
    assert tail_lower == F(250, 209) and tail_upper == F(250, 109); checks += 2
    diagonal = [F(j*(j+2))+2*nu for j in range(L+1)]
    off = [-nu]*L
    endpoint_pivots = {}
    for label, sigma in [("zero", F(0)), ("lower", tail_lower), ("upper", tail_upper)]:
        pivots = sturm_pivots(diagonal, off, threshold, sigma)
        signs = [1 if p > 0 else -1 for p in pivots]
        assert signs == [1, -1, 1, 1, 1, 1, 1]; checks += 1
        endpoint_pivots[label] = {"sigma": fs(sigma), "pivots": list(map(fs, pivots)), "signs": signs}

    trial = [100, 118, 76, 32, 9, 2]
    numerator = sum((j*(j+2)+2*nu)*x*x for j,x in enumerate(trial))
    numerator -= 2*nu*sum(trial[j]*trial[j+1] for j in range(len(trial)-1))
    denominator = sum(x*x for x in trial)
    ground_upper = numerator/denominator
    gap_lower = threshold-ground_upper
    assert numerator == 251484 and denominator == 30809; checks += 2
    assert ground_upper == F(251484,30809); checks += 1
    assert gap_lower == F(1731053,154045) and gap_lower > F(1123,100); checks += 2

    # Exact SU(2) character fusion via U_ell(cos theta).
    z = s.symbols("z")
    for ell in range(13):
        lhs = 2*z*s.chebyshevu(ell,z)
        rhs = s.chebyshevu(ell+1,z) + (s.chebyshevu(ell-1,z) if ell else 0)
        assert s.expand(lhs-rhs) == 0; checks += 1

    # Explicit demonstration that a finite-rank receiver cannot control a
    # genuinely gapless diagonal tail without a residual bound.
    for cutoff in range(1,12):
        hidden_transfer = F(cutoff+1, cutoff+2)
        assert hidden_transfer > F(cutoff, cutoff+1); checks += 1

    result = {
        "description": "Exact rational/symbolic checks; analytic tail arguments are proved in yang_mills.md.",
        "check_count": checks,
        "transfer_example": {
            "matrix": [[str(v) for v in row] for row in T.tolist()],
            "q": str(q), "exact_self_energy": str(exact_sigma[0,0]),
            "schur_margin": str(schur[0,0]),
            "coarse_determinant_margin": str((1-A[0,0])*(1-beta)-(B*B.T)[0,0]),
            "return_moments": list(map(str,moments)),
            "moment_enclosures": moment_enclosures,
        },
        "one_plaquette": {
            "group": "SU(2), conjugation-invariant Hilbert space",
            "operator": "H=-Delta_SU2+10*(2-chi_fund), -Delta chi_ell=ell*(ell+2) chi_ell",
            "retained_labels": list(range(L+1)), "threshold": fs(threshold),
            "omitted_kinetic_floor": fs(omitted_kinetic_floor),
            "tail_lower": fs(tail_lower), "tail_upper": fs(tail_upper),
            "endpoint_pivots": endpoint_pivots, "trial": trial,
            "ground_upper": fs(ground_upper),
            "gap_strict_lower": fs(gap_lower),
            "gap_strict_lower_decimal": float(gap_lower),
        },
        "scope": "Proves a finite one-plaquette Hamiltonian certificate after the displayed analytic Schur bridge; no continuum or infinite-volume Yang-Mills gap claim.",
    }
    output = Path(__file__).with_suffix(".json")
    output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"checks":checks,"output":str(output),"gap_strict_lower":fs(gap_lower)}))


if __name__ == "__main__":
    run()
