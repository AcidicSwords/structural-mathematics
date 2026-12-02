"""Independent exact review of the rational DQI transfer certificate.

Imports no producer code. The primary checks use source-coordinate identities,
literal irreducible factors, and complete path enumeration of eight shears.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def trim(values):
    values = list(values)
    while values and not values[-1]:
        values.pop()
    return values


def xor_polys(a, b):
    out = list(a) + [0] * max(0, len(b)-len(a))
    for i, value in enumerate(b):
        out[i] ^= value
    return trim(out)


def binary_reduce(value, modulus):
    for degree in range(value.bit_length()-1, modulus.bit_length()-2, -1):
        if value & (1 << degree):
            value ^= modulus << (degree-(modulus.bit_length()-1))
    return value


def binary_product(a, b):
    out = 0
    for i in range(a.bit_length()):
        if (a >> i) & 1:
            out ^= b << i
    return out


def binary_rank(values):
    pivots = {}
    for value in values:
        while value:
            low = value & -value
            if low not in pivots:
                pivots[low] = value
                break
            value ^= pivots[low]
    return len(pivots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, required=True)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        raise FileExistsError("Refusing to overwrite an existing review receipt")
    certificate_bytes = args.certificate.read_bytes()
    source_bytes = args.source.read_bytes()
    certificate_hash = hashlib.sha256(certificate_bytes).hexdigest()
    source_hash = hashlib.sha256(source_bytes).hexdigest()
    reviewer_hash = sha(__file__)
    if source_hash != "b720926e6bec665b5804a71d966e867b259893ad350baaaa68718a666a6fb3a1":
        raise ValueError("The native common-algebra source certificate is not the pinned source")
    certificate = json.loads(certificate_bytes)
    source = json.loads(source_bytes)
    assert source_hash == certificate["source_certificate_sha256"]
    modulus = int(certificate["source_field_modulus_hex"],16)
    assert modulus.bit_length()==13
    # Independent irreducibility: trial-divide every monic binary polynomial
    # of degrees1,...,6, rather than reuse the producer's Rabin test.
    trial_count = 0
    for degree in range(1,7):
        for lower in range(1 << degree):
            trial_count += 1
            assert binary_reduce(modulus,(1 << degree)|lower)
    @lru_cache(maxsize=None)
    def mul(a,b):
        return binary_reduce(binary_product(a,b),modulus)
    def power(a,n):
        value=1
        while n:
            if n&1:value=mul(value,a)
            a=mul(a,a);n>>=1
        return value
    def inv(a):
        assert a
        result=power(a,4094)
        assert mul(a,result)==1
        return result
    def pscale(p,c):
        return trim(mul(x,c) for x in p)
    def pmul(a,b):
        out=[0]*(len(a)+len(b)-1) if a and b else []
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                out[i+j] ^= mul(x,y)
        return trim(out)
    def pmod(a,b):
        a=trim(a);b=trim(b)
        while len(a)>=len(b):
            degree=len(a)-len(b)
            factor=mul(a[-1],inv(b[-1]))
            for i,x in enumerate(b):a[degree+i]^=mul(factor,x)
            a=trim(a)
        return a
    def pgcd(a,b):
        while b:a,b=b,pmod(a,b)
        return pscale(a,inv(a[-1]))
    def peval(poly,x):
        result=0
        for value in reversed(poly):result=mul(result,x)^value
        return result

    ambient=int(certificate["ambient_polynomial_hex"],16)
    assert ambient.bit_length()==313
    assert ambient==int(source["common_algebra"]["generator_minimal_polynomial"],16)
    embedding=[int(x,16) for x in certificate["field_embedding_basis_hex"]]
    assert len(embedding)==12 and embedding[0]==1 and binary_rank(embedding)==12
    def rmul(a,b):
        return binary_reduce(binary_product(a,b),ambient)
    def embed(x):
        out=0
        for i,base in enumerate(embedding):
            if (x>>i)&1:out^=base
        return out
    embedding_checks=0
    for i in range(12):
        for j in range(12):
            assert rmul(embedding[i],embedding[j])==embed(mul(1<<i,1<<j))
            embedding_checks+=1
    basis=[binary_reduce(base<<degree,ambient) for degree in range(26) for base in embedding]
    assert binary_rank(basis)==312
    def eval_ambient(poly):
        result=0
        for x in reversed(poly):result=binary_reduce(result<<1,ambient)^embed(x)
        return result
    P=[int(x,16) for x in certificate["ambient_modulus_over_field_coefficients_hex"]]
    assert len(P)==27 and P[-1]==P[0]==1
    assert eval_ambient(P)==0
    assert P==P[::-1]

    reciprocal=certificate["reciprocal_involution"]
    Q=[int(x,16) for x in reciprocal["Q_degree13_coefficients_hex"]]
    roots=[int(x,16) for x in reciprocal["Q_roots_hex"]]
    actual_roots=[x for x in range(4096) if peval(Q,x)==0]
    assert actual_roots==roots and len(set(roots))==13 and 0 not in roots
    qproduct=[1]
    pproduct=[1]
    root_test_count=0
    for s in roots:
        qproduct=pmul(qproduct,[s,1])
        quadratic=[1,s,1]
        pproduct=pmul(pproduct,quadratic)
        for x in range(4096):
            assert peval(quadratic,x)
            root_test_count+=1
    assert qproduct==Q and pproduct==P
    # T^-1 has binary polynomial representative(p(T)+1)/T.
    T_inverse=ambient>>1
    assert rmul(2,T_inverse)==1
    assert binary_reduce(1<<4096,ambient)==T_inverse
    S=2^T_inverse
    s_powers=[1]
    for _ in range(12):s_powers.append(rmul(s_powers[-1],S))
    base=[rmul(v,f) for v in s_powers for f in embedding]
    assert binary_rank(base)==156
    assert binary_rank(base+[rmul(2,v) for v in base])==312
    Q_at_S=0
    for value in reversed(Q):Q_at_S=rmul(Q_at_S,S)^embed(value)
    assert Q_at_S==0

    qs=[[int(x,16) for x in row] for row in certificate["denominator_coefficients_hex"]]
    assert len(qs)==8
    coordinate_maps=[[int(x,16) for x in row]
                     for row in certificate["native_to_alpha_beta_binary_columns_hex"]]
    native=[[int(x,16) for x in row]
            for row in source["common_algebra"]["coefficient_polynomials"]]
    coordinate_checks=0
    for i in range(8):
        q=qs[i]
        assert q==[1] if i%2==0 else len(q)==3 and q[0]==q[2]==1
        assert pgcd(q,P)==[1]
        if i%2:assert q[1] not in roots
        assert binary_rank(coordinate_maps[i])==24
        for x,value in zip(native[i],coordinate_maps[i],strict=True):
            assert value<1<<24
            alpha,beta=value&4095,value>>12
            assert rmul(x,eval_ambient(q))==embed(alpha)^rmul(2,embed(beta))
            coordinate_checks+=1
    for i in range(1,8,2):
        for j in range(i+2,8,2):assert pgcd(qs[i],qs[j])==[1]

    D=[1]
    for q in qs:D=pmul(D,q)
    assert D==[int(x,16) for x in certificate["common_denominator_coefficients_hex"]]
    assert pgcd(D,P)==[1]
    order=certificate["order_counterexample"]
    q1_inverse=int(order["q1_inverse_ring_hex"],16)
    assert rmul(eval_ambient(qs[1]),q1_inverse)==1
    assert order["alpha0_alpha1"]==[1,1] and order["beta0_beta1"]==[0,0]
    assert [int(x,16) for x in order["lower_then_upper_hex"]]==[1^q1_inverse,1]
    assert [int(x,16) for x in order["upper_then_lower_hex"]]==[1,1]
    assert [int(x,16) for x in order["difference_hex"]]==[q1_inverse,0]
    assert order["input"]==[1,0] and q1_inverse!=0

    # Independent complete path expansion, rather than the producer's
    # two matrix recurrences. A diagonal edge contributes q_i; the allowed
    # off-diagonal edge contributes alpha_i or beta_i*T.
    exact=[[{},{}],[{},{}]]
    def visit(layer,state,start,monomial,polynomial):
        if layer==8:
            cell=exact[state][start]
            value=xor_polys(cell.get(monomial,[]),polynomial)
            if value:cell[monomial]=value
            elif monomial in cell:del cell[monomial]
            return
        visit(layer+1,state,start,monomial,pmul(polynomial,qs[layer]))
        target=1 if layer%2==0 else 0
        if state!=target:
            visit(layer+1,target,start,monomial|(1<<(2*layer)),polynomial)
            visit(layer+1,target,start,monomial|(1<<(2*layer+1)),[0]+polynomial)
    for start in (0,1):visit(0,start,start,0,[1])
    recorded=[[{int(key,16):[int(v,16) for v in value]
                for key,value in cell.items()} for cell in row]
              for row in certificate["symbolic_numerator"]]
    assert exact==recorded
    final_degrees=[[max(len(v)-1 for v in cell.values()) for cell in row] for row in exact]
    assert final_degrees==certificate["stages"][-1]["entry_degree_bounds"]
    counts=[[len(cell) for cell in row] for row in exact]
    assert counts==certificate["final_monomial_counts"]
    all_alpha=sum(1<<(2*i) for i in range(8))
    assert exact[0][0][all_alpha]==[1]
    assert max(m.bit_count() for row in exact for cell in row for m in cell)==8
    assert all(all(((m>>(2*i))&3)!=3 for i in range(8))
               for row in exact for cell in row for m in cell)

    coefficient_rows=[]
    for row in exact:
        for cell in row:
            for degree in range(max(len(p) for p in cell.values())):
                coefficient_rows.append({m:p[degree] for m,p in cell.items()
                                         if m and degree<len(p) and p[degree]})
    pivots={}
    for original in coefficient_rows:
        row=dict(original)
        while row:
            pivot=min(row)
            if pivot not in pivots:
                scale=inv(row[pivot])
                pivots[pivot]={m:mul(v,scale) for m,v in row.items()}
                break
            scale=row[pivot]
            for m,v in pivots[pivot].items():
                row[m]=row.get(m,0)^mul(scale,v)
                if not row[m]:del row[m]
    assert len(coefficient_rows)==certificate["numerator_coefficient_slots"]==36
    assert len(pivots)==certificate["nonconstant_coefficient_function_rank_over_GF4096"]==32

    # Explicit interpolation certificate for the27 F-product upper bound.
    nodes=list(range(27))
    cards=[]
    for i,x in enumerate(nodes):
        polynomial=[1];denominator=1
        for j,y in enumerate(nodes):
            if i!=j:
                polynomial=pmul(polynomial,[y,1])
                denominator=mul(denominator,x^y)
        cards.append(pscale(polynomial,inv(denominator)))
    interpolation_checks=0
    for degree in range(27):
        reconstructed=[]
        for x,card in zip(nodes,cards,strict=True):
            reconstructed=xor_polys(reconstructed,pscale(card,power(x,degree)))
        assert reconstructed==[0]*degree+[1]
        interpolation_checks+=1
    for left in (0,1):
        for right in range(26):
            result=[]
            for x,card in zip(nodes,cards,strict=True):
                result=xor_polys(result,pscale(card,mul(power(x,left),power(x,right))))
            assert pmod(result,P)==pmod([0]*(left+right)+[1],P)
    # Involution-fiber loss: T != T^-1 although both have the same S.
    assert 2!=T_inverse
    assert 2^T_inverse==T_inverse^2
    report={
        "scope":"Independent exact algebra and full symbolic transfer; no physical replacement circuit",
        "producer_certificate_sha256":certificate_hash,
        "source_certificate_sha256":source_hash,
        "review_script_sha256":reviewer_hash,
        "checks":{
            "field_irreducibility_trial_divisors":trial_count,
            "field_embedding_basis_products":embedding_checks,
            "ambient_polynomial_basis_rank":312,
            "Q_roots_exhausted_field_elements":4096,
            "quadratic_factors":13,
            "quadratic_nonroot_checks":root_test_count,
            "full_factor_product_equals_degree26_modulus":True,
            "T_4096_equals_inverse":True,
            "fixed_subalgebra_binary_dimension":156,
            "full_dimension_with_T_fiber":312,
            "native_coordinate_identities":coordinate_checks,
            "all_denominators_units":True,
            "nontrivial_denominators_pairwise_coprime":True,
            "corrected_actual_native_order_breaker_checked":True,
            "all_symbolic_numerator_entries_match_path_enumeration":True,
            "monomial_counts":counts,
            "T_degree_bounds":final_degrees,
            "numerator_coefficient_slots":36,
            "nonconstant_coefficient_function_rank_over_F":32,
            "operator_boolean_degree8_witness":True,
            "bank_boolean_degree9_witness_follows_by_independent_input_bit":True,
            "interpolation_degree_basis_checks":interpolation_checks,
            "bilinear_tensor_basis_checks":52,
            "involution_fiber_loss_breaker":True,
        },
        "mathematical_findings":{
            "rank27_lower_bound":"rank>=26 from slice(1,0)=I. If rank26, square input/output factors invertible; any coefficient linear form has a nonzero kernel, contradicting invertibility of all nonzero slices.",
            "rank27_upper_bound":"The actual module is cyclic R=F[T]/p_F of degree26;27 distinct F-points interpolate a degree26 product. No-eigenvalue alone is not the representation hypothesis for this construction.",
            "depth_scope":"ceil(log2(9))=4 is a lower bound in fan-in-two Boolean multiplication with linear operations; no general quantum/T-depth inference.",
            "order_breaker_scope":"The corrected native first-pair outputs are(1+q1^-1,1) and(1,1), separated because q1 is a unit; the earlier numeric q0=q1=1 example was only illustrative.",
            "physical_frame":"Native final CNOT frame remains required. transfer_probe derives it but does not serialize it; rational transfer alone is not a physical source replacement.",
            "verification_scope":"New exact audit trusts JSON source binding and the preceding native common-frame extraction; it does not reprocess the complete source window or run a full organizer score."
        }
    }
    if sha(args.certificate)!=certificate_hash or sha(args.source)!=source_hash:
        raise RuntimeError("A certificate changed during the review")
    if sha(__file__)!=reviewer_hash:
        raise RuntimeError("The reviewer source changed during the review")
    report["inputs_and_reviewer_unchanged_at_completion"] = True
    with args.output.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()

