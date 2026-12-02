"""Exact fixed-pole normal form for the retained native eight-layer DQI window.

Inputs are the already source-bound common-algebra certificate. This script
independently derives field coordinates, denominators, and the complete symbolic
chronological transfer. It does not emit or price a replacement quantum circuit.
"""
from __future__ import annotations
import argparse, hashlib, json
from pathlib import Path

class Basis:
    def __init__(self, vectors=()):
        self.raw=[]; self.pivots={}
        for x in vectors:self.add(x)
    def reduce(self,x):
        c=0
        while x:
            p=x.bit_length()-1
            if p not in self.pivots:break
            v,a=self.pivots[p];x^=v;c^=a
        return x,c
    def add(self,x):
        r,c=self.reduce(x)
        if r:self.pivots[r.bit_length()-1]=(r,c^(1<<len(self.raw)));self.raw.append(x)
    def coordinates(self,x):
        r,c=self.reduce(x)
        if r:raise ValueError('outside certified span')
        return c

def bmul(a,b):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
    return r

def bdiv(a,b):
    if not b:raise ZeroDivisionError
    q=0
    while a.bit_length()>=b.bit_length():
        k=a.bit_length()-b.bit_length();a^=b<<k;q^=1<<k
    return q,a

def bgcd(a,b):
    while b:a,b=b,bdiv(a,b)[1]
    return a

def binv(a,p):
    b=p;u,v=1,0
    while b:
        q,c=bdiv(a,b);a,b=b,c;u,v=v,u^bmul(q,v)
    if a!=1:raise ValueError('not a unit in quotient algebra')
    return bdiv(u,p)[1]

def trim(p):
    p=list(p)
    while p and not p[-1]:p.pop()
    return p

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source_certificate',type=Path)
    parser.add_argument('--receipt',type=Path,required=True)
    args=parser.parse_args()
    if args.receipt.exists():
        raise FileExistsError('Refusing to overwrite a retained research receipt')
    if hashlib.sha256(args.source_certificate.read_bytes()).hexdigest() != 'b720926e6bec665b5804a71d966e867b259893ad350baaaa68718a666a6fb3a1':
        raise ValueError('unrecognized retained source certificate; re-audit its source binding')
    src=json.loads(args.source_certificate.read_text())
    c=src['common_algebra'];assert c['common_commutative_algebra']
    p=int(c['generator_minimal_polynomial'],16)
    assert p.bit_length()==313
    rows=[[int(x,16) for x in row] for row in c['coefficient_polynomials']]
    assert len(rows)==8 and all(len(r)==24 for r in rows)
    rmul=lambda a,b:bdiv(bmul(a,b),p)[1]
    initialF=Basis(rows[0][:12]);assert len(initialF.raw)==12
    assert initialF.reduce(1)[0]==0
    for a in initialF.raw:
        for b in initialF.raw:assert initialF.reduce(rmul(a,b))[0]==0
    # Find a primitive degree12 coordinate generator. Multiplicative primitive
    # order4095 is unnecessary; linear cyclicity is the property needed.
    for generator in initialF.raw[1:]:
        powers=[];v=1
        for _ in range(12):powers.append(v);v=rmul(v,generator)
        FB=Basis(powers)
        if len(FB.raw)==12:break
    else:raise ValueError('no degree12 generator among tested source basis')
    field_modulus=(1<<12)^FB.coordinates(v)
    fmul=lambda a,b:bdiv(bmul(a,b),field_modulus)[1]
    finv=lambda a:binv(a,field_modulus)
    value=2
    for j in range(1,13):
        value=fmul(value,value)
        if j in [4,6]:assert bgcd(field_modulus,value^2)==1
    assert value==2
    def embed(a):
        r=0
        for j in range(12):
            if a>>j&1:r^=powers[j]
        return r
    for i in range(12):
        for j in range(12):
            assert rmul(embed(1<<i),embed(1<<j))==embed(fmul(1<<i,1<<j))
    bigB=Basis(rmul(1<<i,x) for i in range(26) for x in powers)
    assert len(bigB.raw)==312
    def decode(value):
        c=bigB.coordinates(value)
        return trim((c>>(12*i))&4095 for i in range(26))
    def evaluate(poly):
        y=0
        for a in reversed(poly):y=rmul(y,2)^embed(a)
        return y
    field_degree26_modulus=decode(1<<26)+[1]
    assert len(field_degree26_modulus)==27 and evaluate(field_degree26_modulus)==0
    def padd(a,b):
        r=list(a)+[0]*max(0,len(b)-len(a))
        for i,v in enumerate(b):r[i]^=v
        return trim(r)
    def pscale(a,b):return trim(fmul(x,b) for x in a)
    def pmul(a,b):
        if not a or not b:return []
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):r[i+j]^=fmul(x,y)
        return trim(r)
    def pdiv(a,b):
        a=trim(a);b=trim(b);q=[0]*max(0,len(a)-len(b)+1)
        bi=finv(b[-1])
        while len(a)>=len(b):
            j=len(a)-len(b);v=fmul(a[-1],bi);q[j]^=v
            for k,w in enumerate(b):a[j+k]^=fmul(v,w)
            a=trim(a)
        return trim(q),a
    def pgcd(a,b):
        while b:a,b=b,pdiv(a,b)[1]
        return pscale(a,finv(a[-1]))
    qs=[];maps=[]
    for i,row in enumerate(rows):
        reciprocal=decode(binv(row[0],p))
        assert len(reciprocal)==(1 if i%2==0 else 3)
        q=pscale(reciprocal,finv(reciprocal[-1]))
        assert q==[1] if i%2==0 else q[0]==q[2]==1
        assert pgcd(q,field_degree26_modulus)==[1]
        encoded=evaluate(q)
        cols=[decode(rmul(x,encoded)) for x in row]
        assert all(len(x)<=2 for x in cols)
        columns=[sum(v<<(12*j) for j,v in enumerate(x)) for x in cols]
        assert len(Basis(columns).raw)==24
        for x,coord in zip(row,cols):assert rmul(evaluate(coord),binv(encoded,p))==x
        qs.append(q);maps.append(columns)
    for i in [1,3,5,7]:
        for j in [1,3,5,7]:
            if i<j:assert pgcd(qs[i],qs[j])==[1]
    # The native degree26 polynomial is reciprocal. Quotient by the
    # explicitly available involution T -> T^-1, keeping its two-dimensional
    # fiber, rather than deleting that fiber and losing the full value map.
    assert field_degree26_modulus==field_degree26_modulus[::-1]
    dickson=[[],[0,1]]
    for k in range(1,13):dickson.append(padd([0]+dickson[-1],dickson[-2]))
    Q=[field_degree26_modulus[13]]
    for k in range(1,14):Q=padd(Q,pscale(dickson[k],field_degree26_modulus[13+k]))
    assert len(Q)==14 and Q[-1]==1
    Tinv=binv(2,p);S=2^Tinv
    qvalue=0
    for v in reversed(Q):qvalue=rmul(qvalue,S)^embed(v)
    assert qvalue==0
    spowers=[];value=1
    for _ in range(13):spowers.append(value);value=rmul(value,S)
    SB=Basis(rmul(f,v) for v in spowers for f in powers)
    assert len(SB.raw)==156
    doubled=Basis(SB.raw+[rmul(2,v) for v in SB.raw]);assert len(doubled.raw)==312
    frob=2
    for _ in range(12):frob=rmul(frob,frob)
    assert frob==Tinv
    def feval(poly,x):
        y=0
        for v in reversed(poly):y=fmul(y,x)^v
        return y
    sroots=[x for x in range(4096) if feval(Q,x)==0]
    assert len(sroots)==13 and 0 not in sroots
    product=[1]
    for x in sroots:product=pmul(product,[x,1])
    assert product==Q
    for x in sroots:
        # T^2+xT+1 irreducible iff Tr(1/x^2)=1.
        v=finv(fmul(x,x));trace=0
        for _ in range(12):trace^=v;v=fmul(v,v)
        assert trace==1
    for i in [1,3,5,7]:assert qs[i][1] not in sroots
    # A polynomial in sixteen independent field coordinates represented by
    # monomial bitmask -> polynomial in T. Every factor uses at most one of
    # the two variables belonging to each time step, because it is a shear.
    def sadd(a,b):
        r=dict(a)
        for m,v in b.items():
            z=padd(r.get(m,[]),v)
            if z:r[m]=z
            elif m in r:del r[m]
        return r
    def sscale(a,q):return {m:pmul(v,q) for m,v in a.items() if pmul(v,q)}
    def svar(a,i):
        r={}
        for m,v in a.items():
            assert not (m>>(2*i))&3
            r[m|(1<<(2*i))]=v
            r[m|(1<<(2*i+1))]=[0]+v
        return r
    N=[[{0:[1]},{}],[{},{0:[1]}]];D=[1];stages=[]
    # Independently compute symbolic rational transfer directly in R. Inputs
    # here are coefficient values in R; no polynomial degree truncation.
    R=[[{0:1},{}],[{},{0:1}]]
    def radd(a,b):
        out=dict(a)
        for m,v in b.items():
            out[m]=out.get(m,0)^v
            if not out[m]:del out[m]
        return out
    def rvar(a,i):
        di=binv(evaluate(qs[i]),p);out={}
        for m,v in a.items():
            assert not (m>>(2*i))&3
            out[m|(1<<(2*i))]=rmul(v,di)
            out[m|(1<<(2*i+1))]=rmul(rmul(v,di),2)
        return out
    for i,q in enumerate(qs):
        target=1 if i%2==0 else 0;other=1-target
        old=N
        N=[[sscale(old[a][b],q) for b in range(2)] for a in range(2)]
        for b in range(2):N[target][b]=sadd(N[target][b],svar(old[other][b],i))
        for b in range(2):R[target][b]=radd(R[target][b],rvar(R[other][b],i))
        D=pmul(D,q);D_at_T=evaluate(D)
        checked=0
        for a in range(2):
            for b in range(2):
                for monomial in N[a][b].keys()|R[a][b].keys():
                    assert evaluate(N[a][b].get(monomial,[]))==rmul(D_at_T,R[a][b].get(monomial,0))
                    checked+=1
        stages.append({'after_layer':i+1,'denominator_degree':len(D)-1,
                       'entry_degree_bounds':[[max((len(x)-1 for x in N[a][b].values()),default=-1) for b in range(2)] for a in range(2)],
                       'coefficientwise_monomial_checks':checked})
    # Dimension of the F-linear span of all *nonconstant* coefficient
    # functions. This distinguishes matrix storage from forced dependencies.
    coefficient_functions=[]
    for a in range(2):
        for b in range(2):
            deg=max((len(x) for x in N[a][b].values()),default=0)
            for k in range(deg):
                coefficient_functions.append({m:v[k] for m,v in N[a][b].items() if m and k<len(v) and v[k]})
    pivots={}
    for row in coefficient_functions:
        row=dict(row)
        while row:
            j=max(row)
            if j not in pivots:
                s=finv(row[j]);pivots[j]={m:fmul(v,s) for m,v in row.items()};break
            s=row[j]
            for m,v in pivots[j].items():
                row[m]=row.get(m,0)^fmul(s,v)
                if not row[m]:del row[m]
    all_alpha_monomial=sum(1<<(2*i) for i in range(8))
    assert N[0][0][all_alpha_monomial]==[1]
    # Actual first native pair, rather than an abstract q0=q1=1 example:
    # alpha0=alpha1=1, beta0=beta1=0 gives ell0=1, ell1=q1^-1.
    q1_inverse=binv(evaluate(qs[1]),p)
    def lower(x,y,c):return x,y^rmul(c,x)
    def upper(x,y,c):return x^rmul(c,y),y
    lower_then_upper=upper(*lower(1,0,1),q1_inverse)
    upper_then_lower=lower(*upper(1,0,q1_inverse),1)
    assert lower_then_upper==(1^q1_inverse,1)
    assert upper_then_lower==(1,1)
    assert lower_then_upper!=upper_then_lower
    source_keys={k:src[k] for k in ['source_window_sha256','source_parent_kmb_sha256','first_parent_kmx_line','last_parent_kmx_line','ccx','cx']}
    report={
      'scope':'Exact chronological transfer normal form; no cheaper quantum circuit or lower width claimed',
      'producer_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
      'source_certificate_sha256':hashlib.sha256(args.source_certificate.read_bytes()).hexdigest(),
      'source':source_keys,
      'ambient_algebra':'R=F2[T]/p(T), degree312; this is not a field assertion',
      'source_field_modulus_hex':hex(field_modulus),
      'field_embedding_basis_hex':[hex(v) for v in powers],
      'ambient_polynomial_hex':hex(p),
      'ambient_modulus_over_field_coefficients_hex':[hex(v) for v in field_degree26_modulus],
      'reciprocal_involution':{
        'definition':'S=T+T^-1; T^(4096)=T^-1; T^2+S*T+1=0',
        'Q_degree13_coefficients_hex':[hex(v) for v in Q],
        'Q_roots_hex':[hex(v) for v in sroots],
        'base_algebra':'F[S]/Q is isomorphic to F^13; retain the quadratic T-fiber',
        'base_binary_dimension':156,
        'full_binary_dimension_with_T_fiber':312,
        'full_algebra':'R is isomorphic to the product of13 copies of GF(4096^2), not one field',
        'factorization':'p_F(T)=T^13*Q(T+T^-1)=product_{s in roots(Q)}(T^2+s*T+1)',
        'denominators':'q_(odd)=T*(S+rho_i), where rho_i is absent from roots(Q)',
        'loss_boundary':'Remembering S alone merges the two conjugate T values and does not preserve arbitrary312-bit outputs'},
      'normal_form':'ell_i(T)=(alpha_i+beta_i*T)/q_i(T); even layers update second bank, odd layers first bank',
      'denominator_coefficients_hex':[[hex(v) for v in q] for q in qs],
      'native_to_alpha_beta_binary_columns_hex':[[hex(v) for v in row] for row in maps],
      'all_eight_coordinate_maps_rank':24,
      'all_four_nontrivial_denominators_pairwise_coprime':True,
      'all_denominators_units_in_ambient_algebra':True,
      'common_denominator_coefficients_hex':[hex(v) for v in D],
      'stages':stages,
      'final_monomial_counts':[[len(N[a][b]) for b in range(2)] for a in range(2)],
      'numerator_coefficient_slots':len(coefficient_functions),
      'nonconstant_coefficient_function_rank_over_GF4096':len(pivots),
      'formal_total_degree_in_layer_inputs':max(m.bit_count() for row in N for cell in row for m in cell),
      'ambient_boolean_degree':{
        'operator_coefficients_exact_degree':8,
        'full_bank_value_map_exact_degree':9,
        'witness':'Set every beta_i=0, alpha_i=x_i in F2, input first bank=x_8*1 and second bank=0. The product x_0*...*x_8 has nonzero output coefficient D(T)^-1.',
        'witness_coefficient_is_unit':True,
        'scope':'All-input extension at this native boundary; no assertion that this affine cube lies in the earlier decoder-reachable locus',
        'multiplicative_depth_lower_bound_for_that_all_input_extension':4},
      'individual_layer_field_bilinear_rank':{
        'exact_rank':27,
        'field':'the certified embedded GF4096',
        'dimensions':[2,26,26],
        'upper_certificate':'Evaluate degree1 and degree25 polynomials at27 distinct field points, multiply pointwise, interpolate the degree26 product, reduce modulo p_F and apply fixed q_i^-1.',
        'lower_certificate':'Every nonzero(a,b) induces an invertible map. A hypothetical26-term decomposition has invertible output and input bases; a nonzero zero of any coefficient linear form kills a diagonal term and contradicts invertibility.',
        'verified_premise':'p_F is a product of13 irreducible quadratics, so T has no eigenvalue in F; all q_i are units.',
        'scope':'F-linear bilinear algorithms on the full independent coefficient/data interface. Not a lower bound of1134 binary Toffolis, not a reachable-locus lower bound, and not an additive lower bound across layers.',
        'prior_scope':'The rank26 obstruction was already recorded in dqi_research/NATIVE_PENCILS.md; this receipt supplies its explicit common-chart interpolation upper bound.'},
      'determinant_identity':'det(N)=D^2 in F[alpha_0,beta_0,...,alpha_7,beta_7,T], by triangular-factor determinant multiplication',
      'order_counterexample':{
        'scope':'Actual first native pair in the recovered common ring coordinates',
        'alpha0_alpha1':[1,1],'beta0_beta1':[0,0],
        'q1_inverse_ring_hex':hex(q1_inverse),
        'lower_then_upper_hex':[hex(v) for v in lower_then_upper],
        'upper_then_lower_hex':[hex(v) for v in upper_then_lower],
        'difference_hex':[hex(a^b) for a,b in zip(lower_then_upper,upper_then_lower)],
        'input':[1,0]},
      'endpoint_frame_scope':{
        'native_final_CNOT_frame_serialized':False,
        'obligation':'The existing transfer_probe computes but does not serialize the final native CNOT frame. This common-coordinate receipt alone does not emit original physical outputs. A physical candidate must retain or extract endpoint encoders and decoders and include their actual resource and scheduling costs.'},
      'pricing_boundary':{'native_toffolis':src['ccx'],'native_clean_workspace_qubits':60,
        'naive_full_numerator_storage_qubits':12*len(coefficient_functions),
        'independent_nonconstant_coefficient_storage_qubits':12*len(pivots),
        'algebraic_field_product_bound_to_evaluate_N_on_two_data_polynomials_of_degree25':136,
        'warning':'The136 count assumes available numerator coefficients and separate outputs. It excludes their construction, reversible scheduling, endpoint encodings, cleanup and extra quantum width. It is not a circuit-cost result.'},
      'symbolic_numerator':[[{hex(m):[hex(v) for v in poly] for m,poly in sorted(N[a][b].items())} for b in range(2)] for a in range(2)]}
    args.receipt.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['symbolic_numerator','field_embedding_basis_hex','native_to_alpha_beta_binary_columns_hex']},indent=2))

if __name__=='__main__':main()
