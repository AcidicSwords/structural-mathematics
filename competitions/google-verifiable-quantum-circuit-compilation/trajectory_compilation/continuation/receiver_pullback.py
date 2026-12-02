"""Pull the actual DQI mask receiver through its shared six-factor source.

Exact algebra/terminal phase verification only. No circuit constructing the
locator-dependent receiver, no full replacement, and no charged-cost gain.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=Path,required=True)
    p.add_argument("--capture",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    args=p.parse_args()
    if args.output.exists():
        raise FileExistsError("Refusing to overwrite a receiver receipt")
    competition=args.repo/"competitions/google-verifiable-quantum-circuit-compilation"
    mask_path=competition/"observer_compilation/dqi/native_mask_coefficients.npz"
    binding_path=competition/"dqi_research/native_numerator_binding.npz"
    expected={
        mask_path:"bf6f36fa11be580942853f490aa59645679d6da255e1640237cb0da9bb1ef3d8",
        binding_path:"51ef7b6b90ac1189c8aecf9fa2e54fff1e1d0592e8feacdd53d1f9c89faa80e2",
        args.capture:"7b5985078112399e5253a942456b5e7b2ec941b85eda0e5e954f088a5c4105c7",
    }
    for path,want in expected.items():
        if digest(path)!=want:raise ValueError(f"Source binding mismatch: {path.name}")
    self_hash=digest(__file__)
    # Self-contained organizer field; no producer or project imports.
    modulus=0x1053
    exponents=[];logs=np.full(4096,-1,dtype=np.int32);value=1
    for i in range(4095):
        assert value and logs[value]<0
        logs[value]=i;exponents.append(value)
        value<<=1
        if value&4096:value^=modulus
    assert value==1 and np.all(logs[1:]>=0)
    exponents=np.asarray(exponents,dtype=np.uint16)
    product=exponents[(logs[:,None]+logs[None,:])%4095]
    product[0,:]=0;product[:,0]=0
    square=product[np.arange(4096),np.arange(4096)]
    trace=np.zeros(4096,dtype=np.uint16);value=np.arange(4096,dtype=np.uint16)
    for _ in range(12):trace^=value;value=square[value]
    assert np.all((trace==0)|(trace==1))
    frob64=np.arange(4096,dtype=np.uint16)
    for _ in range(6):frob64=square[frob64]
    def mulpoly(a,b):
        out=np.zeros(len(a)+len(b)-1,dtype=np.uint16)
        for i,x in enumerate(b):
            if x:out[i:i+len(a)]^=product[int(x),a]
        return out
    def frobpoly(a,shift):
        coeff=np.asarray(a,dtype=np.uint16)
        for _ in range(shift.bit_length()-1):coeff=square[coeff]
        out=np.zeros((len(a)-1)*shift+1,dtype=np.uint16)
        out[::shift]=coeff
        return out
    def half(b):
        b3=mulpoly(b,frobpoly(b,2))
        b7=mulpoly(b3,frobpoly(b,4))
        return mulpoly(b7,frobpoly(b7,8))
    def divide(a,b,count):
        result=np.zeros(count,dtype=np.uint16)
        for k in range(count):
            width=min(k,35)
            if width:
                result[k]=np.bitwise_xor.reduce(product[b[1:width+1],result[k-width:k][::-1]])
            if k<len(a):result[k]^=a[k]
        return result
    mask=np.load(mask_path,allow_pickle=False)
    M=np.r_[mask["M_coefficients"],np.zeros(35,dtype=np.uint16)]
    raw=np.frombuffer(args.capture.read_bytes(),np.uint8).reshape(900,192)
    bits=np.unpackbits(raw,axis=1,bitorder="little").T.astype(bool)
    binding=np.load(binding_path,allow_pickle=False)
    values=np.broadcast_to(binding["offset"],(1536,70)).copy()
    for wire,coefficient in enumerate(binding["wire_coefficients"]):
        values[bits[:,wire]]^=coefficient
    cases=[]
    for shot in (0,1,2,3,64,127,511,1535):
        cases.append((f"native-{shot}",values[shot,35:][::-1],
                      np.r_[values[shot,:35],np.uint16(1)][::-1],shot))
    rng=np.random.default_rng(20261202)
    for i in range(8):
        cases.append((f"arbitrary-monic-{i}",rng.integers(0,4096,35,dtype=np.uint16),
                      np.r_[np.uint16(1),rng.integers(0,4096,35,dtype=np.uint16)],None))
    for i in range(3):
        a=np.zeros(35,dtype=np.uint16);a[i]=i+1
        b=np.zeros(36,dtype=np.uint16);b[0]=1
        if i:b[i]=0x123
        cases.append((f"degenerate-{i}",a,b,None))
    checks=[]
    for name,a,b,shot in cases:
        c=half(b)
        h=divide(np.asarray([1],dtype=np.uint16),b,4096)
        assert np.array_equal(c[:64],h[:64])
        W=np.zeros(35,dtype=np.uint16)
        for j in range(64):
            width=min(len(c),4095-64*j)
            indexes=np.arange(35)[:,None]+np.arange(width)[None,:]+64*j
            inner=np.bitwise_xor.reduce(product[M[indexes],c[:width][None,:]],axis=1)
            W^=product[int(frob64[c[j]]),inner]
        direct_W=np.asarray([np.bitwise_xor.reduce(product[M[k:4095],h[:4095-k]])
                             for k in range(35)],dtype=np.uint16)
        assert np.array_equal(W,direct_W)
        receiver_scalar=int(np.bitwise_xor.reduce(product[a,W]))
        original_series=divide(a,b,4096)
        original_scalar=int(np.bitwise_xor.reduce(product[M[:4095],original_series[:4095]]))
        assert receiver_scalar==original_scalar
        sign=int(trace[receiver_scalar])
        if shot is not None:assert sign==int(mask["native_scan_phase"][shot])
        checks.append(dict(case=name,receiver_word_equalities=35,low_inverse_coefficients=64,
                           field_valued_scalar_agrees=True,phase=sign,native_checked=shot is not None))
    # Gram matrix for the nondegenerate trace pairing. Apply it to W via
    # CNOTs, use12 pairwise CZs, then undo the CNOT basis change.
    gram=[sum(int(trace[product[1<<i,1<<j]])<<j for j in range(12)) for i in range(12)]
    rows=gram.copy();elimination=[]
    for column in range(12):
        pivot=next(i for i in range(column,12) if (rows[i]>>column)&1)
        if pivot!=column:
            rows[pivot],rows[column]=rows[column],rows[pivot]
            elimination.extend([(pivot,column),(column,pivot),(pivot,column)])
        for i in range(12):
            if i!=column and ((rows[i]>>column)&1):
                rows[i]^=rows[column];elimination.append((column,i))
    assert rows==[1<<i for i in range(12)]
    forward=elimination[::-1]
    def run_cnot(word,sequence):
        for control,target in sequence:
            if (word>>control)&1:word^=1<<target
        return word
    for word in range(4096):
        dual=run_cnot(word,forward)
        assert dual==sum(((row&word).bit_count()%2)<<i for i,row in enumerate(gram))
        assert run_cnot(dual,forward[::-1])==word
    for i in range(12):
        for j in range(12):
            a=1<<i;w=1<<j
            dual=run_cnot(w,forward)
            sign=(a&dual).bit_count()%2
            assert sign==int(trace[product[a,w]])
            assert run_cnot(dual,forward[::-1])==w
    # Detect a wrong trace-receiver bit on at least one basis pair.
    corrupted=gram.copy();corrupted[0]^=1
    assert ((corrupted[0]&1).bit_count()%2)!=int(trace[product[1,1]])
    report=dict(
        scope="Exact receiver pullback and conditional Clifford terminal readout; no receiver-construction circuit or gain",
        self_sha256=self_hash,
        sources={path.name:want for path,want in expected.items()},
        organizer_field_modulus=hex(modulus),
        field_primitive_cycle_nonzero_elements_checked=4095,
        identities={
            "shared_half":"c=b^63",
            "receiver":"W_k(c)=sum_(j=0)^63 c_j^64 sum_(l>=0,k+l+64j<=4094) M_(k+l+64j)c_l",
            "observation":"phi=Tr sum_(k=0)^34 a_k W_k(c)",
            "equivalent_adjoint":"W_k=sum_(m=0)^(4094-k) M_(k+m)[t^m](1/b)",
            "low_inverse":"c modt^64=b^-1 modt^64",
            "receiver_degree_upper_bound_in_locator_bits":11,
            "shared_source_obligation":"Both c occurrences are determined by the same quantum locator b",
        },
        checked_cases=checks,
        total_receiver_word_comparisons=35*len(checks),
        total_low_inverse_coefficient_comparisons=64*len(checks),
        terminal_phase={
            "trace_gram_rows_hex":[hex(r) for r in gram],
            "trace_pairing_rank":12,
            "CNOT_basis_transform":forward,
            "basis_frame_values_checked":4096,
            "phase_bilinear_basis_pairs_checked":144,
            "words":35,
            "CZ_count":35*12,
            "CNOT_count_including_return":35*2*len(forward),
            "CCX_count":0,"CCZ_count":0,"T_count":0,
            "additional_helpers":0,"measurements":0,
            "input_values_restored":True,
            "precondition":"All35 a and35 W words already coexist in disjoint coherent registers with a lawful encoding and history",
            "missing_cost":"Computing/retaining W, its representation and reversibility, peak width, cleanup and full decoder composition",
        },
        prior_code={
            "file":"observer_compilation/dqi/cartier.py",
            "sha256":digest(competition/"observer_compilation/dqi/cartier.py"),
            "existing_principle":["parity_phase","adjoint_linear_forms","squared_form_phase"],
            "distinction":"Existing quadratic terminal phases already have this Clifford readout principle; this note expresses the actual full-mask receiver in the shared six-factor coordinates",
        },
        raw_mask_rank_scope="The raw64x64 mask rank is not a paid-phase-gate lower bound.",
    )
    for path,want in expected.items():
        if digest(path)!=want:raise RuntimeError("Input changed during receiver verification")
    if digest(__file__)!=self_hash:raise RuntimeError("Verifier changed during receiver verification")
    report["inputs_unchanged_at_completion"]=True
    with args.output.open("x",encoding="utf-8") as output:
        output.write(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="checked_cases"},indent=2))


if __name__=="__main__":
    main()

