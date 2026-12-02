"""Compile changed terminal-product bases with exact whole-trajectory cleanup.

The live interface comes from the actual native prefix. Output products may be
replaced by an exact product basis in the finite address algebra. Measurement
cleanup is regenerated and certified for every legal address, both incoming
word contexts, and every measurement record through exact kickback identities.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
import time

import numpy as np

from product_quotient import COMPETITION, XorSpace, canonical, combine, extract, packed, parse
sys.path.insert(0,str(COMPETITION/"chemistry_research"))
from compile_native_plane import controls

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def initial_values(words,regs,k):
    n=len(words);one=(1<<n)-1
    old=words[:,5*k-5:5*k] if k else np.zeros((n,5),dtype=np.int64)
    current=words[:,5*k:5*k+5]
    incoming=np.concatenate((old,current))
    values=[0]*128
    for i,q in enumerate(regs["selection"]):
        v=packed((np.arange(n)>>i)&1)
        values[q]=v|(v<<n)
    for j in range(5):
        for i,q in enumerate(regs[f"word_{j}"]):
            values[q]=packed((incoming[:,j]>>i)&1)
    return values,old,current

def advance(values,gate,qs,domain):
    if gate=="X":values[qs[0]]^=domain
    elif gate=="CX":values[qs[1]]^=values[qs[0]]
    elif gate=="SWAP":
        a,b=qs;values[a],values[b]=values[b],values[a]
    elif gate=="CCX":
        a,b,t=qs;values[t]^=values[a]&values[b]
    else:raise ValueError("Unexpected prefix operation: "+gate)

def compile_one(source,words,k,exchange=None):
    if k==0:raise ValueError("This warm-cache compiler does not assume a cold-word cache")
    import kickmix
    original=kickmix.Circuit.from_file(source/f"angle_k_{k}.kmb")
    text=canonical(source/f"angle_k_{k}.kmb")
    lines=text.splitlines();regs,ops=parse(text)
    word_low=[q for j in range(5) for q in regs[f"word_{j}"][:6]]
    word_all={q for j in range(5) for q in regs[f"word_{j}"]}
    # Stop before the first output-target affine action. Prefix generators
    # use only selection, the five already-carried cache bits, and scratch.
    cut=None
    for index,(lineno,gate,qs) in enumerate(ops):
        target=qs[-1] if gate in {"CX","CCX"} else qs[0] if gate=="X" else None
        if target in word_low:
            cut=index;break
    if cut is None:raise ValueError("No output interface")
    prefix=ops[:cut]
    if any(g=="CCX" and qs[-1] not in word_all for _,g,qs in ops[cut:]):
        raise ValueError("Source has later cache generation; needs another interface")
    values,previous,current=initial_values(words,regs,k)
    saved=values.copy();n=len(words);one=(1<<n)-1;domain=(1<<(2*n))-1
    for _,gate,qs in prefix:
        if gate=="CCX" and values[qs[-1]]:
            raise ValueError("Prefix AND target is not initially clean on the promised domain")
        advance(values,gate,qs,domain)
    candidates=[one];candidate_wires=[-1]
    for q,value in enumerate(values):
        if value and value>>n==(value&one):
            candidates.append(value&one);candidate_wires.append(q)
    f=[];wires=[];span=XorSpace([])
    for value,q in zip(candidates,candidate_wires):
        if span.reduce(value)[0]:
            f.append(value);wires.append(q);span=XorSpace(f)
    original_data=extract(source,words,k)
    products=original_data["products"].copy()
    factors=[]
    old_base=original_data["base"]
    for a,b in original_data["controls"]:
        av,bv=combine(old_base,a),combine(old_base,b)
        ra,ia=span.reduce(av);rb,ib=span.reduce(bv)
        assert not ra and not rb
        factors.append((ia,ib))
    if exchange is not None:
        i,j=exchange["i"],exchange["j"]
        av=combine(old_base,int(exchange["a"],16));bv=combine(old_base,int(exchange["b"],16))
        ra,ia=span.reduce(av);rb,ib=span.reduce(bv)
        assert not ra and not rb
        assert span.reduce((av&bv)^products[i]^products[j])[0]==0
        products[j]=av&bv;factors[j]=(ia,ib)
    basis=XorSpace(f+products);nf=len(f)
    expressions=[]
    delta=current^previous
    assert np.array_equal((delta>>5)&1,(delta>>6)&1), "Warm cache must remain the same"
    for j in range(5):
        for bit in range(6):
            residual,label=basis.reduce(packed((delta[:,j]>>bit)&1))
            if residual:raise ValueError("New product basis loses an output plane")
            expressions.append(label)
    output_masks=[sum(((expr>>(nf+i))&1)<<out for out,expr in enumerate(expressions))
                  for i in range(len(products))]
    emitted=[line for line in lines if "REGISTER" in line]
    emitted.extend(lines[lineno] for lineno,_,_ in prefix)
    def form(mask):
        support=set();constant=False
        for j,q in enumerate(wires):
            if mask>>j&1:
                if q==-1:constant^=True
                else:support.add(q)
        return support,constant
    actual_paid=0
    for (a,b),mask,truth in zip(factors,output_masks,products,strict=True):
        if not mask:continue
        pre,qa,qb=controls(form(a),form(b))
        targets=[word_low[j] for j in range(30) if mask>>j&1]
        fan=[f"CX q{targets[0]} q{q}" for q in targets[1:]]
        emitted.extend(pre+fan+[f"CCX q{qa} q{qb} q{targets[0]}"]+fan[::-1]+pre[::-1])
        for q in targets:values[q]^=truth|(truth<<n)
        actual_paid+=1
    for q,expr in zip(word_low,expressions,strict=True):
        mask=expr&((1<<nf)-1)
        support,constant=form(mask)
        emitted.extend(f"CX q{a} q{q}" for a in sorted(support))
        if constant:emitted.append(f"X q{q}")
        value=combine(f,mask);values[q]^=value|(value<<n)
    erasures=0
    for lineno,gate,qs in reversed(prefix):
        if gate=="CCX":
            a,b,t=qs
            if values[t] != values[a]&values[b]:
                raise ValueError(f"Regenerated cleanup fails exactly at source line {lineno}")
            # HMR kickback r*t and feedforward r*a*b cancel identically.
            emitted.extend((f"HMR q{t} b0",f"CZ q{a} q{b} if b0"))
            values[t]=0;erasures+=1
        else:
            emitted.append(lines[lineno]);advance(values,gate,qs,domain)
    expected=np.concatenate((current,previous))
    for j in range(5):
        for bit,q in enumerate(regs[f"word_{j}"]):
            assert values[q]==packed((expected[:,j]>>bit)&1), ("output",k,j,bit)
    assert all(values[q]==saved[q] for q in regs["selection"])
    assert all(not values[q] for q in range(128) if q not in word_all and q not in regs["selection"])
    candidate=kickmix.Circuit("\n".join(emitted)+"\n")
    old_stats=dict(original.operation_statistics());new_stats=dict(candidate.operation_statistics())
    report={"batch":k,"interface_features":nf,"prefix_ands":erasures,
            "old_terminal_products":len(products),"new_terminal_products":actual_paid,
            "source_kmb_sha256":sha(source/f"angle_k_{k}.kmb"),
            "source_canonical_sha256":hashlib.sha256(text.encode()).hexdigest(),
            "new_canonical_sha256":hashlib.sha256(str(candidate).encode()).hexdigest(),
            "old_num_ops":len(original),"new_num_ops":len(candidate),
            "old_operation_statistics":old_stats,"new_operation_statistics":new_stats,
            "exchange":exchange,"exact_addresses_per_direction":n,"exact_incoming_contexts":2,
            "measurement_phase_identities_checked":erasures,
            "exact_outputs_selection_and_scratch":True}
    return candidate,report

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",type=Path,required=True)
    p.add_argument("--actual",type=Path,required=True)
    p.add_argument("--runtime",type=Path,required=True)
    p.add_argument("--verifiers",type=Path,required=True)
    p.add_argument("--exchange-audit",type=Path,required=True)
    p.add_argument("--destination",type=Path,required=True)
    p.add_argument("--receipt",type=Path,required=True)
    p.add_argument("--batches",type=int,nargs="+",default=[2,3,4,6,8,12])
    a=p.parse_args();started=time.monotonic()
    sys.path[:0]=[str(a.runtime.resolve()),str(a.verifiers.resolve())]
    from dfthcsos.scoreinfra.circuits import read_circuit_family,recover_words_from_circuits
    words=np.load(a.actual,allow_pickle=False)["angle_words"]
    audit=json.loads(a.exchange_audit.read_text())
    exchanges={r["batch"]:r["pair_factor_exchange"]["new_pair_products"] for r in audit["loaders"]}
    if a.destination.exists():raise FileExistsError(a.destination)
    a.destination.mkdir(parents=True)
    shutil.copy2(a.source/"submission.npz",a.destination/"submission.npz")
    reports=[]
    for k in range(15):
        target=a.destination/f"angle_k_{k}.kmb"
        if k in a.batches:
            if not exchanges[k]:raise ValueError("No nonlinear exchange for selected batch")
            circuit,report=compile_one(a.source,words,k,exchanges[k][0])
            circuit.to_file(target,format="kmb")
            report["candidate_kmb_sha256"]=sha(target)
            reports.append(report)
            print(json.dumps({key:value for key,value in report.items() if key in
                  {"batch","prefix_ands","new_terminal_products","old_num_ops","new_num_ops"}}),flush=True)
        else:shutil.copy2(a.source/f"angle_k_{k}.kmb",target)
    family=read_circuit_family(a.destination)
    recovered,layout,paid=recover_words_from_circuits(
        family,num_vectors=len(words),num_angles=75,shots_per_address=2,seed=202612033)
    assert np.array_equal(recovered,words)
    result={"status":"PASS_EXACT_CHANGED_PRODUCT_BASIS_BUILD","candidate":str(a.destination.resolve()),
            "forward_angle_toffolis":paid/2,"num_qubits":max(c.num_qubits for c in family),
            "brot":layout.brot,"batch_size":layout.batch_size,
            "new_priced_gain_claimed":False,"source_words_sha256":sha(a.actual),
            "source_factorization_sha256":sha(a.source/"submission.npz"),
            "script_sha256":sha(__file__),"native_build_check_shots":2*len(words),
            "source_loader_reports":reports,"elapsed_seconds":time.monotonic()-started}
    a.receipt.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({key:value for key,value in result.items() if key!="source_loader_reports"}),flush=True)

if __name__=="__main__":
    main()

