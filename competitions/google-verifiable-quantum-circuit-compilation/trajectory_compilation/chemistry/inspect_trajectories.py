"""Inspect exact two-direction source trajectories before nonlinear resynthesis."""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

import numpy as np

HERE=Path(__file__).resolve().parent
COMPETITION=HERE.parents[1]
sys.path.insert(0,str(COMPETITION/"structure_transport/chemistry"))
from scan_reachable_linearizations import canonical, packed, parse
sys.path.insert(0,str(COMPETITION/"observer_compilation/chemistry"))
from feature_boundary import XorSpace

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def inspect(source, words, batch):
    text=canonical(source/f"angle_k_{batch}.kmb")
    regs,ops=parse(text)
    n=len(words)
    one=(1<<n)-1
    both=(1<<(2*n))-1
    previous=words[:,5*(batch-1):5*batch] if batch else np.zeros((n,5),dtype=np.int64)
    current=words[:,5*batch:5*batch+5]
    incoming=np.concatenate((previous,current))
    expected=np.concatenate((current,previous))
    values=[0]*128
    for digit,q in enumerate(regs["selection"]):
        v=packed((np.arange(n)>>digit)&1)
        values[q]=v|(v<<n)
    wq=[]
    for j in range(5):
        for digit,q in enumerate(regs[f"word_{j}"]):
            values[q]=packed((incoming[:,j]>>digit)&1)
            wq.append(q)
    counts=Counter()
    paid_truths=[]
    for lineno,name,qs in ops:
        if name=="X":
            values[qs[0]]^=both
        elif name=="CX":
            values[qs[1]]^=values[qs[0]]
        elif name=="SWAP":
            a,b=qs
            values[a],values[b]=values[b],values[a]
        elif name=="HMR":
            values[qs[0]]=0
        elif name=="CCX":
            a,b,t=qs
            stable_a=(values[a]&one)==values[a]>>n
            stable_b=(values[b]&one)==values[b]>>n
            product=values[a]&values[b]
            stable_product=(product&one)==product>>n
            counts[f"controls_stable_{int(stable_a)+int(stable_b)}"]+=1
            counts["output_target" if t in wq else "scratch_target"]+=1
            counts["product_stable" if stable_product else "product_contextual"]+=1
            paid_truths.append(product&one)
            values[t]^=product
    for j in range(5):
        for digit,q in enumerate(regs[f"word_{j}"]):
            assert values[q]==packed((expected[:,j]>>digit)&1)
    delta=current^previous
    delta_cols=[packed((delta[:,j]>>bit)&1) for j in range(5) for bit in range(7)]
    input_cols=[packed((incoming[:,j]>>bit)&1) for j in range(5) for bit in range(7)]
    counts["delta_rank"]=len(XorSpace(delta_cols).rows)
    counts["incoming_word_rank"]=len(XorSpace(input_cols).rows)
    counts["paid_truth_rank"]=len(XorSpace(paid_truths).rows)
    return {"batch":batch,"source_sha256":digest(source/f"angle_k_{batch}.kmb"),**counts}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",type=Path,required=True)
    p.add_argument("--actual",type=Path,required=True)
    p.add_argument("--runtime",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    sys.path.insert(0,str(a.runtime))
    with np.load(a.actual,allow_pickle=False) as z:
        words=z["angle_words"].copy()
    rows=[inspect(a.source,words,k) for k in range(15)]
    result={"source":str(a.source.resolve()),"actual_npz_sha256":digest(a.actual),
            "script_sha256":digest(__file__),"loaders":rows}
    a.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(rows,indent=2))

if __name__=="__main__":
    main()

