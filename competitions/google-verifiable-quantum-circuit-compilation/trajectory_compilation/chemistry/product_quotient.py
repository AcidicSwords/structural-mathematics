"""Search changed nonlinear products in the actual finite-address quotient.

The old products are only coordinates. A new product a*b is admitted when its
truth table is exactly an affine combination of the available interface
features and old products on all legal addresses. Direct replacements may
combine only old products with one common complete output mask. This is an
exact nonlinear re-factorization test, not unchanged-feature deletion.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import itertools
import json
from pathlib import Path
import sys
import time

import numpy as np

HERE=Path(__file__).resolve().parent
COMPETITION=HERE.parents[1]
sys.path.insert(0,str(COMPETITION/"structure_transport/chemistry"))
from scan_reachable_linearizations import canonical, packed, parse
sys.path.insert(0,str(COMPETITION/"observer_compilation/chemistry"))
from feature_boundary import XorSpace

def kernel(columns):
    pivots={}
    relations=[]
    for j,col in enumerate(columns):
        label=1<<j
        while col:
            top=col.bit_length()-1
            if top not in pivots:
                pivots[top]=(col,label)
                break
            x,y=pivots[top]
            col^=x
            label^=y
        if not col:
            relations.append(label)
    return relations

def combine(columns,mask):
    out=0
    while mask:
        bit=mask&-mask
        out^=columns[bit.bit_length()-1]
        mask^=bit
    return out

def extract(source,words,k):
    n=len(words); one=(1<<n)-1; both=(1<<(2*n))-1
    previous=words[:,5*(k-1):5*k] if k else np.zeros((n,5),dtype=np.int64)
    incoming=np.concatenate((previous,words[:,5*k:5*k+5]))
    text=canonical(source/f"angle_k_{k}.kmb")
    regs,ops=parse(text)
    values=[0]*128; labels=[0]*128
    for i,q in enumerate(regs["selection"]):
        v=packed((np.arange(n)>>i)&1)
        values[q]=v|(v<<n)
    outputs=[q for j in range(5) for q in regs[f"word_{j}"]]
    for j in range(5):
        for i,q in enumerate(regs[f"word_{j}"]):
            values[q]=packed((incoming[:,j]>>i)&1)
    base=None; products=[]; controls=[]; source_lines=[]
    for lineno,g,qs in ops:
        if g=="X":values[qs[0]]^=both
        elif g=="CX":
            a,t=qs;values[t]^=values[a];labels[t]^=labels[a]
        elif g=="SWAP":
            a,b=qs;values[a],values[b]=values[b],values[a];labels[a],labels[b]=labels[b],labels[a]
        elif g=="HMR":values[qs[0]]=0;labels[qs[0]]=0
        elif g=="CCX":
            a,b,t=qs
            if t in outputs:
                if base is None:
                    # The prefix may be inside a free affine conjugation.
                    # These exact current wires remain a valid linear interface.
                    candidates=[one]
                    wires=[-1]
                    for q,v in enumerate(values):
                        if v and (v&one)==v>>n:
                            candidates.append(v&one);wires.append(q)
                    span=XorSpace(candidates)
                    # Keep only independent columns, represented by actual wires.
                    base=[];base_wires=[]; temp=XorSpace([])
                    for v,q in zip(candidates,wires):
                        if temp.reduce(v)[0]:
                            base.append(v);base_wires.append(q);temp=XorSpace(base)
                    base_space=XorSpace(base)
                assert not labels[a] and not labels[b], "Output product used nonlinearly"
                va,vb=values[a]&one,values[b]&one
                assert values[a]>>n==va and values[b]>>n==vb
                assert not base_space.reduce(va)[0] and not base_space.reduce(vb)[0], "Feature not in first-output interface"
                controls.append((base_space.reduce(va)[1],base_space.reduce(vb)[1]))
                products.append(va&vb)
                source_lines.append(lineno)
                labels[t]^=1<<(len(products)-1)
            elif base is not None:
                raise ValueError("This loader changes the nonlinear cache after its first output product")
            values[t]^=values[a]&values[b]
    masks=[]
    for i in range(len(products)):
        masks.append(sum(((labels[q]>>i)&1)<<j for j,q in enumerate(outputs)))
    assert all(masks)
    return {"base":base,"base_wires":base_wires,"products":products,"controls":controls,
            "masks":masks,"source_lines":source_lines,"source_sha256":hashlib.sha256(text.encode()).hexdigest()}

def search(data):
    f=data["base"];p=data["products"];nf=len(f);np_=len(p)
    space=XorSpace(f+p)
    assert len(space.rows)==nf+np_, "Coordinate model requires independent old products modulo interface"
    groups={}
    for i,mask in enumerate(data["masks"]):
        groups[mask]=groups.get(mask,0)|(1<<i)
    controls=set(itertools.chain.from_iterable(data["controls"]))
    controls.update(a^b for a,b in data["controls"])
    controls.update(1<<i for i in range(nf))
    reports=[]; replacements=[]; dictionary={}
    allp=(1<<np_)-1
    for aform in sorted(controls):
        avalue=combine(f,aform)
        projected=[space.reduce(avalue & b) for b in f]
        relations=kernel([x[0] for x in projected])
        p_labels=[combine([x[1] for x in projected],v)>>nf for v in relations]
        nontrivial=[(v,l) for v,l in zip(relations,p_labels) if l]
        if not nontrivial:continue
        outspace=XorSpace([l for _,l in nontrivial])
        reports.append(len(outspace.rows))
        for v,l in nontrivial:
            dictionary.setdefault(l,(aform,v,combine([x[1] for x in projected],v)&((1<<nf)-1)))
        # A whole common-output group is one observable. Search product
        # changes only after projecting away all other output classes.
        for mask,group in groups.items():
            if group.bit_count()<2:continue
            rel=kernel([l & (allp^group) for l in p_labels])
            useful=[]
            for comb in rel:
                label=combine(p_labels,comb)
                if label.bit_count()>1:
                    bform=combine(relations,comb)
                    full=combine([x[1] for x in projected],bform)
                    assert full>>nf==label and not(label&~group)
                    assert (avalue&combine(f,bform))==combine(f+p,full)
                    useful.append((label.bit_count(),label,bform,full&((1<<nf)-1)))
            if useful:
                weight,label,bform,linear=max(useful)
                replacements.append({"savings":weight-1,"product_indices":[i for i in range(np_) if label>>i&1],
                                     "a":hex(aform),"b":hex(bform),"linear_correction":hex(linear),
                                     "output_mask":hex(mask)})
    return {"interface_rank":nf,"old_output_products":np_,
            "distinct_output_masks":len(groups),"output_mask_multiplicity":dict(Counter(x.bit_count() for x in groups.values())),
            "candidate_left_factors":len(controls),"nontrivial_factor_fibers":len(reports),
            "factor_fiber_rank_histogram":dict(Counter(reports)),
            "new_product_directions":sum(l.bit_count()>1 for l in dictionary),
            "dictionary_size":len(dictionary),"direct_replacements":replacements}

def pair_search(data):
    """All 35 rank-two wedges in the four controls of each source pair.

    Products differing by a square differ by an available affine form because
    Boolean pointwise functions satisfy a*a=a. Each two-dimensional subspace
    has three possible nonzero factor pairs, equivalent modulo affine terms.
    """
    f=data["base"]; products=data["products"]; forms=data["controls"]
    space=XorSpace(f)
    wedges=[]
    for u in range(1,16):
        for v in range(u+1,16):
            if v>u^v:continue
            coefficients=0
            for index,(i,j) in enumerate(itertools.combinations(range(4),2)):
                coefficients |= (((u>>i&1)&(v>>j&1)) ^ ((u>>j&1)&(v>>i&1))) << index
            wedges.append((u,v,coefficients))
    assert len(wedges)==35
    truth={v:combine(f,v) for pair in forms for v in pair}
    cache={}
    def polar(a,b):
        if a==b:return 0
        key=(min(a,b),max(a,b))
        if key not in cache:cache[key]=space.reduce(truth[a]&truth[b])[0]
        return cache[key]
    edges=[]
    adjacency=[set() for _ in products]
    for i,j in itertools.combinations(range(len(products)),2):
        controls=(*forms[i],*forms[j])
        cross=[polar(controls[a],controls[b]) for a,b in itertools.combinations(range(4),2)]
        target=cross[0]^cross[5]
        for u,v,coefficients in wedges:
            if combine(cross,coefficients)!=target:continue
            left=combine(controls,u);right=combine(controls,v)
            correction=(combine(f,left)&combine(f,right))^products[i]^products[j]
            residual,label=space.reduce(correction)
            assert not residual and combine(f,label)==correction
            edges.append({"i":i,"j":j,"a":hex(left),"b":hex(right),"linear_correction":hex(label)})
            adjacency[i].add(j);adjacency[j].add(i)
            break
    components=[]; remaining=set(range(len(products)))
    while remaining:
        start=min(remaining);todo=[start];component=set()
        while todo:
            a=todo.pop()
            if a in component:continue
            component.add(a);todo.extend(adjacency[a]-component)
        remaining-=component;components.append(sorted(component))
    candidates=[]
    for component in components:
        relations=kernel([data["masks"][i] for i in component])
        for relation in relations:
            support={component[j] for j in range(len(component)) if relation>>j&1}
            todo=[min(support)];seen=set()
            while todo:
                a=todo.pop()
                if a in seen:continue
                seen.add(a);todo.extend((adjacency[a]&support)-seen)
            if seen==support:candidates.append(sorted(support))
    return {"source_pairs":len(products)*(len(products)-1)//2,
            "rank_two_wedges_per_pair":35,"new_pair_products":edges,
            "component_sizes":sorted(map(len,components),reverse=True),
            "connected_zero_output_dependencies":candidates}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",type=Path,required=True)
    p.add_argument("--actual",type=Path,required=True)
    p.add_argument("--runtime",type=Path,required=True)
    p.add_argument("--batches",type=int,nargs="+",default=[2,3,4,6,8,9,10,12,13,14])
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args();sys.path.insert(0,str(a.runtime))
    words=np.load(a.actual,allow_pickle=False)["angle_words"]
    results=[]
    for k in a.batches:
        start=time.monotonic()
        data=extract(a.source,words,k)
        result={"batch":k,**search(data),"pair_factor_exchange":pair_search(data)}
        result["seconds"]=time.monotonic()-start
        results.append(result)
        print(json.dumps({key:value for key,value in result.items() if key not in {"direct_replacements","pair_factor_exchange"}}),flush=True)
        print(json.dumps({"batch":k,**{key:value for key,value in result["pair_factor_exchange"].items() if key!="new_pair_products"},"pair_product_count":len(result["pair_factor_exchange"]["new_pair_products"])}),flush=True)
    a.output.write_text(json.dumps({"status":"EXACT_PRODUCT_QUOTIENT_SEARCH","loaders":results},indent=2)+"\n")
if __name__=="__main__":
    main()

