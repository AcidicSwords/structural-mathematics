"""Find exact native field multiplication tensors behind arbitrary CNOT bases.

This script is deliberately conservative: a window whose Toffoli control uses
an earlier nonlinear term is rejected by this extractor, not labelled linear.
"""
from __future__ import annotations
from collections import deque
import hashlib
from itertools import islice
import json
from pathlib import Path
import sys
import argparse

COMPETITION = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(COMPETITION/'dqi_research'))
from native_pencils import Basis, canonical_rows, positions, inverse, compose


def tensor(lines):
    linear=[1<<i for i in range(900)]
    nonlinear=[0]*900
    invcols=linear.copy()
    terms=[]
    for line in lines:
        t=line.split();q=[int(v[1:]) for v in t[1:]]
        if t[0]==b'CX' and len(q)==2:
            a,b=q;linear[b]^=linear[a];nonlinear[b]^=nonlinear[a]
            invcols[a]^=invcols[b]
        elif t[0]==b'CCX' and len(q)==3:
            a,b,c=q
            if nonlinear[a] or nonlinear[b]:
                return {'bilinear':False,'first_nonlinear_control_after_terms':len(terms)}
            nonlinear[c]^=1<<len(terms)
            terms.append((linear[a],linear[b],invcols[c]))
        else:raise ValueError(line)
    bases=[Basis(canonical_rows([t[j] for t in terms])) for j in range(3)]
    dims=list(map(lambda b:len(b.raw),bases))
    r={'bilinear':True,'dimensions':dims,'terms':len(terms)}
    joint=Basis(bases[0].raw+bases[1].raw)
    r['joint_input_rank']=len(joint.raw)
    r['input_intersection_rank']=dims[0]+dims[1]-len(joint.raw)
    if dims!=[24,24,24]:return r
    if any((u&w).bit_count()&1 for u in bases[0].raw+bases[1].raw for w in bases[2].raw):
        r['simple_accumulator']=False;return r
    r['simple_accumulator']=True
    matrices=[[0]*24 for _ in range(24)]
    for u,v,w in terms:
        a,b,c=[z.coordinates(x)for z,x in zip(bases,(u,v,w))]
        for i in positions(c):
            for j in positions(a):matrices[j][i]^=b
    try:base_inv=inverse(matrices[0])
    except StopIteration:r['invertible_first_slice']=False;return r
    r['invertible_first_slice']=True
    mats=[compose(base_inv,m)for m in matrices]
    r['normalized_slices_commute']=all(compose(a,b)==compose(b,a)for i,a in enumerate(mats)for b in mats[:i])
    if r['normalized_slices_commute']:
        flat=[sum(row<<(24*i)for i,row in enumerate(m))for m in mats]
        span=Basis(flat)
        r['normalized_slice_rank']=len(span.raw)
        r['normalized_slices_closed']=all(span.reduce(sum(row<<(24*i)for i,row in enumerate(compose(a,b))))[0]==0
                                        for a in mats for b in mats)
    return r


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path);p.add_argument('runs',type=Path)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--cache',type=Path)
    a=p.parse_args();runs=json.loads(a.runs.read_text())['large_runs']
    selected=[r for r in runs if r[2] in (105,126,198,210,252)]
    result=[];position=0
    with a.source.open('rb') as f:
        for first,last,n in selected:
            deque(islice(f,first-position-1),maxlen=0)
            lines=list(islice(f,last-first+1));position=last
            if a.cache:
                a.cache.mkdir(exist_ok=True,parents=True)
                (a.cache/f'block_{first}_{last}.kmx').write_bytes(b''.join(lines))
            report=tensor(lines)
            report.update(first_parent_kmx_line=first,last_parent_kmx_line=last,
                          ccx=n,sha256=hashlib.sha256(b''.join(lines)).hexdigest())
            result.append(report)
    report={'source_parent_kmb_sha256':'3fb3bafb43fe78f55c2d3f8b8ca996dd20738f177992cef3fca227b481ffcc0f',
            'scope':'Exact tensor classification of selected pure-CX/CCX windows; no reduction claimed',
            'windows':result}
    a.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__=='__main__':main()
