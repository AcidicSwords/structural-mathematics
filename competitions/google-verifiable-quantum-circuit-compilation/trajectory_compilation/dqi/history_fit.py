"""Discover trajectory-enforced affine relations in an actual quadratic block.

All equations are checked on held-out native trajectories, but this program
does not certify a replacement on all inputs.  Its output is a source-proof
obligation, never an automatic circuit splice.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import sys
import numpy as np

COMPETITION=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(COMPETITION/'dqi_research'))
from native_pencils import Basis,canonical_rows,positions


def extract(path):
    rows=[1<<i for i in range(900)];inv=rows.copy();terms=[];taint=[0]*900
    for line in path.read_bytes().splitlines():
        t=line.split();q=[int(x[1:])for x in t[1:]]
        if t[0]==b'CX'and len(q)==2:
            a,b=q;rows[b]^=rows[a];inv[a]^=inv[b];taint[b]^=taint[a]
        elif t[0]==b'CCX'and len(q)==3:
            a,b,c=q
            assert not taint[a]and not taint[b],'Nonlinear input to candidate product'
            taint[c]^=1<<len(terms);terms.append((rows[a],rows[b],inv[c]))
        else:raise ValueError(line)
    output=Basis(canonical_rows([w for _,_,w in terms]))
    return terms,output


def combo(rows,mask):
    v=0
    for i in positions(mask):v^=rows[i]
    return v


class LabeledBasis:
    def __init__(self):self.pivots={}
    def reduce(self,value):
        tag=0
        while value:
            p=value.bit_length()-1
            if p not in self.pivots:break
            row,label=self.pivots[p];value^=row;tag^=label
        return value,tag
    def add(self,value,label):
        r,t=self.reduce(value)
        if r:self.pivots[r.bit_length()-1]=(r,t^label)
        return r,t^label


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('block',type=Path);p.add_argument('states',type=Path)
    p.add_argument('--shots',type=int,default=1536);p.add_argument('--train',type=int,default=960)
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();raw=a.states.read_bytes();stride=(a.shots+7)//8
    if len(raw)!=900*stride:raise ValueError('Wrong native state capture size')
    rows=[int.from_bytes(raw[i*stride:(i+1)*stride],'little')for i in range(900)]
    terms,out=extract(a.block);quadratic=[0]*len(out.raw)
    for u,v,w in terms:
        product=combo(rows,u)&combo(rows,v)
        for i in positions(out.coordinates(w)):quadratic[i]^=product
    affine=[(1<<a.shots)-1]+rows;train=(1<<a.train)-1
    basis=LabeledBasis()
    for i,row in enumerate(affine):basis.add(row&train,1<<i)
    quotient=LabeledBasis();relations=[]
    reductions=[]
    for i,row in enumerate(quadratic):
        residual,label=basis.reduce(row&train);reductions.append(label)
        rem,qt=quotient.add(residual,1<<i)
        if rem:continue
        lin=combo(reductions,qt)
        discrepancy=combo(quadratic,qt)^combo(affine,lin)
        relations.append({'quadratic_combination_hex':hex(qt),'affine_input_combination_hex':hex(lin),
                          'heldout_errors':(discrepancy>>a.train).bit_count(),
                          'training_errors':(discrepancy&train).bit_count(),
                          'affine_term_count':lin.bit_count()})
    report={'scope':'Finite native-trajectory relation discovery; requires a separate all-input source proof',
            'block_sha256':hashlib.sha256(a.block.read_bytes()).hexdigest(),
            'state_sha256':hashlib.sha256(raw).hexdigest(),'shots':a.shots,'train':a.train,
            'entry_affine_rank_with_constant':len(basis.pivots),
            'ambient_quadratic_output_directions':len(quadratic),
            'new_quadratic_directions_mod_entry_affine_span':len(quotient.pivots),
            'relations':relations}
    a.output.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))


if __name__=='__main__':main()
