"""Measure exact quadratic information carried by the actual incoming words.

All 1219 addresses and both legal incoming word states are included. Membership
is only a representation certificate, never by itself a reversible circuit or
resource saving: liveness, nonlinear generation, and erasure remain obligations.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
import numpy as np

from compile_interface import initial_values, advance
from product_quotient import XorSpace, canonical, packed, parse

class IncrementalSpace:
    def __init__(self):
        self.rows={}; self.ncolumns=0
    def add(self,value):
        label=1<<self.ncolumns; self.ncolumns+=1
        while value:
            p=value.bit_length()-1
            if p not in self.rows:
                self.rows[p]=(value,label)
                return True
            row,coeff=self.rows[p];value^=row;label^=coeff
        return False
    def reduce(self,value):
        label=0;residual=0
        while value:
            p=value.bit_length()-1
            if p not in self.rows:
                residual^=1<<p;value^=1<<p
            else:
                row,coeff=self.rows[p];value^=row;label^=coeff
        return residual,label

class QuadraticClosure:
    def __init__(self):
        self.linear=IncrementalSpace();self.quadratic=IncrementalSpace()
        self.functions=[];self.monomials=[]
    def add(self,value):
        if not self.linear.add(value):return False
        j=len(self.functions)
        for i,f in enumerate(self.functions):
            self.monomials.append((i,j));self.quadratic.add(f&value)
        self.monomials.append((j,j));self.quadratic.add(value)
        self.functions.append(value)
        return True
    def quadratic_rank(self,expr):
        n=len(self.functions);rows=[0]*n
        for k,(i,j) in enumerate(self.monomials):
            if i!=j and expr>>k&1:rows[i]^=1<<j;rows[j]^=1<<i
        return len(XorSpace(rows).rows)//2

def probe(source,words,k):
    started=time.monotonic();text=canonical(source/f'angle_k_{k}.kmb');regs,ops=parse(text)
    values,previous,current=initial_values(words,regs,k)
    n=len(words);domain=(1<<(2*n))-1
    delta=current^previous
    targets=[]
    for j in range(5):
        for b in range(6):
            v=packed((delta[:,j]>>b)&1);targets.append(v|(v<<n))
    contextual=QuadraticClosure();stable=QuadraticClosure()
    contextual.add(domain);stable.add(domain)
    for v in values:
        if v:
            contextual.add(v)
            if v>>n==v&((1<<n)-1):stable.add(v)
    # Include all stable linear combinations, in particular the five Gray-cache
    # directions, before adding any paid nonlinear feature.
    for j in range(5):
        v=values[regs[f'word_{j}'][5]]^values[regs[f'word_{j}'][6]]
        stable.add(v)
    output=set(q for j in range(5) for q in regs[f'word_{j}'])
    snapshots=[]
    def record(count):
        row={'prefix_ands':count,'contextual_linear_rank':len(contextual.functions),
             'stable_linear_rank':len(stable.functions)}
        for name,c in [('contextual',contextual),('stable',stable)]:
            reduced=[c.quadratic.reduce(v) for v in targets]
            row[name+'_quadratic_rank']=len(c.quadratic.rows)
            row[name+'_uncovered_output_rank']=len(XorSpace([v for v,_ in reduced]).rows)
            row[name+'_covered_planes']=sum(not v for v,_ in reduced)
            if all(not v for v,_ in reduced):
                row[name+'_independent_plane_and_upper_bound']=sum(c.quadratic_rank(e) for _,e in reduced)
        snapshots.append(row)
        print(json.dumps({'batch':k,**row}),flush=True)
    record(0);count=0
    for _,gate,qs in ops:
        if gate=='CCX' and qs[-1] in output:break
        if gate=='CCX':
            count+=1
            v=values[qs[0]]&values[qs[1]]
            contextual.add(v);stable.add(v)
        advance(values,gate,qs,domain)
        if gate=='CCX' and (count%5==0):record(count)
    if snapshots[-1]['prefix_ands']!=count:record(count)
    return {'batch':k,'source_kmb_sha256':hashlib.sha256((source/f'angle_k_{k}.kmb').read_bytes()).hexdigest(),
            'snapshots':snapshots,'elapsed_seconds':time.monotonic()-started}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',required=True,type=Path);p.add_argument('--actual',required=True,type=Path)
    p.add_argument('--runtime',required=True,type=Path);p.add_argument('--output',required=True,type=Path)
    p.add_argument('--batches',nargs='+',type=int,default=[2])
    a=p.parse_args();sys.path.insert(0,str(a.runtime));words=np.load(a.actual,allow_pickle=False)['angle_words']
    result={'status':'EXACT_QUADRATIC_REPRESENTATION_PROBE','gain_claimed':False,
            'actual_npz_sha256':hashlib.sha256(a.actual.read_bytes()).hexdigest(),
            'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'loaders':[probe(a.source,words,k) for k in a.batches]}
    a.output.write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
