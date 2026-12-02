"""One bounded COMM tensor search on the actual batch-2 multioutput block.

Uses the published Polytof optimizer, not a new rank algorithm. The source
block is represented as sum (a_i wedge b_i) tensor output_mask_i. Constant and
Boolean-square terms are free affine corrections. Every returned tensor is
checked independently, then checked again in the actual address algebra.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
import numpy as np
from product_quotient import XorSpace, combine, extract

UPSTREAM='https://github.com/ZIB-IOL/polytof'
UPSTREAM_REF='0dcac107d15adc34dc646242d222f21ae7d32699'

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def bits(v):
    while v:
        x=v&-v;yield x.bit_length()-1;v^=x

def tensor(terms):
    rows={}
    for u,v,w in terms:
        for i in bits(u):
            for j in bits(v):
                if i==j:continue
                key=(min(i,j),max(i,j))
                rows[key]=rows.get(key,0)^w
    return {k:v for k,v in rows.items() if v}

def flatten(terms):
    return np.array([[digit for term in terms for v in term
                      for digit in (v&((1<<64)-1),v>>64)]],dtype=np.uint64)

def unflatten(row):
    assert len(row)%6==0
    for offset in range(0,len(row),6):
        term=tuple(int(row[offset+j])|(int(row[offset+j+1])<<64) for j in (0,2,4))
        u,v,w=term
        if u and v and u!=v and w:yield term

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,required=True);p.add_argument('--actual',type=Path,required=True)
    p.add_argument('--runtime',type=Path,required=True);p.add_argument('--optimizer',type=Path,required=True)
    p.add_argument('--work',type=Path,required=True);p.add_argument('--receipt',type=Path,required=True)
    a=p.parse_args();sys.path.insert(0,str(a.runtime));started=time.monotonic()
    words=np.load(a.actual,allow_pickle=False)['angle_words']
    data=extract(a.source,words,2);f=data['base'];assert f[0]==(1<<len(words))-1
    terms=[(u>>1,v>>1,w) for (u,v),w in zip(data['controls'],data['masks'],strict=True)]
    terms=[t for t in terms if t[0] and t[1] and t[0]!=t[1] and t[2]]
    formal=tensor(terms);n=len(f)-1;nout=35;ident=9002
    if a.work.exists():raise FileExistsError(a.work)
    (a.work/'data/tensors').mkdir(parents=True);(a.work/'data/cpd/comm').mkdir(parents=True)
    tpath=a.work/f'data/tensors/{ident}.npy';seedpath=a.work/f'data/cpd/comm/{ident}-{len(terms):05d}.npy'
    triples=[(n,n,nout)]+[(i,j,k) for (i,j),w in sorted(formal.items()) for k in bits(w)]
    np.save(tpath,np.array(triples,dtype=np.int64));np.save(seedpath,flatten(terms))
    cmd=[str(a.optimizer.resolve()),str(ident),'--continue','--reduce','--fgs','--plus','--verify',
         '--save','--log','-t','1','-m','32','-s','4','-f','100000','-p','5000','-r','1000']
    run=subprocess.run(cmd,cwd=a.work,text=True,capture_output=True,check=False)
    (a.work/'optimizer.log').write_text(run.stdout+run.stderr)
    if run.returncode:raise RuntimeError(run.stdout+run.stderr)
    pools=sorted((a.work/'data/cpd/comm').glob(f'{ident}-*.npy'),key=lambda q:int(q.stem.split('-')[1]))
    best=pools[0];schemes=np.load(best,allow_pickle=False)
    checks=[];old_values=[0]*nout
    for truth,w in zip(data['products'],data['masks'],strict=True):
        for j in bits(w):old_values[j]^=truth
    fspace=XorSpace(f)
    for row in schemes:
        candidate=list(unflatten(row));assert tensor(candidate)==formal
        new_values=[0]*nout
        for u,v,w in candidate:
            val=combine(f,u<<1)&combine(f,v<<1)
            for j in bits(w):new_values[j]^=val
        affine=[]
        for x,y in zip(old_values,new_values,strict=True):
            remainder,label=fspace.reduce(x^y);assert not remainder
            assert combine(f,label)==x^y;affine.append(hex(label))
        checks.append({'products':len(candidate),'formal_quadratic_equality':True,
                       'exact_1219_address_affine_correction':affine})
    match=re.search(r'^Seed: (\d+)$',run.stdout,re.M)
    result={'status':'EXACT_BOUNDED_COUPLED_SEARCH','new_priced_gain_claimed':False,
            'upstream_repository':UPSTREAM,'upstream_tree_ref':UPSTREAM_REF,
            'optimizer_binary_sha256':sha(a.optimizer),'optimizer_source_root':str(a.optimizer.parent.parent.resolve()),
            'source_loader_kmb_sha256':sha(a.source/'angle_k_2.kmb'),'actual_npz_sha256':sha(a.actual),
            'adapter_sha256':sha(__file__),'command':cmd,'random_seed':int(match.group(1)) if match else None,
            'batch':2,'interface_variables':n,'output_bits':nout,'source_products':len(terms),'prefix_ands':82,
            'best_products':min(x['products'] for x in checks),'tensor_sha256':sha(tpath),
            'seed_pool_sha256':sha(seedpath),'best_pool_path':str(best.resolve()),'best_pool_sha256':sha(best),
            'optimizer_log_sha256':sha(a.work/'optimizer.log'),'exact_candidate_checks':checks,
            'elapsed_seconds':time.monotonic()-started,
            'scope':'One bounded source-seeded quadratic-tensor heuristic; no global optimum or circuit gain unless independently compiled and whole-family priced.'}
    a.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='exact_candidate_checks'},indent=2))
if __name__=='__main__':main()
