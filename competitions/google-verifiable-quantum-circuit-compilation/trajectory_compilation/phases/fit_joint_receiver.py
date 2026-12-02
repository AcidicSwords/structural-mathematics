"""Discover cheaper phase features on the actual complete input chart.

Floating optimization proposes coefficients. Emission must be followed by
independent exact full-input and all-record checks and native cost evaluation.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import hashlib
from itertools import combinations
import json
from pathlib import Path
import time

import numpy as np
from scipy.optimize import linprog

SCALE_BITS=44

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--receipt',type=Path,required=True)
    p.add_argument('--triadic',action='store_true')
    p.add_argument('--zero-constant',action='store_true')
    a=p.parse_args();started=time.monotonic()
    provenance=json.loads((a.work/'feature_receipt.json').read_text())
    source=a.work/'actual_phase_features.npz';assert sha(source)==provenance['artifact_sha256']
    data=np.load(source);features=data['features'];n,k=features.shape
    error=data['error_units'].astype(float)/float(1<<(64-SCALE_BITS))
    tolerance=data['tolerance_units'].astype(float)/float(1<<(64-SCALE_BITS))
    alpha=[]
    for row in provenance['fine_rotations']:
        value=Fraction(row['turns']);value-=int(value+Fraction(1,2));alpha.append(value)
    near=sorted(range(k),key=lambda j:abs(alpha[j]))[:4]
    initial=set(range(min(n,2048)))|set(np.random.default_rng(2026120208).integers(0,n,4096).tolist())
    initial.update(np.argpartition(tolerance-np.abs(error),4096)[:4096].tolist())
    results=[]
    proposals=[]
    if a.triadic:
        for target in near:
          for control_a,control_b in combinations([v for v in near if v!=target],2):
            for complement_a in [0,1]:
              for complement_b in [0,1]:
                dropped=near[0] if target!=near[0] else near[1]
                proposals.append((target,dropped,{'op':'xor_and','target':target,
                    'control_a':control_a,'control_b':control_b,
                    'complement_a':complement_a,'complement_b':complement_b}))
    else:
        for i,j in combinations(near,2):
          for op in ['xor','and','or','and_not','not_and']:
            proposals.append((i,j,{'op':op}))
    for i,j,descriptor in proposals:
        op=descriptor['op']
        if op=='xor_and':
            h=features[:,i]^((features[:,descriptor['control_a']]^descriptor['complement_a'])
                            &(features[:,descriptor['control_b']]^descriptor['complement_b']))
        elif op=='and_not':h=features[:,i]&(features[:,j]^1)
        elif op=='not_and':h=(features[:,i]^1)&features[:,j]
        else:h={'xor':np.bitwise_xor,'and':np.bitwise_and,'or':np.bitwise_or}[op](features[:,i],features[:,j])
        active=set(initial);attempts=[];accepted=None
        for iteration in range(20):
            indices=np.array(sorted(active),dtype=np.int64)
            matrix=np.column_stack([features[indices].astype(float),h[indices],np.ones(len(indices))])
            inequality=np.vstack([np.column_stack([matrix,np.ones(len(indices))]),np.column_stack([-matrix,np.ones(len(indices))])])
            rhs=np.r_[tolerance[indices]-error[indices],tolerance[indices]+error[indices]]
            bounds=[(None,None)]*(k+2)+[(0,None)]
            if a.zero_constant:bounds[k+1]=(0,0)
            for index in [i,j]:
                fixed=float(-alpha[index]*(1<<SCALE_BITS));bounds[index]=(fixed,fixed)
            objective=np.r_[np.zeros(k+2),-1.0]
            lp=linprog(objective,A_ub=inequality,b_ub=rhs,bounds=bounds,method='highs',
                       options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
            attempt={'iteration':iteration,'constraints':len(indices)*2,'status':int(lp.status),'message':lp.message};attempts.append(attempt)
            if not lp.success:break
            delta=lp.x[:-1];margin=lp.x[-1];residual=error+delta[-1]+h*delta[-2]
            for start in range(0,n,65536):
                stop=min(n,start+65536);residual[start:stop]+=features[start:stop].astype(float)@delta[:k]
            slack=tolerance-np.abs(residual);actual=float(np.min(slack))
            attempt.update(lp_margin=float(margin),complete_min_margin=actual)
            if actual>=margin-1e-6:
                accepted={'delta_scaled':delta.tolist(),'minimum_margin_scaled':actual,
                          'fine_rotation_count':k-2+int(abs(delta[-2])>1e-8)+int(abs(delta[-1])>1e-8),
                          'complete_max_error_fraction':float(np.max(np.abs(residual)/tolerance))}
                break
            violation=margin-slack
            candidates=np.argpartition(violation,-min(512,n))[-min(512,n):]
            added={int(v)for v in candidates if violation[v]>1e-7}-active
            if not added:break
            active.update(added)
        row={'dropped_indices':[i,j],'new_boolean_feature':descriptor,'attempts':attempts,'accepted_discovery':accepted};results.append(row)
        print(json.dumps({'drop':[i,j],'feature':op,'accepted':accepted is not None,'margin':None if accepted is None else accepted['minimum_margin_scaled'],'fine':None if accepted is None else accepted['fine_rotation_count'],'iterations':len(attempts)}),flush=True)
        report={'status':'FLOATING_DISCOVERY_ONLY','source_sha256':provenance['source_sha256'],
                'feature_receipt_sha256':sha(a.work/'feature_receipt.json'),'artifact_sha256':sha(source),
                'script_sha256':sha(__file__),'scale_bits':SCALE_BITS,'input_count':n,
                'zero_constant':a.zero_constant,'triadic':a.triadic,'results':results,
                'elapsed_seconds':time.monotonic()-started,
                'scope':'New Boolean phase-feature proposals only; no physical availability, exact acceptance, or cost gain follows from a numerical fit.'}
        a.receipt.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
