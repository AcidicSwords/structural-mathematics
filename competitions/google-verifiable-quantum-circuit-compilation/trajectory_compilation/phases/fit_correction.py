"""Price a new source-available input-bit rotation against synthesis slack.

A rotation can pay for itself by increasing the smallest remaining tolerance
and thereby reducing synthesis cost of every rotation. Floating discovery is
not acceptance: a positive proposal needs exact dyadic and all-record replay.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import math
from pathlib import Path
import time

import numpy as np
from scipy.optimize import linprog

SCALE_BITS=44
BASE_PAID=1433.249755481335+4.499563854616251/4

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def rotation_cost(number,margin):
    if margin<=0:return float('inf')
    eps=math.pi*margin/(2**SCALE_BITS*number)
    return number*(0.56*math.log2(1/eps)+5.3)/4

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--receipt',type=Path,required=True)
    a=p.parse_args();started=time.monotonic()
    provenance=json.loads((a.work/'feature_receipt.json').read_text())
    source=a.work/'actual_phase_features.npz';assert sha(source)==provenance['artifact_sha256']
    data=np.load(source);features=data['features'];n,k=features.shape
    error=data['error_units'].astype(float)/float(1<<(64-SCALE_BITS))
    tolerance=data['tolerance_units'].astype(float)/float(1<<(64-SCALE_BITS))
    baseline_margin=float(np.min(tolerance-np.abs(error)))
    baseline=36*(BASE_PAID+rotation_cost(k,baseline_margin))
    initial=set(range(min(n,2048)))|set(np.random.default_rng(2026120209).integers(0,n,4096).tolist())
    initial.update(np.argpartition(tolerance-np.abs(error),4096)[:4096].tolist())
    inputs=np.arange(1,n+1,dtype=np.uint32);results=[]
    for bit in range(22):
        h=((inputs>>bit)&1).astype(np.uint8);active=set(initial);attempts=[];accepted=None
        for iteration in range(20):
            indices=np.array(sorted(active),dtype=np.int64)
            matrix=np.column_stack([features[indices].astype(float),h[indices]])
            inequality=np.vstack([np.column_stack([matrix,np.ones(len(indices))]),np.column_stack([-matrix,np.ones(len(indices))])])
            rhs=np.r_[tolerance[indices]-error[indices],tolerance[indices]+error[indices]]
            objective=np.r_[np.zeros(k+1),-1.0]
            lp=linprog(objective,A_ub=inequality,b_ub=rhs,bounds=[(None,None)]*(k+1)+[(0,None)],method='highs',
                       options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
            attempt={'iteration':iteration,'constraints':len(indices)*2,'status':int(lp.status),'message':lp.message};attempts.append(attempt)
            if not lp.success:break
            delta=lp.x[:-1];margin=lp.x[-1]
            # The restricted-domain optimum is an upper bound on full-domain
            # slack. If even it cannot pay for this new rotation, stop.
            optimistic=36*(BASE_PAID+rotation_cost(k+1,margin))
            attempt.update(lp_margin=float(margin),optimistic_cost=float(optimistic))
            if optimistic>=baseline:
                attempt['pricing_stop']='The restricted-domain optimum cannot beat the baseline cost.';break
            residual=error+h*delta[-1]
            for start in range(0,n,65536):
                stop=min(n,start+65536);residual[start:stop]+=features[start:stop].astype(float)@delta[:k]
            slack=tolerance-np.abs(residual);actual=float(np.min(slack))
            attempt.update(complete_min_margin=actual)
            if actual>=margin-1e-6:
                accepted={'delta_scaled':delta.tolist(),'minimum_margin_scaled':actual,
                          'fine_rotation_count':k+1,'cost_prediction':36*(BASE_PAID+rotation_cost(k+1,actual)),
                          'complete_max_error_fraction':float(np.max(np.abs(residual)/tolerance))};break
            violation=margin-slack;candidates=np.argpartition(violation,-min(512,n))[-min(512,n):]
            added={int(v)for v in candidates if violation[v]>1e-7}-active
            if not added:break
            active.update(added)
        results.append({'input_bit':bit,'attempts':attempts,'accepted_discovery':accepted})
        print(json.dumps({'input_bit':bit,'accepted':accepted,'attempts':len(attempts),'optimistic_cost':attempts[-1].get('optimistic_cost')}),flush=True)
        a.receipt.write_text(json.dumps({'status':'FLOATING_DISCOVERY_ONLY','source_sha256':provenance['source_sha256'],
            'feature_receipt_sha256':sha(a.work/'feature_receipt.json'),'artifact_sha256':sha(source),'script_sha256':sha(__file__),
            'scale_bits':SCALE_BITS,'input_count':n,'baseline_margin_scaled':baseline_margin,'baseline_cost_prediction':baseline,
            'results':results,'elapsed_seconds':time.monotonic()-started,
            'scope':'Floating full-domain discovery when promising; restricted-domain numerical upper bounds otherwise. Not an exact lower-bound theorem or accepted candidate.'},indent=2)+'\n')

if __name__=='__main__':main()
