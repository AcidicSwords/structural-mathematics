"""Fit the actual compiled receiver, then separate against EVERY legal input.

This is floating discovery only. A feasible numerical point is never an
accepted quantum circuit: emit dyadic coefficients and invoke both unchanged
exact full-domain/all-record checkers afterward.
"""
from __future__ import annotations
import argparse
from fractions import Fraction
import hashlib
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
    p.add_argument('--minimum-drop',type=int,default=-1)
    a=p.parse_args();started=time.monotonic();provenance=json.loads((a.work/'feature_receipt.json').read_text())
    source=a.work/'actual_phase_features.npz';assert sha(source)==provenance['artifact_sha256']
    data=np.load(source);features=data['features'];n,k=features.shape
    denominator=float(1<<(64-SCALE_BITS))
    error=data['error_units'].astype(np.float64)/denominator
    tolerance=data['tolerance_units'].astype(np.float64)/denominator
    alpha=[]
    for row in provenance['fine_rotations']:
        value=Fraction(row['turns']);value-=int(value+Fraction(1,2))
        alpha.append(value)
    baseline_margin=float(np.min(tolerance-np.abs(error)))
    initial=set(range(min(n,2048)))|set(np.random.default_rng(2026120207).integers(0,n,4096).tolist())
    initial.update(np.argpartition(tolerance-np.abs(error),4096)[:4096].tolist())
    results=[]

    def complete_residual(delta):
        output=error+delta[-1]
        for start in range(0,n,65536):
            stop=min(n,start+65536)
            output[start:stop]+=features[start:stop].astype(np.float64)@delta[:-1]
        return output

    # Near-zero rotations are the first candidates for exact removal. The
    # initial unconstrained fit also measures remaining synthesis slack.
    near=sorted(range(k),key=lambda j:abs(alpha[j]))
    drop_sets=[[]]+[[j]for j in near[:10]]
    if a.minimum_drop>=0:drop_sets=[[a.minimum_drop]]
    for dropped in drop_sets:
        active=set(initial);attempts=[];accepted=None
        for iteration in range(20):
            indices=np.array(sorted(active),dtype=np.int64)
            matrix=np.column_stack([features[indices].astype(float),np.ones(len(indices))])
            inequality=np.vstack([np.column_stack([matrix,np.ones(len(indices))]),
                                  np.column_stack([-matrix,np.ones(len(indices))])])
            rhs=np.r_[tolerance[indices]-error[indices],tolerance[indices]+error[indices]]
            bounds=[(None,None)]*(k+1)+[(0,None)]
            for j in dropped:
                fixed=float(-alpha[j]*(1<<SCALE_BITS));bounds[j]=(fixed,fixed)
            objective=np.r_[np.zeros(k+1),-1.0]
            lp=linprog(objective,A_ub=inequality,b_ub=rhs,bounds=bounds,method='highs',
                       options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
            attempt={'iteration':iteration,'constraints':len(indices)*2,'status':int(lp.status),'message':lp.message}
            attempts.append(attempt)
            if not lp.success:break
            delta=lp.x[:-1];margin=lp.x[-1]
            residual=complete_residual(delta);slack=tolerance-np.abs(residual)
            actual=float(np.min(slack));attempt.update(lp_margin=float(margin),complete_min_margin=actual)
            violation=margin-slack
            if actual>=margin-1e-6:
                accepted={'delta_scaled':delta.tolist(),'minimum_margin_scaled':actual,
                          'fine_rotation_count':k-len(dropped)+int(abs(delta[-1])>1e-8),
                          'complete_max_error_fraction':float(np.max(np.abs(residual)/tolerance))}
                break
            candidates=np.argpartition(violation,-min(512,n))[-min(512,n):]
            added={int(j)for j in candidates if violation[j]>1e-7}-active
            if not added:break
            active.update(added)
        row={'dropped_indices':dropped,'attempts':attempts,'accepted_discovery':accepted}
        results.append(row)
        print(json.dumps({'dropped':dropped,'accepted':accepted is not None,
                          'margin':None if accepted is None else accepted['minimum_margin_scaled'],
                          'iterations':len(attempts)}),flush=True)
    report={'status':'FLOATING_DISCOVERY_ONLY','source_sha256':provenance['source_sha256'],
            'feature_receipt_sha256':sha(a.work/'feature_receipt.json'),'artifact_sha256':sha(source),
            'script_sha256':sha(__file__),'scale_bits':SCALE_BITS,'baseline_margin_scaled':baseline_margin,
            'input_count':n,'results':results,'elapsed_seconds':time.monotonic()-started,
            'scope':'Every numerical proposal is separated over the complete actual input chart; dyadic emission and independent exact all-record acceptance remain mandatory.'}
    a.receipt.write_text(json.dumps(report,indent=2)+'\n')


if __name__=='__main__':main()
