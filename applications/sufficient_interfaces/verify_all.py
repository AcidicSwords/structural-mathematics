"""Replay exact application checks; optionally compile all auxiliary Lean proofs."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
SCRIPTS = [
 'finite_tests.py', 'check_precision.py', 'flow.py', 'check_verifier.py',
 'hidden_phase.py', 'adaptive.py', 'missing.py',
 'aligned_focus.py', 'reviews/review_checks.py',
 'check_integer_interfaces.py', 'check_cubic_ports.py', 'two_loops.py',
 'record_gate.py', 'check_priced_receivers.py',
 'check_certified_recurrence.py', 'dynamics_checks.py',
 'paired_returns_checks.py', 'check_puzzle_interfaces.py',
 'foundations/adelic_and_curve_checks.py', 'foundations/geometry_exact_checks.py',
 'foundations/waves_transfer_checks.py', 'foundations/common_structure_checks.py',
 'foundations/factoring_checks.py', 'foundations/ym_schur_checks.py',
 'foundations/spectral_completion_checks.py', 'foundations/markov_return_checks.py',
 'foundations/common_independent_review_checks.py',
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-bin', help='Also freshly compile the thirteen Std-only modules with this Lean 4.19.0 executable.')
    parser.add_argument('--source-repo', type=Path, default=ROOT.parents[1],
                        help='Checkout with the pinned competition commit available locally.')
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Please run the exact checks without -O or PYTHONOPTIMIZE.')
    (ROOT/'evidence').mkdir(exist_ok=True)
    runs=[]
    for name in SCRIPTS:
        start=time.monotonic()
        extra = [str(args.source_repo.resolve()), '--output', str(ROOT/'evidence/priced_receivers_receipt.json')] if name=='check_priced_receivers.py' else []
        process=subprocess.run([sys.executable,str(ROOT/name)]+extra,cwd=ROOT,
                               capture_output=True,text=True)
        runs.append({'script':name,'sha256':hashlib.sha256((ROOT/name).read_bytes()).hexdigest(),
                     'returncode':process.returncode,'stdout':process.stdout,'stderr':process.stderr,
                     'seconds':round(time.monotonic()-start,4)})
        if process.returncode:
            print(process.stdout,process.stderr,file=sys.stderr)
            raise SystemExit('FAILED '+name)
        print('PASS '+name,flush=True)
    lean = None
    if args.lean_bin:
        from verify_lean import verify
        lean = verify(args.lean_bin)
    result={'status':'PASS','script_count':len(runs),'runs':runs,
            'fresh_auxiliary_lean_theorems':lean['theorems'] if lean else 0,
            'core_workbench_rebuilt':False,
            'scope':'Exact finite examples and checker validation; universal analytic/arithmetic proofs are in the written source. Full 4D Yang-Mills, general polynomial-time factoring, and general MAX-CUT are not proved.'}
    (ROOT/'evidence/replay.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':'PASS','scripts':len(runs),
                      'fresh_auxiliary_lean_theorems':result['fresh_auxiliary_lean_theorems']}))


if __name__=='__main__':
    main()
