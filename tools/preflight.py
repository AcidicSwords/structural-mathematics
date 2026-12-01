"""Immutable release checks and exact certificate replay, optionally Lean build.
Build status is not theorem coverage. Never rewrites evidence or manifests.
"""
import argparse,subprocess,sys,json,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def run(args,cwd=ROOT):
    subprocess.run(args,cwd=cwd,check=True)
def main():
    p=argparse.ArgumentParser();p.add_argument('--lean',action='store_true');p.add_argument('--require-vault',action='store_true');args=p.parse_args()
    run([sys.executable,'tools/verify_release.py']+(['--require-vault'] if args.require_vault else []))
    run([sys.executable,'tools/catalog.py','verify'])
    records=json.loads((ROOT/'docs/registry.json').read_text())['records']
    ledger=json.loads((ROOT/'docs/formalization_ledger.json').read_text())['records']
    assert len(ledger)==len(records) and {a['id'] for a in ledger}=={a['id'] for a in records}
    L={a['id']:a for a in ledger}
    for r in records:
        a=L[r['id']];assert a['sha256']==r['sha256'] and a['lines']==r['lines'] and a['file']==r['file'] and a['prerequisites']==r['dependencies'],r['id']
        if a['kernel_status']=='verified':
            assert a['lean_declarations'] and a['statement_review'] and a['axiom_review'] and a['build_evidence'],r['id']
    print('Ledger bindings PASS',flush=True)
    for s in ('replay.py','replay_interfaces.py','replay_compression.py'):run([sys.executable,'tools/'+s])
    if args.lean:
        if not shutil.which('lake'):raise SystemExit('Lake unavailable: no Lean verification performed')
        run(['lake','build'],ROOT/'formal')
        print('Lean build completed. Universal theorem coverage still requires declaration/statement/axiom review.')
    else:print('Lean build NOT REQUESTED; kernel verification not implied.')
    print('Preflight PASS')
if __name__=='__main__':main()
