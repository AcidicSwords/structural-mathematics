"""Source-bound replay of retained finite-rank interface certificates."""
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from operator_ports import CheckedChart,TraceChart,F,Matrix

def main():
    R=json.loads((ROOT/'evidence/interfaces_certificates.json').read_text());n=0
    for z in R:
        C=CheckedChart(z['T'],z['q'],z['p'],z['ports'],z['chart']);M=z['strengths']
        if 'bounded' in z:assert C.replay_bounded(M,z['bounded'])
        if 'critical' in z:assert C.replay_critical(M,z['critical'])
        if 'trace' in z:
            H=TraceChart(C,z['trace']['detector'],z['trace']['chart']);assert all(H.count_min(M,k)==(None if v is None else F(v)) for k,v in z['trace']['profiles'])
        n+=1
    print(json.dumps({'status':'PASS','interface_certificates':n,'scope':'source-bound exact Python replay; no Lean kernel'},indent=2))
if __name__=='__main__':main()
