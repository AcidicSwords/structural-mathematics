"""Independent source-bound replay of supplied new certificates."""
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
from robust import replay
from polyhedron import replay_geometry

def main():
    R=json.loads((ROOT/'evidence/certificates.json').read_text());G=json.loads((ROOT/'evidence/geometry_certificates.json').read_text())
    for r in R:assert replay(r['T'],r['q'],r['prime'],r['errors'],r['record'])
    for r in G:assert replay_geometry(r['T'],r['prime'],r['certificate'])
    print(json.dumps({'status':'PASS','robust_certificates':len(R),'geometry_certificates':len(G),'scope':'exact reference replay; no Lean kernel'},indent=2))
if __name__=='__main__':main()
