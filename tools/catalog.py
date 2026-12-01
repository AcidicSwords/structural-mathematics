"""Navigation and binding checks; not a mathematical proof verifier."""
import argparse,hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def main():
    a=argparse.ArgumentParser();a.add_argument('command',choices=('list','show','verify'));a.add_argument('id',nargs='?');a=a.parse_args()
    R=json.loads((ROOT/'docs/registry.json').read_text())['records'];D={r['id']:r for r in R}
    if a.command=='list':
        for r in R:print(r['id'],r['title'])
    elif a.command=='show':
        r=D[a.id];lo,hi=r['lines'];print(json.dumps({k:v for k,v in r.items() if k!='source_status'},indent=2));print('\n'.join((ROOT/r['file']).read_text().splitlines()[lo-1:hi]))
    else:
        assert len(D)==len(R)
        for r in R:
            p=ROOT/r['file'];assert p.resolve().is_relative_to(ROOT.resolve()) and hashlib.sha256(p.read_bytes()).hexdigest()==r['sha256'],r['id'];lo,hi=r['lines'];assert 1<=lo<=hi<=len(p.read_text().splitlines()),r['id'];assert all(d in D for d in r['dependencies']),r['id']
        for row in (ROOT/'docs/dependencies.tsv').read_text().splitlines()[1:]:
            u,v,kind=row.split('\t');assert u in D and v in D and u!=v
        print(json.dumps({'status':'PASS','records':len(R),'scope':'source bindings and registered dependencies; not proof checking'},indent=2))
if __name__=='__main__':main()
