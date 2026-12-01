"""Verify active manifest and original archive hashes. Optional large vault."""
import argparse,hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''):h.update(block)
    return h.hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--require-vault',action='store_true');a=ap.parse_args();n=0
    for line in (ROOT/'MANIFEST.sha256').read_text().splitlines():
        h,name=line.split('  ',1);p=ROOT/name
        if not p.is_file() or digest(p)!=h:raise ValueError('manifest mismatch: '+name)
        n+=1
    records=json.loads((ROOT/'docs/sources.json').read_text());vault=False
    for r in records:
        p=ROOT/'archive'/(r['name']+'.zip')
        if not p.is_file():
            if r['name'].startswith('CRC_RGM_Complete_Research_Handoff') and not a.require_vault:continue
            raise ValueError('missing original archive '+p.name)
        if digest(p)!=r['sha256']:raise ValueError('original archive changed '+p.name)
        if r['name'].startswith('CRC_RGM_Complete_Research_Handoff'):vault=True
    print(json.dumps({'status':'PASS','manifest_files':n,'original_large_vault_attached':vault},indent=2))
if __name__=='__main__':main()
