"""Bind a conservative chart and literal window to the complete source bytes."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

def sha(path):
    h=hashlib.sha256()
    with Path(path).open('rb')as f:
        for block in iter(lambda:f.read(8<<20),b''):h.update(block)
    return h.hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,required=True)
    p.add_argument('--expected-source-sha256',required=True)
    p.add_argument('--compiler',type=Path,required=True)
    p.add_argument('--snapshot-line',type=int,required=True)
    p.add_argument('--snapshot',type=Path,required=True)
    p.add_argument('--window-first',type=int,required=True)
    p.add_argument('--window-last',type=int,required=True)
    p.add_argument('--window',type=Path,required=True)
    p.add_argument('--binding',type=Path,required=True)
    a=p.parse_args();started=time.monotonic()
    if not 0<a.window_first<=a.window_last:raise ValueError('Invalid source interval')
    compiler_source=Path(__file__).with_name('lifetime_pack.cc')
    protected={a.source.resolve(),a.compiler.resolve(),compiler_source.resolve(),Path(__file__).resolve()}
    outputs=[a.snapshot.resolve(),a.window.resolve(),a.binding.resolve()]
    if len(set(outputs))!=3 or protected.intersection(outputs):raise ValueError('Output aliases protected input')
    source_sha=sha(a.source)
    if source_sha!=a.expected_source_sha256:raise ValueError('Unexpected complete canonical source')
    compiler_sha=sha(a.compiler)
    compiler_source_sha=sha(compiler_source)
    print('Complete source hash verified; running conservative snapshot.',flush=True)
    environment=os.environ.copy();environment['VQCC_SNAPSHOT_LINE']=str(a.snapshot_line)
    command=[str(a.compiler),str(a.source),'--affine']
    result=subprocess.run(command,env=environment,check=True,capture_output=True)
    report=json.loads(result.stdout)
    if not report['affine_enabled'] or report['snapshot_line']!=a.snapshot_line:
        raise ValueError('Snapshot configuration mismatch')
    if report['physical_lines']<a.window_last or not report['snapshot_coordinates']:
        raise ValueError('Source interval or snapshot was not reached')
    window=[]
    with a.source.open('rb')as f:
        for number,line in enumerate(f,1):
            if number>=a.window_first:window.append(line)
            if number==a.window_last:break
    if len(window)!=a.window_last-a.window_first+1:raise ValueError('Truncated source window')
    if sha(a.source)!=source_sha or sha(a.compiler)!=compiler_sha or sha(compiler_source)!=compiler_source_sha:
        raise ValueError('A protected source changed during acquisition')
    a.snapshot.write_bytes(result.stdout);a.window.write_bytes(b''.join(window))
    binding={'status':'SOURCE_BOUND_CONSERVATIVE_SNAPSHOT_AND_LITERAL_WINDOW',
        'source_sha256':source_sha,'source_bytes':a.source.stat().st_size,
        'compiler_sha256':compiler_sha,'compiler_source_sha256':compiler_source_sha,
        'acquisition_script_sha256':sha(__file__),'snapshot_line':a.snapshot_line,
        'snapshot_sha256':sha(a.snapshot),'window_first_line':a.window_first,
        'window_last_line':a.window_last,'window_sha256':sha(a.window),
        'source_physical_lines':report['physical_lines'],'elapsed_seconds':time.monotonic()-started,
        'scope':'Exact conservative affine abstraction on the complete unchanged canonical source. The abstraction supplies sufficient identities, not a complete description of the reachable image.'}
    a.binding.write_text(json.dumps(binding,indent=2)+'\n');print(json.dumps(binding),flush=True)

if __name__=='__main__':main()
