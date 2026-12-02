"""Acquire real native states before the selected correlated arithmetic block.

This is a discovery trace under the same fixed classical mask and zero-HMR
transcript as the earlier native chart work.  A finite fit is not a source proof.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
import numpy as np

COMPETITION=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(COMPETITION/'dqi_research'))
from check_native_width import write_basis_projection, physical_inputs

PARENT_KMX_SHA='5175e9e3c4cf47de85306d65e72614f32b37edab768685bd0af57250bbff82f2'
CUT=113582728


def sha(path):
    with Path(path).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--projection',type=Path,required=True)
    args=p.parse_args();started=time.monotonic()
    assert sha(args.source)==PARENT_KMX_SHA,'Unrecognized source'
    import kickmix as km
    input_ids=write_basis_projection(args.source,args.projection,cut=CUT)
    inputs=physical_inputs()
    c=km.Circuit.from_file(args.projection,format='kmx')
    s=km.Simulator(batch_size=inputs.shape[1],seed=12345)
    s.write_across_shots(km.array([km.q(i)for i in input_ids]),inputs)
    s.do(c)
    values=s.read_across_shots(km.array([km.q(i)for i in range(900)]))
    packed=np.packbits(values,axis=1,bitorder='little');args.output.write_bytes(packed.tobytes())
    r={'scope':'Finite source-bound discovery states; no universal candidate certificate',
       'parent_kmx_sha256':PARENT_KMX_SHA,'parent_cut_after_line':CUT,
       'projection_sha256':sha(args.projection),'projection_operations':len(c),
       'shots':inputs.shape[1],'state_sha256':sha(args.output),
       'input_sha256':hashlib.sha256(np.packbits(inputs,axis=1,bitorder='little').tobytes()).hexdigest(),
       'mask':'fixed_mask_bits seed13377339','HMR_transcript':'all zero',
       'runtime_sha256':sha(km.__file__),'elapsed_seconds':time.monotonic()-started}
    args.output.with_suffix('.json').write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps(r,indent=2),flush=True)


if __name__=='__main__':main()
