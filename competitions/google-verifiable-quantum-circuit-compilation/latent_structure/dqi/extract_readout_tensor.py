"""Extract and exactly check the real two-product quantum phase readout tensor.

Its 30 variables are x0[6],x1[6],L0[6],L1[6],z[6], and its phase is
dot(L0,x0*z)+dot(L1,x1*z). This is the actual public quantum64 readout block.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
from itertools import product
import phase33


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream-root',type=Path,default=phase33.DEFAULT_UPSTREAM)
    parser.add_argument('--npy-directory',type=Path)
    args = parser.parse_args()
    root, old, _ = phase33.load_upstream(args.upstream_root)
    field = old.field(6)
    target, scheme = set(), []
    for block in range(2):
        for i,j,k in product(range(6),repeat=3):
            if (field.mul(1<<i,1<<k)>>j)&1:
                target.add((6*block+i,12+6*block+j,24+k))
        for mask,vector in old.tensor(6):
            scheme.append([mask<<(6*block),vector<<(12+6*block),mask<<24])
    actual = set()
    for u,v,w in scheme:
        for i,j,k in product(bits(u),bits(v),bits(w)):
            term = tuple(sorted(set((i,j,k))))
            actual.symmetric_difference_update({term})
    assert actual == target
    assert len(scheme)==30 and len(target)==102
    result = {'status':'PASS_EXACT_READOUT_TENSOR_EXTRACTION','variables':30,'cubic_monomials':sorted(target),
        'ccz_decomposition':scheme,'ccz_count':30,'field_modulus':field.modulus,
        'source_files_sha256':phase33.source_hashes(root),
        'extractor_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'cost_claim':'Existing30CCZ decomposition checked; no lower bound or improved tensor rank claimed.'}
    here=Path(__file__).resolve().parent
    (here/'evidence/readout_tensor.json').write_text(json.dumps(result,indent=2)+'\n')
    if args.npy_directory:
        import numpy as np
        args.npy_directory.mkdir(parents=True,exist_ok=True)
        np.save(args.npy_directory/'9002.npy',np.array([[30,30,30]]+list(sorted(target)),dtype=np.int64))
        np.save(args.npy_directory/'9002-00030.npy',np.array([[v for row in scheme for v in row]],dtype=np.uint64))
    print(result['status'])


if __name__ == '__main__':main()
