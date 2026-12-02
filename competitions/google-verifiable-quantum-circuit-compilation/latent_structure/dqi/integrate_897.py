"""Build a source-pinned 897Q decoder with process-local inverse-phase injection.

No upstream file is edited. The baseline and adapted modes use the same kit,
Kickmix runtime and build entry. Every invocation through the older 34/64T
phase function is counted; held-flag17T and other already-specialized kernels
are untouched. Full decoder acceptance still requires the official verifier.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import importlib.util
import inspect
import json
from pathlib import Path
import sys
import time

import kickmix as km
import phase33
import phase32

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream-root', type=Path, default=phase33.DEFAULT_UPSTREAM)
    parser.add_argument('--mode', choices=('baseline','adapted'), required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        raise RuntimeError('refusing to replace an existing decoder artifact')
    modules = phase33.load_upstream(args.upstream_root)
    root, kernel, _ = modules
    original = kernel.phase_inverse12_quantum64
    calls, sites = Counter(), Counter()

    def selected(b, x, coefficient, zero_mask=None):
        quantum = str(coefficient[0]).startswith('q')
        calls['quantum' if quantum else 'classical'] += 1
        if zero_mask is not None: calls['with_zero_phase'] += 1
        frame = inspect.currentframe().f_back
        parts = []
        for _ in range(4):
            if frame is None: break
            file = Path(frame.f_code.co_filename).resolve()
            if file.is_relative_to(root):
                parts.append(f'{file.relative_to(root)}::{frame.f_code.co_name}:{frame.f_lineno}')
            frame = frame.f_back
        sites[' <- '.join(parts)] += 1
        if args.mode == 'baseline':
            return original(b, x, coefficient, zero_mask)
        return phase32.phase_inverse12(b, x, coefficient, zero_mask, modules=modules)

    # The tiny public phase34 wrapper resolves this global on each call. Any
    # aliases to that wrapper therefore reach the injection too. Load and patch
    # before importing the final decoder, so new imports capture the adapter.
    from exp.fold_cached_norm import phase34
    phase34.phase_inverse12_quantum64 = selected
    kernel.phase_inverse12_quantum64 = selected
    entry = root / 'final_decoder/decode.py'
    spec = importlib.util.spec_from_file_location('latent_dqi_decoder', entry)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    start = time.perf_counter()
    b = km.CircuitBuilder()
    syndrome = [b.alloc_qubits(12) for _ in range(70)]
    errors = [b.alloc_bits(12) for _ in range(4095)]
    print(f'building {args.mode} source-pinned decoder', flush=True)
    module.decode(b, syndrome, errors)
    metadata = []
    for i in range(70):
        metadata.append(f'REGISTER r{i} "S{i}"')
        metadata.extend(f'APPEND_TO_REGISTER q{12*i+k} r{i}' for k in range(12))
    for j in range(4095):
        metadata.append(f'REGISTER r{70+j} "E{j}"')
        metadata.extend(f'APPEND_TO_REGISTER b{12*j+k} r{70+j}' for k in range(12))
    circuit = km.Circuit('\n'.join(metadata)) + b.finish_circuit()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    circuit.to_file(str(args.output), format='kmb')
    with args.output.open('rb') as f:
        digest = hashlib.file_digest(f,'sha256').hexdigest()
    # Recheck every source after building. Source mutations are never accepted.
    phase33.load_upstream(root)
    report = {'status': 'SOURCE_BUILT_NOT_OFFICIALLY_VERIFIED', 'mode': args.mode,
        'upstream_commit': phase33.UPSTREAM_COMMIT, 'output_sha256': digest,
        'qubits': circuit.num_qubits, 'bits': circuit.num_bits,
        'toffoli_like_static': circuit.operation_statistics().num_toffoli_like,
        'instructions': len(circuit), 'phase_calls': dict(calls), 'call_sites': dict(sites),
        'replacement_static_saving_if_all_calls_injected': 2*(calls['quantum']+calls['classical']),
        'elapsed_seconds': time.perf_counter()-start,
        'upstream_files_unchanged': True, 'source_binding_sha256': hashlib.sha256((HERE/'upstream_binding.json').read_bytes()).hexdigest(),
        'driver_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'adapters_sha256': {name: hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in ['phase32.py','phase33.py']},
        'runtime_kickmix_sha256': hashlib.sha256(Path(km.__file__).read_bytes()).hexdigest(),
        'claim_boundary': 'Static source build only; no measured mean-T, official acceptance or current900Q score claim.'}
    args.output.with_suffix('.build.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2),flush=True)


if __name__ == '__main__':
    main()
