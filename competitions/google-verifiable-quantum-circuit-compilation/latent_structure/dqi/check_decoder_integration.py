"""Small valid-RS workload sanity check of the two complete 897Q binaries.

This is sampled integration evidence, separate from the exhaustive component
proof. It does not claim official verifier acceptance or estimate a score.
"""
from __future__ import annotations
import gc
import hashlib
import json
from pathlib import Path
import random
import time
import kickmix as km
import numpy as np
from verify_phase33 import mul

HERE = Path(__file__).resolve().parent


def main():
    rng = random.Random(2026120232)
    count = 4
    alpha = km.GF2Field(12).primitive_element
    roots = [1]
    for _ in range(4094): roots.append(mul(roots[-1],alpha))
    assert len(set(roots)) == 4095 and mul(roots[-1],alpha) == 1
    masks = np.array([[rng.randrange(4096) for _ in range(count)] for _ in range(4095)],dtype=np.uint64)
    syndromes = np.zeros((70,count),dtype=np.uint64)
    errors, expected = [], []
    for shot, weight in enumerate([0,1,2,31]):
        pairs = [(position,rng.randrange(1,4096)) for position in rng.sample(range(4095),weight)]
        errors.append(pairs)
        phase = 0
        for position,value in pairs:
            phase ^= (value & int(masks[position,shot])).bit_count() & 1
            power = roots[position]
            for k in range(70):
                syndromes[k,shot] ^= np.uint64(mul(value,power))
                power = mul(power,roots[position])
        expected.append(phase)
    s_bits = ((syndromes[:,None,:] >> np.arange(12,dtype=np.uint64)[None,:,None]) & 1).reshape(840,count).astype(bool)
    e_bits = ((masks[:,None,:] >> np.arange(12,dtype=np.uint64)[None,:,None]) & 1).reshape(4095*12,count).astype(bool)
    report = {'status':'PASS_SAMPLED_FULL_DECODER_INTEGRATION','sample_count':count,
        'error_weights':[len(v) for v in errors],'errors':errors,
        'syndrome_formula':'S_k = sum_position error[position]*alpha^(position*(k+1)), k=0..69',
        'gf4096_modulus':'0x1053','primitive_element':alpha,
        'expected_phases':expected,'input_masks_sha256':hashlib.sha256(masks.tobytes()).hexdigest(),
        'circuits':{},'official_verifier':False,'score_estimate':False}
    for label in ['decoder897_baseline','decoder897_phase32']:
        path = HERE/'evidence'/f'{label}.kmb'
        binding = json.loads(path.with_suffix('.build.json').read_text())
        with path.open('rb') as f: sha = hashlib.file_digest(f,'sha256').hexdigest()
        assert sha == binding['output_sha256']
        started = time.perf_counter()
        circuit = km.Circuit.from_file(str(path))
        sim = km.Simulator(batch_size=count,seed=20261202)
        sim.write_across_shots([km.q(i) for i in range(840)],s_bits)
        sim.write_across_shots([km.b(i) for i in range(4095*12)],e_bits)
        sim.do(circuit)
        phases = [int(sim.read_shot_phase(shot_index=i)%2) for i in range(count)]
        assert phases == expected, (label,phases,expected)
        assert np.array_equal(sim.read_across_shots([km.q(i) for i in range(840)]),s_bits)
        assert not sim.read_across_shots([km.q(i) for i in range(840,circuit.num_qubits)]).any()
        assert np.array_equal(sim.read_across_shots([km.b(i) for i in range(4095*12)]),e_bits)
        report['circuits'][label] = {'sha256':sha,'phases':phases,'input_syndromes_restored':True,
            'input_masks_restored':True,'workspace_clean':True,'seconds':time.perf_counter()-started}
        print(label,'PASS',phases,flush=True)
        del circuit,sim
        gc.collect()
    report['checker_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['field_arithmetic_source_sha256'] = hashlib.sha256((HERE/'verify_phase33.py').read_bytes()).hexdigest()
    (HERE/'evidence/decoder_integration_check.json').write_text(json.dumps(report,indent=2)+'\n')


if __name__ == '__main__':main()
