"""Retain one carry frame across four native inverse-square-root transitions.

The eleven-input/four-record truth table checks the complete native interval.
Optional disjoint source-bound manifests compose prior contractions. The
retained lifetime packer then exposes the global width still required. This
construction costs four extra CCX; it is not a cheaper complete submission.
Run with Python 3.13 and the pinned native Kickmix binary. Existing output
directories and receipts are refused, including failed-run directories.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


SOURCE_SHA = '19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1'
RUNTIME_SHA = 'c66b3216c4029e0cdfd09054306aa0feadf53ab2f50c1164e37f752874e5005e'
WINDOW_SHA = 'b248d9564b78636ea9e2dda27311be880ed53f0fdc72b9785777d8851633d25a'
PACKER_SOURCE_SHA = '3f0d289f1671111db3b84f50ff24df997b689b6a0b637196fed2912e1dfd5041'
START, END = 6128, 6172  # Half-open native canonical-text interval.


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def maj(a, b, c):
    return [f'CX q{a} q{b}', f'CX q{a} q{c}', f'CCX q{b} q{c} q{a}']


def uma(a, b, c):
    return [f'CCX q{b} q{c} q{a}', f'CX q{a} q{c}', f'CX q{c} q{b}']


def top(a, b, c, out):
    # MAJ, copy carry, UMA: conjugating across the copy leaves one CCX.
    return [f'CX q{a} q{b}', f'CX q{a} q{c}', f'CX q{a} q{out}',
            f'CCX q{b} q{c} q{out}', f'CX q{a} q{c}', f'CX q{c} q{b}']


def replacement():
    body = [f'HMR q24 b{m}' for m in range(260, 264)] + maj(8, 9, 29)
    stages = [(23, 25, 8), (10, 31, 23), (11, 0, 10)]
    for i, (a, b, carry) in enumerate(stages):
        body += [f'Z q{carry} if b{260+i}'] + maj(a, b, carry)
    body += ['Z q11 if b263'] + top(34, 1, 11, 24)
    for a, b, carry in reversed(stages):
        body += uma(a, b, carry)
    body += list(reversed(maj(8, 9, 29))) + ['CX q8 q29', 'CX q9 q29']
    return body


def run(lines, quantum, records, domain):
    """Bit-parallel exact data and branch-sign semantics on the local domain."""
    quantum, classical, phase, peak = list(quantum), {}, 0, 0
    for line in lines:
        tokens = line.split()
        op, condition = tokens[0], domain
        if 'if' in tokens:
            index = tokens.index('if')
            condition = classical[int(tokens[index+1][1:])]
            tokens = tokens[:index]
        args = [int(token[1:]) for token in tokens[1:]]
        if op == 'X':
            quantum[args[0]] ^= condition
        elif op == 'CX':
            quantum[args[1]] ^= quantum[args[0]] & condition
        elif op == 'CCX':
            quantum[args[2]] ^= quantum[args[0]] & quantum[args[1]] & condition
        elif op == 'HMR':
            wire, bit = args
            require(condition == domain, 'Unexpected conditional local measurement')
            measured = records[bit]
            phase ^= quantum[wire] & measured
            quantum[wire], classical[bit] = 0, measured
        elif op == 'Z':
            phase ^= quantum[args[0]] & condition
        else:
            raise ValueError(f'Unrecognized local instruction: {line}')
        peak = max(peak, sum(bool(v) for v in quantum))
    return quantum, classical, phase, peak


def compose(lines, blocks):
    output, position = [], 0
    for block in sorted(blocks, key=lambda item: item['start']):
        start, end = block['start'], block['end']
        require(start >= position and end >= start, 'Overlapping or reversed replacement')
        require(digest('\n'.join(lines[start:end+1])) == block['original_block_sha256'],
                'Source block binding changed')
        output += lines[position:start] + block['gates']
        position = end + 1
    return '\n'.join(output + lines[position:]) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('repo', 'source', 'runtime', 'metadata', 'work', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--manifest', type=Path, action='append', default=[])
    parser.add_argument('--packer', type=Path,
                        help='Retained lifetime-packer binary; otherwise compile pinned source')
    parser.add_argument('--whole-circuit', action='store_true')
    args = parser.parse_args()
    require(not args.work.exists(), 'Refusing to overwrite research output directory')
    require(not args.output.exists(), 'Refusing to overwrite research receipt')
    require(sha(args.source) == SOURCE_SHA, 'Native source pin mismatch')
    require(sha(args.runtime/'kickmix.so') == RUNTIME_SHA, 'Native runtime pin mismatch')
    competition = args.repo.resolve()/'competitions/google-verifiable-quantum-circuit-compilation'
    compiler_source = competition/'trajectory_compilation/frames/lifetime_pack.cc'
    require(sha(compiler_source) == PACKER_SOURCE_SHA, 'Lifetime packer source pin mismatch')
    metadata = args.metadata/'kickmix-0.1.dist-info/METADATA'
    require(metadata.is_file(), 'Provide the pinned runtime version metadata directory')
    protected = [args.source, args.runtime/'kickmix.so', metadata, Path(__file__),
                 compiler_source, *args.manifest]
    # Bind helpers before importing or running them, including dynamic loaders.
    helper_relpaths = [
        'contextual_compilation/certify_invsqrt.py',
        'contextual_compilation/math_bridge/check_record_polynomials.py',
        'contextual_compilation/math_bridge/check_all_branches.py',
        'contextual_compilation/invsqrt/check_exact_phase.py',
        'contextual_compilation/invsqrt/macro_certificates.py',
        'structure_transport/math/record_trace.py',
        'structure_transport/phase/phase_runtime.py',
        'structure_transport/phase/exact_record_gate_cost.py',
    ]
    protected += [competition/relative for relative in helper_relpaths]
    if args.packer:
        protected.append(args.packer)
    bindings = {str(path.resolve()): sha(path) for path in protected}
    sys.path[:0] = [str(args.runtime.resolve()), str(args.metadata.resolve()),
                   str(competition/'contextual_compilation'),
                   str(competition/'structure_transport/phase')]
    os.environ['VQCC_RESEARCH_ROOT'] = str(competition/'contextual_compilation')
    os.environ['VQCC_TRACE_ROOT'] = str(competition/'structure_transport/math')
    import kickmix
    import certify_invsqrt
    from exact_record_gate_cost import count
    require(Path(kickmix.__file__).resolve() == (args.runtime/'kickmix.so').resolve(),
            'Imported a different native runtime')
    lines = str(kickmix.Circuit.from_file(args.source)).splitlines()
    original, body = lines[START:END], replacement()
    require(digest('\n'.join(original)+'\n') == WINDOW_SHA, 'Native window pin mismatch')
    require(sum(line.startswith('CCX ') for line in original) == 5, 'Unexpected source CCX')
    require(sum(line.startswith('CCX ') for line in body) == 9, 'Unexpected replacement CCX')
    require(not any('q35' in line.split() for line in body), 'Replacement used the freed wire')
    data_wires = [8, 9, 29, 23, 25, 10, 31, 11, 0, 34, 1]
    assignments, domain = 1 << 15, (1 << (1 << 15))-1
    def column(bit):
        return sum(((value >> bit) & 1) << value for value in range(assignments))
    quantum = [0]*36
    for bit, wire in enumerate(data_wires):
        quantum[wire] = column(bit)
    records = {260+bit: column(11+bit) for bit in range(4)}
    old, new = run(original, quantum, records, domain), run(body, quantum, records, domain)
    require(old[:3] == new[:3], 'Value, record or branch-sign mismatch on local full domain')
    blocks, manifest_bindings = [], {}
    for path in args.manifest:
        receipt = json.loads(path.read_text())
        require(receipt['source_sha256'] == SOURCE_SHA and receipt['status'].startswith('PASS_'),
                'Unverified or differently bound prior replacement')
        manifest_bindings[str(path.resolve())] = sha(path)
        if 'blocks' in receipt:
            blocks += receipt['blocks']
        else:
            blocks.append({'start': receipt['start'], 'end': receipt['end'],
                           'original_block_sha256': receipt['original_block_sha256'],
                           'gates': receipt['replacement_gates']})
    ours = {'start': START, 'end': END-1, 'gates': body,
            'original_block_sha256': digest('\n'.join(original))}
    args.work.mkdir(parents=True)
    # Retain the single replacement as well as the composed and packed candidates.
    single = kickmix.Circuit(compose(lines, [ours]))
    single_kmx, single_kmb = args.work/'persistent_carry.kmx', args.work/'persistent_carry.kmb'
    single.to_file(single_kmx)
    single.to_file(single_kmb, format='kmb')
    packer = args.packer or args.work/'lifetime_pack'
    if args.packer is None:
        subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++20',
                        str(compiler_source), '-o', str(packer)], check=True)
    products = {}
    for label, replacements in [('comparison', blocks), ('candidate', blocks+[ours])]:
        raw, packed = args.work/(label+'_raw.kmx'), args.work/(label+'.kmx')
        raw.write_text(compose(lines, replacements))
        process = subprocess.run([str(packer), str(raw), str(packed), '--affine'],
                                 check=True, text=True, stdout=subprocess.PIPE)
        statistics = json.loads(process.stdout)
        circuit = kickmix.Circuit.from_file(packed)
        binary = args.work/(label+'.kmb')
        circuit.to_file(binary, format='kmb')
        products[label] = {'raw_sha256': sha(raw), 'kmx_sha256': sha(packed),
                           'kmb_sha256': sha(binary), 'packing_statistics': statistics,
                           'peak_entry_count': len(statistics['peak_entries']),
                           'exact_expected_cost': count(binary)}
    candidate = args.work/'candidate.kmb'
    report = {
        'status': 'PASS_UNIVERSAL_FOUR_STAGE_PERSISTENT_CARRY',
        'source_sha256': SOURCE_SHA, 'runtime_sha256': RUNTIME_SHA,
        'producer_sha256': bindings[str(Path(__file__).resolve())],
        'source_zero_based_half_open_interval': [START, END],
        'source_interval_sha256': WINDOW_SHA, 'source_gates': original,
        'start': START, 'end': END-1, 'original_block_sha256': ours['original_block_sha256'],
        'replacement_gates': body,
        'local_contract': {
            'independent_data_wires': data_wires, 'independent_data_bits': 11,
            'all_record_assignments': 16, 'combined_assignments_checked': assignments,
            'entry_zero_wires': [24, 35], 'exit_zero_wire': 35, 'final_carry_wire': 24,
            'live_phase_records': [260, 261, 262, 263], 'value_map_equal': True,
            'classical_records_equal': True, 'branch_sign_equal': True,
            'amplitude_contract': 'All four HMR sites have equal normalization in each padded record. '
                'The native measured carry is a function of retained data; the replacement measures '
                'zero and restores the same carry-dependent sign. Spectator wires are untouched.'},
        'resources': {
            'source_ccx': 5, 'replacement_ccx': 9, 'extra_ccx': 4,
            'source_nonzero_active_slots_peak': old[3],
            'replacement_nonzero_active_slots_peak': new[3],
            'unchanged_spectator_slots': 23,
            'source_whole_width_upper_bound_in_window': old[3]+23,
            'replacement_whole_width_upper_bound_in_window': new[3]+23,
            'complete_unpacked_qubits': single.num_qubits,
            'complete_unpacked_bits': single.num_bits},
        'single_replacement_kmb_sha256': sha(single_kmb),
        'single_replacement_kmx_sha256': sha(single_kmx),
        'prior_replacement_regions': len(blocks), 'manifest_bindings': manifest_bindings,
        'packing_source_sha256': PACKER_SOURCE_SHA, 'packing_binary_sha256': sha(packer),
        'comparison': products['comparison'], 'candidate': products['candidate'],
        'scope': 'Exact source-bound local width contraction on all independent data inputs and '
                 'measurement records; four extra CCX. Other global width peaks remain. '
                 'No official native acceptance, synthesized-gate error or score gain asserted.'}
    expected = {}
    for label in ('comparison', 'candidate'):
        expected[label] = {key: Fraction(value['numerator'], value['denominator'])
                          for key, value in products[label]['exact_expected_cost']['expected'].items()}
    report['expected_gate_delta'] = {
        key: str(expected['candidate'].get(key, 0)-expected['comparison'].get(key, 0))
        for key in sorted(set(expected['candidate']) | set(expected['comparison']))}
    if args.whole_circuit:
        report['global_certificate'] = certify_invsqrt.certify(candidate)
    imported = {}
    for module in list(sys.modules.values()):
        path = getattr(module, '__file__', None)
        if path and Path(path).suffix == '.py' and Path(path).resolve().is_relative_to(competition):
            resolved = str(Path(path).resolve())
            require(resolved in bindings, f'Unbound imported repository helper: {resolved}')
            imported[resolved] = bindings[resolved]
    report['imported_repository_helper_bindings'] = imported
    report['protected_source_bindings'] = bindings
    for path, expected_sha in bindings.items():
        require(sha(path) == expected_sha, f'Protected input changed during the run: {path}')
    require(sha(candidate) == products['candidate']['kmb_sha256'], 'Candidate changed after checks')
    report['protected_inputs_unchanged_at_exit'] = True
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open('x') as handle:
        handle.write(json.dumps(report, indent=2)+'\n')
    print(json.dumps({
        'status': report['status'], 'receipt': str(args.output),
        'candidate_sha256': products['candidate']['kmb_sha256'],
        'single_replacement_sha256': report['single_replacement_kmb_sha256'],
        'prior_replacement_regions': len(blocks),
        'peak_entries': {key: products[key]['peak_entry_count'] for key in products},
        'qubits': {key: products[key]['exact_expected_cost']['qubits'] for key in products},
        'expected_gate_delta': report['expected_gate_delta'],
        'global_certificate_status': report.get('global_certificate', {}).get('status')}, indent=2))


if __name__ == '__main__':
    main()
