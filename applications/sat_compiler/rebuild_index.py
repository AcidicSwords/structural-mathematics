"""Index the completed full-source audit; this program is not a proof checker.

Sources must match the executed receipt before any new manifest is written.
The previous resource/guard checkpoint remains immutable in its own directory.
"""
from pathlib import Path
import hashlib
import json
import re

APP = Path(__file__).resolve().parent
PREVIOUS_INDEX = 'THEOREM_INDEX_RESOURCE.json'
PREVIOUS_EVIDENCE = 'evidence/resource_checkpoint'
CONTRACTS = {
    'MachineQuantifiers': 'SAT.15',
    'WitnessTransportAcquisition': 'SAT.16',
    'BalancedClosureGrowth': 'SAT.17',
    'BalancedCNFComposition': 'SAT.17',
}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    receipt = json.loads((APP / 'evidence/current/consolidation_receipt.json').read_text())
    assert receipt['status'] == 'PASS'
    assert sha(APP / 'formal/SATFormal.lean') == receipt['source_sha256']
    old = json.loads((APP / PREVIOUS_INDEX).read_text())
    assert old['complete_source_sha256'] == receipt['previous_sha256']
    assert old['complete_endpoint_count'] == receipt['previous_endpoints']
    records = old['records']
    for record in records:
        for field in ('exact_statement_and_hypotheses', 'verification_checkpoint'):
            record[field] = record[field].replace('evidence/current/', PREVIOUS_EVIDENCE + '/')
        assert sha(APP / record['source']) == record['source_sha256']
    for row in receipt['new_modules']:
        path = APP / row['source']
        assert sha(path) == row['sha256']
        source = path.read_text()
        lines = source.splitlines()
        starts = [i for i, line in enumerate(lines, 1)
                  if re.match(r"^(?:@\[[^]]+\] *)?theorem ([\w.']+)", line)]
        assert len(starts) == len(row['theorems'])
        entries = []
        for name, start in zip(row['theorems'], starts):
            # These modules use a blank line after every complete declaration.
            end = start
            while end < len(lines) and lines[end].strip():
                end += 1
            entries.append({'name': name, 'declaration_line': start,
                            'proof_range': [start, end], 'axioms': receipt['axioms'][name]})
        records.append({
            'contract': CONTRACTS[row['module']], 'module': row['module'],
            'source': row['source'], 'source_sha256': row['sha256'],
            'module_import_dependencies': re.findall(r'^import (\S+)$', source, re.M),
            'theorems': entries,
            'formal_status': 'Fresh full-source kernel check and transitive axiom audit passed',
            'exact_statement_and_hypotheses': 'The cited declaration and evidence/current/signatures.log',
            'verification_checkpoint': 'evidence/current/consolidation_receipt.json',
        })
    dependencies = dict(old['dependency_graph'])
    dependencies.update({'SAT.15': ['SI.27', 'SAT.13'],
                         'SAT.16': ['SI.27'],
                         'SAT.17': ['SI.27']})
    index = {
        'schema': 3, 'source_contracts': 'docs/SAT_COMPILER.md (repository root)',
        'written_proofs': 'CURRENT_RESEARCH.md', 'preceding_index': PREVIOUS_INDEX,
        'previous_complete_endpoints': receipt['previous_endpoints'],
        'new_endpoint_count': receipt['new_endpoint_count'],
        'complete_endpoint_count': receipt['endpoint_count'],
        'complete_source_sha256': receipt['source_sha256'],
        'axiom_union': receipt['axiom_union'], 'records': records,
        'dependency_graph': dependencies,
        'scope': 'Exact Lean declarations, hypotheses, source bindings and standard axioms. '
                 'The full endpoint inventory is the receipt and manifest; the records '
                 'provide a modular navigation index. Module imports are not a complete '
                 'elaborated-term dependency graph. SAT.15 is an exact binary machine '
                 'reformulation, not an arbitrary-alphabet transfer or a resolution. '
                 'SAT.16 reduces existence of a specifically requested transport to SAT '
                 'with proved output length, not a physical runtime theorem. SAT.17 gives '
                 'every-CNF coverage and conditional semantic/charged-cost composition; '
                 'uniform finite encodings, efficient operations/readout, and actual '
                 'machine realization remain to be supplied for an unrestricted conclusion.'
    }
    (APP / 'THEOREM_INDEX.json').write_text(json.dumps(index, indent=2) + '\n')
    old_manifest = json.loads((APP / PREVIOUS_EVIDENCE / 'source_manifest.json').read_text())
    suites = list(old_manifest['python_suites'])
    assert len(suites) == len(set(suites))
    controls = sorted(str(p.relative_to(APP)) for p in (APP / 'controls').rglob('*.lean'))
    semantic = json.loads((APP / 'evidence/current/semantic_replay.json').read_text())
    assert semantic['status'] == 'PASS'
    assert set(controls) == set(semantic['controls'])
    assert semantic['source_sha256'] == receipt['source_sha256']
    for relative in controls:
        assert sha(APP / relative) == semantic['controls'][relative]['source_sha256']
    hashes = {}
    for path in sorted(APP.rglob('*')):
        if not path.is_file() or any(part in ('__pycache__', '.lake', '.replay') for part in path.parts):
            continue
        relative = str(path.relative_to(APP))
        if relative in ('MANIFEST.json', '.gitignore') or path.suffix in ('.pyc', '.olean', '.ilean'):
            continue
        hashes[relative] = sha(path)
    manifest = {
        'schema': 3, 'sha256': hashes, 'python_suites': suites,
        'theorem_endpoints': list(receipt['axioms']), 'semantic_controls': controls,
        'scope': 'Exact current source/evidence bindings. Digest verification is not a fresh '
                 'execution of every retained receipt. Compiler and executable-suite sources are unchanged in this '
                 'continuation; prior runtime evidence is retained in the resource checkpoint.'
    }
    (APP / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print(json.dumps({'files': len(hashes), 'new_modules': len(receipt['new_modules']),
                      'indexed_modules': len(records), 'new_endpoints': receipt['new_endpoint_count'],
                      'complete_endpoints': receipt['endpoint_count'], 'controls': len(controls),
                      'python_suites': len(suites)}))


if __name__ == '__main__':
    main()
