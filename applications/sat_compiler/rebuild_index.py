"""Index the completed full-source audit; this program is not a proof checker.

Sources must match the executed receipt before any new manifest is written.
The previous uniform-composition checkpoint remains immutable in its own directory.
"""
from pathlib import Path
import hashlib
import json
import re

APP = Path(__file__).resolve().parent
PREVIOUS_INDEX = 'THEOREM_INDEX_RESOLUTION.json'
PREVIOUS_EVIDENCE = 'evidence/resolution_checkpoint'
CONTRACTS = {
    'MatchingFanout': 'SAT.18',
    'MatchingFanoutGraph': 'SAT.18',
    'PinnedBasisObstruction': 'SAT.19',
    'SignedMatchingEscape': 'SAT.20',
    'SignedClauseGadgets': 'SAT.20',
    'SignedMatchingSoundness': 'SAT.20',
    'SuccinctTraceValidity': 'SAT.21',
    'SignedGraphGluing': 'SAT.22',
    'SignedTensorAssembly': 'SAT.23',
    'SignedFactorNetwork': 'SAT.23',
    'SignedCNFTensorNetwork': 'SAT.23',
    'SignedSourceAdapter': 'SAT.25',
    'SignedReadoutDiscriminator': 'SAT.24',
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
    dependencies.update({'SAT.18': ['SAT.01'],
                         'SAT.19': ['SAT.18'],
                         'SAT.20': ['SAT.18'],
                         'SAT.21': ['SI.27', 'SAT.15'],
                         'SAT.22': ['SAT.20'],
                         'SAT.23': ['SAT.20'],
                         'SAT.24': ['SAT.19', 'SAT.20'],
                         'SAT.25': ['SI.27', 'SAT.23']})
    index = {
        'schema': 3, 'source_contracts': 'docs/SAT_COMPILER.md (repository root)',
        'written_proofs': 'CURRENT_RESEARCH.md', 'preceding_index': PREVIOUS_INDEX,
        'previous_complete_endpoints': receipt['previous_endpoints'],
        'new_endpoint_count': receipt['new_endpoint_count'],
        'complete_endpoint_count': receipt['endpoint_count'],
        'complete_source_sha256': receipt['source_sha256'],
        'axiom_union': receipt['axiom_union'], 'records': records,
        'dependency_graph': dependencies,
        'scope': 'Exact Lean declarations, retained hypotheses, source bindings and standard '
                 'axioms. Every complete-source proof body was compiled. The receipt and '
                 'manifest contain the complete endpoint inventory; records provide modular '
                 'navigation, not a full elaborated-term dependency graph. The new graph '
                 'support obstruction is specific to ordinary matching deletion semantics. '
                 'Signed rational gadgets escape it. The report distinguishes local tables, '
                 'graph composition, tensor contraction, finite descriptions, and physical '
                 'polynomial runtime. No P-versus-NP resolution is asserted.'

    }
    (APP / 'THEOREM_INDEX.json').write_text(json.dumps(index, indent=2) + '\n')
    old_manifest = json.loads((APP / PREVIOUS_EVIDENCE / 'source_manifest.json').read_text())
    suites = list(old_manifest['python_suites']) + ['forcing_push/test_signed_graph.py']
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
                 'execution of every retained receipt. The preceding compiler and its executable suites are unchanged in this '
                 'continuation; the new signed-graph suite has separate executed evidence. Prior runtime evidence remains in historical checkpoints.'
    }
    (APP / 'MANIFEST.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print(json.dumps({'files': len(hashes), 'new_modules': len(receipt['new_modules']),
                      'indexed_modules': len(records), 'new_endpoints': receipt['new_endpoint_count'],
                      'complete_endpoints': receipt['endpoint_count'], 'controls': len(controls),
                      'python_suites': len(suites)}))


if __name__ == '__main__':
    main()
