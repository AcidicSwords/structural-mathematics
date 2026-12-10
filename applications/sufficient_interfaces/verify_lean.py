"""Freshly compile the thirteen scoped Std-only modules and audit every theorem."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SPECS = [
    ('formal/FiniteDecision.lean', 'formal/check_FiniteDecision_axioms.lean', 7, 'Finite binary-reply decision, greatest fixed point, postfixed obstructions, rank and exact transport.'),
    ('formal/Precision.lean', 'formal/check_Precision_axioms.lean', 4, 'Local and joint guard inequalities, infinite stream ambiguity and decoder exclusion.'),
    ('formal/Verifier.lean', 'formal/check_Verifier_axioms.lean', 5, 'Signed edge forcing, disjoint split, tree size and implication transitivity.'),
    ('formal/Debit.lean', 'formal/check_Debit_axioms.lean', 3, 'Joint child polynomial potential inequality and strict decrease given the dimension bounds.'),
    ('formal/WilsonRows.lean', 'formal/check_WilsonRows_axioms.lean', 3, 'Spatial and temporal incidence estimates and the cleared maximum-excess step.'),
    ('formal/PortFlow.lean', 'formal/check_PortFlow_axioms.lean', 7, 'Telescope, finite Bellman tables and compulsory loss for the stochastic integer process.'),

    ('formal/PhaseSum.lean', 'formal/check_PhaseSum_axioms.lean', 5, 'Multiplier filter, paired Boolean Gaussian elimination, shared-state summation, and collision implication. Not a formalization of the trilinear optimization theorem.'),
    ('formal/RegularFilter.lean', 'formal/check_RegularFilter_axioms.lean', 5, 'Common generator cancellation under supplied ring and Bézout hypotheses, and adaptive oracle obstruction. Not a formalized polynomial Euclid solver or hidden-rank theorem.'),
    ('formal/RecordGate.lean', 'formal/check_RecordGate_axioms.lean', 10, 'Integer gate identities, cleared record pivot, centered arithmetic, first ascent and a family of deep children. No analytic ballot or eventual absorption claim.'),
    ('formal/PricedReceiver.lean', 'formal/check_PricedReceiver_axioms.lean', 6, 'Abstract path costs, consistency, tight-subgraph obstruction and lifting. Does not formalize host semantics or the quartic obstruction.'),

    ('formal/CertifiedRecurrence.lean', 'formal/check_recurrence_axioms.lean', 8,
     'Finite determinacy under an explicitly supplied recurrence law, short residual witnesses, transport, prefix ambiguity, and Pell output-size floor. Does not formalize Cayley-Hamilton, polynomial gcd, Hankel acquisition, or the Python certificate checker.'),
    ('foundations/common_Closure.lean', 'foundations/common_check_axioms.lean', 8,
     'Exact observation agreement under a supplied closed family of continuations and its logical consequences. Does not formalize the analytic Gram, Schur, or infinite-tail theorems.'),
    ('foundations/RWLCNormalization.lean', 'foundations/check_normalization_axioms.lean', 16,
     'Bidirectional composition and conditional termination, confluence, and consequence normalization. Does not prove that an arbitrary arithmetic or analytic system has such a normalization.'),
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(lean_location):
    lean = Path(shutil.which(lean_location) or lean_location).resolve()
    if not lean.is_file():
        raise ValueError('Supply Lean 4.19.0 with --lean-bin or SUFFICIENT_LEAN.')
    version = subprocess.run([str(lean), '--version'], check=True,
                             capture_output=True, text=True).stdout.strip()
    if not re.search(r'version 4\.19\.0(?:,|\s)', version):
        raise ValueError('This proof package is pinned to Lean 4.19.0: ' + version)
    receipts = []
    with tempfile.TemporaryDirectory(prefix='sufficient-lean-') as temporary:
        build_dir = Path(temporary)
        env = os.environ.copy()
        env['LEAN_PATH'] = str(build_dir) + (os.pathsep + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
        for source_name, audit_name, count, scope in SPECS:
            source, audit = ROOT / source_name, ROOT / audit_name
            source_text = source.read_text()
            if re.search(r'\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s', source_text, re.M):
                raise ValueError('Forbidden proof shortcut in ' + source_name)
            build = subprocess.run([str(lean), '-o', str(build_dir/(source.stem+'.olean')), str(source)],
                                   cwd=ROOT, env=env, capture_output=True, text=True, check=True)
            names = re.findall(r'^#print axioms (\S+)\s*$', audit.read_text(), re.M)
            if len(names) != count or len(set(names)) != count:
                raise ValueError('Incomplete or duplicate audit declarations: ' + audit_name)
            generated = build_dir/(source.stem+'_audit.lean')
            generated.write_text(audit.read_text()+'\n'+'\n'.join('#check '+name for name in names)+'\n')
            checked = subprocess.run([str(lean), str(generated)], cwd=ROOT, env=env,
                                     capture_output=True, text=True, check=True)
            if 'sorryAx' in checked.stdout or ': error:' in checked.stdout+checked.stderr:
                raise ValueError('Invalid Lean audit output')
            axioms = {}
            for match in re.finditer(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", checked.stdout, re.M):
                name, deps = match.groups()
                if name in axioms:
                    raise ValueError('Duplicate checked declaration ' + name)
                ds = [s.strip() for s in deps.split(',')] if deps else []
                if set(ds)-ALLOWED:
                    raise ValueError('Unexpected axiom dependencies: '+str(ds))
                axioms[name] = ds
            if set(axioms) != set(names):
                raise ValueError('Missing axiom audit output')
            receipts.append({'source':source_name, 'source_sha256':digest(source),
                'audit':audit_name, 'audit_sha256':digest(audit), 'theorem_count':count,
                'axioms':axioms, 'build_stdout':build.stdout, 'build_stderr':build.stderr,
                'audit_stdout':checked.stdout, 'audit_stderr':checked.stderr, 'scope':scope})
    result = {'status':'PASS','lean_version':version,'lean_binary_sha256':digest(lean),
              'theorems':sum(r['theorem_count'] for r in receipts),'modules':receipts,
              'core_workbench_rebuilt':False,
              'scope':'Fresh auxiliary-module compilation and exact axiom/type audit. Historical core workbench receipts are preserved separately.'}
    path = ROOT/'evidence/lean_receipt.json'
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':'PASS','fresh_auxiliary_theorems':result['theorems']}))
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-bin', default=os.environ.get('SUFFICIENT_LEAN') or os.environ.get('RWLC_LEAN') or 'lean')
    verify(parser.parse_args().lean_bin)
