"""Freshly compile all scoped Std-only modules and audit every theorem."""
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
    ('formal/Space.lean', 'formal/check_Space_axioms.lean', 10, 'Ternary affine closure, translations and binary operations.'),
    ('formal/BinaryRank.lean', 'formal/check_BinaryRank_axioms.lean', 4, 'Coordinate dimension, strict inclusion and the intersection estimate.'),
    ('formal/ThinRows.lean', 'formal/check_ThinRows_axioms.lean', 3, 'Extraction of a bounded spanning subfamily of original generators.'),
    ('formal/CrossRows.lean', 'formal/check_CrossRows_axioms.lean', 6, 'Complete ordered cross products with arbitrary affine tails.'),
    ('formal/PartialRows.lean', 'formal/check_PartialRows_axioms.lean', 10, 'Joint blind spaces, affine cancellation, exact residuals and full neighborhoods.'),
    ('formal/CrossSums.lean', 'formal/check_CrossSums_axioms.lean', 6, 'Provenance of pivot combinations with all original rows retained.'),
    ('formal/ProbeRows.lean', 'formal/check_ProbeRows_axioms.lean', 14, 'Completeness of weight-zero, one and two tests under the quadratic promise.'),
    ('formal/Windows.lean', 'formal/check_Windows_axioms.lean', 6, 'A triangular set of quadratic probes, cardinality and injectivity.'),
    ('formal/SmallWords.lean', 'formal/check_SmallWords_axioms.lean', 4, 'Bounded provenance through XOR cancellation and minimal formal support.'),
    ('formal/Acquire.lean', 'formal/check_Acquire_axioms.lean', 5, 'Executable binary elimination with positive witnesses and dual separation.'),
    ('formal/Polar.lean', 'formal/check_Polar_axioms.lean', 3, 'Polar table linearity and the exact affine kernel on quadratics.'),
    ('formal/Width.lean', 'formal/check_Width_axioms.lean', 8, 'Width, live pivot selection and dimension outside the maximizing block.'),
    ('formal/JointBound.lean', 'formal/check_JointBound_axioms.lean', 7, 'Simultaneous bounds on both descendant spaces, including missing relations.'),
    ('formal/Cover.lean', 'formal/check_Cover_axioms.lean', 1, 'Disjoint affine partitions with a positive number of leaves.'),
    ('formal/Slicing.lean', 'formal/check_Slicing_axioms.lean', 1, 'Affine slicing to a single varying block.'),
    ('formal/AffineCount.lean', 'formal/check_AffineCount_axioms.lean', 10, 'Cardinality via distinct witnesses and the dimension of an affine slice.'),
    ('formal/Tally.lean', 'formal/check_Tally_axioms.lean', 7, 'Exact summation of disjoint leaves and transport back to original coordinates.'),
    ('formal/TallyTests.lean', 'formal/check_TallyTests_axioms.lean', 5, 'Count width and failures due to omitted coordinates or repeated leaves.'),
    ('formal/Plan.lean', 'formal/check_Plan_axioms.lean', 6, 'Existence, universal size bound and affine refinement of legal pivot trees.'),
    ('formal/SI17.lean', 'formal/check_SI17_axioms.lean', 4, 'Structured and complete counting, source probes and transfer under a supplied binding.'),
    ('formal/ProbeTests.lean', 'formal/check_ProbeTests_axioms.lean', 5, 'Edits, hidden residuals, and deletion of a real witness by an invalid lift.'),
    ('formal/Discover.lean', 'formal/check_Discover_axioms.lean', 6, 'Extraction of a source combination for any requested neighbor sum or a refutation.'),
    ('formal/FromSource.lean', 'formal/check_FromSource_axioms.lean', 5, 'Executable complete-frame test, verified acquisition, and structural count.'),
    ('formal/InfiniteRows.lean', 'formal/check_InfiniteRows_axioms.lean', 6, 'Infinite sources, finite preservation of every row word and late contradictions.'),
    ('formal/DualSize.lean', 'formal/check_DualSize_axioms.lean', 2, 'Quadratic length bound for a dual witness of rejection.'),
    ('formal/AcqDemo.lean', 'formal/check_AcqDemo_axioms.lean', 14, 'Kernel-reduced recovery, separation, joint recovery and exact five-witness test.'),
    ('formal/ThreeBlocks.lean', 'formal/check_ThreeBlocks_axioms.lean', 10, 'Symbolic grid counts, 766 and the same-polar constant perturbation.'),
    ('formal/PairCover.lean', 'formal/check_PairCover_axioms.lean', 3, 'Upper bound by pairing the remaining isolated witnesses.'),
    ('formal/LeafGeometry.lean', 'formal/check_LeafGeometry_axioms.lean', 5, 'An affine piece in the three-block union lies in one block or has two points.'),
    ('formal/BitPrice.lean', 'formal/check_BitPrice_axioms.lean', 8, 'Binary carries and the lower cost of covering a punctured block.'),
    ('formal/PriceLower.lean', 'formal/check_PriceLower_axioms.lean', 10, 'Exact minimum for disjoint affine partitions of three equal blocks.'),
    ('formal/MixedDemo.lean', 'formal/check_MixedDemo_axioms.lean', 11, 'Pullback, an affine shear, its sensitivity, and the exact optimum after mixing.'),
    ('formal/Matching.lean', 'formal/check_Matching_axioms.lean', 8, 'Deleting a perfect matching costs one blind dimension and gives 8203 at size 12.'),
    ('formal/PairBarrier.lean', 'formal/check_PairBarrier_axioms.lean', 9, 'Independent clauses force many affine pieces, even with overlap.'),
    ('formal/Product.lean', 'formal/check_Product_axioms.lean', 10, 'Product counts, necessity of exchange closure, diagonal loss and triangular XOR.'),
    ('formal/NoTrap.lean', 'formal/check_NoTrap_axioms.lean', 3, 'Finite resolution horizon, absence of invariant traps and logarithmic defect regime.'),
    ('formal/SI17Audit.lean', 'formal/check_SI17Audit_axioms.lean', 2, 'Aggregate theorem on frame recognition, counting or obstruction, and mixed optimum.'),
]


def run_lean(*args, **kwargs):
    try:
        return subprocess.run(*args, **kwargs)
    except subprocess.CalledProcessError as exc:
        raise ValueError(str(exc.stdout)+str(exc.stderr)) from exc


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(lean_location):
    lean = Path(shutil.which(lean_location) or lean_location).resolve()
    if not lean.is_file():
        raise ValueError('Supply Lean 4.19.0 with --lean-bin or SUFFICIENT_LEAN.')
    version = run_lean([str(lean), '--version'], check=True,
                             capture_output=True, text=True).stdout.strip()
    if not re.search(r'version 4\.19\.0(?:,|\s)', version):
        raise ValueError('This proof package is pinned to Lean 4.19.0: ' + version)
    receipts = []
    with tempfile.TemporaryDirectory(prefix='sufficient-lean-') as temporary:
        build_dir = Path(temporary)
        env = os.environ.copy()
        env['LEAN_PATH'] = str(build_dir)
        for source_name, audit_name, count, scope in SPECS:
            source, audit = ROOT / source_name, ROOT / audit_name
            source_text = source.read_text()
            if re.search(r'\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\s', source_text, re.M):
                raise ValueError('Forbidden proof shortcut in ' + source_name)
            build = run_lean([str(lean), '-o', str(build_dir/(source.stem+'.olean')), str(source)],
                                   cwd=ROOT, env=env, capture_output=True, text=True, check=True)
            if build.stderr or build.stdout:
                raise ValueError('Unexpected Lean build messages in ' + source_name + '\n' + build.stdout+build.stderr)
            names = re.findall(r'^#print axioms (\S+)\s*$', audit.read_text(), re.M)
            if len(names) != count or len(set(names)) != count:
                raise ValueError('Incomplete or duplicate audit declarations: ' + audit_name)
            generated = build_dir/(source.stem+'_audit.lean')
            generated.write_text(audit.read_text()+'\n'+'\n'.join('#check '+name for name in names)+'\n')
            checked = run_lean([str(lean), str(generated)], cwd=ROOT, env=env,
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
        # Post-build inspection only. No proof module imports this script.
        edge_probe = build_dir/'ReadEdges.lean'
        edge_probe.write_text('import Lean\nimport SI17Audit\nopen Lean\nrun_cmd\n  let env ← getEnv\n  for (n, ci) in env.constants.toList do\n    let localName := fun (c : Name) =>\n      let s := c.toString\n      s.startsWith "Joint." || s.startsWith "SpectralCertificates.Debit." ||\n        s.startsWith "FiniteDecision." || (s.startsWith "_private." && (s.splitOn "Joint.").length > 1)\n    if localName n then\n      let cs := ((ci.getUsedConstantsAsSet.toList.filter localName).map Name.toString)\n      IO.println (String.intercalate " " ((n.toString)::cs))\n')
        edges = run_lean([str(lean), str(edge_probe)], cwd=ROOT, env=env,
                         capture_output=True, text=True, check=True).stdout
        graph = {}
        for s in edges.splitlines():
            if s.strip():
                n, *used = s.split()
                graph[n] = sorted(set(used))
        catalogue = ROOT/'evidence/counting_index.json'
        idx = json.loads(catalogue.read_text())
        new = {key for module in receipts for key in module['axioms'] if key.startswith('Joint.')}
        if new != set(idx):
            raise ValueError('Missing or stale Joint declarations')
        for name, info in idx.items():
            source = ROOT/info['source']
            lines = source.read_text().splitlines()
            start = info['line']
            if name not in graph or lines[start-1].split()[:2] != ['theorem',name.split('.')[-1]]:
                raise ValueError('Missing declaration '+name)
            stop = start
            for j in range(start, len(lines)):
                if lines[j] and not lines[j][0].isspace():
                    break
                if lines[j].strip():
                    stop = j+1
            info['end_line'] = stop
            info['source_sha256'] = digest(source)
            info['project_constants'] = graph[name]
            # Follow internal helper declarations to the next audited statement.
            seen, hits, queue = set(), set(), graph[name].copy()
            while queue:
                x = queue.pop()
                if x in seen:
                    continue
                seen.add(x)
                if x in new or x.startswith(('FiniteDecision.', 'SpectralCertificates.Debit.')):
                    hits.add(x)
                else:
                    queue.extend(graph.get(x, []))
            info['next_named_dependencies'] = sorted(hits - {name})
        catalogue.write_text(json.dumps(idx, indent=2)+'\n')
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
