"""Regression checks for queue metadata gates, using synthetic proof metadata only.

These fixtures test bookkeeping and provenance rejection; they are not Lean proofs.
"""
import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location('research', ROOT / 'tools/research.py')
research = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(research)


class QueueTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name) / 'project'
        self.root.mkdir()
        self.write('math/contract.md', 'Synthetic contract for metadata tests.\n')
        self.write('formal/New.lean', '-- Synthetic fixture; not a compiled theorem.\n')
        self.write('formal/Helper.lean', '-- Synthetic shared definition.\n')
        self.write('formal/lean-toolchain', 'synthetic-toolchain\n')
        self.write_json('formal/lake-manifest.json', {'synthetic': True})
        self.write('evidence/proof.log', 'synthetic recorded validation output\n')
        records = [{'id': name, 'file': 'math/contract.md', 'lines': [1, 1],
                    'sha256': self.hash('math/contract.md'), 'prerequisites': []}
                   for name in ('CO.03', 'CO.05')]
        self.write_json('docs/formalization_ledger.json', {'records': records[:1]})
        self.write_json('docs/successor_registry.json', {'records': records[1:]})
        rows = [{'declaration': name, 'file': 'formal/New.lean', 'group': 'New',
                 'contract_ids': [contract], 'statement_review': 'Synthetic scope review.',
                 'elaborated_type': 'Synthetic type, not kernel evidence.',
                 'axioms': [], 'project_dependencies': []}
                for name, contract in [('Example.old', 'CO.03'), ('Example.fresh', 'CO.03'),
                                       ('Example.unrelated', 'CO.05')]]
        self.write_json('docs/proof_reviews.json', {'theorems': {
            r['declaration']: {'contracts': r['contract_ids'],
                               'statement': r['statement_review'], 'module': 'New'} for r in rows}})
        self.write_json('docs/workbench_ledger.json', {
            'declarations': rows,
            'reviewed_files': {p: self.hash(p) for p in
                               ['formal/New.lean', 'formal/Helper.lean', 'formal/lean-toolchain',
                                'formal/lake-manifest.json', 'docs/proof_reviews.json']}})
        self.write_json('autonomy/baseline.json', {'declarations': ['Example.old']})
        prove = {'id': 'prove', 'title': 'Prove the new bridge', 'priority': 1,
                 'kind': 'theorem', 'status': 'pending', 'depends_on': [],
                 'contracts': ['CO.03'], 'requires_new_declarations': True,
                 'deliverables': ['formal/New.lean'], 'acceptance': ['Exact scope review'],
                 'evidence': [], 'attempts': [], 'declarations': [],
                 'statement_review': None, 'blocker': None}
        use = copy.deepcopy(prove)
        use.update(id='use', title='Integrate bridge', priority=2, kind='integration',
                   depends_on=['prove'], requires_new_declarations=False)
        self.write_json(research.QUEUE, {'schema': 1,
            'campaign': {'id': 'test', 'required_tasks': ['prove', 'use']},
            'baseline': {'path': 'autonomy/baseline.json',
                         'sha256': self.hash('autonomy/baseline.json')}, 'tasks': [prove, use]})

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def write_json(self, name, value):
        self.write(name, json.dumps(value, indent=2) + '\n')

    def hash(self, name):
        return research.digest(self.root / name)

    def queue(self):
        return research.read_json(self.root / research.QUEUE)

    def change(self, operation):
        queue = self.queue()
        operation(queue)
        self.write_json(research.QUEUE, queue)

    def report(self):
        queue, baseline = research.load(self.root)
        return research.assess(self.root, queue, baseline)[0]

    def finish(self, task_id='prove', declarations=None):
        return research.record(self.root, {'task_id': task_id, 'status': 'done',
            'summary': 'Synthetic task validation completed.',
            'evidence': [{'path': 'evidence/proof.log'}],
            'declarations': ['Example.fresh'] if declarations is None else declarations,
            'statement_review': 'Reviewed the exact hypotheses and conclusion in the synthetic fixture.'})

    def cli(self, *arguments):
        with patch.object(research, 'ROOT', self.root), patch('sys.argv', ['research.py', *arguments]):
            with contextlib.redirect_stdout(io.StringIO()) as output:
                code = research.main()
        return code, json.loads(output.getvalue())

    def test_read_only_commands_and_deterministic_next(self):
        before = self.hash(research.QUEUE)
        for command in ['check', 'status', 'next']:
            code, output = self.cli(command)
            self.assertEqual(code, 0)
            self.assertEqual(output['next']['id'], 'prove')
            self.assertFalse(output['required_tasks_complete'])
            self.assertIn('does not run Lean', output['scope'])
        self.assertEqual(before, self.hash(research.QUEUE))

    def test_duplicate_cycle_unknown_dependency_and_contract(self):
        original = self.queue()
        mutations = [lambda q: q['tasks'].append(copy.deepcopy(q['tasks'][0])),
                     lambda q: q['tasks'][0].update(depends_on=['use']),
                     lambda q: q['tasks'][0].update(depends_on=['missing']),
                     lambda q: q['tasks'][0].update(contracts=['UNKNOWN.01'])]
        for mutate in mutations:
            with self.subTest(mutation=mutate):
                self.write_json(research.QUEUE, original)
                self.change(mutate)
                with self.assertRaises(ValueError):
                    research.load(self.root)

    def test_existing_unknown_and_unrelated_declarations_rejected(self):
        before = self.hash(research.QUEUE)
        for name in ['Example.old', 'Example.missing', 'Example.unrelated']:
            with self.subTest(declaration=name), self.assertRaises(ValueError):
                self.finish(declarations=[name])
            self.assertEqual(before, self.hash(research.QUEUE))

    def test_completion_requires_review_and_evidence(self):
        for missing in ['statement_review', 'evidence']:
            payload = {'task_id': 'prove', 'status': 'done', 'summary': 'Completed.',
                       'statement_review': 'Exact review.', 'declarations': ['Example.fresh'],
                       'evidence': [{'path': 'evidence/proof.log'}]}
            payload.pop(missing)
            with self.subTest(missing=missing), self.assertRaises(ValueError):
                research.record(self.root, payload)

    def test_completion_and_dependency_order(self):
        with self.assertRaisesRegex(ValueError, 'Dependencies'):
            self.finish('use', [])
        self.finish()
        self.assertEqual(self.report()['next']['id'], 'use')
        self.finish('use', [])
        report = self.report()
        self.assertTrue(report['required_tasks_complete'])
        self.assertEqual(report['campaign_status'], 'ready_for_final_review')
        self.assertTrue(report['metadata_current'])

    def test_stale_evidence_invalidates_dependents(self):
        self.finish()
        self.finish('use', [])
        self.write('evidence/proof.log', 'changed evidence\n')
        report = self.report()
        self.assertFalse(report['required_tasks_complete'])
        self.assertFalse(report['metadata_current'])
        self.assertIsNone(report['next'])
        self.assertTrue(all(t['effective_status'] == 'stale' for t in report['tasks']))
        self.assertEqual(self.cli('check')[0], 1)

    def test_source_and_review_staleness_rejected(self):
        self.finish()
        self.write('formal/New.lean', 'changed mathematical source\n')
        report = self.report()
        self.assertTrue(report['proof_metadata_issues'])
        self.assertEqual(report['tasks'][0]['effective_status'], 'stale')
        self.assertIsNone(report['next'])
        with self.assertRaisesRegex(ValueError, 'proof ledger is stale'):
            self.finish()
        self.write('formal/New.lean', '-- Synthetic fixture; not a compiled theorem.\n')
        reviews = research.read_json(self.root / 'docs/proof_reviews.json')
        reviews['theorems']['Example.fresh']['statement'] = 'Revised synthetic scope review.'
        self.write_json('docs/proof_reviews.json', reviews)
        self.assertTrue(self.report()['proof_metadata_issues'])
        # Simulate refreshed, internally consistent reviewed metadata; the earlier
        # task still binds the old statement review and therefore becomes stale.
        ledger = research.read_json(self.root / 'docs/workbench_ledger.json')
        ledger['reviewed_files']['docs/proof_reviews.json'] = self.hash('docs/proof_reviews.json')
        ledger['declarations'][1]['statement_review'] = 'Revised synthetic scope review.'
        self.write_json('docs/workbench_ledger.json', ledger)
        self.assertFalse(self.report()['proof_metadata_issues'])
        self.assertEqual(self.report()['tasks'][0]['effective_status'], 'stale')

    def test_missing_or_changed_implementation_deliverable(self):
        self.finish()
        self.change(lambda q: q['tasks'][1].update(deliverables=['src/compiler.py']))
        with self.assertRaisesRegex(ValueError, 'Missing deliverable'):
            self.finish('use', [])
        self.write('src/compiler.py', '# Checked implementation fixture.\n')
        self.finish('use', [])
        self.assertTrue(self.report()['required_tasks_complete'])
        self.write('src/compiler.py', '# Changed implementation fixture.\n')
        report = self.report()
        self.assertEqual(report['tasks'][0]['effective_status'], 'done')
        self.assertEqual(report['tasks'][1]['effective_status'], 'stale')
        self.assertFalse(report['required_tasks_complete'])

    def test_changed_existing_proof_corpus_and_toolchain_after_ledger_refresh(self):
        self.finish()
        for name in ['formal/Helper.lean', 'formal/lean-toolchain', 'formal/lake-manifest.json']:
            with self.subTest(source=name):
                original = (self.root / name).read_text()
                self.write(name, original + '\n')
                ledger = research.read_json(self.root / 'docs/workbench_ledger.json')
                ledger['reviewed_files'][name] = self.hash(name)
                self.write_json('docs/workbench_ledger.json', ledger)
                report = self.report()
                self.assertFalse(report['proof_metadata_issues'])
                self.assertEqual(report['tasks'][0]['effective_status'], 'stale')
                self.write(name, original)
                ledger['reviewed_files'][name] = self.hash(name)
                self.write_json('docs/workbench_ledger.json', ledger)

    def test_unrelated_new_ledger_entry_preserves_prior_checkpoint(self):
        self.finish()
        ledger = research.read_json(self.root / 'docs/workbench_ledger.json')
        ledger['unrelated_later_audit_metadata'] = 'later full proof gate'
        self.write('formal/Independent.lean', '-- New independent module.\n')
        ledger['reviewed_files']['formal/Independent.lean'] = self.hash('formal/Independent.lean')
        self.write_json('docs/workbench_ledger.json', ledger)
        self.assertEqual(self.report()['tasks'][0]['effective_status'], 'done')

    def test_changed_task_scope_or_dependency_checkpoint_invalidates_done(self):
        self.finish()
        self.finish('use', [])
        self.change(lambda q: q['tasks'][0]['acceptance'].append('Additional proof obligation'))
        self.assertFalse(self.report()['required_tasks_complete'])
        self.assertEqual(self.report()['tasks'][1]['effective_status'], 'stale')

    def test_changed_completion_review_or_summary_is_stale(self):
        self.finish()
        original = self.queue()
        for field in ['statement_review', 'summary']:
            with self.subTest(field=field):
                self.write_json(research.QUEUE, original)
                self.change(lambda q: q['tasks'][0].update({field: 'Changed result or scope.'}))
                report = self.report()
                self.assertFalse(report['proof_metadata_issues'])
                self.assertEqual(report['tasks'][0]['effective_status'], 'stale')
                self.assertIsNone(report['next'])

    def test_completed_required_campaign_does_not_select_optional_frontier(self):
        optional = copy.deepcopy(self.queue()['tasks'][0])
        optional.update(id='optional_frontier', priority=0)
        self.change(lambda q: q['tasks'].append(optional))
        self.finish()
        self.finish('use', [])
        report = self.report()
        self.assertTrue(report['required_tasks_complete'])
        self.assertEqual(report['campaign_status'], 'ready_for_final_review')
        self.assertIsNone(report['next'])
        self.assertEqual(self.cli('next')[0], 0)

    def test_unrelated_optional_task_is_not_selected_when_required_tasks_blocked(self):
        optional = copy.deepcopy(self.queue()['tasks'][0])
        optional.update(id='optional_frontier', priority=0)
        self.change(lambda q: q['tasks'].append(optional))
        research.record(self.root, {'task_id': 'prove', 'status': 'blocked',
            'summary': 'Required branch has a retained blocker.', 'blocker': 'Missing hypothesis.'})
        report = self.report()
        self.assertFalse(report['required_tasks_complete'])
        self.assertIsNone(report['next'])
        # Explicit requests remain possible even outside the default campaign.
        self.assertEqual(self.cli('start', 'optional_frontier')[0], 0)
        self.assertIsNone(self.report()['next'])

    def test_optional_prerequisite_of_required_task_is_selected(self):
        optional = copy.deepcopy(self.queue()['tasks'][0])
        optional.update(id='optional_bridge', priority=0)
        def change(queue):
            queue['tasks'].append(optional)
            queue['tasks'][0]['depends_on'] = ['optional_bridge']
        self.change(change)
        self.assertEqual(self.report()['next']['id'], 'optional_bridge')

    def test_blocked_and_refuted_never_satisfy_dependencies(self):
        for status in ['blocked', 'refuted']:
            research.record(self.root, {'task_id': 'prove', 'status': status,
                'summary': 'A retained obstruction prevents this target.', 'blocker': 'Missing hypothesis.',
                'evidence': [{'path': 'evidence/proof.log'}]})
            report = self.report()
            self.assertFalse(report['required_tasks_complete'])
            self.assertIsNone(report['next'])
            self.assertEqual(report['tasks'][1]['unmet_dependencies'], ['prove'])
            with self.assertRaisesRegex(ValueError, 'Dependencies'):
                self.finish('use', [])

    def test_blocker_and_refutation_evidence_required(self):
        for status in ['blocked', 'refuted']:
            with self.subTest(status=status), self.assertRaises(ValueError):
                research.record(self.root, {'task_id': 'prove', 'status': status,
                                            'summary': 'Attempt stopped.'})

    def test_path_escape_absolute_and_symlink_escape(self):
        outside = self.root.parent / 'outside.log'
        outside.write_text('outside\n')
        for path in ['../outside.log', str(outside)]:
            with self.subTest(path=path), self.assertRaises(ValueError):
                research.record(self.root, {'task_id': 'prove', 'status': 'in_progress',
                    'summary': 'Checkpoint.', 'evidence': [{'path': path}]})
        with self.subTest(path='symlink escape'):
            try:
                (self.root / 'evidence/link.log').symlink_to(outside)
            except (OSError, NotImplementedError):
                self.skipTest('Symlink creation is unavailable; other escape cases still ran')
            with self.assertRaises(ValueError):
                research.record(self.root, {'task_id': 'prove', 'status': 'in_progress',
                    'summary': 'Checkpoint.', 'evidence': [{'path': 'evidence/link.log'}]})

    def test_wrong_evidence_digest_and_tampered_baseline(self):
        with self.assertRaisesRegex(ValueError, 'Stale supplied evidence'):
            research.record(self.root, {'task_id': 'prove', 'status': 'in_progress',
                'summary': 'Checkpoint.', 'evidence': [{'path': 'evidence/proof.log', 'sha256': '0'*64}]})
        self.write_json('autonomy/baseline.json', {'declarations': []})
        with self.assertRaisesRegex(ValueError, 'baseline is stale'):
            research.load(self.root)

    def test_writer_lock_prevents_overlapping_mutations(self):
        lock = self.root / 'autonomy/tasks.lock'
        lock.mkdir()
        before = self.hash(research.QUEUE)
        with self.assertRaisesRegex(ValueError, 'writer lock exists'):
            self.finish()
        self.assertEqual(before, self.hash(research.QUEUE))
        self.assertTrue(lock.exists())
        lock.rmdir()
        self.finish()
        self.assertFalse(lock.exists())

    def test_structured_record_and_start_preserve_attempt_history(self):
        self.assertEqual(self.cli('start', 'prove')[0], 0)
        self.assertEqual(len(self.queue()['tasks'][0]['attempts']), 1)
        self.write_json('autonomy/records/prove.json', {'task_id': 'prove', 'status': 'done',
            'summary': 'Recorded exact synthetic scope.', 'evidence': [{'path': 'evidence/proof.log'}],
            'declarations': ['Example.fresh'], 'statement_review': 'Scope reviewed explicitly.'})
        self.assertEqual(self.cli('record', 'autonomy/records/prove.json')[0], 0)
        task = self.queue()['tasks'][0]
        self.assertEqual(len(task['attempts']), 2)
        self.assertEqual(task['evidence'][0]['sha256'], self.hash('evidence/proof.log'))
        self.assertEqual(self.cli('start', 'prove')[0], 2)


if __name__ == '__main__':
    unittest.main(verbosity=2)
