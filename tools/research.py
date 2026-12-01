#!/usr/bin/env python3
"""Inspect and checkpoint the research queue; never execute proofs or run an agent.

A successful check establishes metadata consistency and hash freshness only.
Statement fidelity remains an explicit review; Lean/workbench gates are separate.
"""
import argparse
import copy
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

ROOT = Path(__file__).resolve().parents[1]
QUEUE = 'autonomy/tasks.json'
STATUSES = {'pending', 'in_progress', 'done', 'blocked', 'refuted'}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
MUTABLE = {'status', 'summary', 'evidence', 'declarations', 'statement_review',
           'attempts', 'blocker', 'checkpoint', 'priority'}
SCOPE = ('Metadata and provenance check only; this command does not run Lean, '
         'establish statement fidelity, or certify completion of the mathematics.')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def within(root, name):
    require(isinstance(name, str) and name, 'A repository-relative path is required')
    p = Path(name)
    require(not p.is_absolute(), f'Absolute path is not portable: {name}')
    result = (root / p).resolve()
    require(result.is_relative_to(root.resolve()), f'Path escapes repository: {name}')
    return result


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, ensure_ascii=False,
                                    separators=(',', ':')).encode()).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8-sig'))


def hash_issues(root, bindings):
    issues = []
    for name, expected in bindings.items():
        path = within(root, name)
        require(isinstance(expected, str) and re.fullmatch('[0-9a-f]{64}', expected),
                f'Invalid SHA256 for {name}')
        if not path.is_file() or digest(path) != expected:
            issues.append(f'Stale or missing file: {name}')
    return issues


def catalog(root):
    records = read_json(root / 'docs/formalization_ledger.json')['records']
    successor = root / 'docs/successor_registry.json'
    extra = read_json(successor) if successor.exists() else {}
    records = records + extra.get('records', [])
    ids = {row['id'] for row in records}
    require(len(ids) == len(records), 'Duplicate contract IDs')
    for row in records + extra.get('bridges', []):
        require(not hash_issues(root, {row['file']: row['sha256']}),
                f'Stale written contract: {row["file"]}')
        require(set(row.get('prerequisites', []) + row.get('contract_ids', [])) <= ids,
                'Unknown written contract dependency')
    return ids


def load(root):
    queue = read_json(root / QUEUE)
    require(queue.get('schema') == 1, 'Unsupported queue schema')
    tasks = queue['tasks']
    require(isinstance(tasks, list), 'tasks must be a list')
    ids = [t['id'] for t in tasks]
    require(all(isinstance(i, str) and re.fullmatch('[a-z][a-z0-9_]*', i) for i in ids),
            'Invalid task ID')
    require(len(set(ids)) == len(ids), 'Duplicate task IDs')
    required = queue['campaign']['required_tasks']
    require(required and len(set(required)) == len(required) and set(required) <= set(ids),
            'Invalid required task list')
    known = catalog(root)
    by_id = {t['id']: t for t in tasks}
    for task in tasks:
        require(task['status'] in STATUSES, f'Invalid status: {task["id"]}')
        require(type(task['priority']) is int, 'Priority must be an integer')
        require(task['kind'] in {'theorem', 'implementation', 'integration', 'research'},
                f'Unknown task kind: {task["id"]}')
        require(type(task.get('requires_new_declarations')) is bool,
                'requires_new_declarations must be Boolean')
        require(task['contracts'] and set(task['contracts']) <= known,
                f'Unknown or empty task contracts: {task["id"]}')
        deps = task['depends_on']
        require(len(set(deps)) == len(deps) and set(deps) <= set(ids),
                f'Unknown or duplicate dependency: {task["id"]}')
        for item in task.get('evidence', []):
            within(root, item['path'])
        for name in task.get('deliverables', []):
            within(root, name)
    visiting, visited = set(), set()
    def visit(name):
        require(name not in visiting, f'Dependency cycle at {name}')
        if name not in visited:
            visiting.add(name)
            for dep in by_id[name]['depends_on']:
                visit(dep)
            visiting.remove(name)
            visited.add(name)
    for name in ids:
        visit(name)
    baseline = queue['baseline']
    require(not hash_issues(root, {baseline['path']: baseline['sha256']}),
            'Immutable campaign baseline is stale')
    names = read_json(within(root, baseline['path']))['declarations']
    require(all(isinstance(name, str) for name in names) and len(set(names)) == len(names),
            'Invalid baseline declaration inventory')
    return queue, set(names)


def proof_state(root):
    ledger = read_json(root / 'docs/workbench_ledger.json')
    files = ledger['reviewed_files']
    require(files and 'docs/proof_reviews.json' in files, 'Missing bound proof reviews')
    issues = hash_issues(root, files)
    reviews = read_json(root / 'docs/proof_reviews.json')['theorems']
    rows = ledger['declarations']
    require(len({r['declaration'] for r in rows}) == len(rows), 'Duplicate proof declarations')
    declarations = {r['declaration']: r for r in rows}
    for name, row in declarations.items():
        review = reviews.get(name, {})
        if (row['file'] not in files or row['contract_ids'] != review.get('contracts')
                or row['statement_review'] != review.get('statement')
                or set(row['axioms']) - ALLOWED_AXIOMS):
            issues.append(f'Stale or unreviewed declaration: {name}')
    return ledger, declarations, issues


def checkpoint(root, task, by_id, ledger, declarations):
    names = task.get('declarations', [])
    evidence = {item['path']: item['sha256'] for item in task.get('evidence', [])}
    entrypoints = {'formal/Audit.lean', 'formal/SpectralCertificates.lean',
                   'formal/SpectralCertificates/Workbench.lean'}
    sources = {p: sha for p, sha in ledger['reviewed_files'].items() if names and
               ((p.startswith('formal/') and p.endswith('.lean') and p not in entrypoints)
                or p in {'formal/lean-toolchain', 'formal/lake-manifest.json'})}
    return {'specification': fingerprint({k: v for k, v in task.items() if k not in MUTABLE}),
            'evidence': evidence, 'sources': sources,
            'completion_review': fingerprint({k: task.get(k) for k in ('summary', 'statement_review')}),
            'deliverables': {p: digest(within(root, p)) for p in task.get('deliverables', [])},
            'declarations': {n: fingerprint(declarations[n]) for n in names},
            'dependencies': {n: fingerprint(by_id[n].get('checkpoint'))
                             for n in task['depends_on']}}


def completion_issues(root, task, baseline, declarations):
    issues = []
    names = task.get('declarations', [])
    if not isinstance(names, list) or not all(isinstance(n, str) for n in names):
        return ['Completion declarations must be a list of names']
    if not all(isinstance(task.get(k), str) and task[k].strip()
               for k in ('summary', 'statement_review')):
        issues.append('Completion requires a summary and explicit statement review')
    if not task.get('evidence'):
        issues.append('Completion requires hashed evidence')
    issues += [f'Missing deliverable: {p}' for p in task.get('deliverables', [])
               if not within(root, p).is_file()]
    if len(set(names)) != len(names):
        issues.append('Duplicate completion declarations')
    if task['kind'] == 'theorem' and not names:
        issues.append('A theorem task requires reviewed declarations')
    if task['requires_new_declarations'] and not set(names) - baseline:
        issues.append('Completion requires a declaration absent from the campaign baseline')
    for name in names:
        row = declarations.get(name)
        if not row or not set(row['contract_ids']) & set(task['contracts']):
            issues.append(f'Declaration is missing or unrelated to task contracts: {name}')
    return issues


def assess(root, queue, baseline):
    ledger, declarations, global_issues = proof_state(root)
    by_id = {t['id']: t for t in queue['tasks']}
    states = {}
    def evaluate(name):
        if name in states:
            return states[name]
        task = by_id[name]
        deps = {d: evaluate(d) for d in task['depends_on']}
        reasons = hash_issues(root, {e['path']: e['sha256'] for e in task.get('evidence', [])})
        unmet = [d for d, state in deps.items() if state['effective_status'] != 'done']
        if task['status'] == 'done':
            saved = task.get('checkpoint', {})
            reasons += hash_issues(root, saved.get('sources', {}))
            reasons += hash_issues(root, saved.get('deliverables', {}))
            reasons += completion_issues(root, task, baseline, declarations)
            if not reasons:
                expected = checkpoint(root, task, by_id, ledger, declarations)
                # Keep the recorded corpus boundary: later independent modules
                # may be added, but every previously relied-on source stays bound.
                expected['sources'] = {p: ledger['reviewed_files'].get(p)
                                       for p in saved.get('sources', {})}
                if not {declarations[n]['file'] for n in task.get('declarations', [])} <= saved.get('sources', {}).keys():
                    reasons.append('Completion is missing its declaration source bindings')
                if task.get('checkpoint') != expected:
                    reasons.append('Completion checkpoint no longer matches source, review or dependencies')
            reasons += [f'Unfinished prerequisite: {d}' for d in unmet]
        state = {'id': name, 'status': task['status'],
                 'effective_status': 'stale' if reasons else task['status'],
                 'unmet_dependencies': unmet, 'issues': reasons}
        states[name] = state
        return state
    for name in by_id:
        evaluate(name)
    active = set(queue['campaign']['required_tasks'])
    frontier = list(active)
    while frontier:
        for dep in by_id[frontier.pop()]['depends_on']:
            if dep not in active:
                active.add(dep)
                frontier.append(dep)
    candidates = [t for t in queue['tasks'] if t['id'] in active and states[t['id']]['effective_status']
                  in {'pending', 'in_progress'} and not states[t['id']]['unmet_dependencies']]
    candidates.sort(key=lambda t: (t['priority'], t['status'] != 'in_progress', t['id']))
    selected = candidates[0] if candidates and not global_issues else None
    complete = not global_issues and all(states[i]['effective_status'] == 'done'
                                         for i in queue['campaign']['required_tasks'])
    if complete:
        selected = None
    return {'scope': SCOPE, 'metadata_current': not global_issues and
            not any(s['issues'] for s in states.values()), 'proof_metadata_issues': global_issues,
            'required_tasks_complete': complete,
            'campaign_status': 'ready_for_final_review' if complete else 'incomplete',
            'next': selected, 'tasks': list(states.values())}, ledger, declarations


def _record(root, payload):
    queue_path = root / QUEUE
    original = digest(queue_path)
    queue, baseline = load(root)
    report, ledger, declarations = assess(root, queue, baseline)
    by_id = {t['id']: t for t in queue['tasks']}
    require(payload.get('task_id') in by_id, 'Unknown task ID')
    status = payload.get('status')
    require(status in STATUSES - {'pending'}, 'Invalid recorded status')
    require(isinstance(payload.get('summary'), str) and payload['summary'].strip(),
            'A nonempty checkpoint summary is required')
    task = by_id[payload['task_id']]
    if status in {'in_progress', 'done'}:
        states = {s['id']: s for s in report['tasks']}
        require(all(states[d]['effective_status'] == 'done' for d in task['depends_on']),
                'Dependencies must be completed with current evidence')
    if status == 'blocked':
        require(isinstance(payload.get('blocker'), str) and payload['blocker'].strip(),
                'A blocked task requires an explicit blocker')
    evidence = []
    for item in payload.get('evidence', []):
        path = within(root, item['path'])
        require(path.is_file(), f'Missing evidence: {item["path"]}')
        actual = digest(path)
        require(item.get('sha256', actual) == actual, f'Stale supplied evidence: {item["path"]}')
        evidence.append({'path': item['path'], 'sha256': actual})
    require(len({e['path'] for e in evidence}) == len(evidence), 'Duplicate evidence paths')
    require(status != 'refuted' or evidence, 'A refutation requires retained evidence')
    task.update(status=status, summary=payload['summary'], evidence=evidence,
                declarations=payload.get('declarations', []),
                statement_review=payload.get('statement_review'), blocker=payload.get('blocker'))
    task.pop('checkpoint', None)
    if status == 'done':
        require(not report['proof_metadata_issues'], 'Current proof ledger is stale; rerun the proof gate')
        issues = completion_issues(root, task, baseline, declarations)
        require(not issues, '; '.join(issues))
        task['checkpoint'] = checkpoint(root, task, by_id, ledger, declarations)
    attempt = {k: copy.deepcopy(task.get(k)) for k in
               ('status', 'summary', 'evidence', 'declarations', 'statement_review', 'blocker', 'checkpoint')}
    attempt['recorded_at'] = datetime.now(timezone.utc).isoformat()
    task.setdefault('attempts', []).append(attempt)
    output = json.dumps(queue, indent=2, ensure_ascii=False) + '\n'
    require(digest(queue_path) == original, 'Queue changed concurrently; reread before recording')
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', newline='\n', dir=queue_path.parent,
                                     prefix='tasks-', suffix='.tmp', delete=False) as handle:
        temporary = Path(handle.name)
        handle.write(output)
    try:
        os.replace(temporary, queue_path)
    finally:
        temporary.unlink(missing_ok=True)
    return {'recorded': task['id'], 'status': status, 'scope': SCOPE}


def record(root, payload):
    lock = within(root, 'autonomy/tasks.lock')
    try:
        lock.mkdir()
    except FileExistsError:
        raise ValueError('Queue writer lock exists: autonomy/tasks.lock; no state was changed') from None
    try:
        return _record(root, payload)
    finally:
        lock.rmdir()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['check', 'status', 'next', 'start', 'record'])
    parser.add_argument('argument', nargs='?')
    args = parser.parse_args()
    try:
        require((args.argument is not None) == (args.command in {'start', 'record'}),
                'Only start TASK_ID and record PATH take an argument')
        if args.command in {'start', 'record'}:
            if args.command == 'start':
                queue, baseline = load(ROOT)
                report, _, _ = assess(ROOT, queue, baseline)
                state = next((s for s in report['tasks'] if s['id'] == args.argument), {})
                require(not report['proof_metadata_issues'] and
                        state.get('effective_status') in {'pending', 'in_progress'},
                        'Start requires a pending/in-progress task and current proof metadata')
            payload = ({'task_id': args.argument, 'status': 'in_progress',
                        'summary': 'Started the next research attempt.'} if args.command == 'start'
                       else read_json(within(ROOT, args.argument)))
            result = record(ROOT, payload)
            code = 0
        else:
            queue, baseline = load(ROOT)
            result, _, _ = assess(ROOT, queue, baseline)
            code = 0 if args.command == 'status' or result['metadata_current'] else 1
            if args.command == 'next':
                code = 0 if result['next'] or result['required_tasks_complete'] else 1
                result.pop('tasks')
        print(json.dumps(result, indent=2, ensure_ascii=False))
        return code
    except (ValueError, KeyError, TypeError, OSError) as error:
        print(json.dumps({'error': str(error), 'scope': SCOPE}, indent=2))
        return 2


if __name__ == '__main__':
    raise SystemExit(main())
