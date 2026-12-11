"""Replay the twelve inherited Python suites in isolated complete app copies.

The source snapshot and exact stdout bytes are hashed.  Suites may regenerate
their historical fixtures only inside their own temporary copy.  This runner
does not execute the new raw m=3 frontier diagnostic.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


HERE = Path(__file__).resolve().parent
APP = HERE.parent
SUITES = (
    'matching_extension/compiler/test_acquired_matching.py',
    'matching_extension/compiler/test_acquired_boundary.py',
    'matching_extension/compiler/universal_solver.py',
    'matching_extension/theory/test_theory.py',
    'matching_extension/theory/test_symbolic_matching.py',
    'matching_extension/theory/reduced_core_parameter_test.py',
    'hall_push/theory/test_hall_learning.py',
    'hall_push/boundary/test_parameter_elimination.py',
    'hall_push/test_profile_dp.py',
    'hall_push/test_profile_frontier.py',
    'hall_push/boundary/review_profile_certificates.py',
    'hall_push/theory/frontier_review.py',
)


def python_hashes(directory):
    return {str(path.relative_to(directory)): sha256(path.read_bytes()).hexdigest()
            for path in sorted(directory.rglob('*.py'))}


def main():
    started = time.monotonic()
    destination = HERE / 'evidence'
    logs = destination / 'inherited_stdout'
    logs.mkdir(parents=True, exist_ok=True)
    results = {}
    with tempfile.TemporaryDirectory(prefix='resource-inherited-replay-') as directory:
        work = Path(directory)
        snapshot = work / 'source_snapshot'
        shutil.copytree(APP, snapshot,
                        ignore=shutil.ignore_patterns('__pycache__', '.lake', '*.olean'))
        sources = python_hashes(snapshot)
        snapshot_digest = sha256(json.dumps(sources, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        manifest_hash = sha256((snapshot / 'MANIFEST.json').read_bytes()).hexdigest()
        manifest = json.loads((snapshot / 'MANIFEST.json').read_text())
        if not set(SUITES) <= set(manifest['python_suites']):
            raise ValueError('The inherited suite inventory is not present in the source manifest.')

        def replay(index, relative):
            copied = work / ('suite_' + str(index)) / 'application'
            shutil.copytree(snapshot, copied)
            before = python_hashes(copied)
            if before != sources:
                raise AssertionError('Temporary source copy differs from frozen source snapshot.')
            suite = copied / relative
            start = time.monotonic()
            process = subprocess.run([sys.executable, str(suite)], cwd=suite.parent,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            elapsed = time.monotonic() - start
            after = python_hashes(copied)
            name = relative.replace('/', '__').removesuffix('.py') + '.stdout.txt'
            (logs / name).write_bytes(process.stdout)
            return relative, dict(exit_code=process.returncode, seconds=round(elapsed, 3),
                stdout_file='inherited_stdout/' + name,
                stdout_sha256=sha256(process.stdout).hexdigest(), stdout_bytes=len(process.stdout),
                suite_source_sha256=sources[relative],
                python_snapshot_sha256=snapshot_digest, python_sources_unchanged=after == before)

        with ThreadPoolExecutor(max_workers=2) as pool:
            futures = [pool.submit(replay, index, relative) for index, relative in enumerate(SUITES)]
            for future in as_completed(futures):
                relative, result = future.result()
                results[relative] = result
                okay = result['exit_code'] == 0 and result['python_sources_unchanged']
                print(relative + (' PASS' if okay else ' FAIL'), flush=True)
    okay = (set(results) == set(SUITES)
            and all(result['exit_code'] == 0 and result['python_sources_unchanged'] for result in results.values()))
    receipt = dict(status='PASS' if okay else 'FAIL', suite_count=len(results),
        seconds=round(time.monotonic() - started, 3), python_version=sys.version,
        source_manifest_sha256=manifest_hash, python_snapshot_sha256=snapshot_digest,
        sources=sources, suites={relative: results[relative] for relative in SUITES},
        scope='All twelve inherited Python suites executed unmodified against one frozen current-source '
              'snapshot, each in a separate complete temporary application copy. Source code and exact '
              'stdout bytes are hash-bound; regenerated fixtures and historical evidence never touch '
              'the retained application. No Lean/kernel claim and no new raw m=3 frontier rerun.')
    (destination / 'inherited_python_replay.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': receipt['status'], 'suites': len(results),
                      'seconds': receipt['seconds'], 'python_snapshot_sha256': snapshot_digest}), flush=True)
    if not okay:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
