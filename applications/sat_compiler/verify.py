"""Replay the current SAT continuation without mutating its retained evidence.

The manifest binds sources to the recorded audit. --python freshly runs the
executable checks in a temporary copy. --lean freshly compiles every proof body
in SATFormal and checks every listed endpoint's axioms. Supplied library paths
are dependencies, not a claim that those dependencies were rebuilt in this run.
Use formal/lakefile.toml for a source-pinned dependency build from a clean clone.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def check_manifest():
    manifest = json.loads((ROOT / 'MANIFEST.json').read_text())
    for name, expected in manifest['sha256'].items():
        actual = sha(ROOT / name)
        if actual != expected:
            raise ValueError('Source/evidence changed: ' + name)
    return manifest

def run(args, *, cwd, env=None, negative=False):
    start = time.monotonic()
    process = subprocess.run(args, cwd=cwd, env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = process.stdout
    if negative:
        intended = (process.returncode != 0
            and 'Tactic `decide` proved that the proposition' in text and 'is false' in text)
        setup_error = re.search(r'unknown namespace|[Uu]nknown identifier|unknown constant|'
                               r'failed to synthesize|object file .* does not exist|unexpected token', text)
        if not intended or setup_error:
            raise RuntimeError('Negative control failed for the wrong reason:\n' + text)
    elif process.returncode or 'warning:' in text:
        raise RuntimeError('Replay failed:\n' + text)
    return {'exit_code': process.returncode,
            'seconds': round(time.monotonic()-start, 3), 'output': text}

def parse_axioms(text):
    text = re.sub(r'\[([^\]]*)\]', lambda m: '[' + ' '.join(m.group(1).split()) + ']', text)
    text = re.sub(r'\n[ \t]+', ' ', text)
    result = {}
    for line in text.splitlines():
        match = re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
        if not match:
            raise ValueError('Unexpected audit output: ' + line)
        name, values = match.groups()
        values = values.split(', ') if values else []
        if name in result or set(values)-ALLOWED_AXIOMS:
            raise ValueError('Unapproved or duplicate axiom result: ' + line)
        result[name] = values
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--python', action='store_true', help='freshly run executable checks')
    parser.add_argument('--lean', type=Path, help='pinned Lean 4.36.0 executable')
    parser.add_argument('--dependency-path', type=Path, action='append', default=[])
    parser.add_argument('--output', type=Path, help='write this run receipt outside retained evidence')
    args = parser.parse_args()
    manifest = check_manifest()
    receipt = {'status': 'RUNNING', 'bound_files': len(manifest['sha256']),
               'manifest_sha256': sha(ROOT / 'MANIFEST.json'), 'checks': {}}
    with tempfile.TemporaryDirectory(prefix='sat-current-replay-') as directory:
        work = Path(directory)
        if args.python:
            copied = work / 'application'
            shutil.copytree(ROOT, copied, ignore=shutil.ignore_patterns('.lake', '__pycache__', '*.olean', '.replay'))
            for relative in manifest['python_suites']:
                source = copied / relative
                result = run([sys.executable, str(source)], cwd=source.parent)
                receipt['checks'][relative] = result
                print(relative + ' PASS', flush=True)
        if args.lean:
            lean = args.lean.resolve()
            version = subprocess.check_output([str(lean), '--version'], text=True).strip()
            if 'version 4.36.0,' not in version:
                raise ValueError('Use Lean 4.36.0: ' + version)
            build = work / 'lean'
            build.mkdir()
            env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(build)] +
                       [str(p.resolve()) for p in args.dependency_path]))
            receipt.update(lean_version=version, lean_sha256=sha(lean))
            prefix = [str(lean), '-j', '1', '-DwarningAsError=true']
            for name in ('HallFinite', 'SATFormal', 'CombinedAxiomAudit'):
                shutil.copyfile(ROOT / 'formal' / (name + '.lean'), build / (name + '.lean'))
                command = prefix + ([] if name == 'CombinedAxiomAudit' else ['-o', name + '.olean']) + [name + '.lean']
                result = run(command, cwd=build, env=env)
                receipt['checks'][name] = result
                print(name + ' PASS', flush=True)
            axioms = parse_axioms(receipt['checks']['CombinedAxiomAudit']['output'])
            if set(axioms) != set(manifest['theorem_endpoints']):
                raise ValueError('The exact theorem endpoint inventory did not match')
            receipt['theorem_endpoints'] = len(axioms)
            receipt['axiom_union'] = sorted(set().union(*map(set, axioms.values())))
            for relative in manifest['semantic_controls']:
                original = (ROOT / relative).read_text()
                # All original local modules are already assembled in SATFormal.
                # Only import directives are changed; the false proposition and
                # its attempted proof remain byte-for-byte identical.
                rewritten = 'import SATFormal\n' + re.sub(r'^import [^\n]+\n', '', original, flags=re.M)
                (build / 'RejectedControl.lean').write_text(rewritten)
                result = run(prefix + ['RejectedControl.lean'], cwd=build, env=env, negative=True)
                receipt['checks'][relative] = result
                print(relative + ' REJECTED', flush=True)
        receipt['status'] = 'PASS'
        receipt['scope'] = ('Manifest verification plus only the explicitly requested fresh checks. '
                            'No universal polynomial total SAT cost is asserted.')
    if args.output:
        output = args.output.resolve()
        if output == (ROOT / 'MANIFEST.json').resolve():
            raise ValueError('Do not overwrite the source manifest with a receipt')
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps({'status': 'PASS', 'bound_files': receipt['bound_files'],
                      'fresh_checks': len(receipt['checks']),
                      'theorem_endpoints': receipt.get('theorem_endpoints')}), flush=True)

if __name__ == '__main__':
    main()
