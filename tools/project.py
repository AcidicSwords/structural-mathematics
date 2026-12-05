"""Live route inventory and one reproducible workbench entry point.

Route dependencies are navigation/consumer relationships, not additional
formal theorem premises. The original and successor proof ledgers keep their
own authority. A passing group certifies only the commands it actually ran.
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = 'docs/PROJECT_ROUTES.json'
STRICT = ('math/', 'src/', 'research/graded_wave/')


def fail(message):
    raise ValueError(message)


def relative(path):
    if (not isinstance(path, str) or not path or '\\' in path or
            PurePosixPath(path).is_absolute() or '..' in PurePosixPath(path).parts):
        fail(f'invalid repository path: {path!r}')
    return path


def validate(data, tracked):
    """Validate ownership, route DAG, source paths and runnable checks."""
    tracked = set(tracked)
    if data['schema'] != 1:
        fail('unknown route schema')
    routes = {r['id']: r for r in data['routes']}
    if len(routes) != len(data['routes']):
        fail('duplicate route ID')
    paths, scopes = {}, {}
    for rid, route in routes.items():
        for path in route.get('paths', []):
            relative(path)
            if path not in tracked or path in paths:
                fail(f'missing or duplicate owned file: {path}')
            paths[path] = rid
        for scope in route.get('scopes', []):
            relative(scope)
            if not scope.endswith('/') or scope in scopes or not any(p.startswith(scope) for p in tracked):
                fail(f'invalid or duplicate scope: {scope}')
            scopes[scope] = rid
        for path in route.get('references', []):
            if relative(path) not in tracked:
                fail(f'missing reference: {rid}: {path}')
    visiting, done = set(), set()

    def visit(rid):
        if rid not in routes:
            fail(f'unknown route: {rid}')
        if rid in visiting:
            fail(f'cycle in route graph: {rid}')
        if rid not in done:
            visiting.add(rid)
            for dep in routes[rid]['depends']:
                visit(dep)
            visiting.remove(rid)
            done.add(rid)

    for rid in routes:
        visit(rid)
    owners = Counter()
    for path in tracked:
        if path in paths:
            owners[paths[path]] += 1
            continue
        if path.startswith(STRICT):
            fail(f'active mathematical source has no explicit owner: {path}')
        matches = [s for s in scopes if path.startswith(s)]
        if not matches:
            fail(f'unowned tracked path: {path}')
        owners[scopes[max(matches, key=len)]] += 1
    checks = set()
    groups = set()
    for c in data['checks']:
        if c['id'] in checks or c['route'] not in routes or not c['groups']:
            fail(f'invalid check: {c}')
        checks.add(c['id'])
        groups.update(c['groups'])
        if c['kind'] not in ('python', 'python-run', 'lean', 'lake-build'):
            fail(f'unknown check kind: {c}')
        if c['kind'] != 'lake-build' and relative(c['path']) not in tracked:
            fail(f'missing check file: {c}')
        cwd = relative(c.get('cwd', '.'))
        if cwd != '.' and not any(p.startswith(cwd.rstrip('/') + '/') for p in tracked):
            fail(f'unknown check directory: {cwd}')
    if checks & groups or checks & set(routes) or groups & set(routes):
        fail('route, check and group names must be disjoint')
    return dict(routes=len(routes), checks=len(checks), groups=sorted(groups),
                tracked_files=len(tracked), ownership=dict(sorted(owners.items())))


def tracked_files():
    raw = subprocess.check_output(['git', 'ls-files', '-z'], cwd=ROOT)
    return [os.fsdecode(p) for p in raw.split(b'\0') if p]


def command(c):
    cwd = ROOT / c.get('cwd', '.')
    args = c.get('args', [])
    if c['kind'] == 'python':
        return [sys.executable, str(ROOT / c['path']), *args], cwd
    if c['kind'] == 'python-run':
        return [sys.executable, '-c', "import runpy,sys; runpy.run_path(sys.argv[1])['run']()",
                str(ROOT / c['path'])], cwd
    if c['kind'] == 'lean':
        return ['lake', 'env', 'lean', str(ROOT / c['path']), *args], ROOT / 'formal'
    if c['kind'] == 'lake-build':
        return ['lake', 'build', c['module']], ROOT / 'formal'
    fail(f'unknown check kind: {c}')


def select(data, name):
    return [c for c in data['checks'] if name == c['id'] or name == c['route'] or name in c['groups']]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    subs = cli.add_subparsers(dest='cmd', required=True)
    subs.add_parser('list')
    subs.add_parser('audit')
    show = subs.add_parser('show'); show.add_argument('route')
    run = subs.add_parser('run'); run.add_argument('target'); run.add_argument('--log-dir', type=Path)
    args = cli.parse_args()
    if sys.flags.optimize:
        fail('run with assertions enabled')
    data = json.loads((ROOT / REGISTRY).read_text(encoding='utf-8'))
    summary = validate(data, tracked_files())
    if args.cmd == 'audit':
        print(json.dumps(summary, indent=2))
    elif args.cmd == 'list':
        for r in data['routes']:
            print(f"{r['id']}: {r['title']}")
        print('\nCheck groups: ' + ', '.join(summary['groups']))
    elif args.cmd == 'show':
        route = next((r for r in data['routes'] if r['id'] == args.route), None)
        if route is None:
            cli.error('unknown route')
        print(json.dumps(dict(route, checks=select(data, args.route)), indent=2))
    else:
        selected = select(data, args.target)
        if not selected:
            cli.error('no runnable check with that name')
        env = dict(os.environ, PYTHONUTF8='1', PYTHONDONTWRITEBYTECODE='1')
        env.pop('PYTHONOPTIMIZE', None)
        if args.log_dir:
            args.log_dir = args.log_dir.resolve()
            args.log_dir.mkdir(parents=True, exist_ok=True)
        for c in selected:
            cmd, cwd = command(c)
            print(f"Checking {c['id']} ({c['route']})", flush=True)
            if args.log_dir:
                with (args.log_dir / (c['id'] + '.log')).open('x', encoding='utf-8') as log:
                    result = subprocess.run(cmd, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT)
                print((args.log_dir / (c['id'] + '.log')).read_text(encoding='utf-8', errors='replace'), end='')
                result.check_returncode()
            else:
                subprocess.run(cmd, cwd=cwd, env=env, check=True)
        print(f'PASS: {len(selected)} checks in {args.target}')


if __name__ == '__main__':
    main()
