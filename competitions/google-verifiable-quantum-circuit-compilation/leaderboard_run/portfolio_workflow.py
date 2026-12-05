"""One source-bound candidate assembly and full-metric pricing path.

Historical byte-reproduction builders stay separate. Staging is not a circuit
correctness certificate; only fresh organizer replay can price a staged ZIP.
"""
import argparse
from contextlib import ExitStack
from hashlib import file_digest
import json
import math
from pathlib import Path, PurePosixPath
import re
import shutil
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

BENCHMARKS = {'invsqrt', 'dqi', 'dfthcsos'}
ANGLE = re.compile(r'dfthcsos/angle_k_(0|[1-9][0-9]*)\.(kmb|kmx)')


def digest(path):
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def names(archive):
    """Reject ambiguous or unsafe member identities before any copy."""
    result = []
    for item in archive.infolist():
        p = PurePosixPath(item.filename)
        if (p.is_absolute() or '..' in p.parts or '\\' in item.filename or
                p.as_posix() != item.filename.rstrip('/') or
                (item.external_attr >> 16) & 0o170000 == 0o120000):
            raise ValueError(f'invalid archive member: {item.filename!r}')
        if not item.is_dir():
            result.append(item.filename)
    if len(set(result)) != len(result):
        raise ValueError('duplicate archive member')
    return result


def legs(paths):
    """Identify exactly one inverse, DQI and contiguous chemistry family."""
    result = {}
    for key in ('invsqrt', 'dqi'):
        found = [p for p in paths if p in (key + '.kmb', key + '.kmx')]
        if len(found) != 1:
            raise ValueError(f'expected one {key} circuit')
        result[key] = found
    angles = {}
    for p in paths:
        m = ANGLE.fullmatch(p)
        if m:
            k = int(m[1])
            if k in angles:
                raise ValueError('duplicate chemistry angle index')
            angles[k] = p
    if (not angles or set(angles) != set(range(len(angles))) or
            'dfthcsos/submission.npz' not in paths):
        raise ValueError('incomplete chemistry family')
    result['dfthcsos'] = [angles[i] for i in range(len(angles))] + ['dfthcsos/submission.npz']
    return result


def member_hashes(archive):
    paths = names(archive)
    legs(paths)
    result = {}
    for p in paths:
        with archive.open(p) as stream:
            result[p] = file_digest(stream, 'sha256').hexdigest()
    return result


def write_json(path, result):
    with path.open('x', encoding='utf-8') as f:
        json.dump(result, f, indent=2, sort_keys=True)
        f.write('\n')


def stage(parent, run, inverse=None, dqi=None, chemistry=None):
    parent, run = parent.resolve(strict=True), run.resolve()
    if run.exists():
        raise FileExistsError(run)
    initial = digest(parent)
    with TemporaryDirectory(dir=run.parent) as tmp, ExitStack() as stack:
        temp = Path(tmp)
        old = stack.enter_context(ZipFile(parent))
        original = member_hashes(old)
        original_legs = legs(original)
        replacements = {}
        removed = set()
        for key, path in (('invsqrt', inverse), ('dqi', dqi)):
            if path is None:
                continue
            path = path.resolve(strict=True)
            if path.suffix not in ('.kmb', '.kmx'):
                raise ValueError('invalid circuit extension')
            removed.update(original_legs[key])
            replacements[key + path.suffix] = path
        if chemistry is not None:
            chemistry = chemistry.resolve(strict=True)
            paths = ['dfthcsos/' + p.name for p in chemistry.iterdir() if p.is_file()]
            family = legs(['invsqrt.kmb', 'dqi.kmb', *paths])['dfthcsos']
            removed.update(original_legs['dfthcsos'])
            replacements.update({p: chemistry / PurePosixPath(p).name for p in family})
        if not replacements:
            raise ValueError('choose at least one replacement leg')
        expected = {p: h for p, h in original.items() if p not in removed}
        expected.update({p: digest(f) for p, f in replacements.items()})
        candidate = temp / 'candidate.zip'
        with ZipFile(candidate, 'x') as new:
            for p in sorted(expected):
                info = ZipInfo(p, (1980, 1, 1, 0, 0, 0))
                info.compress_type = ZIP_DEFLATED
                info.create_system = 3
                info.external_attr = 0o100644 << 16
                with (replacements[p].open('rb') if p in replacements else old.open(p)) as src:
                    with new.open(info, 'w', force_zip64=True) as dst:
                        shutil.copyfileobj(src, dst, 1 << 20)
        with ZipFile(candidate) as z:
            final = member_hashes(z)
        if final != expected or digest(parent) != initial:
            raise ValueError('source changed during assembly')
        changed = sorted(p for p in original.keys() | final.keys() if original.get(p) != final.get(p))
        if not changed:
            raise ValueError('replacement has no changed member')
        result = {'status': 'UNPRICED_ARCHIVE', 'parent_sha256': initial,
                  'candidate_sha256': digest(candidate), 'parent_members': original,
                  'candidate_members': final, 'changed_members': changed}
        write_json(temp / 'candidate.json', result)
        run.mkdir()
        try:
            (run / 'candidate.zip').hardlink_to(candidate)
            (run / 'candidate.json').hardlink_to(temp / 'candidate.json')
        except BaseException:
            shutil.rmtree(run)
            raise
    return result


def verify_stage(parent, run):
    stage = json.loads((run / 'candidate.json').read_text(encoding='utf-8'))
    if stage['status'] != 'UNPRICED_ARCHIVE':
        raise ValueError('invalid staging receipt')
    for label, path in (('parent', parent), ('candidate', run / 'candidate.zip')):
        if digest(path) != stage[label + '_sha256']:
            raise ValueError(f'{label} archive changed')
        with ZipFile(path) as z:
            if member_hashes(z) != stage[label + '_members']:
                raise ValueError(f'{label} member binding changed')
    a, b = stage['parent_members'], stage['candidate_members']
    if stage['changed_members'] != sorted(p for p in a.keys() | b.keys() if a.get(p) != b.get(p)):
        raise ValueError('invalid changed-member receipt')
    return stage


def compare(stage, new, old):
    """Check actual returned full-budget results and recompute their prices."""
    for label, result in (('candidate', new), ('parent', old)):
        if (result['status'] != 'PASS_LOCAL_ORGANIZER_METRIC' or
                result['verification_shot_divisor'] != 1 or
                result['submission_zip_sha256'] != stage[label + '_sha256'] or
                set(result['reference_costs']) != BENCHMARKS or
                set(result['measured_rows']) != BENCHMARKS):
            raise ValueError(f'wrong or incomplete {label} replay')
        ratios = []
        for k in sorted(BENCHMARKS):
            a, b = result['reference_costs'][k], result['measured_rows'][k]['cost']
            if not all(math.isfinite(v) and v > 0 for v in (a, b)):
                raise ValueError('invalid price')
            ratios.append(a / b)
        if not math.isclose(math.prod(ratios)**(1/3), result['geometric_mean'], rel_tol=1e-12):
            raise ValueError('aggregate price inconsistent')
    for key in ('salt', 'metric_notebook_sha256', 'kickmix_sha256', 'host_verifier_sha256', 'reference_costs'):
        if new[key] != old[key]:
            raise ValueError(f'unmatched replay: {key}')
    return {'status': 'FRESH_LOCAL_ORGANIZER_COMPARISON',
            'candidate_sha256': stage['candidate_sha256'], 'parent_sha256': stage['parent_sha256'],
            'changed_members': stage['changed_members'], 'salt': new['salt'],
            'score': new['geometric_mean'], 'parent_score': old['geometric_mean'],
            'score_delta': new['geometric_mean'] - old['geometric_mean'],
            'component_costs': {k: new['measured_rows'][k]['cost'] for k in sorted(BENCHMARKS)},
            'parent_component_costs': {k: old['measured_rows'][k]['cost'] for k in sorted(BENCHMARKS)},
            'scope': 'Local full-budget host replay; no universal quantum correctness or official leaderboard assertion.'}


def price(parent, run, data, metric, salt, streamer=None):
    from replay_portfolio import replay_many
    parent, run = parent.resolve(strict=True), run.resolve(strict=True)
    stage = verify_stage(parent, run)
    if (run / 'comparison.json').exists():
        raise FileExistsError(run / 'comparison.json')
    if len(salt) < 32:
        raise ValueError('organizer salt requires at least 32 characters')
    stream = None if streamer is None else streamer.resolve(strict=True)
    new, old = replay_many(data, metric, [run / 'candidate.zip', parent], salt,
                           receipts=run / 'native-replay', disk_hash=stream is not None,
                           streamer=stream)
    if verify_stage(parent, run) != stage:
        raise ValueError('staged inputs changed during replay')
    result = compare(stage, new, old)
    write_json(run / 'comparison.json', result)
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest='action', required=True)
    build = sub.add_parser('stage')
    for key in ('parent', 'run'):
        build.add_argument(key, type=Path)
    for key in ('inverse', 'dqi', 'chemistry'):
        build.add_argument('--' + key, type=Path)
    score = sub.add_parser('price')
    for key in ('parent', 'run'):
        score.add_argument(key, type=Path)
    for key in ('data', 'metric'):
        score.add_argument('--' + key, type=Path, required=True)
    score.add_argument('--salt', required=True)
    score.add_argument('--stream-depth', type=Path)
    a = cli.parse_args()
    if a.action == 'stage':
        result = stage(a.parent, a.run, a.inverse, a.dqi, a.chemistry)
    else:
        result = price(a.parent, a.run, a.data, a.metric, a.salt, a.stream_depth)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
