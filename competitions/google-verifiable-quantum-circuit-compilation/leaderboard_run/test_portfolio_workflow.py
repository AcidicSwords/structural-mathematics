"""Independent staging and receipt controls; not a host simulator."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from portfolio_workflow import stage, verify_stage, compare


def rejected(call):
    try:
        call()
    except (ValueError, FileExistsError):
        return
    raise AssertionError('invalid portfolio or receipt accepted')


def run():
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        parent = root / 'source.zip'
        with ZipFile(parent, 'w') as z:
            for name in ('invsqrt.kmb', 'dqi.kmb', 'dfthcsos/angle_k_0.kmb',
                         'dfthcsos/submission.npz', 'credits/LICENSE'):
                z.writestr(name, name.encode())
        inv = root / 'inverse.kmx'; inv.write_bytes(b'new circuit')
        dest = root / 'run'
        manifest = stage(parent, dest, inverse=inv)
        assert verify_stage(parent, dest) == manifest
        assert manifest['changed_members'] == ['invsqrt.kmb', 'invsqrt.kmx']
        with ZipFile(dest / 'candidate.zip') as z:
            assert z.read('credits/LICENSE') == b'credits/LICENSE'
        rejected(lambda: stage(parent, dest, inverse=inv))
        common = dict(status='PASS_LOCAL_ORGANIZER_METRIC', verification_shot_divisor=1,
                      reference_costs=dict(invsqrt=20, dqi=20, dfthcsos=20),
                      salt='same salt', metric_notebook_sha256='metric',
                      kickmix_sha256='runtime', host_verifier_sha256={'v': 'same'})
        old = dict(common, submission_zip_sha256=manifest['parent_sha256'], geometric_mean=2.,
                   measured_rows={k: {'cost': 10} for k in common['reference_costs']})
        new = dict(common, submission_zip_sha256=manifest['candidate_sha256'], geometric_mean=4.,
                   measured_rows={k: {'cost': 5} for k in common['reference_costs']})
        assert compare(manifest, new, old)['score_delta'] == 2.
        for field, value in (('geometric_mean', 2.), ('salt', 'different'),
                             ('verification_shot_divisor', 2), ('submission_zip_sha256', 'wrong')):
            bad = deepcopy(new); bad[field] = value
            rejected(lambda: compare(manifest, bad, old))
        bad = deepcopy(new); bad['measured_rows']['dqi']['cost'] = 0
        rejected(lambda: compare(manifest, bad, old))
        with ZipFile(dest / 'candidate.zip', 'a') as z:
            z.writestr('extra.txt', 'changed')
        rejected(lambda: verify_stage(parent, dest))
        with ZipFile(root / 'bad.zip', 'w') as z:
            z.writestr('../escape', 'bad')
        rejected(lambda: stage(root / 'bad.zip', root / 'bad-run', inverse=inv))
    print('PASS: fresh candidate staging, retained notices, exact changed members, matched-score replay and mutation refusal')


if __name__ == '__main__':
    run()
