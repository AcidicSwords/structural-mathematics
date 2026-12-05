"""Breakers for the live route inventory, independent of the mathematical gates."""
import copy
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from project import select, validate


def run():
    routes = [dict(id='a', title='a', depends=[], paths=['src/a.py'], scopes=['docs/']),
              dict(id='b', title='b', depends=['a'], paths=['math/b.md'], scopes=['tests/'],
                   references=['src/a.py'])]
    checks = [dict(id='example', route='b', groups=['finite'], kind='python', path='tests/b.py')]
    data = dict(schema=1, routes=routes, checks=checks)
    files = ['src/a.py', 'math/b.md', 'docs/notes.md', 'tests/b.py']
    assert validate(data, files)['ownership'] == {'a': 2, 'b': 2}
    assert select(data, 'example') == select(data, 'b') == select(data, 'finite') == checks
    cases = []
    x = copy.deepcopy(data); x['routes'][0]['depends'] = ['b']; cases.append((x, files))
    x = copy.deepcopy(data); x['routes'][0]['paths'].append('math/b.md'); cases.append((x, files))
    x = copy.deepcopy(data); x['checks'][0]['path'] = 'tests/missing.py'; cases.append((x, files))
    x = copy.deepcopy(data); x['routes'][1]['references'].append('docs/missing.md'); cases.append((x, files))
    cases.append((data, files + ['src/unowned.py']))
    cases.append((data, files + ['unowned.txt']))
    for fixture, inventory in cases:
        try:
            validate(fixture, inventory)
        except ValueError:
            pass
        else:
            raise AssertionError('invalid project graph accepted')
    print('PASS: project graph ownership, route selection, cycles and missing-source refusal')


if __name__ == '__main__':
    run()
