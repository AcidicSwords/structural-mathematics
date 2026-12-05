"""Independent replay of the common packed/sparse/DAG span kernel."""
import random
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from receiver_span import TaggedSpan, packed_span
from boolean_zdd import Manager
from nonlinear_boundary import leading, key


def run():
    rng = random.Random(1205)
    for _ in range(128):
        rows = [rng.randrange(1 << 8) for _ in range(10)]
        all_sums = {0}
        for r in rows:
            all_sums |= {v ^ r for v in all_sums}
        manager = Manager(3)
        sparse = lambda x: frozenset(i for i in range(8) if x >> i & 1)
        dag = lambda x: manager.from_terms(sparse(x))
        for encode, chart in ((lambda x: x, packed_span()),
                              (sparse, TaggedSpan(leading, order=key)),
                              (dag, TaggedSpan(leading, order=key))):
            for r in rows:
                chart.add(encode(r))
            assert 1 << len(chart.generators) == len(all_sums)
            for x in range(256):
                rem, tag = chart.reduce(encode(x))
                assert (not rem) == (x in all_sums)
                assert rem ^ chart.reconstruct(tag, encode(0)) == encode(x)
    print('PASS: 98,304 packed/sparse/DAG membership and actual-generator replay checks')


if __name__ == '__main__':
    run()
