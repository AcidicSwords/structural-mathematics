"""Independent source truth tables, closure invariants, and negative controls."""
from copy import deepcopy
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import sys
import time

from binary_source import solve_binary, verify_binary, source_graph, satisfies

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'hall_push'))
from compiler_frontier import solve_cnf, verify_result


def models(formula):
    atoms = sorted({abs(lit) for clause in formula for lit in clause})
    return [dict(zip(atoms, bits)) for bits in product((False, True), repeat=len(atoms))
            if satisfies(formula, dict(zip(atoms, bits)))]


def finite_sources():
    literals = (1, -1, 2, -2)
    clauses = [()] + [(literal,) for literal in literals] + list(product(literals, repeat=2))
    yield ()
    for clause in clauses:
        yield (clause,)
    yield from product(clauses, repeat=2)
    literals = (1, -1, 2, -2, 3, -3)
    clauses = [()] + [(literal,) for literal in literals] + list(combinations(literals, 2))
    for length in (1, 2, 3):
        yield from combinations(clauses, length)
    rng = Random(20261211)
    literals = (1, -1, 2, -2, 3, -3, 4, -4)
    for _ in range(256):
        yield tuple(tuple(rng.choice(literals) for _ in range(rng.choice((1, 2, 2, 2))))
                    for _ in range(rng.randrange(1, 17)))
    yield ((10**30,), (-10**30, 7), (-7,))
    yield ((-10**30, 7), (10**30, -7))


def run_checks():
    counts = dict(sources=0, sat=0, unsat=0, closure_rank_checks=0,
                  implication_model_checks=0, compiler_binary_calls=0)
    for formula in finite_sources():
        result = solve_binary(formula)
        assert verify_binary(formula, result)
        actual = models(formula)
        assert (result.status == 'sat') == bool(actual)
        compiled = solve_cnf(formula)
        assert compiled.certificate['kind'] == 'binary-source' and verify_result(formula, compiled)
        assert compiled.status == result.status and compiled.operations['retained_states'] == 0
        counts['sources'] += 1
        counts[result.status] += 1
        counts['compiler_binary_calls'] += 1
        if result.certificate['kind'] == 'binary-empty-clause':
            continue
        _, atoms, implications, adjacency = source_graph(formula)
        reachability = result.certificate['reachability']
        ranks = result.certificate['ranks']
        n, m = len(atoms), 2 * len(atoms)
        for a in range(m):
            neg_a = (a + n) % m
            assert reachability[a] & (1 << a)
            if result.status == 'sat':
                assert ranks[a] != ranks[neg_a]
            for b in range(m):
                neg_b = (b + n) % m
                if reachability[a] & (1 << b):
                    assert ranks[a] <= ranks[b]
                    assert reachability[neg_b] & (1 << neg_a)
                    counts['closure_rank_checks'] += 1
        for actual_model in actual:
            truth = [actual_model[atom] for atom in atoms] + [not actual_model[atom] for atom in atoms]
            for a, b, _ in implications:
                assert not truth[a] or truth[b]
                counts['implication_model_checks'] += 1

    bad_sources = [((1, 2, 3),), ((0,),), ((True,),)]
    assert solve_binary(bad_sources[0]).status == 'unsupported'
    for formula in bad_sources[1:]:
        try:
            solve_binary(formula)
        except ValueError:
            pass
        else:
            raise AssertionError('Invalid signed source literal was accepted.')
    return counts


def corruption_checks():
    formula = ((1, 2), (-1, 2), (1, -2))
    good = solve_binary(formula)
    assert good.status == 'sat' and verify_binary(formula, good)
    names = []

    def reject(name, mutate):
        bad = deepcopy(good)
        mutate(bad)
        assert not verify_binary(formula, bad), name
        names.append(name)

    reject('changed-source-hash', lambda x: x.certificate.__setitem__('source_sha256', '0' * 64))
    reject('hidden-source-strengthening', lambda x: x.certificate.__setitem__('source', formula + ((-1,),)))
    reject('missing-source-implication', lambda x: x.certificate.__setitem__('implications', x.certificate['implications'][:-1]))
    reject('missing-closure-row', lambda x: x.certificate.__setitem__('reachability', x.certificate['reachability'][:-1]))
    reject('missing-reflexive-reach', lambda x: x.certificate.__setitem__('reachability', (0,) + x.certificate['reachability'][1:]))
    reject('invented-reach', lambda x: x.certificate.__setitem__('reachability', (15,) * 4))
    reject('incorrect-predecessor-rank', lambda x: x.certificate.__setitem__('ranks', (0,) * 4))
    reject('unknown-certificate-mode', lambda x: x.certificate.__setitem__('kind', 'unknown'))
    reject('wrong-source-model', lambda x: x.values.__setitem__(2, False))
    reject('integer-in-place-of-Boolean-model', lambda x: x.values.__setitem__(2, 1))
    reject('positive-receipt-used-as-negative', lambda x: setattr(x, 'status', 'unsat'))

    unsat = ((1,), (-1,))
    result = solve_binary(unsat)
    assert result.status == 'unsat' and verify_binary(unsat, result)
    bad = deepcopy(result)
    variable, forward, backward = bad.certificate['contradiction']
    bad.certificate['contradiction'] = variable, forward[:-1], backward
    assert not verify_binary(unsat, bad)
    names.append('truncated-actual-contradiction-path')
    bad = deepcopy(result)
    bad.certificate['contradiction'] = (99, forward, backward)
    assert not verify_binary(unsat, bad)
    names.append('non-source-contradiction-variable')
    bad = solve_binary(((), (1,)))
    bad.certificate['index'] = 1
    assert not verify_binary(((), (1,)), bad)
    names.append('false-empty-clause-index')

    compiled = solve_cnf(formula)
    for tag in ('profile', 'unknown'):
        bad = deepcopy(compiled)
        bad.certificate['backend_kind'] = tag
        assert not verify_result(formula, bad)
        names.append('compiled-binary-backend-' + tag)
    bad = deepcopy(compiled)
    bad.certificate['kind'] = 'unknown'
    assert not verify_result(formula, bad)
    names.append('unknown-compiled-dispatch-mode')
    return names


def main():
    started = time.monotonic()
    counts = run_checks()
    mutations = corruption_checks()
    receipt = dict(status='PASS', exact_checks=counts, mutations_rejected=mutations,
        seconds=round(time.monotonic() - started, 3),
        source_sha256={name: sha256((HERE / name).read_bytes()).hexdigest()
                       for name in ('binary_source.py', 'source_binding.py', 'test_binary_source.py')},
        compiler_sha256=sha256((HERE.parent / 'hall_push/compiler_frontier.py').read_bytes()).hexdigest(),
        scope='Source clauses of size zero, one, and two, duplicate literals, tautologies, large atom labels, '
              'exact Boolean models, source implications, complete independent closure replay, predecessor '
              'rank invariants, opposite-literal paths, and the compiler source-binary dispatch. '
              'The complete polynomial theorem applies only to binary CNF.')
    (HERE / 'evidence/binary_source_checks.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
