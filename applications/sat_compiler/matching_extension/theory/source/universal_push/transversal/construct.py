"""Explicit SAT translation into a class with no progress under the present rules.

Literals use signed, nonzero, one-based integer variable names.  The generated
target consists of disjoint positive blocks and negative, cross-block edges.
Every block has at least two distinct atoms and every atom has a neighbor.
The constructor is polynomial; deciding its output remains the SAT problem.

This executable and its finite checks complement, and are not a substitute
for, the mathematical and Lean proofs recorded alongside them.
"""
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import hashlib
import json


@dataclass
class Target:
    source: tuple[tuple[int, ...], ...]
    blocks: tuple[tuple[int, ...], ...]
    edges: tuple[tuple[int, int], ...]
    atom_count: int
    case: str
    occurrences: tuple[tuple[int, int], ...]

    @property
    def cnf(self):
        return self.blocks + tuple((-a, -b) for a, b in self.edges)


def value(literal, assignment):
    bit = assignment.get(abs(literal), False)
    return bit if literal > 0 else not bit


def satisfies(formula, assignment):
    return all(any(value(lit, assignment) for lit in clause) for clause in formula)


def coloring_case(source, vertices, tag):
    blocks = tuple(tuple(3 * v + c + 1 for c in range(3)) for v in range(vertices))
    edges = tuple((3 * u + c + 1, 3 * v + c + 1)
                  for u in range(vertices) for v in range(u + 1, vertices) for c in range(3))
    return Target(source, blocks, edges, 3 * vertices, tag, ())


def construct(formula):
    source = tuple(tuple(c) for c in formula)
    if any(not isinstance(lit, int) or isinstance(lit, bool) or lit == 0
           for clause in source for lit in clause):
        raise ValueError('Every literal must be a nonzero integer.')
    if any(not clause for clause in source):
        return coloring_case(source, 4, 'empty_clause')
    if not source:
        return coloring_case(source, 2, 'empty_formula')

    occurrences = []
    blocks = []
    for ci, clause in enumerate(source):
        block = []
        for literal in clause:
            for _ in range(2):
                occurrences.append((ci, literal))
                block.append(len(occurrences))
        blocks.append(tuple(block))
    base_count = len(occurrences)
    edges = []
    for a, (ca, la) in enumerate(occurrences, 1):
        for b in range(a + 1, base_count + 1):
            cb, lb = occurrences[b - 1]
            if ca != cb and la == -lb:
                edges.append((a, b))
    for a in range(1, base_count + 1):
        b, c, d, e = (base_count + 4 * (a - 1) + k for k in range(1, 5))
        blocks.extend([(b, c), (d, e)])
        edges.extend([(a, b), (b, d), (c, e)])
    return Target(source, tuple(blocks), tuple(edges), 5 * base_count,
                  'occurrences', tuple(occurrences))


def extend(target, assignment):
    if not satisfies(target.source, assignment):
        raise ValueError('The supplied source assignment is not a witness.')
    if target.case == 'empty_formula':
        return {1: True, 5: True}
    if target.case == 'empty_clause':
        raise AssertionError('An empty source clause has no satisfying witness.')
    out = {a: value(lit, assignment)
           for a, (_, lit) in enumerate(target.occurrences, 1)}
    base_count = len(target.occurrences)
    for a in range(1, base_count + 1):
        b, c, d, e = (base_count + 4 * (a - 1) + k for k in range(1, 5))
        out.update({b: False, c: True, d: True, e: False})
    return out


def reconstruct(target, assignment):
    if not satisfies(target.cnf, assignment):
        raise ValueError('The supplied target assignment is not a witness.')
    if target.case == 'empty_formula':
        return {}
    if target.case == 'empty_clause':
        raise AssertionError('The K4 target cannot have a three-color witness.')
    selected = []
    for block in target.blocks[:len(target.source)]:
        atom = next(a for a in block if assignment.get(a, False))
        selected.append(target.occurrences[atom - 1][1])
    return {lit: True for lit in selected if lit > 0}


def structural_certificate(target):
    owners = {}
    for i, block in enumerate(target.blocks):
        assert len(block) >= 2 and len(set(block)) == len(block)
        for a in block:
            assert a not in owners
            owners[a] = i
    assert set(owners) == set(range(1, target.atom_count + 1))
    degrees = {a: 0 for a in owners}
    for a, b in target.edges:
        assert a != b and owners[a] != owners[b]
        degrees[a] += 1
        degrees[b] += 1
    assert all(d > 0 for d in degrees.values())
    # The general proof in TRANSVERSAL_REDUCTION.md turns exactly these
    # syntactic facts into singleton probes, no common head, and no block.
    return True


def size_bound(target):
    literal_count = sum(map(len, target.source))
    clause_count = len(target.source)
    size = sum(len(c) + 1 for c in target.cnf)
    bound = 70 + 12 * literal_count ** 2 + 32 * literal_count + clause_count
    assert size <= bound
    assert target.atom_count <= max(12, 10 * literal_count)
    encoded_length = 1 + sum(2 + sum(abs(lit) - 1 + 3 for lit in c)
                             for c in target.cnf)
    source_bits = 1 + sum(2 + sum(abs(lit) - 1 + 3 for lit in c)
                         for c in target.source)
    assert encoded_length <= 1 + (10 * source_bits + 15) * (
        12 * source_bits ** 2 + 33 * source_bits + 70)
    return size, encoded_length


def blocked_pivots(formula):
    answer = []
    for ci, clause in enumerate(formula):
        for pivot in clause:
            resolvents = [set(x for x in clause if x != pivot) |
                          set(x for x in other if x != -pivot)
                          for other in formula if -pivot in other]
            if all(any(-x in r for x in r) for r in resolvents):
                answer.append((ci, pivot))
    return answer


def search(formula, assignment=None):
    """A separate ordinary DPLL checker, used only for finite verification."""
    assignment = {} if assignment is None else dict(assignment)
    formula = tuple(tuple(c) for c in formula)
    while True:
        if any(not c for c in formula):
            return None
        if not formula:
            return assignment
        units = [c[0] for c in formula if len(c) == 1]
        if not units:
            break
        lit = units[0]
        assignment[abs(lit)] = lit > 0
        formula = tuple(tuple(x for x in c if x != -lit)
                        for c in formula if lit not in c)
    pivot = formula[0][0]
    for lit in (pivot, -pivot):
        result = search(((lit,),) + formula, assignment)
        if result is not None:
            return result
    return None


def check():
    literals = (1, -1, 2, -2)
    clauses = [()] + [c for length in range(1, 4) for c in product(literals, repeat=length)]
    formulas = [()] + [(c,) for c in clauses] + [(c, d) for c in clauses for d in clauses]
    assignments = [{1: a, 2: b} for a, b in product((False, True), repeat=2)]
    checked = source_witnesses = target_witnesses = 0
    max_size = max_bits = 0
    # Reuse identical constant targets in the independent checker.
    answers = {}
    for formula in formulas:
        target = construct(formula)
        structural_certificate(target)
        size, bits = size_bound(target)
        max_size, max_bits = max(max_size, size), max(max_bits, bits)
        source_sat = False
        for assignment in assignments:
            if satisfies(formula, assignment):
                source_sat = True
                output = extend(target, assignment)
                assert satisfies(target.cnf, output)
                assert satisfies(formula, reconstruct(target, output))
                source_witnesses += 1
        if target.cnf not in answers:
            answers[target.cnf] = search(target.cnf)
        witness = answers[target.cnf]
        assert source_sat == (witness is not None)
        if witness is not None:
            assert satisfies(target.cnf, witness)
            assert satisfies(formula, reconstruct(target, witness))
            target_witnesses += 1
        checked += 1
    examples = [(), ((),), ((1,),), ((1,), (-1,)),
                ((1, -1),), ((1, 2, -1), (-2, 2, 1)),
                ((1, 1), (-1, -1)), ((1, -2), (-1, 2))]
    for f in examples:
        assert blocked_pivots(construct(f).cnf) == []
    return {'status': 'PASS', 'finite_source_formulas': checked,
            'source_witness_transfers_checked': source_witnesses,
            'independent_target_witnesses_reconstructed': target_witnesses,
            'explicit_no_blocked_checks': len(examples),
            'largest_checked_target_symbol_size': max_size,
            'largest_checked_target_encoded_length': max_bits,
            'constructor_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope': 'Exhaustive finite inputs with at most two clauses of length at most three over two source variables, including repetitions, tautologies, units, and empty clauses. Finite cross-checks support the implementation; they are not a universal proof or a polynomial SAT solver.'}


if __name__ == '__main__':
    receipt = check()
    Path(__file__).with_name('construction_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))
