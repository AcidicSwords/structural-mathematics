"""Audit the public H1 phase fold and enumerate bounded replacements on its ten data wires."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import inspect
from itertools import combinations, permutations
import json
import os
from pathlib import Path
import sys

import numpy as np


HERE = Path(__file__).resolve().parent
PREVIOUS = "4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09"
FOLDED = "19ac00a3612d1d20489b842bd9b4796d2a7f8e174d67fe924612db7b58aca7e1"
DATA = (2, 3, 4, 5, 11, 12, 13, 14, 23, 24)
START, STOP = 24082, 24230  # Zero-based half-open canonical instruction interval.
MAXIMUM = 3133452
WORDS = 1 << len(DATA)
ALL = (1 << WORDS) - 1


class Basis:
    def __init__(self):
        self.pivots = {}

    def add(self, value):
        while value:
            pivot = value.bit_length() - 1
            if pivot not in self.pivots:
                self.pivots[pivot] = value
                return True
            value ^= self.pivots[pivot]
        return False

    def contains(self, value):
        while value:
            row = self.pivots.get(value.bit_length()-1)
            if row is None:
                return False
            value ^= row
        return True

    def remainder(self, value):
        for pivot in sorted(self.pivots, reverse=True):
            if value >> pivot & 1:
                value ^= self.pivots[pivot]
        return value

    def key(self):
        # Back-reduction makes equal spaces compare equal despite different wire bases.
        rows = self.pivots.copy()
        for pivot in sorted(rows):
            for other in rows:
                if other > pivot and rows[other] >> pivot & 1:
                    rows[other] ^= rows[pivot]
        return tuple(sorted(rows.items()))


def read_native(path, expected):
    import kickmix

    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest != expected:
        raise ValueError(f"Unexpected circuit SHA-256 at {path}: {digest}")
    return kickmix.Circuit.from_file(path)


def live_chart(circuit, checker):
    """Capture the untouched exact interpreter immediately before the folded computation."""
    class Captured(Exception):
        pass

    source, first_line = inspect.getsourcelines(checker.analyze)
    boundary, = [first_line+i for i, line in enumerate(source) if line.strip() == 't = line.split()']
    chart = {}

    def capture(frame, event, arg):
        if frame.f_code is not checker.analyze.__code__:
            return None
        if event == "line" and frame.f_lineno == boundary and frame.f_locals["line_no"] == START+1:
            quantum = frame.f_locals["quantum"]
            if any(quantum[j] for j in (27, 30, 34, 35)):
                raise ValueError("The four advertised temporary wires are not clean")
            for j in DATA:
                if set(quantum[j]) != {0}:
                    raise ValueError(f"Data wire q{j} depends on measurement records")
                chart[j] = quantum[j][0]
            raise Captured()
        return capture

    if sys.gettrace() is not None:
        raise RuntimeError("Run the audit outside a debugger")
    sys.settrace(capture)
    try:
        checker.analyze(str(circuit), qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                        input_qubits=list(range(22)), minimum=1, maximum=MAXIMUM, max_seconds=300)
    except Captured:
        pass
    finally:
        sys.settrace(None)
    words = np.zeros(MAXIMUM+1, np.uint16)
    for bit, q in enumerate(DATA):
        packed = chart[q].to_bytes((MAXIMUM + 8)//8, "little")
        column = np.unpackbits(np.frombuffer(packed, np.uint8), bitorder="little")[:len(words)]
        words |= column.astype(np.uint16) << bit
    counts = np.bincount(words[1:], minlength=WORDS)
    return counts, (chart[23] & chart[14]).bit_count()


def expected_cost(circuit, start, stop):
    from exact_record_gate_cost import probability
    from phase_runtime import load_checker, trace_program

    engine = load_checker().Engine(1)
    local, total, branches, probabilities = Counter(), Fraction(0), {}, {}

    def tap(state):
        nonlocal total
        parts = state.line.split()
        if state.start_index == start:
            a, b = state.classical[1384], state.classical[1388]
            ab = engine.cmul(a, b)
            branches.update({name: str(probability(guard)) for name, guard in
                             (("A", a), ("B", b), ("A_and_B", ab), ("A_or_B", a^b^ab), ("A_only", a^ab))})
        op = parts[0]
        if op not in ("CCX", "CCZ", "CSWAP", "HMR"):
            return
        guard = state.active
        if "if" in parts:
            guard = engine.cmul(guard, state.classical[int(parts[-1][1:])])
        if guard not in probabilities:
            probabilities[guard] = probability(guard)
        if start <= state.start_index < stop:
            local[op] += probabilities[guard]
        if op != "HMR":
            total += probabilities[guard]

    trace_program(str(circuit), qubit_count=circuit.num_qubits, bit_count=circuit.num_bits,
                  input_qubits=list(range(22)), input_values=[1], on_cut=tap, max_seconds=300)
    return dict(changed_canonical_lines=[start+1, stop], expected_changed_block={k: str(v) for k, v in sorted(local.items())},
                whole_circuit_expected_native_toffolis=str(total), guards=branches)


def zero_record_block(lines, pattern, omitted=()):
    a, b, c = (pattern >> j & 1 for j in range(3))
    record = {1384:a, 1388:b, 1387:c, 1391:b|c, 1393:a|b|c, 2134:a&b, 2135:a|b, 2136:a&(1-b)}
    q = [0]*36
    numbers = np.arange(WORDS, dtype=np.uint16)
    for j, wire in enumerate(DATA):
        q[wire] = int.from_bytes(np.packbits((numbers >> j)&1, bitorder="little").tobytes(), "little")
    original, states, paid = tuple(q), [], []
    stack, active, phase = [], 1, 0
    for i in range(START, STOP):
        parts = lines[i].split()
        op = parts[0]
        flag = active & (record.get(int(parts[-1][1:]), 0) if "if" in parts else 1)
        wires = [int(t[1:]) for t in parts if t.startswith("q")]
        if not stack and (not states or states[-1] != tuple(q)):
            states.append(tuple(q))
        if op == "PUSH_CONDITION":
            stack.append(active)
            active = flag
        elif op == "POP_CONDITION":
            active = stack.pop()
        elif flag and i not in omitted:
            if op in ("CCX", "CCZ"):
                paid.append(i)
            if op == "X":
                q[wires[0]] ^= ALL
            elif op == "CX":
                q[wires[1]] ^= q[wires[0]]
            elif op == "CCX":
                q[wires[2]] ^= q[wires[0]] & q[wires[1]]
            elif op == "HMR":
                q[wires[0]] = 0
                record[int(parts[2][1:])] = 0
            elif op in ("Z", "CZ", "CCZ", "NEG"):
                term = ALL
                for j in wires:
                    term &= q[j]
                phase ^= term
            else:
                raise ValueError(f"Unhandled folded instruction {lines[i]}")
    if stack or tuple(q) != original:
        raise ValueError("The proposed block has residual data or control stack")
    return phase, states, paid


def available_signs(states, mask):
    free, spaces = Basis(), {}
    free.add(mask)
    for state in states:
        basis, independent = Basis(), []
        for q in state:
            v = q & mask
            free.add(v)
            if basis.add(v):
                independent.append(v)
        for a, b in combinations(independent, 2):
            free.add(a & b)
        spaces.setdefault(basis.key(), independent)
    return free, spaces.values()


def cubic_factors(columns, free, target):
    """One affine CCZ permits a decomposable alternating cubic modulo the free signs."""
    n = len(columns)
    elements = [[[0]*n for _ in range(n)] for _ in range(n)]
    cubic = Basis()
    for a, b, c in combinations(range(n), 3):
        v = free.remainder(columns[a] & columns[b] & columns[c])
        cubic.add(v)
        for i, j, k in permutations((a, b, c)):
            elements[i][j][k] = v
    if not cubic.contains(target):
        return False, 0, False
    pairs = list(combinations(range(n), 2))
    first, previous = [], [0]*len(pairs)
    prior = 0
    for counter in range(1, 1 << n):
        form = counter ^ (counter >> 1)
        toggled = (form ^ prior).bit_length()-1
        previous = [v ^ elements[toggled][a][b] for v, (a, b) in zip(previous, pairs)]
        principal = Basis()
        for v in previous:
            principal.add(v)
        if principal.contains(target):
            first.append(form)
        prior = form
    for a, b in combinations(first, 2):
        third = Basis()
        for k in range(n):
            v = 0
            for i in range(n):
                if a >> i & 1:
                    for j in range(n):
                        if b >> j & 1:
                            v ^= elements[i][j][k]
            third.add(v)
        if third.contains(target):
            return True, len(first), True
    return True, len(first), False


def search(lines, mask):
    results = []
    for pattern in range(8):
        target, _, paid = zero_record_block(lines, pattern)
        counts = Counter(single_cases=0, single_hits=0, pair_cases=0, pair_hits=0, cubic_envelope_spaces=0,
                         admissible_first_factors=0)
        for size in (1, 2):
            for omitted in combinations(paid, size):
                phase, states, _ = zero_record_block(lines, pattern, omitted)
                free, spaces = available_signs(states, mask)
                residual = free.remainder((phase ^ target) & mask)
                if size == 1:
                    counts["single_cases"] += 1
                    counts["single_hits"] += not residual
                    continue
                counts["pair_cases"] += 1
                found = not residual
                for columns in spaces:
                    envelope, candidates, hit = cubic_factors(columns, free, residual)
                    counts["cubic_envelope_spaces"] += envelope
                    counts["admissible_first_factors"] += candidates
                    found |= hit
                counts["pair_hits"] += found
        results.append(dict(A=pattern&1, B=(pattern>>1)&1, C=(pattern>>2)&1, paid_sites=len(paid), **counts))
    return results


def run(args):
    os.environ["VQCC_RESEARCH_ROOT"] = str(args.research_root.resolve())
    sys.path[:0] = [str(args.phase_tools.resolve()), str(args.research_root.resolve()/"math_bridge")]
    import check_record_polynomials as checker

    before, after = read_native(args.previous, PREVIOUS), read_native(args.folded, FOLDED)
    old, new = str(before).splitlines(), str(after).splitlines()
    start = next(i for i, (a,b) in enumerate(zip(old,new)) if a != b)
    tail = next(i for i, (a,b) in enumerate(zip(reversed(old),reversed(new))) if a != b)
    old_cost, new_cost = expected_cost(before, start, len(old)-tail), expected_cost(after, start, len(new)-tail)
    counts, and_support = live_chart(after, checker)
    mask = sum(1 << j for j,n in enumerate(counts) if n)
    return dict(previous_sha256=PREVIOUS, folded_sha256=FOLDED,
                checker_sha256=hashlib.sha256(Path(checker.__file__).read_bytes()).hexdigest(),
                previous_cost=old_cost, folded_cost=new_cost, inputs=MAXIMUM, data_wires=DATA,
                chart_histogram_sha256=hashlib.sha256(counts.astype("<u4").tobytes()).hexdigest(),
                reachable_words=mask.bit_count(), first_and_true_inputs=and_support, branches=search(new, mask))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path)
    parser.add_argument("folded", type=Path)
    parser.add_argument("--research-root", type=Path, default=HERE.parent/"contextual_compilation")
    parser.add_argument("--phase-tools", type=Path, default=HERE.parent/"structure_transport"/"phase")
    parser.add_argument("--output", type=Path, required=True)
    options = parser.parse_args()
    options.output.write_text(json.dumps(run(options), indent=2)+"\n")
