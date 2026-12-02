"""Independent dense-operator/Kraus audit of universal XOR cancellation.

The oracle constructs matrices from bit-level gate definitions. It does not
reuse the production commutation predicate to decide operator equivalence.
Numerical matrix checks supplement the exact support-based proof; this is not
a proof-assistant artifact or an official competition verification.
"""
from __future__ import annotations

import functools
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path

import numpy as np

SOURCE = Path(__file__).resolve().with_name("cancel_commuting_xor.py")
OUT = Path(__file__).resolve().parent


@functools.lru_cache(None)
def matrices(op, qs, n, angle=1.0):
    dimension = 1 << n
    if op in {"HMR", "R"}:
        bit = qs[0]
        result = []
        for outcome in (0, 1):
            a = np.zeros((dimension, dimension), dtype=complex)
            for x in range(dimension):
                value = x >> bit & 1
                if op == "HMR":
                    a[x & ~(1 << bit), x] = (-1) ** (value * outcome) / np.sqrt(2)
                elif value == outcome:
                    a[x & ~(1 << bit), x] = 1
            result.append(a)
        return tuple(result)
    a = np.zeros((dimension, dimension), dtype=complex)
    for x in range(dimension):
        y = x
        coefficient = 1.0 + 0j
        if op in {"X", "CX", "CCX"}:
            if all(x >> bit & 1 for bit in qs[:-1]):
                y ^= 1 << qs[-1]
        elif op in {"SWAP", "CSWAP"}:
            if op == "SWAP" or (x >> qs[0] & 1):
                first, second = qs[-2:]
                if (x >> first ^ x >> second) & 1:
                    y ^= (1 << first) | (1 << second)
        elif op in {"Z", "CZ", "CCZ", "NEG", "Z_POW"}:
            if all(x >> bit & 1 for bit in qs):
                coefficient = np.exp(1j * np.pi * angle) if op == "Z_POW" else -1
        else:
            raise AssertionError(op)
        a[y, x] = coefficient
    return (a,)


def trajectory(text, *, n=3, initial_classical=(0, 0), record=()):
    """One padded Kraus branch, with independent scalar classical control."""
    c = list(initial_classical)
    result = np.eye(1 << n, dtype=complex)
    active, stack, next_record = True, [], 0
    for line in text.splitlines():
        tokens = line.split()
        if not tokens:
            continue
        op, args = tokens[0], tokens[1:]
        if op in {"REGISTER", "APPEND_TO_REGISTER", "INFO_TAG"}:
            continue
        local = True
        if "if" in args:
            index = args.index("if")
            local = bool(c[int(args[index + 1][1:])])
            args = args[:index]
        if op == "PUSH_CONDITION":
            stack.append(active)
            active = active and local
            continue
        if op == "POP_CONDITION":
            active = stack.pop()
            continue
        enabled = active and local
        if op in {"HMR", "R"}:
            outcome = record[next_record]
            next_record += 1
            if enabled:
                bit = int(args[0][1:])
                result = matrices(op, (bit,), n)[outcome] @ result
                if op == "HMR":
                    c[int(args[1][1:])] = outcome
            else:
                result /= np.sqrt(2)
            continue
        if not enabled:
            continue
        if op.startswith("BIT_"):
            bit = int(args[0][1:])
            c[bit] = {"BIT_STORE0": 0, "BIT_STORE1": 1, "BIT_INVERT": c[bit] ^ 1}[op]
            continue
        if op == "Z_POW":
            matrix = matrices(op, (int(args[0][1:]),), n, float(args[1]))[0]
        else:
            matrix = matrices(op, tuple(int(arg[1:]) for arg in args), n)[0]
        result = matrix @ result
    assert not stack
    return tuple(c), result


def line(op, qs):
    args = " ".join(f"q{q}" for q in qs)
    if op == "HMR":
        args += " b0"
    if op == "Z_POW":
        args += " 0.25"
    return op + (" " + args if args else "")


def main():
    original = SOURCE.read_bytes()
    spec = importlib.util.spec_from_file_location("xor_cancellation_under_audit", SOURCE)
    engine = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(engine)
    n = 4
    candidates = [(op, qs) for op, arity in (("X", 1), ("CX", 2))
                  for qs in itertools.permutations(range(n), arity)]
    others = [(op, qs) for op, arity in (("X", 1), ("CX", 2), ("CCX", 3),
              ("SWAP", 2), ("CSWAP", 3), ("Z", 1), ("CZ", 2),
              ("CCZ", 3), ("Z_POW", 1), ("HMR", 1), ("R", 1))
              for qs in itertools.permutations(range(n), arity)] + [("NEG", ())]
    accepted, matrix_cases = 0, 0
    for (op, qs), (other_op, other_qs) in itertools.product(candidates, others):
        a = matrices(op, qs, n)[0]
        descriptor = engine.describe(line(op, qs))
        for conditional in (False, True):
            if conditional and other_op not in {"Z", "CZ", "CCZ", "Z_POW", "NEG"}:
                continue
            text = line(other_op, other_qs) + (" if b0" if conditional else "")
            if not engine.commutes_xor(descriptor, engine.describe(text)):
                continue
            accepted += 1
            for matrix in matrices(other_op, other_qs, n, 0.25 if other_op == "Z_POW" else 1.0):
                assert np.max(np.abs(a @ matrix - matrix @ a)) < 1e-12, (op, qs, text)
                matrix_cases += 1
            if conditional:
                matrix = np.eye(1 << n)
                assert np.array_equal(a @ matrix, matrix @ a)
                matrix_cases += 1
    # Five wires are needed for this accepted disjoint-support case.
    a = matrices("CX", (0, 1), 5)[0]
    b = matrices("CSWAP", (2, 3, 4), 5)[0]
    assert engine.commutes_xor(engine.describe("CX q0 q1"), engine.describe("CSWAP q2 q3 q4"))
    assert np.array_equal(a @ b, b @ a)
    accepted += 1
    matrix_cases += 1

    fixtures = [
        ("adjacent_x", "X q0\nX q0\n"),
        ("same_target_xors", "CX q0 q2\nCX q1 q2\nCX q0 q2\n"),
        ("diagonal_on_control", "CX q0 q1\nZ_POW q0 0.25\nCX q0 q1\n"),
        ("diagonal_target_barrier", "CX q0 q1\nZ q1\nCX q0 q1\n"),
        ("noncommuting_chain_barrier", "CX q0 q1\nCX q1 q2\nCX q0 q1\n"),
        ("disjoint_hmr_with_record_phase", "CX q0 q1\nHMR q2 b0\nZ q0 if b0\nCX q0 q1\n"),
        ("overlapping_hmr_barrier", "CX q0 q1\nHMR q0 b0\nCX q0 q1\n"),
        ("disjoint_reset", "X q0\nR q1\nX q0\n"),
        ("conditional_measurement_barrier", "X q0\nHMR q1 b0 if b1\nX q0\n"),
        ("outer_condition_snapshot", "PUSH_CONDITION if b0\nX q0\nHMR q1 b0\nX q0\nPOP_CONDITION\n"),
        ("global_classical_phase", "X q0\nHMR q1 b0\nNEG if b0\nX q0\n"),
        ("nested_transcript", "X q0\nCX q0 q1\nCX q0 q1\nX q0\n"),
        ("classical_mutation_barrier", "X q0\nBIT_INVERT b0\nX q0\n"),
        ("metadata_crossing", 'X q0\nAPPEND_TO_REGISTER q0 r0\nREGISTER r0 "x"\nX q0\n'),
    ]
    fixture_rows, trajectory_cases = [], 0
    for name, text in fixtures:
        candidate, witnesses = engine.optimize(text)
        receipt = engine.verify_witness(text, candidate, witnesses)
        count = sum(line.split()[0] in {"HMR", "R"} for line in text.splitlines() if line.split())
        for initial in itertools.product((0, 1), repeat=2):
            for record in itertools.product((0, 1), repeat=count):
                old_c, old = trajectory(text, initial_classical=initial, record=record)
                new_c, new = trajectory(candidate, initial_classical=initial, record=record)
                assert old_c == new_c and np.max(np.abs(old - new)) < 1e-12, (name, initial, record)
                trajectory_cases += 1
        fixture_rows.append({"case": name, "cancelled_gates": receipt["cancelled_gates"]})

    tampered = [
        ("reversed_pair", "X q0\nX q0\n", "\n", [{"left": 1, "right": 0}]),
        ("different_gates", "X q0\nX q1\n", "\n", [{"left": 0, "right": 1}]),
        ("phase_target_crossing", "X q0\nZ q0\nX q0\n", "Z q0\n", [{"left": 0, "right": 2}]),
        ("hmr_overlap", "X q0\nHMR q0 b0\nX q0\n", "HMR q0 b0\n", [{"left": 0, "right": 2}]),
        ("conditional_pair", "X q0 if b0\nX q0 if b0\n", "\n", [{"left": 0, "right": 1}]),
        ("extra_candidate_deletion", "X q0\nX q0\nZ q1\n", "\n", [{"left": 0, "right": 1}]),
        ("overlapping_pairs", "X q0\nX q0\n", "\n", [{"left": 0, "right": 1}, {"left": 0, "right": 1}]),
    ]
    for name, text, candidate, witness in tampered:
        try:
            engine.verify_witness(text, candidate, witness)
        except (ValueError, AssertionError):
            pass
        else:
            raise AssertionError((name, "tampered transcript accepted"))
    assert SOURCE.read_bytes() == original, "reviewed source changed during audit"
    report = {"status": "PASS_INDEPENDENT_OPERATOR_KRAUS_AUDIT",
              "optimizer_sha256": hashlib.sha256(original).hexdigest(),
              "audit_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "accepted_commutation_descriptors": accepted,
              "operator_or_kraus_checks": matrix_cases,
              "adaptive_fixture_kraus_branches": trajectory_cases,
              "fixtures": fixture_rows, "tampered_transcripts_refused": len(tampered),
              "matrix_tolerance": 1e-12,
              "scope": "All accepted small-support rewrite patterns plus adaptive/reset/measurement fixtures, compared as operators and individual padded Kraus branches. Exact disjoint-support and target-preservation laws justify all dimensions. Does not independently rerun the full chemistry verifier or establish a Toffoli-score gain.",
              "interface_boundary": "Production main canonicalizes inputs with Kickmix; standalone describe/verify assumes valid canonical instructions unless separately validated.",
              "transcript_boundary": "left/right indices and candidate bytes are verified independently; the descriptive gate/crossed metadata is not needed or trusted."}
    OUT.joinpath("commuting_xor_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: report[key] for key in ["status", "optimizer_sha256", "accepted_commutation_descriptors", "operator_or_kraus_checks", "adaptive_fixture_kraus_branches", "tampered_transcripts_refused"]}, indent=2))


if __name__ == "__main__":
    main()
