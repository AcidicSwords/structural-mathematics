"""Independent exact audits of Boolean-record and modulo-eight phase semantics."""
from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import random
import sys
import tempfile

from audit_branch_checker import execute, exhaustive

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "math_bridge/check_record_polynomials.py"
BASE = ROOT / "math_bridge/check_all_branches.py"


def bvalue(polynomial, x, record):
    value = 0
    for monomial, mask in polynomial.items():
        if record & monomial == monomial:
            value ^= (mask >> x) & 1
    return value


def cvalue(polynomial, record):
    return sum(record & monomial == monomial for monomial in polynomial) % 2


def phase_value(polynomial, x, record):
    result = 0
    for monomial, planes in polynomial.items():
        if record & monomial == monomial:
            result += sum(((mask >> x) & 1) << bit for bit, mask in enumerate(planes))
    return result % 8


def guarded(op, args, conditions=()):
    return ([f"PUSH_CONDITION if b{bit}" for bit in conditions]
            + [op + " " + args]
            + ["POP_CONDITION"] * len(conditions))


def parity_lift_program(components):
    """T on XOR of Boolean terms, cancelled by the integer inclusion formula.

The first component is the input bit x0. Each other component is a classical
monomial, possibly sharing outcome variables with another component.
"""
    lines = ["HMR q2 b0", "HMR q2 b1", "HMR q2 b2"]
    for component in components[1:]:
        lines += guarded("X", "q0", component)
    lines.append("Z_POW q0 0.25")
    for component in reversed(components[1:]):
        lines += guarded("X", "q0", component)
    lines.append("X q2")
    for size in range(1, min(3, len(components)) + 1):
        angle = -((-2) ** (size - 1)) / 4
        for selected in itertools.combinations(range(len(components)), size):
            uses_input = 0 in selected
            conditions = sorted({bit for index in selected if index for bit in components[index]})
            lines += guarded("Z_POW", f"q{0 if uses_input else 2} {angle:.2f}", conditions)
    lines.append("X q2")
    return "\n".join(lines)


def main():
    original, helper = CHECKER.read_bytes(), BASE.read_bytes()
    sys.path.insert(0, str(CHECKER.parent))
    spec = importlib.util.spec_from_file_location("record_checker_under_audit", CHECKER)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    rng = random.Random(908871)
    operation_cases = 0
    for _ in range(400):
        a = {m: rng.randrange(1, 256) for m in rng.sample(range(8), rng.randrange(9))}
        b = {m: rng.randrange(1, 256) for m in rng.sample(range(8), rng.randrange(9))}
        c = frozenset(rng.sample(range(8), rng.randrange(9)))
        d = frozenset(rng.sample(range(8), rng.randrange(9)))
        engine = checker.Engine(255)
        xor, mul = engine.qxor(a, b), engine.qmul(a, b)
        controlled, combined = engine.controlled(c, a), engine.cmul(c, d)
        for x, r in itertools.product(range(8), repeat=2):
            av, bv, cv, dv = bvalue(a, x, r), bvalue(b, x, r), cvalue(c, r), cvalue(d, r)
            assert bvalue(xor, x, r) == av ^ bv
            assert bvalue(mul, x, r) == av & bv
            assert bvalue(controlled, x, r) == cv & av
            assert cvalue(combined, r) == cv & dv
            operation_cases += 4
    phase_cases = 0
    for _ in range(400):
        engine = checker.Engine(255)
        gates = []
        for _ in range(5):
            p = {m: rng.randrange(1, 256) for m in rng.sample(range(8), rng.randrange(9))}
            amount = rng.randrange(-16, 17)
            gates.append((p, amount))
            engine.add_phase(p, amount)
            for x, r in itertools.product(range(8), repeat=2):
                expected = sum(a * (bvalue(p, x, r) - bvalue(p, x, 0)) for p, a in gates) % 8
                assert phase_value(engine.phase, x, r) == expected
                phase_cases += 1

    positive = [
        ("balanced_quantum_feedback", "HMR q2 b0\nX q0 if b0\nX q0 if b0\n"),
        ("nonlinear_record_control", "HMR q2 b0\nHMR q2 b1\nPUSH_CONDITION if b0\nX q0 if b1\nX q0 if b1\nPOP_CONDITION\n"),
        ("conditional_HMR_inactive_cleanup", "HMR q2 b0\nCX q0 q3\nHMR q3 b1 if b0\nZ q0 if b1\nBIT_INVERT b0\nCX q0 q3 if b0\nBIT_INVERT b0\n"),
        ("conditional_HMR_preserves_old_cbit", "HMR q2 b0\nCX q0 q3\nHMR q3 b1\nBIT_INVERT b2 if b1\nCX q0 q3\nHMR q3 b1 if b0\nZ q0 if b1\nPUSH_CONDITION if b0\nZ q0 if b2\nPOP_CONDITION\nBIT_INVERT b0\nCX q0 q3 if b0\n"),
        ("HMR_condition_is_its_output_slot", "HMR q2 b0\nBIT_INVERT b2 if b0\nCX q0 q3\nHMR q3 b0 if b0\nZ q0 if b0\nBIT_INVERT b2\nCX q0 q3 if b2\n"),
        ("nested_snapshot_after_mutation", "HMR q2 b0\nHMR q2 b1\nPUSH_CONDITION if b0\nPUSH_CONDITION if b1\nBIT_INVERT b0\nX q0\nX q0\nPOP_CONDITION\nPOP_CONDITION\n"),
        ("reset_only_when_clean", "HMR q2 b0\nX q3 if b0\nBIT_INVERT b0\nR q3 if b0\nBIT_INVERT b0\nX q3 if b0\n"),
        ("fine_angle_after_restoration", "HMR q2 b0\nX q0 if b0\nX q0 if b0\nZ_POW q0 0.125\n"),
        ("quarter_phase_three_xor_terms", parity_lift_program([(), (0,), (1,)])),
        ("quarter_phase_four_xor_terms", parity_lift_program([(), (0,), (1,), (2,)])),
        ("quarter_phase_overlapping_monomials", parity_lift_program([(), (0,), (0, 1), (1, 2)])),
    ]
    negative = [
        ("quantum_feedback_not_restored", "HMR q2 b0\nX q0 if b0\n"),
        ("input_erased_without_recovery", "HMR q0 b0\n"),
        ("conditional_HMR_missing_inactive_cleanup", "HMR q2 b0\nCX q0 q3\nHMR q3 b1 if b0\nZ q0 if b1\n"),
        ("conditional_HMR_old_cbit_matters", "HMR q2 b0\nCX q0 q3\nHMR q3 b1\nCX q0 q3\nHMR q3 b1 if b0\nZ q0 if b1\nBIT_INVERT b0\nCX q0 q3 if b0\n"),
        ("conditional_dirty_reset", "HMR q2 b0\nCX q0 q3\nR q3 if b0\nCX q0 q3\n"),
        ("uncancelled_quarter_feedback_phase", "HMR q2 b0\nX q0 if b0\nZ_POW q0 0.25\nX q0 if b0\n"),
        ("record_dependent_fine_angle", "HMR q2 b0\nX q0 if b0\nZ_POW q0 0.125\nX q0 if b0\n"),
        ("record_dependent_global_quarter_phase", "HMR q2 b0\nX q2\nZ_POW q2 0.25 if b0\nX q2\n"),
    ]
    for i in range(60):
        forward = []
        for _ in range(9):
            op = rng.choice(("X", "CX", "CCX", "SWAP", "CSWAP", "Z_POW"))
            arity = {"X": 1, "CX": 2, "CCX": 3, "SWAP": 2, "CSWAP": 3, "Z_POW": 1}[op]
            wires = rng.sample(range(4), arity)
            conditions = sorted(rng.sample(range(2), rng.randrange(3)))
            angle = rng.choice((0.25, 0.5, 1.0, -0.25)) if op == "Z_POW" else None
            forward.append((op, wires, conditions, angle))
        lines = ["HMR q4 b0", "HMR q4 b1"]
        for inverse_pass in (False, True):
            for op, wires, conditions, angle in (reversed(forward) if inverse_pass else forward):
                args = " ".join(f"q{q}" for q in wires)
                if angle is not None:
                    args += f" {(-angle if inverse_pass else angle):.2f}"
                lines += guarded(op, args, conditions)
        positive.append((f"balanced_feedback_and_phase_composition_{i}", "\n".join(lines)))

    rows = []
    exact_pairs = 0
    for name, text in positive:
        report = checker.analyze(text, qubit_count=5, bit_count=5,
                                 input_qubits=[0, 1], minimum=0, maximum=3)
        assert report["status"] == "PASS_EXACT_RECORD_POLYNOMIALS"
        assert report["phase_accuracy_checked"] is False
        valid, count = exhaustive(text)
        assert valid, (name, count)
        exact_pairs += count
        rows.append({"case": name, "status": "PASS", "input_record_pairs": count})
    for name, text in negative:
        try:
            checker.analyze(text, qubit_count=5, bit_count=5,
                            input_qubits=[0, 1], minimum=0, maximum=3)
        except checker.Refused as error:
            rows.append({"case": name, "status": "REFUSED", "reason": str(error)})
        else:
            raise AssertionError((name, "negative control accepted"))

    import kickmix as km
    import numpy as np
    metadata_rejections = []
    metadata_cases = {
        "classical_x_register": 'APPEND_TO_REGISTER b0 r0\nAPPEND_TO_REGISTER b1 r0\nREGISTER r0 "x"\nCX q0 q1\nCX q0 q1\n',
        "mixed_x_register": 'APPEND_TO_REGISTER q0 r0\nAPPEND_TO_REGISTER b1 r0\nREGISTER r0 "x"\nX q1\nX q1\n',
        "duplicate_x_wire": 'APPEND_TO_REGISTER q0 r0\nAPPEND_TO_REGISTER q0 r0\nREGISTER r0 "x"\nX q1\nX q1\n',
        "additional_named_register": 'APPEND_TO_REGISTER q0 r0\nAPPEND_TO_REGISTER q1 r0\nREGISTER r0 "x"\nAPPEND_TO_REGISTER q2 r1\nREGISTER r1 "extra"\n',
    }
    with tempfile.TemporaryDirectory() as temporary:
        for name, text in metadata_cases.items():
            path = Path(temporary) / (name + ".kmb")
            km.Circuit(text).to_file(path, format="kmb")
            try:
                checker.check_file(path, minimum=0, maximum=3, width=2)
            except checker.Refused as error:
                metadata_rejections.append({"case": name, "status": "REFUSED", "reason": str(error)})
            else:
                raise AssertionError((name, "invalid binary interface accepted"))
    simulator_pairs = 0
    for name, text in positive:
        circuit = km.Circuit(text)
        sim = km.Simulator(batch_size=32, seed=623890)
        xs = np.arange(32) % 4
        for q in range(5):
            sim.write_across_shots(km.q(q), ((xs >> q) & 1).astype(bool) if q < 2 else np.zeros(32, dtype=bool))
        sim.do(circuit)
        measurements = sum(line.split()[0] == "HMR" for line in text.splitlines() if line.split())
        for shot, x in enumerate(xs):
            expected_q, expected_phase = execute(text, int(x), (0,) * measurements)
            actual_q = tuple(int(sim.read_within_shot(km.q(q), shot_index=shot)) for q in range(5))
            actual_phase = Fraction(sim.read_shot_phase(shot_index=shot)) / 2 % 1
            assert actual_q == expected_q and actual_phase == expected_phase, (name, shot)
            simulator_pairs += 1

    assert CHECKER.read_bytes() == original and BASE.read_bytes() == helper
    output = {"status": "PASS_INDEPENDENT_RECORD_POLYNOMIAL_AUDIT",
              "checker_sha256": hashlib.sha256(original).hexdigest(),
              "helper_sha256": hashlib.sha256(helper).hexdigest(),
              "audit_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "oracle_source_sha256": hashlib.sha256(Path(__file__).with_name("audit_branch_checker.py").read_bytes()).hexdigest(),
              "kickmix_module_sha256": hashlib.sha256(Path(km.__file__).read_bytes()).hexdigest(),
              "boolean_operation_point_checks": operation_cases,
              "mod8_phase_point_checks": phase_cases,
              "accepted_programs": len(positive), "refused_programs": len(negative),
              "binary_interface_rejections": metadata_rejections,
              "explicit_input_record_pairs": exact_pairs,
              "kickmix_sampled_pairs": simulator_pairs,
              "cases": rows,
              "official_evaluator_run": False,
              "scope": "Independent scalar enumeration and exact phase arithmetic, Boolean/mod8 operator checks, plus actual Kickmix small-circuit comparisons. Does not itself run or certify the full competition circuit."}
    Path(__file__).with_name("record_polynomial_audit.json").write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({key: output[key] for key in ["status", "checker_sha256", "boolean_operation_point_checks", "mod8_phase_point_checks", "accepted_programs", "refused_programs", "explicit_input_record_pairs", "kickmix_sampled_pairs"]}, indent=2))


if __name__ == "__main__":
    main()
