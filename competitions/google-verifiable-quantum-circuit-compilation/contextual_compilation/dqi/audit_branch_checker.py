"""Independent small-program exhaustive audit of the all-branch checker.

The reference interpreter uses explicit scalar bits, explicit measurement
records, and rational phases. It does not reuse affine masks, the production
interpreter, or its truth-table utilities. This is a local semantic audit,
not an official competition evaluation or a proof assistant.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "math_bridge/check_all_branches.py"


def execute(text: str, value: int, record: tuple[int, ...], *, width=2, nq=5, nb=5):
    q = [(value >> i) & 1 if i < width else 0 for i in range(nq)]
    c = [0] * nb
    active = True
    stack = []
    phase = Fraction(0)
    next_measurement = 0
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
        if not active or not local:
            continue
        if op.startswith("BIT_"):
            b = int(args[0][1:])
            if op == "BIT_STORE0":
                c[b] = 0
            elif op == "BIT_STORE1":
                c[b] = 1
            elif op == "BIT_INVERT":
                c[b] ^= 1
            else:
                raise ValueError(op)
            continue
        if op == "Z_POW":
            if q[int(args[0][1:])]:
                phase += Fraction(args[1]) / 2
            continue
        if op in {"NEG", "Z", "CZ", "CCZ"}:
            if all(q[int(arg[1:])] for arg in args):
                phase += Fraction(1, 2)
            continue
        if op == "HMR":
            wire, bit = int(args[0][1:]), int(args[1][1:])
            c[bit] = record[next_measurement]
            next_measurement += 1
            phase += Fraction(c[bit] * q[wire], 2)
            q[wire] = 0
            continue
        wires = [int(arg[1:]) for arg in args]
        if op == "R":
            if q[wires[0]]:
                raise ValueError("reference dirty reset")
            q[wires[0]] = 0
        elif op == "X":
            q[wires[0]] ^= 1
        elif op == "CX":
            q[wires[1]] ^= q[wires[0]]
        elif op == "CCX":
            q[wires[2]] ^= q[wires[0]] & q[wires[1]]
        elif op == "SWAP":
            a, b = wires
            q[a], q[b] = q[b], q[a]
        elif op == "CSWAP":
            control, a, b = wires
            if q[control]:
                q[a], q[b] = q[b], q[a]
        else:
            raise ValueError(op)
    assert not stack
    return tuple(q), phase % 1


def exhaustive(text: str, width=2):
    count = sum(line.split()[0] == "HMR" for line in text.splitlines() if line.split())
    cases = 0
    for x in range(1 << width):
        expected_q = tuple((x >> i) & 1 if i < width else 0 for i in range(5))
        expected_phase = execute(text, x, (0,) * count, width=width)[1]
        for r in itertools.product((0, 1), repeat=count):
            q, phase = execute(text, x, r, width=width)
            if q != expected_q or phase != expected_phase:
                return False, {"x": x, "record": list(r), "qubits": q,
                               "phase": str(phase), "reference_phase": str(expected_phase)}
            cases += 1
    return True, cases


def main():
    original = CHECKER.read_bytes()
    spec = importlib.util.spec_from_file_location("independently_audited_checker", CHECKER)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    positive = [
        ("input_wire_measured_but_information_retained",
         "CX q0 q2\nHMR q0 b0\nZ q2 if b0\nSWAP q0 q2\n"),
        ("fresh_outcomes_in_reused_classical_slot",
         "CX q0 q2\nHMR q2 b0\nZ q0 if b0\nCX q1 q2\nHMR q2 b0\nZ q1 if b0\n"),
        ("xor_two_record_coefficients",
         "CX q0 q2\nCX q0 q3\nHMR q2 b0\nHMR q3 b1\nBIT_INVERT b0 if b1\nZ q0 if b0\n"),
        ("condition_snapshot_survives_bit_mutation",
         "CX q0 q2\nHMR q2 b0\nPUSH_CONDITION if b0\nBIT_INVERT b0\nZ q0\nPOP_CONDITION\n"),
        ("complementary_conditions_disjoint",
         "HMR q2 b0\nBIT_STORE0 b1\nBIT_INVERT b1 if b0\nBIT_INVERT b1\nPUSH_CONDITION if b0\nX q0 if b1\nPOP_CONDITION\n"),
        ("conditional_store_on_its_own_source",
         "HMR q2 b0\nBIT_STORE0 b0 if b0\nX q0 if b0\n"),
        ("constant_one_after_store",
         "HMR q2 b0\nBIT_STORE1 b0\nX q0 if b0\nX q0\n"),
        ("nonintegral_deterministic_phase_is_separate",
         "Z_POW q0 0.125\nCX q1 q2\nHMR q2 b0\nZ q1 if b0\n"),
        ("integral_rotation_record_fixup",
         "CX q0 q2\nHMR q2 b0\nZ_POW q0 -3.0 if b0\n"),
        ("clean_reset_and_disabled_measurement",
         "R q2\nHMR q2 b0 if b1\n"),
        ("affine_global_phase_cancels",
         "X q2\nHMR q2 b0\nNEG if b0\n"),
    ]
    negative = [
        ("reused_classical_slot_loses_first_outcome",
         "CX q0 q2\nHMR q2 b0\nCX q1 q2\nHMR q2 b0\nZ q0 if b0\nZ q1 if b0\n"),
        ("lost_input_without_copy", "HMR q0 b0\n"),
        ("uncorrected_global_record_phase", "X q2\nHMR q2 b0\n"),
        ("nonaffine_condition", "HMR q2 b0\nHMR q3 b1\nPUSH_CONDITION if b0\nZ q0 if b1\nPOP_CONDITION\n"),
        ("quantum_feedback", "HMR q2 b0\nX q0 if b0\n"),
        ("fractional_record_phase", "HMR q2 b0\nZ_POW q0 0.125 if b0\n"),
        ("dirty_reset", "R q0\n"),
        ("unterminated_stack", "PUSH_CONDITION\n"),
    ]
    rng = random.Random(623881)
    for index in range(80):
        lines = []
        for stage in range(rng.randrange(1, 5)):
            inputs = rng.sample((0, 1), rng.choice((1, 2)))
            gate = "CX" if len(inputs) == 1 else "CCX"
            phase = "Z" if len(inputs) == 1 else "CZ"
            args = " ".join(f"q{i}" for i in inputs)
            bit = rng.randrange(2)
            lines += [f"{gate} {args} q2", f"HMR q2 b{bit}"]
            if rng.randrange(2):
                lines += [f"PUSH_CONDITION if b{bit}", f"{phase} {args}", "POP_CONDITION"]
            else:
                lines += [f"{phase} {args} if b{bit}"]
            lines += ["R q2"]
        if rng.randrange(2):
            lines.append("Z_POW q1 0.1875")
        positive.append((f"deterministic_generated_composition_{index}", "\n".join(lines)))
    rows = []
    branch_cases = 0
    for name, text in positive:
        result = checker.analyze(text, qubit_count=5, bit_count=5,
                                 input_qubits=[0, 1], minimum=0, maximum=3)
        assert result["status"] == "PASS_EXACT_ALL_MEASUREMENT_OUTCOMES"
        assert result["phase_accuracy_checked"] is False
        valid, detail = exhaustive(text)
        assert valid, (name, detail)
        branch_cases += detail
        rows.append({"case": name, "status": "PASS", "input_record_pairs": detail})
    for name, text in negative:
        try:
            checker.analyze(text, qubit_count=5, bit_count=5,
                            input_qubits=[0, 1], minimum=0, maximum=3)
        except checker.Refused as error:
            rows.append({"case": name, "status": "REFUSED", "reason": str(error)})
        else:
            raise AssertionError((name, "negative control accepted"))
    # Separate semantic comparison against the pinned actual Kickmix runtime.
    # This is finite sampling of outcomes, supplementing the exhaustive scalar
    # reference above; it is not a replacement for that exact enumeration.
    import kickmix as km
    import numpy as np
    simulator_pairs = 0
    for name, text in positive:
        circuit = km.Circuit(text)
        sim = km.Simulator(batch_size=32, seed=20261202)
        values = np.arange(32) % 4
        for q in range(5):
            sim.write_across_shots(km.q(q), ((values >> q) & 1).astype(bool) if q < 2 else np.zeros(32, dtype=bool))
        sim.do(circuit)
        measurements = sum(line.split()[0] == "HMR" for line in text.splitlines() if line.split())
        for shot, x in enumerate(values):
            expected_q, expected_phase = execute(text, int(x), (0,) * measurements)
            actual_q = tuple(int(sim.read_within_shot(km.q(q), shot_index=shot)) for q in range(5))
            actual_phase = (Fraction(sim.read_shot_phase(shot_index=shot)) / 2) % 1
            assert actual_q == expected_q and actual_phase == expected_phase, (name, shot, actual_q, str(actual_phase))
            simulator_pairs += 1
    assert CHECKER.read_bytes() == original, "checker changed during independent audit"
    self_bytes = Path(__file__).read_bytes()
    report = {"status": "PASS_INDEPENDENT_SMALL_PROGRAM_AUDIT",
              "checker_sha256": hashlib.sha256(original).hexdigest(),
              "audit_sha256": hashlib.sha256(self_bytes).hexdigest(),
              "accepted_programs": len(positive), "rejected_programs": len(negative),
              "explicit_input_record_pairs": branch_cases,
              "kickmix_sampled_input_record_pairs": simulator_pairs,
              "kickmix_module_sha256": hashlib.sha256(Path(km.__file__).read_bytes()).hexdigest(),
              "cases": rows,
              "scope": "Independent scalar-bit and rational-phase interpreter; all records on small programs. No complete competition circuit or official score is certified by this audit.",
              "full_frontier_macro_extension_audited": False}
    output = Path(__file__).with_name("branch_checker_audit.json")
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: report[key] for key in ["status", "checker_sha256", "accepted_programs", "rejected_programs", "explicit_input_record_pairs"]}, indent=2))


if __name__ == "__main__":
    main()
