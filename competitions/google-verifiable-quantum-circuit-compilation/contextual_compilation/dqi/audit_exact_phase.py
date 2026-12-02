"""Independent exact audit of fixed-record phase arithmetic and semantics.

This compares packed production arithmetic with scalar Python integers and a
separate scalar trajectory interpreter. Selected real-corpus inputs supplement
small adversarial fixtures; this audit does not rerun the full-domain receipt.
"""
from __future__ import annotations

from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import random
import re
import tempfile

from audit_branch_checker import execute

ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "invsqrt/check_exact_phase.py"
ACTUAL = ROOT / "invsqrt/reference_sources/nasir26/public_frontier_invsqrt.kmb"
ORACLE = Path(__file__).with_name("audit_branch_checker.py")


def decimal(fraction):
    with localcontext() as context:
        context.prec = 400
        result = format(Decimal(fraction.numerator) / Decimal(fraction.denominator), "f")
        return result if "." in result else result + ".0"


def numerators(phase, count):
    return [sum(int(limb) << (64 * index) for index, limb in enumerate(row))
            for row in zip(*phase.words(count), strict=True)]


def register(width):
    return "\n".join([f"APPEND_TO_REGISTER q{q} r0" for q in range(width)]
                     + ['REGISTER r0 "x"']) + "\n"


def main():
    original, oracle_bytes, actual_bytes = CHECKER.read_bytes(), ORACLE.read_bytes(), ACTUAL.read_bytes()
    spec = importlib.util.spec_from_file_location("phase_checker_under_audit", CHECKER)
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    import kickmix as km

    rng = random.Random(717407)
    arithmetic_cases = 0
    widths = (1, 2, 3, 31, 63, 64, 65, 127, 128, 129, 255, 256)
    counts = (1, 3, 63, 64, 65, 137)
    for width in widths:
        for count in counts:
            domain = (1 << count) - 1
            engine = checker.DyadicPhase(width, domain)
            expected = [0] * count
            operations = [(domain, -1), (domain, 1), (domain, 1 << (width - 1)),
                          (domain, 1 << (width - 1)), (domain, -(1 << width) - 1)]
            operations += [(rng.getrandbits(count), rng.getrandbits(width + 11) * rng.choice((-1, 1)))
                           for _ in range(80)]
            for mask, amount in operations:
                engine.add(mask, amount)
                for lane in range(count):
                    if mask >> lane & 1:
                        expected[lane] = (expected[lane] + amount) % (1 << width)
                assert numerators(engine, count) == expected, (width, count, amount)
                arithmetic_cases += count
            before = tuple(engine.bits)
            try:
                engine.add(1 << count, 1)
            except checker.Refused:
                assert tuple(engine.bits) == before
            else:
                raise AssertionError("out-of-domain phase mask accepted")

    positive = [
        ("condition_snapshot_after_source_clear", "BIT_STORE1 b0\nPUSH_CONDITION if b0\nBIT_STORE0 b0\nX q0\nZ_POW q0 0.125\nPOP_CONDITION\nX q0\n"),
        ("inactive_measurement_retains_classical_destination", "BIT_STORE1 b0\nHMR q2 b0 if b1\nZ_POW q0 0.25 if b0\n"),
        ("active_self_guarded_measurement_clears_old_destination", "BIT_STORE1 b0\nHMR q2 b0 if b0\nZ q0 if b0\n"),
        ("inactive_dirty_measurement_does_not_reset", "X q2\nHMR q2 b0 if b1\nX q2\n"),
        ("same_cbit_reuse_fresh_zero_records", "CX q0 q2\nHMR q2 b0\nBIT_STORE1 b0\nCX q1 q2\nHMR q2 b0\nZ q0 if b0\n"),
        ("nested_snapshot_with_mutated_source", "BIT_STORE1 b0\nPUSH_CONDITION if b0\nBIT_STORE0 b0\nBIT_STORE1 b1\nPUSH_CONDITION if b1\nBIT_STORE0 b1\nZ_POW q1 -1.75\nPOP_CONDITION\nNEG\nPOP_CONDITION\n"),
        ("fixed_record_is_not_all_record_certification", "HMR q2 b0\nX q0 if b0\n"),
        ("input_erased_after_copy_then_restored", "CX q0 q2\nHMR q0 b0\nSWAP q0 q2\n"),
        ("all_diagonal_gate_forms", "Z q0\nCZ q0 q1\nX q2\nCCZ q0 q1 q2\nNEG\nX q2\n"),
        ("wide_phase_65_bits", "Z_POW q0 " + decimal(Fraction(1, 1 << 64)) + "\n"),
        ("wide_phase_256_bits", "Z_POW q1 " + decimal(Fraction(-1, 1 << 255)) + "\n"),
        ("clean_resets_and_zero_conditions", "R q2\nHMR q2 b0\nPUSH_CONDITION if b0\nR q0\nPOP_CONDITION\n"),
    ]
    for index in range(60):
        gates, phases = [], []
        for stage in range(rng.randrange(1, 12)):
            op = rng.choice(("X", "CX", "CCX", "SWAP", "CSWAP"))
            arity = {"X": 1, "CX": 2, "CCX": 3, "SWAP": 2, "CSWAP": 3}[op]
            gate = op + " " + " ".join(f"q{q}" for q in rng.sample(range(5), arity))
            gates.append(gate)
            exponent = Fraction(rng.randrange(-63, 64), 1 << rng.randrange(1, 10))
            phases += [gate, f"Z_POW q{rng.randrange(5)} {decimal(exponent)}"]
        positive.append((f"generated_reversible_phase_trajectory_{index}",
                         "\n".join(phases + list(reversed(gates)))))
    rows, scalar_cases = [], 0
    for name, text in positive:
        phase, metadata = checker.execute_zero_record(text, qubit_count=5, bit_count=5,
                                                      input_qubits=[0, 1], minimum=1, maximum=3)
        result = numerators(phase, 3)
        hmr_count = sum(line.startswith("HMR ") for line in text.splitlines())
        for lane, x in enumerate(range(1, 4)):
            q, expected = execute(text, x, (0,) * hmr_count)
            assert q == tuple((x >> bit) & 1 if bit < 2 else 0 for bit in range(5))
            assert Fraction(result[lane], 1 << phase.width) == expected, (name, x)
            scalar_cases += 1
        rows.append({"case": name, "status": "PASS", "inputs": 3,
                     "phase_denominator_bits": metadata["phase_denominator_bits"]})
    negative = [
        ("dirty_reset", "R q0\n"),
        ("lost_input", "HMR q0 b0\n"),
        ("dirty_scratch", "X q2\n"),
        ("non_dyadic_decimal", "Z_POW q0 0.1\n"),
        ("phase_denominator_above_budget", "Z_POW q0 " + decimal(Fraction(1, 1 << 256)) + "\n"),
        ("unknown_nonclassical_gate", "H q0\n"),
        ("aliased_nondiagonal_operands", "CX q0 q0\n"),
        ("unclosed_condition", "PUSH_CONDITION\n"),
        ("conditional_pop", "PUSH_CONDITION\nPOP_CONDITION if b0\n"),
        ("wire_type_confusion", "Z b0\n"),
        ("classical_bounds", "BIT_STORE1 b5\n"),
    ]
    for name, text in negative:
        try:
            checker.execute_zero_record(text, qubit_count=5, bit_count=5,
                                        input_qubits=[0, 1], minimum=1, maximum=3)
        except checker.Refused as error:
            rows.append({"case": name, "status": "REFUSED", "reason": str(error)})
        else:
            raise AssertionError((name, "negative fixture accepted"))

    boundary_rows = []
    boundaries = [
        ("x1_exact_zero_turns", 1, 1, Fraction(0), True),
        ("x1_upper_boundary", 1, 1, Fraction(1, 1 << 24), True),
        ("x1_lower_boundary_wrapped", 1, 1, Fraction(-1, 1 << 24), True),
        ("x1_upper_outside", 1, 1, Fraction(3, 1 << 25), False),
        ("x1_lower_outside_wrapped", 1, 1, Fraction(-3, 1 << 25), False),
        ("x4_exact", 4, 3, Fraction(1, 2), True),
        ("x4_lower_boundary", 4, 3, Fraction(1, 2) - Fraction(1, 1 << 25), True),
        ("x4_upper_boundary", 4, 3, Fraction(1, 2) + Fraction(1, 1 << 25), True),
        ("x4_lower_outside", 4, 3, Fraction(1, 2) - Fraction(3, 1 << 26), False),
        ("x4_upper_outside", 4, 3, Fraction(1, 2) + Fraction(3, 1 << 26), False),
    ]
    metadata_rejections = []
    with tempfile.TemporaryDirectory(prefix="quantum_exact_phase_audit_") as directory:
        for name, x, width, turns, accepted in boundaries:
            path = Path(directory) / (name + ".kmb")
            km.Circuit(register(width) + f"Z_POW q{width - 1} {decimal(turns * 2)}\n").to_file(path, format="kmb")
            try:
                receipt = checker.check_file(path, minimum=x, maximum=x, width=width)
            except checker.Refused as error:
                assert not accepted, (name, str(error))
                boundary_rows.append({"case": name, "status": "REFUSED", "reason": str(error)})
            else:
                assert accepted, (name, receipt)
                boundary_rows.append({"case": name, "status": "PASS", "actual_phase_turns": str(turns % 1)})
        malformed = [
            ("classical_x", 'APPEND_TO_REGISTER b0 r0\nAPPEND_TO_REGISTER b1 r0\nREGISTER r0 "x"\nZ q0\n'),
            ("mixed_x", 'APPEND_TO_REGISTER q0 r0\nAPPEND_TO_REGISTER b0 r0\nREGISTER r0 "x"\n'),
            ("duplicate_input_wire", 'APPEND_TO_REGISTER q0 r0\nAPPEND_TO_REGISTER q0 r0\nREGISTER r0 "x"\n'),
            ("extra_named_register", register(2) + 'APPEND_TO_REGISTER q2 r1\nREGISTER r1 "extra"\n'),
        ]
        for name, text in malformed:
            path = Path(directory) / (name + ".kmb")
            km.Circuit(text).to_file(path, format="kmb")
            try:
                checker.check_file(path, minimum=1, maximum=3, width=2)
            except checker.Refused as error:
                metadata_rejections.append({"case": name, "status": "REFUSED", "reason": str(error)})
            else:
                raise AssertionError((name, "malformed binary interface accepted"))

    actual = km.Circuit.from_file(ACTUAL)
    canonical = str(actual)
    inputs = [int(str(q)[1:]) for q in actual.register_data["x"]]
    # The independent scalar interpreter places logical input bit j in q_j.
    # Rename all wires bijectively once to cover arbitrary physical mapping.
    ordered = inputs + [q for q in range(actual.num_qubits) if q not in inputs]
    renaming = {old: new for new, old in enumerate(ordered)}
    renamed = re.sub(r"\bq([0-9]+)\b", lambda match: f"q{renaming[int(match[1])]}", canonical)
    measurements = sum(line.startswith("HMR ") for line in canonical.splitlines())
    actual_rows = []
    intervals = [(1, 64)] + [(x, x) for x in [127, 128, 129, 1023, 1024, 1025,
                 65535, 65536, 65537, 1048575, 1048576, 1048577,
                 2097151, 2097152, 2097153, checker.MAX_X - 1, checker.MAX_X]]
    for minimum, maximum in intervals:
        phase, _ = checker.execute_zero_record(canonical, qubit_count=actual.num_qubits,
                                               bit_count=actual.num_bits, input_qubits=inputs,
                                               minimum=minimum, maximum=maximum)
        results = numerators(phase, maximum - minimum + 1)
        for lane, x in enumerate(range(minimum, maximum + 1)):
            q, expected = execute(renamed, x, (0,) * measurements, width=len(inputs),
                                  nq=actual.num_qubits, nb=actual.num_bits)
            assert q == tuple((x >> j) & 1 if j < len(inputs) else 0 for j in range(actual.num_qubits))
            observed = Fraction(results[lane], 1 << phase.width)
            assert observed == expected, (x, observed, expected)
            actual_rows.append({"x": x, "exact_phase_numerator": str(observed.numerator),
                                "exact_phase_denominator": str(observed.denominator)})
    assert CHECKER.read_bytes() == original, "phase checker changed during audit"
    assert ORACLE.read_bytes() == oracle_bytes, "scalar oracle changed during audit"
    assert ACTUAL.read_bytes() == actual_bytes, "actual circuit changed during audit"
    report = {
        "status": "PASS_INDEPENDENT_EXACT_PHASE_AUDIT",
        "checker_sha256": hashlib.sha256(original).hexdigest(),
        "audit_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "oracle_sha256": hashlib.sha256(oracle_bytes).hexdigest(),
        "kickmix_module_sha256": hashlib.sha256(Path(km.__file__).read_bytes()).hexdigest(),
        "actual_circuit_sha256": hashlib.sha256(actual_bytes).hexdigest(),
        "modular_arithmetic_lane_checks": arithmetic_cases,
        "modular_arithmetic_widths": widths,
        "modular_arithmetic_lane_counts": counts,
        "accepted_small_programs": len(positive),
        "refused_small_programs": len(negative),
        "small_program_scalar_input_checks": scalar_cases,
        "exact_tolerance_boundary_checks": boundary_rows,
        "binary_interface_rejections": metadata_rejections,
        "actual_circuit_scalar_input_checks": len(actual_rows),
        "actual_circuit_selected_input_results": actual_rows,
        "small_program_cases": rows,
        "official_evaluator_run": False,
        "scope": "Independent scalar integers/Fraction trajectories verify packed dyadic arithmetic, exact acceptance endpoints, metadata guards, small adversarial programs, and selected actual 44-qubit inputs. This audit neither replaces the separate full-domain receipt nor proves all-record equivalence by itself."
    }
    Path(__file__).with_name("exact_phase_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: report[key] for key in ["status", "checker_sha256", "modular_arithmetic_lane_checks",
          "accepted_small_programs", "refused_small_programs", "small_program_scalar_input_checks", "actual_circuit_scalar_input_checks"]}, indent=2))


if __name__ == "__main__":
    main()
