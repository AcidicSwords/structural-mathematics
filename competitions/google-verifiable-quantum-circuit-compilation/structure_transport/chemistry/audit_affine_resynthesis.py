"""Independent scalar and operator tests of full-state affine resynthesis."""
from __future__ import annotations

import hashlib
import importlib.util
import json
from pathlib import Path
import random
import sys

from audit_commuting_xor import trajectory

SOURCE = Path(__file__).resolve().with_name("resynthesize_affine_blocks.py")
HELPER = SOURCE.with_name("cancel_commuting_xor.py")


def scalar(ops, value):
    bits = [(value >> i) & 1 for i in range(12)]
    for gate in ops:
        if gate[0] == "X":
            bits[gate[1]] ^= 1
        elif gate[0] == "CX":
            bits[gate[2]] ^= bits[gate[1]]
        else:
            raise AssertionError(gate)
    return sum(bit << i for i, bit in enumerate(bits))


def main():
    raw, helper = SOURCE.read_bytes(), HELPER.read_bytes()
    sys.path.insert(0, str(SOURCE.parent))
    spec = importlib.util.spec_from_file_location("affine_resynthesis_under_audit", SOURCE)
    engine = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(engine)
    rng = random.Random(2026120241)
    point_cases, blocks, improvements = 0, 0, 0
    for n in range(1, 7):
        for _ in range(60):
            ops = []
            for _ in range(rng.randrange(1, 55)):
                if n == 1 or rng.randrange(5) == 0:
                    ops.append(("X", rng.randrange(n)))
                else:
                    a, b = rng.sample(range(n), 2)
                    ops.append(("CX", a, b))
            candidate, _ = engine.synthesize_block(ops, n, max_active=6)
            assert len(candidate) <= len(ops)
            for value in range(1 << n):
                assert scalar(ops, value) == scalar(candidate, value), (n, ops, candidate, value)
                point_cases += 1
            rows, shift = engine.affine(ops, n)
            for value in range(1 << n):
                implied = sum(((row & value).bit_count() & 1) << i for i, row in enumerate(rows)) ^ shift
                assert implied == scalar(ops, value)
                point_cases += 1
            blocks += 1
            improvements += len(candidate) < len(ops)
    # Borrowed spectator parity is tested with all spectator inputs arbitrary.
    ops = [("CX", control, target) for control in range(4) for target in range(4, 7)]
    candidate, _ = engine.synthesize_block(ops, 7, max_active=6)
    assert len(candidate) < len(ops)
    spectator_after = len(candidate)
    for value in range(128):
        assert scalar(ops, value) == scalar(candidate, value)
        point_cases += 1
    fixtures = [
        "X q0\nCX q0 q1\nX q0\nCX q0 q1\n",
        "PUSH_CONDITION if b0\nX q0\nCX q0 q1\nX q0\nCX q0 q1\nPOP_CONDITION\n",
        "HMR q2 b0\nPUSH_CONDITION if b0\nCX q0 q1\nX q0\nCX q0 q1\nX q0\nPOP_CONDITION\n",
        "CX q0 q1\nZ q1\nCX q0 q1\n",
        "CX q0 q1\nHMR q2 b0\nCX q0 q1\nZ q1 if b0\n",
    ]
    operator_cases = 0
    import itertools
    import numpy as np
    for text in fixtures:
        candidate, _ = engine.resynthesize(text, max_active=6)
        count = sum(line.startswith("HMR ") for line in text.splitlines())
        for initial in itertools.product((0, 1), repeat=2):
            for record in itertools.product((0, 1), repeat=count):
                c_old, u_old = trajectory(text, initial_classical=initial, record=record)
                c_new, u_new = trajectory(candidate, initial_classical=initial, record=record)
                assert c_old == c_new and np.max(np.abs(u_old - u_new)) < 1e-12
                operator_cases += 1
    assert SOURCE.read_bytes() == raw and HELPER.read_bytes() == helper
    result = {"status": "PASS_INDEPENDENT_AFFINE_RESYNTHESIS_AUDIT",
              "optimizer_sha256": hashlib.sha256(raw).hexdigest(),
              "helper_sha256": hashlib.sha256(helper).hexdigest(),
              "audit_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "random_blocks": blocks, "improved_random_blocks": improvements,
              "independent_scalar_point_checks": point_cases,
              "operator_kraus_fixture_checks": operator_cases,
              "spectator_parity_before": len(ops), "spectator_parity_after": spectator_after,
              "scope": "Full arbitrary input assignments, including spectator and output bits, plus independent operator/Kraus fixture checks. The exact affine-map equality argument is universal; random block generation tests implementation and heuristic bookkeeping."}
    Path(__file__).with_name("affine_resynthesis_audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
