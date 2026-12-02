import itertools
from pathlib import Path
import tempfile
import unittest

from check_all_branches import Refused, affine_and, analyze, check_file, variable_truth


def run(text, width=2, qubits=4, bits=3):
    return analyze(text, qubit_count=qubits, bit_count=bits,
                   input_qubits=list(range(width)), minimum=0,
                   maximum=(1 << width) - 1)


class AllBranchTests(unittest.TestCase):
    def test_affine_conjunction_against_truth_table(self):
        def value(form, assignment):
            return (form & 1) ^ ((form >> 1 & assignment).bit_count() % 2)
        for a, b in itertools.product(range(16), repeat=2):
            values = [value(a, x) & value(b, x) for x in range(8)]
            matches = [c for c in range(16)
                       if [value(c, x) for x in range(8)] == values]
            if matches:
                self.assertEqual(affine_and(a, b), matches[0])
            else:
                with self.assertRaises(Refused):
                    affine_and(a, b)

    def test_truth_table_masks(self):
        for length in (1, 3, 17, 62):
            for bit in range(6):
                expected = sum(((x >> bit) & 1) << x for x in range(length))
                self.assertEqual(variable_truth(bit, length), expected)

    def test_logical_and_fixup_and_reused_classical_slot(self):
        result = run("CCX q0 q1 q2\nHMR q2 b0\nCZ q0 q1 if b0\n"
                     "CX q0 q2\nHMR q2 b0\nZ q0 if b0\n")
        self.assertEqual(result["fresh_hmr_outcomes"], 2)
        self.assertEqual(result["status"], "PASS_EXACT_ALL_MEASUREMENT_OUTCOMES")

    def test_missing_fixup_rejected(self):
        with self.assertRaisesRegex(Refused, "uncancelled outcome 1 at x=3"):
            run("CCX q0 q1 q2\nHMR q2 b0\n")

    def test_classical_affine_record_recombination(self):
        # Both measured copies are x0; their two signs combine through XOR.
        run("CX q0 q2\nCX q0 q3\nHMR q2 b0\nHMR q3 b1\n"
            "PUSH_CONDITION if b1\nBIT_INVERT b0\nPOP_CONDITION\nZ q0 if b0\n")

    def test_nonaffine_conditions_and_data_feedback_refused(self):
        prefix = "CX q0 q2\nCX q1 q3\nHMR q2 b0\nHMR q3 b1\n"
        with self.assertRaisesRegex(Refused, "non-affine"):
            run(prefix + "PUSH_CONDITION if b0\nZ q0 if b1\nPOP_CONDITION\n")
        with self.assertRaisesRegex(Refused, "trajectory depends"):
            run("HMR q2 b0\nX q0 if b0\n")
        with self.assertRaisesRegex(Refused, "nonintegral Z_POW"):
            run("HMR q2 b0\nZ_POW q0 0.5 if b0\n")

    def test_dirty_reset_output_and_scratch_refused(self):
        for text, error in [("R q0\n", "dirty reset"),
                            ("X q0\n", "not restored"),
                            ("CX q0 q2\n", "scratch")]:
            with self.subTest(text=text), self.assertRaisesRegex(Refused, error):
                run(text)

    def test_nested_affine_conditions_and_conditional_store(self):
        run("HMR q2 b0\nPUSH_CONDITION if b0\nPUSH_CONDITION if b0\n"
            "BIT_STORE1 b1\nPOP_CONDITION\nPOP_CONDITION\nBIT_STORE0 b1\n")
        with self.assertRaisesRegex(Refused, "non-affine"):
            run("HMR q2 b0\nHMR q3 b1\nBIT_STORE1 b1 if b0\n")

    def test_wrong_deterministic_phase_is_not_claimed_checked(self):
        result = run("Z q0\n")
        self.assertFalse(result["phase_accuracy_checked"])

    def test_classical_input_register_is_refused(self):
        import kickmix as km
        circuit = km.Circuit('APPEND_TO_REGISTER b0 r0\nREGISTER r0 "x"\nX q1\nX q1\n')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "wrong-register.kmb"
            circuit.to_file(path, format="kmb")
            with self.assertRaisesRegex(Refused, "non-quantum"):
                check_file(path, minimum=0, maximum=1, width=1)

    def test_dense_kraus_and_superposition_check(self):
        # Separate complex-matrix calculation: temporary AND, HMR, CZ fixup.
        # Includes coherences; computational-basis probabilities alone cannot
        # distinguish corrected from dephased output.
        import numpy as np
        compute = np.zeros((8, 8), dtype=complex)
        for basis in range(8):
            output = basis ^ (4 if basis & 3 == 3 else 0)
            compute[output, basis] = 1
        embed = np.eye(8, 4, dtype=complex)
        target = embed @ np.ones(4, dtype=complex) / 2
        rho_good = np.zeros((8, 8), dtype=complex)
        rho_bad = rho_good.copy()
        for outcome in (0, 1):
            measure = np.zeros((8, 8), dtype=complex)
            fix = np.eye(8, dtype=complex)
            for basis in range(8):
                measure[basis & 3, basis] = (-1)**(outcome * ((basis >> 2) & 1)) / np.sqrt(2)
                if outcome and basis & 3 == 3:
                    fix[basis, basis] = -1
            branch = measure @ compute @ target
            corrected = fix @ branch
            rho_good += np.outer(corrected, corrected.conj())
            rho_bad += np.outer(branch, branch.conj())
        ideal = np.outer(target, target.conj())
        self.assertTrue(np.allclose(rho_good, ideal, atol=1e-14))
        self.assertGreater(np.linalg.norm(rho_bad - ideal), .5)


if __name__ == "__main__":
    unittest.main()
