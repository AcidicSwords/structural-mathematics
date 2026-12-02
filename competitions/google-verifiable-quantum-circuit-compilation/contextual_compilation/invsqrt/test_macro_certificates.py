"""Independent actual-gadget replay and separating mutations, not benchmarks."""
from fractions import Fraction
from pathlib import Path
import unittest
import kickmix as km
from macro_certificates import certify_macro,Refused

ROOT=Path(__file__).resolve().parent

class ActualBlockCertificates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lines=(ROOT/'reference_sources/nasir26/public_frontier_invsqrt.kmx').read_text().splitlines()
        cls.start=7942;cls.end=7959

    def test_real_first_macro_all_inputs_against_separate_kickmix_simulator(self):
        cert=certify_macro(self.lines,self.start,self.end,[19])
        wires=cert['local_qubits'];free=[q for q in wires if q!=19]
        body=km.Circuit('\n'.join(self.lines[self.start+1:self.end]))
        sim=km.Simulator(batch_size=32,seed=217)
        for x in range(32):
            for j,q in enumerate(free):sim.write_within_shot(km.q(q),x,bool(x>>j&1))
        sim.do(body)
        for x in range(32):
            pattern=sum(((x>>j)&1)<<wires.index(q) for j,q in enumerate(free))
            sign=sum((pattern&term)==term for term in cert['phase_ANF'])%2
            self.assertEqual(Fraction(sim.read_shot_phase(x))%2,sign)
            for j,q in enumerate(wires):self.assertEqual(bool(sim.read_within_shot(km.q(q),x)),bool(pattern>>j&1))

    def test_removed_cleanup_phase_exposes_measurement_dependence(self):
        changed=self.lines.copy()
        index=next(i for i in range(self.start+1,self.end) if changed[i]=='CZ q16 q40 if b1')
        changed[index]='INFO_TAG "removed correction"'
        with self.assertRaisesRegex(Refused,'measurement outcome'):
            certify_macro(changed,self.start,self.end,[19])

    def test_missing_restoration_changes_quantum_boundary(self):
        changed=self.lines.copy();changed[self.end-1]='INFO_TAG "removed undo"'
        with self.assertRaisesRegex(Refused,'not restored'):
            certify_macro(changed,self.start,self.end,[19])

    def test_clean_ancilla_hypothesis_is_necessary(self):
        with self.assertRaisesRegex(Refused,'not restored'):
            certify_macro(self.lines,self.start,self.end,[])

    def test_empty_reachable_domain_rejected(self):
        with self.assertRaisesRegex(Refused,'empty reachable'):
            certify_macro(self.lines,self.start,self.end,[19],allowed_input_patterns=[])

    def test_future_record_read_prevents_discard(self):
        changed=self.lines.copy();changed.insert(self.end+1,'Z q15 if b1')
        with self.assertRaisesRegex(Refused,'live classical'):
            certify_macro(changed,self.start,self.end,[19])

if __name__=='__main__':unittest.main(verbosity=2)
