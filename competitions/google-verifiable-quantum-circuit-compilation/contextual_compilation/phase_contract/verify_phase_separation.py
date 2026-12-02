"""Exact contract check: can two benchmark inputs share one phase label?

This is a mathematical obstruction for encodings through which the phase alone
factors. It is not a scratch-qubit or Toffoli lower bound.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

B = 1 << 24
N = 3_133_452


def adjacent_gap_numerator(x: int) -> int:
    # I_(x+1) lies strictly below I_x iff this is positive.
    return (B - 1) ** 2 - 4 * B * x


def main() -> None:
    source = Path(__file__)
    before = hashlib.sha256(source.read_bytes()).hexdigest()
    # The expression decreases strictly in x, so its last value certifies all.
    gap = adjacent_gap_numerator(N - 1)
    assert gap > 0
    wrap_gap = (B - 1) ** 2 - N
    assert wrap_gap > 0  # lower endpoint of I_N exceeds epsilon near phase 0.
    last_disjoint_pair = ((B - 1) ** 2 - 1) // (4 * B)
    first_overlapping_pair = last_disjoint_pair + 1
    assert adjacent_gap_numerator(last_disjoint_pair) > 0
    assert adjacent_gap_numerator(first_overlapping_pair) < 0
    assert hashlib.sha256(source.read_bytes()).hexdigest() == before
    result = {
        'status': 'PASS_EXACT_INTEGER_CERTIFICATE',
        'domain': [1, N],
        'tolerance_relative_denominator': B,
        'all_consecutive_real_phase_intervals_disjoint': True,
        'last_domain_pair_strict_gap_numerator': gap,
        'phase_one_wrap_does_not_overlap_any_other_interval': True,
        'wrap_strict_gap_numerator': wrap_gap,
        'required_distinct_labels_if_phase_factors_through_label_alone': N,
        'fixed_length_classical_label_lower_bound_bits': (N - 1).bit_length(),
        'last_strictly_disjoint_consecutive_pair': [last_disjoint_pair, last_disjoint_pair + 1],
        'first_overlapping_consecutive_pair': [first_overlapping_pair, first_overlapping_pair + 1],
        'checker_sha256': before,
        'scope': 'Written proof plus exact integer premises for the actual benchmark. No numerical square roots, no sampled inputs. Not a quantum gate-count or extra-workspace lower bound.',
    }
    out = source.with_name('phase_separation.json')
    out.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
