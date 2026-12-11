"""Large signed-label totality without changing Python decimal conversion limits."""
from copy import deepcopy
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

from source_binding import source_encoding, source_digest
from binary_source import solve_binary, verify_binary
from guard_frontier import acquire_frame, solve_frame, verify_frame, verify_frame_result

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'hall_push'))
from compiler_frontier import solve_cnf, verify_result


def decode_for_reference(encoded):
    prefix = b'cnf-signed-hex-v1:'
    assert encoded.startswith(prefix)
    clauses = []
    fragments = encoded[len(prefix):].split(b']')
    assert fragments[-1] == b''
    for fragment in fragments[:-1]:
        assert fragment.startswith(b'[')
        tokens = fragment[1:].split(b';')
        assert tokens[-1] == b''
        clauses.append(tuple((1 if token[:1] == b'+' else -1) * int(token[1:], 16)
                             for token in tokens[:-1]))
    return tuple(clauses)


def main():
    started = time.monotonic()
    limit_before = sys.get_int_max_str_digits()
    large = 1 << 20000
    variants = ((), ((),), ((1, -16, 1),), ((1,), (-16, 1)), ((-1, 16, -1),),
                ((large, large + 1, -large, -(large + 1)),),
                ((large,),), ((large + 1,),), ((-large,),), ((), (large,)))
    assert source_encoding(((), (1, -16, 1))) == b'cnf-signed-hex-v1:[][+1;-10;+1;]'
    for formula in variants:
        assert decode_for_reference(source_encoding(formula)) == formula
    assert len({source_encoding(formula) for formula in variants}) == len(variants)
    assert len({source_digest(formula) for formula in variants}) == len(variants)

    binary = (
        ('binary-sat', ((large,), (-large, 7)), 'sat'),
        ('binary-unsat', ((large,), (-large,)), 'unsat'),
        ('binary-negative-label', ((-large,),), 'sat'),
    )
    checks = []
    for label, formula, expected in binary:
        result = solve_binary(formula)
        assert result.status == expected and verify_binary(formula, result)
        compiled = solve_cnf(formula)
        assert compiled.status == expected and verify_result(formula, compiled)
        assert compiled.certificate['kind'] == 'binary-source'
        checks.append({'case': label, 'status': expected, 'source_sha256': source_digest(formula)})

    nonbinary = (
        ('nonbinary-sat', ((large, 2, 3), (-large, -2)), 'sat'),
        ('nonbinary-unsat', ((large, 2, 3), (-large,), (-2,), (-3,)), 'unsat'),
    )
    for label, formula, expected in nonbinary:
        result = solve_cnf(formula)
        assert result.status == expected and verify_result(formula, result)
        assert result.certificate['kind'] == 'occurrence-frontier'
        checks.append({'case': label, 'status': expected, 'source_sha256': source_digest(formula)})

    frames = (
        ('frame-sat', ((large, 2), (-large, -3)), (large,), 'sat'),
        ('frame-unsat', ((large,), (2,), (-large, -2)), (large,), 'unsat'),
        ('frame-nonbinary', ((large, 2, 3), (-large, -2), (-large, -4)), (2, large), 'sat'),
    )
    for label, formula, pins, expected in frames:
        frame = acquire_frame(formula, pins)
        assert verify_frame(frame)
        for initial_probe in (False, True):
            result = solve_frame(frame, initial_probe=initial_probe)
            assert result.status == expected and verify_frame_result(frame, result)
        checks.append({'case': label, 'status': expected, 'source_sha256': frame.source_sha256})

    formula = ((large,),)
    good = solve_binary(formula)
    bad = deepcopy(good)
    bad.certificate['source'] = ((large + 1,),)
    bad.certificate['source_sha256'] = source_digest(bad.certificate['source'])
    assert not verify_binary(formula, bad)
    frame = acquire_frame(((large, 2), (-large, -3)), (large,))
    forged = replace(frame, source_sha256=source_digest(((large + 1, 2), (-(large + 1), -3))))
    assert not verify_frame(forged)
    assert sys.get_int_max_str_digits() == limit_before

    receipt = dict(status='PASS', label_bit_length=large.bit_length(),
        decimal_conversion_limit_before=limit_before,
        decimal_conversion_limit_after=sys.get_int_max_str_digits(),
        encoding_roundtrip_and_distinctness_cases=len(variants), exact_cases=checks,
        source_identity_mutations_rejected=2,
        seconds=round(time.monotonic() - started, 3),
        source_sha256={name: sha256((HERE / name).read_bytes()).hexdigest()
                       for name in ('source_binding.py', 'binary_source.py', 'guard_frontier.py',
                                    'test_source_binding.py')},
        compiler_sha256=sha256((HERE.parent / 'hall_push/compiler_frontier.py').read_bytes()).hexdigest(),
        scope='Complete signed hexadecimal source binding, retaining clause boundaries, signs, order and '
              'repetitions. Labels 1<<20000 and adjacent/sign-changed labels exercise binary and nonbinary '
              'compiler decisions and readers, direct source frames, SAT and UNSAT, with and without the '
              'initial probe. No interpreter-wide conversion setting or immutable constructor changed.')
    (HERE / 'evidence/source_binding_checks.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
