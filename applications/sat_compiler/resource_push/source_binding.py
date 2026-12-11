"""Deterministic full signed-literal source encoding, without decimal limits.

The format has an explicit version prefix, clause brackets, and a signed
hexadecimal token followed by ';' for every literal.  Hexadecimal digits cannot
contain these separators.  Empty clauses, clause order, literal order, signs,
and repetitions are all retained.  Its size is linear in the source bit length.
No interpreter-wide integer conversion limit is changed.
"""
from hashlib import sha256


def source_encoding(formula):
    pieces = [b'cnf-signed-hex-v1:']
    for clause in formula:
        pieces.append(b'[')
        for literal in clause:
            if not isinstance(literal, int) or isinstance(literal, bool) or literal == 0:
                raise ValueError('Source literals must be nonzero signed integers.')
            pieces.append(b'+' if literal > 0 else b'-')
            pieces.append(format(abs(literal), 'x').encode('ascii'))
            pieces.append(b';')
        pieces.append(b']')
    return b''.join(pieces)


def source_digest(formula):
    return sha256(source_encoding(formula)).hexdigest()
