"""Select a fixed syndrome translation from a prefix of consecutive moments."""

from itertools import combinations, product
import numpy as np
from syndrome_prefix import Field, moments


def at_least(field, prefix, threshold):
    """Return whether the shortest prefix recurrence has order at least threshold."""
    exp, log = field.exp, field.log
    q = field.order - 1

    def mul(a, b):
        return int(exp[int(log[a]) + int(log[b])]) if a and b else 0

    # Berlekamp-Massey with C(0)=B(0)=1. Prefix complexity is nondecreasing.
    size = len(prefix) + 1
    c = [1] + [0] * size
    saved = c.copy()
    length, age, previous = 0, 1, 1
    for j, value in enumerate(prefix):
        discrepancy = int(value)
        for i in range(1, length + 1):
            discrepancy ^= mul(c[i], int(prefix[j - i]))
        if not discrepancy:
            age += 1
            continue
        scale = int(exp[(int(log[discrepancy]) - int(log[previous])) % q])
        old = c.copy()
        for i in range(j + 2 - age):
            c[i + age] ^= mul(scale, saved[i])
        if 2 * length <= j:
            length = j + 1 - length
            if length >= threshold:
                return True
            saved, previous, age = old, discrepancy, 1
        else:
            age += 1
    return False


def chart(field, syndrome, offset, t, a):
    width = t + a - 1
    if len(syndrome) < width or len(offset) < width or not 1 <= a <= (t + 1) // 2:
        raise ValueError("Expected at least t+a-1 moments and t >= 2a-1")
    prefix = np.array(syndrome[:width], dtype=np.uint16)
    if at_least(field, prefix, a):
        return 0
    return 1 if at_least(field, prefix ^ offset[:width], a) else 2


def first_shell(field, syndrome, increments, t, a):
    """Return the first public prefix that transports the input to weight a or more."""
    width = t + a - 1
    if not 1 <= a <= t or len(increments) < 2 * a - 1 or len(syndrome) < width:
        raise ValueError(
            "Expected a legal shell, sufficient shifts and sufficient moments"
        )
    s = np.array(syndrome[:width], dtype=np.uint16)
    for j in range(2 * a):
        if at_least(field, s, a):
            return j
        if j < 2 * a - 1:
            s ^= increments[j][:width]
    raise ValueError(
        "Input or public shifts violate the weight or distinct-site promise"
    )


def boundary_example(field, t, a):
    sites = [int(z) for z in field.exp[: t + a - 1]]
    low, high = {}, {}
    for j, x in enumerate(sites):
        denominator = x
        for y in sites:
            if x != y:
                denominator = int(field.multiply(denominator, x ^ y))
        amplitude = int(field.exp[-int(field.log[denominator]) % (field.order - 1)])
        (low if j < a - 1 else high)[x] = amplitude
    low_words, high_words = (moments(field, e, len(sites)) for e in (low, high))
    assert low_words[:-1] == high_words[:-1] and low_words[-1] ^ high_words[-1] == 1
    assert not at_least(field, low_words, a) and at_least(field, high_words, a)
    return dict(
        low=len(low),
        high=len(high),
        equal_prefix=len(low_words) - 1,
        last_words=[low_words[-1], high_words[-1]],
    )


def small_check():
    field = Field(3, 0xB)
    t, a = 3, 2
    offsets = [{1: 1, 2: 1}, {3: 1, 4: 1}]
    delta = np.array(moments(field, offsets[0], 2 * t), dtype=np.uint16)
    counts = [0, 0, 0]
    for w in range(t + 1):
        for sites in combinations(range(1, 8), w):
            for values in product(range(1, 8), repeat=w):
                e = dict(zip(sites, values, strict=True))
                s = moments(field, e, 2 * t)
                k = chart(field, s, delta, t, a)
                assert (k == 0) == (w >= a)
                selected = e.copy()
                for x, val in offsets[k - 1].items() if k else ():
                    selected[x] = selected.get(x, 0) ^ val
                assert a <= sum(v != 0 for v in selected.values()) <= t
                counts[k] += 1
    return dict(
        choices=counts, errors=sum(counts), collision=boundary_example(field, t, a)
    )
