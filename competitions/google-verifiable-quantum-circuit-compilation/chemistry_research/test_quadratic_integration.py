"""A source-shaped frame with a profitable simultaneous update."""
from itertools import product
from total_xor_frame import CACHE, PAIRS, compile_frame
from test_quadratic_broadcast import run


def main():
    prefix = [f"CX q{w-1} q{w}" for w in CACHE]
    twists = [f"CX q{w} q6" for w in CACHE]
    raw = ("\n".join(prefix + twists + ["CCX q6 q7 q50"]
                     + twists[::-1] + prefix[::-1]) + "\n").encode()
    old = compile_frame(raw).splitlines()
    new = compile_frame(raw, joint_quadratic=True).splitlines()
    assert sum(g.startswith("CCX") for g in old) == 11
    assert sum(g.startswith("CCX") for g in new) == 3
    # All four address bits, independent dirty cache values, two controls,
    # and the dirty output. The prefix and suffix must restore the words.
    for x in range(16):
        gamma = sum((x >> a & 1) * (x >> b & 1) for a, b in PAIRS) & 1
        for vals in product(range(2), repeat=8):
            state = x | sum(v << w for v, w in zip(vals, (*CACHE, 6, 7, 50)))
            expected = state ^ ((((state >> 6 & 1) ^ gamma) *
                                 (state >> 7 & 1)) << 50)
            assert run(old, state) == run(new, state) == expected
    print("PASS: actual frame compiler 11 -> 3 CCX; 4096 independent dirty states")


if __name__ == "__main__":
    main()
