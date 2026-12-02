# Public participant source

`public_taylor.py` is an unmodified copy of:

https://github.com/somfieao/kickmix-compiler/blob/b6999aa3e76a9a19fba35468d61236c65f1aa5cd/results/vqcc_invsqrt/b0_a1/program.py

Repository commit: `b6999aa3e76a9a19fba35468d61236c65f1aa5cd`.
The repository distributes this code under Apache License 2.0; its complete
LICENSE is retained beside this notice. Retrieved 2026-12-02.

The coefficient-table algorithm, normalization, and circuit construction are
the participant's baseline, not this project's invention. Our first candidate
uses the same implementation with FP=28 instead of FP=29; the wrapper records
that change explicitly without editing the upstream file.

This project does not redistribute competition data, the official verifier,
or the official reference circuits. Their absence is a separate verification
blocker, not permission to replace them with an independent checker.
