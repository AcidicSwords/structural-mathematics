# Spectral Certificates — exact rates, arithmetic charts, observable witnesses

This package is a standalone mathematical continuation of Relational Reconstruction RR.05/RR.09. It develops finite exact rate certificates for arbitrary noncommuting compositions of explicit rational matrices over prime-adic completions. It does not claim publication novelty for known spectral finiteness results.

Start with [theory](math/THEORY.md). The main additions are:

- SC.01–03: finite horizon, exact critical rate, two-value recovery of an active supporting inequality, actual spectral-word acquisition through finite-field residue factors, and independent acceptance of a supplied invariant lattice and word.
- SC.04–06: trace-only and exterior routes, one count-graded integer chart across all primes, and a sharp common denominator envelope without factoring.
- SC.07–08: sharp scalar transient bounds in minimal observable dimension, and actual repeated-word witnesses with bounded repetition windows.
- SC.09: exact rate transfer through source edits and local constancy of the complete rate region below a fixed coordinatewise ceiling.
- SC.10: mathematical limitations and next research direction.

## Reproduce exact evidence

```sh
sha256sum -c MANIFEST.sha256
python -m pip install -r requirements.txt
python tests/verify.py
python tests/benchmark.py
python tests/export_certificates.py
```

The first command verifies the release before regenerating evidence. Fresh tests/benchmarks overwrite evidence JSON; timings naturally differ. All acceptance arithmetic is exact. SymPy integer/rational arithmetic, HNF, characteristic polynomials, primality and linear algebra are trusted libraries. The benchmark comparison is against explicit short-word spectral enumeration, not the best known implementation. The copied inherited RR module supplies the finite-lattice membership acquisition. The independent critical certificate checker does not rely on it for replay (except the producer's own source tags, revalidated). Small-characteristic composition-factor search is resource-capped and can refuse; polynomial-time decomposition backend remains to be integrated. No Vulkan or real-magnitude guarantee, arbitrary circuit PIT solution, or general Skolem result is claimed.

## Lean

The `formal/` directory is a pinned Lean 4 + Mathlib project containing candidate local proofs and a detailed task map. **Lean is unavailable here; no compiled or kernel-checked claims.** Read `formal/README.md` before running Codex. The mathematical proofs are complete written derivations under stated premises, subject to independent review. The general proof-assistant development remains work, not a hidden set of admitted axioms.
