# Relational reconstruction — finite laws for infinite interaction spaces

Read [math/THEORY.md](math/THEORY.md) in order. The principal result is RR.05: a finite lattice criterion for the exact worst-product valuation slope of a finite rational matrix family, with rational denominator <=dimension and a uniform finite-order bound. RR.06 turns the exact minimum-valuation sequence into an eventually affine-periodic profile over finite residue fields. RR.01–04 connect this to all contextual mixed reorderings and exact all-modulus reconstruction; RR.07 computes full permutation averages and fixed moments for a nilpotent-deviation class. RR.08 specifies limits and complexity barriers. RR.09 extends the finite test to a joint convex rate polyhedron, with a sharp finite intercept attained at a short word.

This is independent research continuation of the previous IG and singular-structure work. It does not modify historical source or claim publication novelty, GPU gains, a general PIT solution or a result about arbitrary nonlinear processes. The existing literature includes non-Archimedean joint spectral radius, PID automata, symmetrization and ideal theory. The main proofs here are self-contained written derivations; formal kernel checking remains outstanding.

## Reproduce

Python 3.10+ and SymPy 1.14.0 (`python -m pip install -r requirements.txt`).

```sh
sha256sum -c MANIFEST.sha256
python tests/verify.py
python tests/benchmark.py
```

`src/reconstruct.py` contains exact reference implementations. `Chart` binds explicit integer source matrices and word relations; `Family` handles ordinary integer matrix products; `rational_rate` clears denominators. `weighted_rates` decides joint rational rate admission and returns the sharp constant and a short attaining word. `rate` is an internal helper on already constructed exact layers, not an admission route for arbitrary purported layer certificates. `period` computes and retains full finite residue state repetition and refuses at caps; `period_value` consumes a trusted returned certificate, not arbitrary user-supplied JSON. `average`/`moment` admit scalar-diagonal upper triangular rational matrices only. All negative/zero cases use explicit status conventions documented in the theory. No general independent proof-certificate kernel is implemented yet.

`evidence/results.json` is the rebuilt release's executed verification; `benchmark.json` contains three-run medians and negative results. An earlier larger exploratory working tree was lost when the execution environment reset; this release was reconstructed and reverified, and only retained release evidence is counted. Benchmarks are matched exact CPU comparisons for the scoped fixtures, not optimized native solver comparisons. `formal/README.md` specifies theorem-level Lean obligations. Lean was not available and no compiled proof is asserted.
