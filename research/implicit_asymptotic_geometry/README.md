# Implicit asymptotic geometry

Research companion — exact rate and finite-scale constant certificates for positive arithmetic DAGs, with signed cancellation extensions and complexity boundaries.

## Start here

The main mathematical document is [math/01_theory.md](math/01_theory.md). Ten numbered statements IG.01–10 establish their precise assumptions, proofs, consequences, counterexamples and computational limits. [Notation](math/00_notation.md) maps mathematical objects to implementation fields. [Registry](math/registry.json) binds theorem IDs to exact proof lines and typed dependencies. [Dependency graph](math/dependency.dot) provides machine-readable graph edges. [References](math/references.md) identifies established ingredients and context; a priority/novelty audit remains open.

The central construction is a compact feasible flow space F(Q) for a positive arithmetic circuit. Its projection v(f) is exactly the Newton polytope. The same space has a concave entropy functional K(f) that preserves the finite magnitude discarded by tropicalization.

For a monomial numerator and positive denominator, the sharp rate and sharp constant on the positive unit box are

$$\Delta(\alpha,Q)=\max_{f\in\mathcal F(Q),\,v(f)\leq\alpha}\sum_i(\alpha_i-v_i(f)),$$

$$-\log_2 C_\delta=\max_{f\in\mathcal F(Q),\,v(f)\leq\alpha,\,\sum_i(\alpha_i-v_i(f))\geq\delta} K(f).$$

Here rho(x)=max_i x_i, and C_delta is the least constant in x^alpha/Q(x)<=C_delta rho(x)^delta. The maximum for Delta is a compact LP; the constant theorem is a compact concave maximization. A feasible flow and dual direction give an exact rate certificate; a feasible entropy flow and an actual log-coordinate point give a verified interval for the optimal constant. Neither general optimizer discovery nor arbitrary circuit comparison is silently assumed.

## Repository layout

```
math/                  canonical proof text, notation, theorem registry, references
src/geometry.py        positive DAG, flow, tropical evaluation, exact rate checker
src/discover.py        numerical LP proposals, exact acceptance/refusal
src/entropy.py         outward rational log/exp intervals and constant certificates
src/cancellation.py    signed residual, rational lift, signed support and PIT tools
src/replay.py          source/query-bound certificate replay (standard library only)
src/verify_smt.py      independent SMT-LIB generation and Z3 C API access
formal/                executed SMT-LIB checks and proof-assistant roadmap
tests/verify.py        independent expansion, explicit-support LP, exact and SMT tests
evidence/              recorded results and replayable exact certificates
ROADMAP.md             next research and formalization obligations
MANIFEST.sha256        release file integrity
```

## Reproduce

Tested Linux, Python 3.13, NumPy 2.3.5, SciPy 1.17.0, mpmath 1.3.0, system Z3 4.13.3 (libz3.so.4). The exact replay uses only Python's standard library. The full suite requires the numerical dependencies and a compatible Z3 shared library (e.g. distribution libz3 package; alternatively replay SMT2 files using a Z3 executable). No network or original project archive is needed for these checks.

```sh
sha256sum -c MANIFEST.sha256
python src/replay.py
python -m pip install -r requirements.txt
python formal/replay_smt.py
python tests/verify.py
```

The last command regenerates evidence and SMT scripts, including host-specific timing, so the release manifest is no longer expected to match regenerated evidence. The full suite uses fixed pseudorandom seeds, exact rational checking, independent expanded-polynomial comparisons on small circuits, explicit-support numerical LP comparisons, high-precision numerical comparisons for interval routines and universal SMT counterexample queries. Numerical LP candidates are never authoritative; exact `geometry.check` may reject or `discover` may return None. The Python reference is trusted code, not a formally verified compiler or sandbox. This package does not implement a general exact LP solver or automatic optimal entropy-flow acquisition.

## Status

- The ten mathematical statements are written proofs; independent expert review and comprehensive Lean/Mathlib formalization remain pending.
- 8 universally quantified local algebraic lemmas and 17 fixed-source universal support/rate inequalities were checked by Z3 through unsatisfiability of their counterexample formulas. These are machine-checked symbolic obligations, not proof-assistant verification of the whole document. The exact solver certificates are also replayable without numerical optimization.
- A degree 2^100 circuit with 103 nodes certifies a sharp uniform rate of one and a best constant with log2 equal to -2^100; no expanded giant rational is constructed.
- A 256-factor fixture has 2^256 monomials and 1023 circuit nodes, with an exact rate and constant check. Measured timings are acquisition/recheck on that fixture, not comparisons against best specialized algorithms or a universal speedup.
- IG.10 gives an exact quantified flow-and-entropy coupling characterization for arbitrary positive circuit pairs; the general coupling acquisition is not implemented. Global BOUND/VANISH for two arbitrary positive implicit circuits are coNP-complete under the specified input model. General signed valuation has a deterministic polynomial-time reduction from PIT, not a proved NP-hardness or exponential lower bound.
- The preceding positive-singular-limit package was not mounted in this runtime. This is a standalone continuation based on the prior stated mathematics, not an inspected or modified copy of that earlier code. It neither changes CRC–RGM nor promotes a native renderer/device result.

See [formal status](formal/README.md) before using the words machine checked or formally verified for any claim.
