# Common notation and source contracts (2026-11-30)

This is a research integration release, not an asserted new axiomatization of mathematics. The existing source documents remain immutable. The new RS/OR contracts use the following common notation, explicitly compatible with RR/SC. IG and the positive-limit work use different carriers and their own hypotheses.

| Symbol | Meaning / executable carrier |
|---|---|
| `d,s,h` | positive state dimension, nonempty nominal alphabet size, number of nonzero rank-one ports (possibly zero) |
| `T_a`, `T_w` | explicit rational square matrices; chronological row-action product in written word order; empty product I |
| `n(w)`, `|w|` | parent letter count vector and length; for augmented words each error inherits its parent letter |
| `p,v` | prime, valuation v_p normalized by v(p)=1; v(0)=+∞; matrix valuation = minimum entry valuation; Python `None` for infinite valuation only in the named field |
| `q` | rational target rate vector, negative permitted; statements over real q use explicit density or convex geometry bridges |
| `A_a` | formal normalized action p^(-q_a)T_a in a finite ramified extension with π^D=p; no real fractional powers are computed |
| `O` | valuation ring in that extension (a DVR); not an orthogonal matrix |
| `C(q)` | least uniform nonnegative matrix intercept; empty word forces ≥0; +∞ if unbounded |
| `P_p`, `f_p` | SC admissible rate region and common-shift critical excess; nilpotent convention f=-∞ |
| `b_j,c_j` | nonzero rational column and row of error port j, not the same as the global detector unless specified |
| `M_j, a(j), ell_j` | integer error strength order, parent action label, normalized error scale M_j-q_a(j) |
| `m_jk` | exact minimum of v(c_j A_w b_k) over every nominal word, empty included |
| `W_jk` | ell_j+m_jk; absent edge if +∞ |
| `P_j,S_j` | minimum prefix-column and suffix-row valuation; finite for nonzero ports |
| `H` | upper bound on common denominator of an affine slope; for SC H=d² |
| `B` | bound on |b| for affine intercept b (unrelated to a lattice basis B in historical texts) |
| `x,t,y` | homogenized direction, nonnegative projective scale, epigraph height; t is not a small physical parameter |

Matrix normalization is algebraic, not a claim about real magnitudes. All rational inputs in the reference are explicit, with prime validation p<2^64. Bit-size and arithmetic costs are distinct. The source-bound certificate verifier checks actual word tags, rational coordinates and valuations. A refusal is not an impossibility unless there is an exact breaker. `BASE_REJECTED` in the graph route delegates to SC/RR; it is not an independently replayable graph certificate. `UNRESOLVED` in OR denotes a cap or missing certificate, not a closed geometry. `CLOSED` in discovery is mathematical closure conditional on the oracle; `replay_geometry` supplies the independent source-bound proof data. No physical or GPU semantics are inferred from these results.

## FI interface notation

`r` = dimension of common error image, `B` = full-column-rank d×r basis, `C_j` = r×d factor, `N` = bounded nominal word O-algebra, `D` = span of scaled C_j, `P=N B`, `H=D N B`, `Q=D N`; products denote O-spans of compatible products. `U_k` is the full operator module of exactly k **marked** errors (not exactly k actual edits). `δ_k` = minimum entry valuation over its actual word generators, `β_n` = analogous return-product minimum, `μ` = gain per marked error (not per total letter), `X,Y` = row/column endpoint lattices, `Ref_k` = operator module closure preserving every shared k-row probe. `L` in FI.06 = trace detector (not invariant lattice), `W_j(L)` = reduced full-operator test module. Positive scalar valuation tags use the same ramified extension as SC/RS. See `INTERFACES.md` for scope and zero conventions.
