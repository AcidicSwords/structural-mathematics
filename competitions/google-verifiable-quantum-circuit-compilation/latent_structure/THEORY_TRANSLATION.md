# Compiling what the continuation can distinguish

## 1. The operative mathematical object

The useful object is a computation together with its reachable inputs and its consumer. Let `R` be the actual reachable input set, `n : R → S` an intermediate address or statistic, `f : S → V` an intermediate function, and `A_x : V → W` a linear receiver depending on the original input. Define

\[
\mathcal N=\{\delta:S\to V:\ \forall x\in R,\ A_x\delta(n(x))=0\}.
\]

For modules over a ring, this is a submodule of the function space. The receiver cannot distinguish `f` from any member of `f + N`. Thus a concrete compilation objective is

\[
\min_{g\in f+\mathcal N}\operatorname{Cost}(\text{complete implementation of }g).
\]

“Complete” includes computing the representation, reading it, retaining necessary state, measurement-phase repair and cleaning private workspace. Choosing a smaller abstract representative is useful only when it reduces that complete cost.

If more than one future observation is permitted, intersect their kernels. A rewrite that preserves one output probe may fail another. A rewrite that preserves a classical truth table may fail coherent phase. A rewrite that preserves the final phase but leaves dirty ancillas may fail the quantum contract. For the record-preserving rewrites checked here, the actual suffix and every raw measurement outcome are included in the protected semantics. More general channel-equivalent transformations can change the record space and require an appropriate channel-level proof instead.

For arbitrary nonlinear consumers the equivalence relation `g ~ f` is still meaningful, but need not be a linear kernel. One may introduce a feature space to make the consumer linear, while charging the cost and dimension of that feature space. No theorem makes this lift automatically small.

This formulation directly expresses the useful part of “the receptor defines the thing”: the receiver selects which distinctions matter to an implementation. It is an equality with explicit quantifiers, and therefore supports both accepted rewrites and counterexamples.

## 2. The actual DQI construction

The public DQI component implements

\[
|x,L\rangle\longmapsto(-1)^{L\cdot\operatorname{inv0}(x)}|x,L\rangle,
\qquad \operatorname{inv0}(0)=0,
\]

with clean private state and restored inputs. The dot is the binary parity in the source's external field basis. The classical interface additionally accepts an optional classical coefficient for `[x=0]`.

In the actual tower `GF(4096) = GF(64)[t]/(t²+t+K)`, write `x=a+bt`, `K=63` in the polynomial basis, and

\[
D=N(x)=a^2+ab+Kb^2,\qquad \bar x=(a+b)+bt.
\]

Then `inv0(x) = bar(x) inv0(D)`. Because this is a field extension, `N(x)=0` if and only if `x=0`.

The public 18-AND scalar DAG already contains a relation between its first final AND `g0`, an affine function `ell` of the retained prefix, and its zero output:

\[
[D=0]=g_0\oplus\ell.
\]

The exact source masks are `ell=1555` and `g0=1<<16`. Replacing `g0` with `ell` changes the six output bits by the element `c=53` only at zero:

\[
\widetilde{\operatorname{inv}}(D)=\operatorname{inv0}(D)+c[D=0].
\]

Here `c` is a field element encoded by the six-bit word 53, not multiplication by the ordinary integer 53 in a characteristic-two field. The equality is checked on all 64 scalar inputs. Its error after the actual receiver is

\[
\bar x\,c[N(x)=0]=0.
\]

The zero branch did not become impossible. Instead, its internal error became unobservable to this multiplication receiver. Every external inverse value is still correct, including at zero. Since the parity exponent is correct for every `L`, the quantum phase is correct as well. The scalar multiplication/parity stage is the linear receiver used by the general lemma; the exponential phase map itself is not being called linear in the reciprocal.

There is a second consequence. HMR on a wire carrying `h(x)` introduces the record-dependent phase exponent `r h(x)`. When `h` changes, cleanup must change too. We substitute the modified output expressions in the cleanup generator, retaining the prefix until all debts are repaid. This is essential to the proof and is checked for every raw record. Merely deleting the old AND and keeping old cleanup would not satisfy the contract.

The actual component count is

\[
15\text{ norm ANDs}+6\text{ raw-prefix ANDs}+3\text{ inverse3 ANDs}
+8\text{ final ANDs}=32.
\]

Quantum `L` adds two 15-CCZ product readouts, giving 62. The previous same-interface source used a 19-AND scalar stage, giving 34/64. Adapting its already published 18-AND successor gives 33/63; the receiver-aware exceptional-value change gives the final 32/62. The public source already has a held-zero-flag 17T variant in a different interface. This work does not claim to have discovered its scalar DAG or the zero relation.

The full source-available decoder contains only 38 calls to the replaced older classical interface, so the whole static reduction is 76 gates. Its dominant already optimized kernels were not changed. A source-specific adaptation can be real yet small at whole-program scale; this census prevents multiplying a component percentage by the wrong baseline.

## 3. Possibility, constraint and probability

The exact inverse relation is an order-reversing relation between possible states and their vanishing constraints. For a state set `S`, define

\[
I(S)=\{f:f(s)=0\text{ for every }s\in S\}.
\]

Then

\[
S_1\subseteq S_2\ \Longrightarrow\ I(S_2)\subseteq I(S_1).
\]

More constraints can leave fewer possible states; fewer possible states permit more identities. With `Z(J)` the common zero set of constraints `J`, the relation is

\[
S\subseteq Z(J)\quad\Longleftrightarrow\quad J\subseteq I(S).
\]

This Galois relation makes impossibility a positive algebraic object. On a finite Boolean domain the function algebra is

\[
\mathbb F_2[z_1,\ldots,z_m]/(z_i^2-z_i),
\]

and restricting to the actual reachable states adds their vanishing ideal. Compiler candidates can be compared in that quotient. If the input includes fresh measurement outcomes, they are separate causal variables, even when the physical classical bit index is reused.

The DQI identity is a receiver annihilator rather than a discarded impossible branch: the zero fiber is possible, but its error lies in the receiver's kernel. Both mechanisms enlarge legal identities, through different premises.

Probability requires additional weights. For nonnegative weights with positive total on `S`,

\[
\Pr(x\mid S)=\frac{w_x}{\sum_{y\in S}w_y}.
\]

Only the uniform finite case gives the reciprocal `1/|S|` for each allowed state. The probability of a set is monotone with inclusion, and arbitrary state probabilities do not follow from the count of possibilities. In quantum computing, amplitudes, relative phases and the measurement map determine probabilities. Counting possible basis strings cannot replace amplitude semantics. For exact compilation, a low-probability error is still an error; a proved impossible state or a proved annihilated discrepancy gives an exact freedom.

The repository's positive-circuit entropy identity accounts for weighted multiplicity in its strictly positive domain. It does not extend unchanged to signed phase cancellation or XOR. That distinction is preserved throughout these experiments.

## 4. Where optimality really becomes a short proof

For the actual chemistry coefficient blocks, let `A=[W; H2_I]`, with 128 rows and 46 columns in each of nine groups. The relevant two-body normalization is

\[
\Lambda_2(A)=\frac14\sum_c\left(\sum_i|a_{ic}|\right)^2.
\]

Expanding the square and applying the triangle inequality gives

\[
\Lambda_2(A)
=\frac14\sum_{i,j,c}|a_{ic}a_{jc}|
\ge\frac14\sum_{i,j}\left|\sum_c a_{ic}a_{jc}\right|
=\frac14\|AA^\top\|_{1,\mathrm{entrywise}}.
\]

The right side depends only on the covariance `G=AAᵀ`. It bounds every real finite factorization `BBᵀ=G`, even with a different number of columns. This is a global certificate for that domain, not a statement about being stuck in a local rotation search.

For each row pair `i<j`, let `P_ij` be the sum of positive column products and `N_ij` the absolute sum of negative products. The exact difference is

\[
\Lambda_2(A)-\tfrac14\|G\|_{1,\mathrm{entrywise}}
=\sum_{i<j}\min(P_{ij},N_{ij}).
\]

Thus the remaining removable normalization is precisely cancellation mass. If every row pair has no sign cancellation, the factorization attains the lower bound and is globally optimal for its covariance. It need not have all positive entries: different row pairs may have different signs.

On the actual serialized binary64 source, interpreted as exact dyadic rationals, the total is `270.0451642107316`, the bound is `270.0258831378868`, and the exact rational gap is approximately `0.019281072844811856`. Any covariance-preserving change can reduce this two-body quantity by at most `0.007139943757617424%`. Group index 2 has exactly zero gap and is globally optimal in this domain. The other eight groups have positive gaps; their optimality is not established.

This resolves a representation question decisively: a large gain cannot be hiding in covariance-preserving refactorization of these coefficients. It could still arise from changed covariance within the host error allowance, changed words or angles, or a lower-cost implementation of a valid factorization. The theorem does not bound those different domains or the complete score.

## 5. How the repository's mathematics transfers

The current [contract index](../../../docs/CONTRACTS.md) and [formalization ledger](../../../docs/formalization_ledger.json) are authoritative for status. Historical prose can lag current Lean results. The per-agent reading maps retain source hashes and full-versus-selected reading scopes.

| Repo family | Useful mathematical structure | Actual transfer here | Premise that cannot be skipped |
|---|---|---|---|
| CO / contextual observation | Continuation-stable observational equivalence and attained behavior quotients | Preserve the exact receiver including phase, records and cleanup | One chosen classical probe does not establish all future observations |
| RR / SC / Hankel realization | Reachable module, detector span, finite word horizons and minimal linear realizations | Motivate computing only the attained observable coordinates | The module must be invariant, generated and appropriately free; wire count is not function-space rank |
| FI / OC | Operator modules, shared probes, attainable images and compression with explicit witnesses | Keep one shared operator witness for simultaneous observations | A fixed nonlinear inverse is not a freely selectable linear operator; minimum alphabet size is not gate cost |
| RS / OR / precision quotients | Exact uncertainty images, tagged lattices, Smith coordinates and precision-aware sufficient state | Bind uncertainty and image constraints to the actual source and receiver | Encoding, decoding and reversible cleanup remain priced; ambient rank is not the attained quotient |
| IG / positive circuits | Occurrence flow, multiplicity, entropy, exact rate certificates | Distinguish support, coefficient mass and probability assumptions | Strict positivity and quantifier order matter; signed cancellation needs separate justification |
| RC / research calculus | Typed translation obligations, acquired witnesses and independently checked consequences | Separate discovery from accepted source-bound evidence | A plausible analogy or a search failure is not the required bridge certificate |

The current core catalog contains 95 indexed records and 906 reviewed named Lean theorems. The retained core proof evidence and source-protection gates were checked; this application does not relabel all 95 records as principal-statement formalizations. The new isolated Lean file proves nine elementary application lemmas and replays 13 declarations. It does not modify the core theory or its historical claims.

## 6. What the actual barriers imply for the next search

The chemistry audit follows all 1,219 addresses in both old/new contexts for all 15 loaders. Every one of the 3,304 paid products introduces a function outside the affine span of every earlier function in that source. The 15 initial caches attain their rank lower bounds: 1,226 ANDs are necessary to reproduce those same complete cache interfaces. However, the externally required output ranks give only a total lower bound of 455. The gap is not an achievable saving; it shows that the internal cache contract is much more restrictive than the external one. Co-designing new features and their consumers is the meaningful remaining direction.

The inverse-square-root audit supplies exact dual parity witnesses against all 1,716 active paid instructions in specified one-gate affine or diagonal-free languages, even allowing arbitrary Boolean functions of causal measurement records as coefficients. These are genuine source counterexamples. They do not prohibit shared multi-gate synthesis, new nonlinear features, another reversible encoding, fresh ancillas, or a different approximate phase implementation satisfying the actual host accuracy condition.

The DQI readout was also extracted as a 102-monomial cubic phase tensor in 30 variables, with a 30-CCZ decomposition. A bounded run of the public Polytof search retained 30. This is a search result, not a lower bound. The successful 32/62 change uses a reachable-state relation outside that fixed tensor, which explains why changing the semantic domain can matter more than optimizing one unchanged polynomial.

A next optimizer should therefore search intermediate functions modulo the entire observed kernel, synthesize the resulting cleanup alongside them, and accept only complete lower-cost programs. For the scalar DQI subproblem, the finite family of all 64 possible values at zero is a concrete enlarged search domain; the current public DAG yields one useful completion. For chemistry, the equivalent operation is to change the cache functions together with the quadratic readout rather than preserve every old cached feature. For inverse square root, it is to co-design the nonlinear feature map and its phase coefficients under the real accuracy contract. None of those broader optimizations is claimed solved by the present package.

## Sources and novelty boundary

The general method of contextual or partial equivalence is established prior work. See Chen, Jiang and Hsieh, [Partial Equivalence Checking of Quantum Circuits](https://arxiv.org/abs/2208.07564), and Wang, Tan and Cong, [Quantum State Preparation Circuit Optimization Exploiting Don't Cares](https://arxiv.org/abs/2409.01418). The covariance inequality is an elementary triangle-inequality consequence. The [Google benchmark paper](https://arxiv.org/html/2610.23832v2) and [official Kickmix instructions](https://github.com/quantumlib/Qualtran/blob/main/docs/kickmix/kickmix_instructions.md) provide the application semantics. The public scalar DAG and arithmetic are attributed in [dqi/NOTICE](dqi/NOTICE).

The contribution claimed here is a concrete source-bound phase-component adaptation, its exact serialized-program checks, a reproduced whole-source integration, and exact source-specific limits that redirect the next search. No claim of a new general theorem, globally optimal compiler, current leaderboard record or official acceptance is made.
