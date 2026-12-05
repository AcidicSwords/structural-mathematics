# Graded matrix waves: exact modular consequences of an exponential Boolean state

**Research continuation · 2026-12-04.** Extends the contextual and modular observation manuscripts; based on the current `research/conditional-boundary` branch of `AcidicSwords/structural-mathematics` (SHA `7b2e975fa25d0860136c276e49f33ca8b0d6d398`). This is a proved-on-paper / independently executed synthesis. The NEW statements below are **not** Lean-kernel checked. The Boolean-zeta/Walsh factorization and Smith factors are known, not original. The proposed research contribution is an explicit *conditional, operator-closed, precision-graded observer compiler* integrating these ingredients with source-bound contextual quotients, noncommuting signed-wave dynamics, and 2-adic interaction budgets.

## A. Types, observers, and exact factorization

Fix `k≥0`, `b≥1`, `G={0,1}^k`, `n=2^k`, `R=Z/(2^b)`. A state is an arbitrary vector `v∈R^G`; it may have all `n` entries independent. The **protected receiver** is the complete family of Walsh character evaluations

`beta(v)(a)=sum_{x in G} (-1)^(a·x) v(x) in R`, for every `a in G`.

The protected receiver is *not* point evaluation, full physical-state reconstruction, higher-degree functionals, or arbitrary postcomposition by matrices outside the certified grammar.

Identify bitvectors with subsets of `[k]`. Define the Boolean zeta incidence matrix

`Z[A,S]=1 if S⊆A; 0 otherwise`.

It is upper/lower triangular (according to the consistent inclusion ordering) with all diagonal entries 1 and an integral inverse given by Möbius inversion:

`Z^{-1}[A,S]=(-1)^(|A|-|S|)` if `S⊆A`, else 0.

Put `D[S,S]=(-2)^|S|`. The ordinary integer Walsh matrix `W[A,x]=(-1)^|A∩x|` has the **exact integral factorization**

`W = Z D Z^T`.

**Proof.** The `(A,x)` entry of the right side is

`sum_{S⊆A∩x}(-2)^|S| = (1-2)^|A∩x| = (-1)^|A∩x|`.

Let `m=Z^T v`. Then `m[S]=sum_{x:S⊆x}v[x]` is the **presence moment** at S, and

`beta(v)(A) = sum_{S⊆A} (-2)^|S| m[S]`.

A set S is a conjunction of *present* bits. Its complement information is contained in the integral Möbius inverse, not silently dropped.

## B. Graded quotient and *sharp* information content

Modulo `2^b`, every term with `|S|≥b` vanishes. Define the code

`C_{k,b}(v) = (m[S] mod 2^(b-|S|))_{S⊆[k], |S|<b}`.

**Theorem B1 (exact factorization).** `beta(v)` is a function of `C_{k,b}(v)`, with decoder

`beta(v)(A) = sum_{S⊆A, |S|<b}(-2)^|S| C_{k,b}(v)[S] mod 2^b`.

**Theorem B2 (full kernel).** `beta(v)=beta(w)` iff for every `|S|<b` the presence moment difference is divisible by `2^(b-|S|)`. There is no restriction on higher-order moments. 

**Proof.** Apply the integral inverse of Z to `W(v-w) = Z D Z^T(v-w) = 0 mod 2^b`. This is equivalent to `D (m(v)-m(w))=0 mod 2^b`, coordinate by coordinate. For grade j<b, this is equivalent to `m[S](v-w)=0 mod 2^(b-j)`. For j≥b it holds automatically.

**Theorem B3 (sharp minimum).** Because `Z^T` is unimodular, all `n` full-precision moments can vary independently when the promised input is all of `R^n`. The attained Walsh profile set has exactly

`2^B(k,b)` possibilities,

`B(k,b)=sum_{j=0}^{min(k,b-1)}(b-j)*binom(k,j)`.

Thus every fixed-width binary encoding retaining *all* Walsh profiles needs at least `B(k,b)` bits, and the graded code attains the bound. This is the precise sense in which the removed degrees contain no further **consequential** information for the specified receiver. It does not establish a minimum number of machine words or minimum runtime for acquiring the code.

For `k=20,b=4`, there are `2^20=1,048,576` physical coordinates (4,194,304 bits). Only `1+20+190+1140=1,351` moments survive, carrying `4+3·20+2·190+1140=1,584` bits. The information compression is approximately 2,648:1. Producing a million separately printed Walsh answers still takes a million output operations.

**Explicit counterexample.** For `k=2,b=2`, the nonzero physical difference `v=(1,-1,-1,1) mod 4` (coordinates `00,01,10,11`) has all four Walsh observations equal to zero modulo four. Its only nonzero full subset moment is the size-two moment; its Fourier contribution contains `(-2)^2=4`. A point receiver sees `v(00)=1`, so the code is *not* sufficient for that receiver.

## C. Exact noncommuting operator closure

On `R^G` define phase and translation operations

`(P_a v)(x)=(-1)^(a·x) v(x)`, `(X_h v)(x)=v(x xor h)`.

Then `P_a X_h = (-1)^(a·h) X_h P_a`, with no assumption of commutativity among different generated products. A matrix wave stage is a finite `R`-linear combination of ordered monomials `P_a X_h`.

Let `S\h=S\setminus supp(h)`, `F=S∩supp(h)`, and `a\S=supp(a)\setminus S`. The following are exact **integer** identities:

**Shift:**

`m_S(X_h v) = sum_{U⊆F}(-1)^|U| m_{(S\h)∪U}(v)`.

**Phase:**

`m_S(P_a v) = (-1)^|S∩a| sum_{U⊆(a\S)}(-2)^|U| m_{S∪U}(v)`.

**Proof.** For translation, substitute `y=x xor h`; the indicator for bit i being present becomes `y_i` for unflipped bits and `1-y_i` for flipped bits. Expand the product. For phase, use `x_i(1-2x_i)=-x_i` when `i∈S∩a`, and expand the remaining factors `1-2x_i`.

**Theorem C1 (operational sufficiency).** These updates are well-defined using only graded moments `C_{k,b}`:

- Shift takes an input moment indexed by T with `|T|≤|S|`; the input code has at least as much precision as the required output modulus `2^(b-|S|)`.
- Phase has a term with `|T|=|S|+|U|` and an explicit coefficient `2^|U|`. Its available precision `b-|T|`, added to the coefficient valuation `|U|`, equals the output precision `b-|S|`. Terms with `|U|≥b-|S|` vanish.

Therefore each generator, each linear combination of generators, and every finite chronological composition descends to a well-defined endomorphism of the graded code. In the notation of the existing contextual-observation source, `C(A v)=Â(C(v))` for every admitted stage A. This is a stronger contract than merely decoding the terminal output: **all future Walsh character queries remain protected**.

This is exact over `R=Z/2^b`, including for noncommuting signed-wave stages. No inversion of the Walsh matrix is used.

**Theorem C2 (canonical contextual realization for the stated grammar).**
Let the future context language contain all finite words of admitted signed-Weyl
stages, including the empty word, and let the protected outputs at each stage
be *all* Walsh character evaluations modulo `2^b`. Then

`v ~ w  <=>  C_{k,b}(v)=C_{k,b}(w)`.

**Proof.** If the codes agree, C1 makes every successor code agree, by
induction on every finite word, and B1 decodes every protected observation.
Conversely the empty continuation forces equality of the current complete
Walsh profiles, which by B2 forces code equality. Thus the code is not merely
a sufficient statistic for one query: it is the coarsest exact all-future
behavioral quotient for the specified grammar. B3 gives the cardinality
`2^B(k,b)` and sharp binary bit bound for *every exact reusable realization*
that retains every attained behavior. The additional operator grammar does not
need more bits, because its action descends to this quotient. No statement is
made for arbitrary physical-state receivers or operator grammars outside the
proved closure.

**Complexity, after acquisition.** The code contains

`N(k,b)=sum_{j<b} binom(k,j)` coordinates. Both the shift and phase formulas require at most `sum_{j<b}2^j binom(k,j)` scalar contributions (up to small constants). A stage with `s` signed monomials therefore costs `O(s sum_{j<b}2^j binom(k,j))` small-residue operations, polynomial in `k` for fixed b. Costs of acquiring an arbitrary full state, describing a large operator as signed monomials, bit arithmetic, requested outputs and witnesses are additional. For `b` growing with `k`, the bound becomes exponential.

## D. Two simultaneous grades: an exact no-enumeration certificate

Suppose stage j has a base and marked deviation `A_j=U_j+2 B_j`, with integer matrices of compatible size. A chronological product expands by distributivity as

`A_T ··· A_1 = sum_{J⊆[T]} 2^|J| V_J`, where each `V_J` preserves the original operator order, taking `B_j` at marked positions and `U_j` otherwise.

Applying the Walsh-moment factorization to each term gives

`beta(v_T)(a) = sum_{J⊆[T]} sum_{S⊆a} 2^|J| (-2)^|S| m_S(V_J v_0)`.

**Theorem D1 (two-grade exclusion).** Modulo `2^b`, every term with `|J|+|S|≥b` is identically zero. This holds with arbitrary noncommuting `U_j,B_j`; no assumption of nonnegative weights or statistical independence is made. An identical statement holds with marked weights `2^w_j` and grade `sum_{j∈J}w_j+|S|`.

**Important:** the surviving terms may still cancel among themselves. The theorem is a sound *exclusion* bound, not a claim of zero-free independence. Combining terms in the quotient is what computes the **interference**. An exact zero can be certified by absent paths, pairwise signed cancellation, or valuation-forced disappearance; these should be separately retained in proof objects.

At fixed b, only `O(T^(b-1))` marked subsets may survive if each mark costs at least one power of two. Together with the `O(k^(b-1))` subset moments, this gives a polynomial *upper envelope* on one expansion strategy, but direct graded updates are often cheaper.

These are source-compatible extensions of `ContextualDegree`'s Boolean cube/Möbius coefficients and `InteractionCollapse`'s modular high-degree vanish criterion. The new contribution being investigated is the **joint state-degree / process-degree observer contract** and its compiler, not the separate subset identity.

## E. Dense matrices become invisible in the exact wave quotient

Take `k≥5`, `b=4`, `n=2^k`. Choose a nonzero binary mask a and a shift h with `a·h=1`. Put

`H={z:a·z=0}`, `J_H=sum_{z∈H}X_z`, `M=X_h+P_a`, and `A=(I+J_H)M`.

All `n²` entries of A are nonzero modulo 16, with entries ±1 or ±2. A is dense.

However, for every Walsh character q,

`beta(J_H v)(q)=(sum_{z∈H}(-1)^(q·z)) beta(v)(q)`.

The scalar multiplier is either `0` or `|H|=2^(k-1)`, hence zero modulo 16 when k≥5. Therefore `beta(J_H v)=0` for every input v. Since the signed-wave grammar descends to the complete Walsh quotient, **every lawful future context** makes A and M indistinguishable as operators on this quotient:

`beta(L A R v)=beta(L M R v)`

for all signed-wave words L,R and all physical states v. Here L,R are *operator contexts*, not arbitrary nonlinear or point receivers.

Yet `A≠M` as matrices modulo 16; on `delta_0` their physical outputs differ. This is an explicit condition-relative replacement, not ordinary matrix equality. It applies to all future Walsh receivers and not merely a sampled finite set.

Finally, `M²=2I` by anticommutation. Thus the quotient of the **dense** A has the simple rule `A²∼2I`, and after 2b occurrences, `A^(2b)∼0`. In this particular family the physical A also has its own nilpotence identity, but the observer substitution holds already at one step and requires less source information.

## F. Executed, independent evidence

Run `python tests/verify_graded_wave.py` (Python 3.10+, no external dependencies). This script uses three deliberately different representations:

1. Direct physical `2^k`-coordinate propagation for small complete-profile cases.
2. Graded presence-moment propagation with no physical state for the large case.
3. A separate noncommutative Weyl monomial accumulator retaining exact signed cocycles.

On the recorded deterministic suite:

- exhaustive two-bit/mod-four universe: all 256 physical vectors, exactly 16 Walsh profiles, and 4,096 signed-Weyl transition checks;
- 315 random complete-profile cases, 1,423 signed operator stages and every Walsh character checked at dimensions 2 to 128, moduli 2,4,8,16,32;
- 29 distinct top-bit precision witnesses;
- 216 independent noncommuting marked expansion checks comparing all 128 binary paths to the 64 retained under b=4;
- 135 checks of dense-A versus sparse-M complete Walsh responses at n=32,64,128, while each A is explicitly checked to have no zero entries;
- k=20,b=4,T=72, three terms per stage, five nonzero terminal queries. The 1,351-moment code yielded the exact answers `15,9,1,15,3`, independently confirmed by the 67,453-monomial Weyl accumulator. Neither program constructed the full `2^20`-coordinate state.

The last test has a nominal `3^72` operation-path expansion. The exact reduction is conditional on the input (point impulse), the signed-Weyl grammar and the Walsh-response receiver. The independent Weyl check expands only 67,453 aggregated surviving monomials after modular cancellation, not all `3^72` paths. There is no benchmark comparing arbitrary dense matrix multiplication to these operators.

## G. Actual relationship to repository Lean and prior literature

Repository mathematical infrastructure:

- `formal/SpectralCertificates/ContextualObservation.lean` proves the all-future behavioral quotient and operator-compatible realization principle.
- `formal/SpectralCertificates/ContextualDegree.lean` proves Boolean Möbius / marked-cube reconstruction for actual substitutions.
- `formal/SpectralCertificates/InteractionCollapse.lean` proves high-order modular disappearance from divisibility of noncommuting products.
- `formal/SpectralCertificates/PrecisionQuotient.lean`, `PrecisionCompletion.lean` and `ObservableSpan.lean` establish exact attained image lattices and precision-sensitive sufficiency.
- `formal/SpectralCertificates/HankelRealization.lean` gives the canonical reachable/future pairing.
- `formal/SpectralCertificates/MatrixRankTests.lean` and `ProbeModules.lean` give receiver-relative operator equivalence.
- `research/singular_structure_final_v3/lean4/SingularStructure/InvolutionCancel.lean` proves a closely related involution cancellation, so anticommutation is not presented as new.

The Boolean-zeta diagonal factorization `W=Z D Z^T` and Smith invariants are known; a 2026 quantum-ansatz appendix states the exact same factorization and triangular proof (arXiv:2607.07942v2, p. 36). The wave generators belong to the classical finite Weyl/Heisenberg framework, and noncommutative marked-word expansion is classical distributivity. Novelty of the **combined** graded-precision endomorphism and conditional compiler has not been established against full literature. Treat it as a concrete research candidate, not a publication-priority assertion.

**Required Lean work:** implement the exact matrix `W=Z D Zᵀ` over ℤ; establish the moment decoder and kernel; prove the two generator commutation laws and the grade-preservation statements over `ZMod (2^b)`; prove the two-grade exclusion; instantiate the dense-A contextual substitution. Import the existing contextual/precision modules rather than copying their definitions. The executable checks and mathematical arguments do not replace kernel replay.

## H. Limits and next discriminator

- Arbitrary goals do not descend: point amplitude and non-Walsh nonlinear receivers may distinguish states with identical graded codes.
- A generic input vector still takes Ω(2^k) reads to acquire all its information; the efficient initialization here uses a succinct point impulse or an already supplied moment code.
- The coefficient ring is `Z/2^b`, not an arbitrary complex-amplitude quantum system. Do not infer quantum gate-count improvements from the modular code alone.
- A general matrix need not have a short signed-Weyl description or respect the quotient. Its grammar acquisition must be separately certified and priced.
- A user asking for all `2^k` individual Walsh values incurs Ω(2^k) output-materialization cost; compact storage and point queries are the proven gains.
- No Lean proof was compiled in this environment. The repo records 5,021 kernel-checked declarations at its pinned checkout, but that is a **prior stored log**, not a proof of this addition.

**Next exact boundary to test:** specialize the *receiver* to a small set of Walsh queries and compute a second, stronger quotient on top of the graded moments using the already checked RR/Hankel or CO future-observer laws. Its minimality must be certified against all actual permitted future continuations. This provides a concrete route from a general source-bound grade quotient to the least goal-specific operator state.