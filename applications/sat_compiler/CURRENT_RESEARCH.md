# Exact decision interfaces and the unresolved P versus NP theorem

This continuation starts from repository commit
`41418a612b5f456bd7cdba8ee95c4930878acb09` and complete formal-source SHA-256
`7a45f18ec5754fd2c296fa1d1259512f44ab372aa0f05738eec21cf72252979f`.
The previous [signed-representation checkpoint](CHECKPOINT_SIGNED_REPRESENTATION.md)
and its [source-bound evidence](evidence/forcing_checkpoint/consolidation_receipt.json)
remain preserved. The new modules extend the existing source semantics; they
do not replace CNFSAT with a newly convenient decision predicate.

## Result and exact status

**No proof of P = NP or P ≠ NP has been obtained.** The current contribution
is a set of executed Lean proofs that makes the remaining decision question
more exact and discharges several representation obligations:

1. An actual Turing-machine construction gives an equivalent signed SAT
   decision target over every finite alphabet with at least two symbols. It
   preserves every physical transition, including the uniform clock.
2. A genuine finite graph allocator realizes typed networks of the verified
   matching dictionary. Global graph partition equals the complete Boolean
   wire contraction. Open-boundary deletion and closing free ports are exact.
3. The lawful decision quotient depends on the permitted continuations:
   nonnegative continuations preserve support equivalence, while arbitrary
   signed continuations preserve projective equivalence. Small matching
   continuations distinguish unlawful identifications.
4. An explicit modulus of at most `N+5` bits preserves the zero of every
   binary source value of length `N`. Integer denominator clearing connects
   modular evaluation to the actual matching recurrence without assuming an
   impossible field homomorphism from the rationals to a finite ring.
5. A constructive padding operation preserves the satisfiability of any CNF
   while forcing its count to be zero modulo any fixed positive modulus.
   Its extra variable and literal counts are bounded by that modulus's bit
   length and its square.

The current [receipt](evidence/current/consolidation_receipt.json),
[exact theorem index](THEOREM_INDEX.json), [signatures](evidence/current/signatures.log),
and [independent statement review](decision_push/INDEPENDENT_FIDELITY_REVIEW.md)
record the executed proof scope. The theorem count is an audit inventory, not
evidence that the unresolved complexity theorem has been proved.

## 1. The theorem that would resolve the problem

The problem uses a single deterministic polynomial-time machine for each
language and polynomially bounded checking relations. The repository retains
the pinned binary Cook-machine definition and Cook–Levin theorem. In
particular, a checker and its witness exponent are fixed before the input;
the witness bound is exactly `|y| ≤ |w|^k`. See the preserved
[relation and machine quantifier theorem](resolution_push/lean/MachineQuantifiers.lean)
and [Cook's official formulation](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf).

The new [AlphabetProjection module](decision_push/lean/AlphabetProjection.lean)
constructs the relevant machine translation. Given a finite source alphabet
`A`, a letter map `f : A → B`, and a machine `M` over `B`, its lifted machine
stores raw input letters and work symbols in the disjoint tape alphabet
`A ⊕ M.Symbol`. A raw letter is read through `f`; a work symbol is read
directly. The lifted machine writes a tagged work symbol and makes exactly
the same move as `M`. Its input embedding is injective even when `f` is not.

The tape projection commutes with every tick and every finite run:

\[
\pi(\operatorname{run}_{\widehat M}(t,\operatorname{start}(w)))
=\operatorname{run}_M(t,\operatorname{start}(\operatorname{map}(f,w))).
\]

No preprocessing-time oracle or assumed alphabet-conversion algorithm occurs
in this theorem. If `f` has a section, the construction works in both
directions for inverse-image language membership in `POver`.

Choose distinct letters `a₀,a₁` in a finite alphabet `A`. Map `a₁` to true
and every other letter to false, and use `a₀,a₁` as the section. Define

\[
Z_A(w)=\operatorname{wordNetwork}(\operatorname{map}(f,w)).
\]

The exact proved criterion is

\[
\mathrm P=\mathrm{NP}
\iff \exists M\;\exists d\;\forall w\in A^*\;\exists b\in\{0,1\},
\quad
\begin{cases}
M\text{ is halted with answer }b\text{ at }|w|^d+d,\\
b=1\iff Z_A(w)\ne0.
\end{cases}
\]

The exact separation criterion negates that statement:

\[
\mathrm P\ne\mathrm{NP}
\iff\forall M\;\forall d\;\exists w,
\quad M\text{ does not give the correct halted answer by that clock}.
\]

The machine and exponent precede every input. The negative statement ranges
over every deterministic machine and every polynomial clock. A different
machine chosen after seeing each input, a bound for one contraction method,
or an arithmetic-circuit lower bound does not fill those quantifiers.

The P and NP sets in these equivalences remain the pinned binary sets. The
new theorem supplies an equivalent physical-machine target on each finite
alphabet; it does not claim a separate complete formalization of every
alphabet's checking-relation class and its block recoding theorem.

## 2. Actual finite graphs, including open boundaries

The earlier source theorem already proves, for every binary word,

\[
Z(w)\ne0\iff w\in\mathrm{CNFSAT},
\]

with `31N+1` local cells and `122N+2` local vertices as structural budgets.
It includes malformed inputs and arbitrary clause widths. Those facts are
retained; they are not newly assumed or reduced to a paired-state promise.

The [new allocator](decision_push/lean/AllocatedGraphNetwork.lean) starts from
a finite list of concrete cells and typed physical wires. It gives every
local vertex a tagged natural-number address. Injectivity, disjoint blocks,
symmetric weights, zero cross-block base weights, local-signature renaming,
and presence of every wire endpoint are proved from the construction.

The interface hypothesis is that each socket appears at most once in the
entire wire-endpoint list. It is carried in the `Program` data. With `W` its
wire list, the exact statement is

\[
Z_{G(P)}=
\sum_{a\in\{0,1\}^{|W|}}
\left(\prod_{e:a_e=1}c_e\right)
\prod_j Z_{G_j}(D_j(a)).
\]

The Boolean-assignment/sublist correspondence is proved with multiplicities.
Cycles, disconnected components, within-cell closing, and an already present
base edge between wire endpoints are permitted. Adding a wire adds its
weight; it does not overwrite the base edge.

The [open-network extension](decision_push/lean/OpenGraphNetwork.lean) retains
free sockets disjoint from internal wire endpoints. For each external deletion
assignment it proves the corresponding graph signature equals the complete
internal wire contraction. Closing two distinct free sockets `u,v` that are
both retained under `D` is exactly

\[
Z_{\mathrm{closed}}(D)
=Z_{\mathrm{open}}(D)+c\,Z_{\mathrm{open}}(D\cup\{u,v\}).
\]

For a unit wire this is the sum over the shared Boolean wire state. The free
socket and disjointness hypotheses are essential; internal wires cannot
silently be reused as new free ports.

For `m` cells from the finite matching dictionary, the allocator proves:

| Output property | Bound or exact restriction |
|---|---|
| Actual vertices | at most `6m` |
| Physical wires | at most `3m` |
| Numeric socket addresses | less than `(m+7)²` |
| Entries in a full directed adjacency table | at most `36m²` |
| Twelve times each edge coefficient, when wires have weight one | one of `−24, −12, −1, 0, 2, 11, 12, 14, 24` |

The unit-wire premise supplies a constant coefficient alphabet. Arbitrary
rational wire weights require their bit lengths to be counted separately.
The structural bounds do not assert a Turing-machine runtime for constructing
or evaluating the table.

Concrete [kernel-checked examples](decision_push/lean/AllocatedGraphExamples.lean)
give value two for a closed EQ2 free-variable cell and for a self-closed EQ4
cell. Reusing a socket gives an actual graph value zero while the naive
independent-wire contraction gives one; the false equality is rejected.

### The precise remaining source representation interface

There are now two proved universal constructions: the complete source tensor
and the typed graph-program allocator, including open signatures. The current
development has not yet reified every source CNF as one of these typed
programs and proved that its `Program.tensor` is the existing `wordNetwork`.
That requires an actual incidence map and a bijection between the nested
copy/occurrence/carry indices and the physical wires, including empty clauses
and unused variables. The open composition API is a proved building block for
that work. The existing Python allocator and its finite checks have their own
scope; they are not relabeled as the missing universal Lean bridge.

## 3. Which information must a decision interface retain?

Let `f,g` be finite boundary signatures and let a continuation `c` close the
boundary by

\[
\langle f,c\rangle=\sum_i f_i c_i.
\]

The [contextual quotient theorem](decision_push/lean/ContextualZero.lean)
separates two different permitted operations.

### Nonnegative logical continuations

If `f,g,c` have nonnegative rational coordinates, then

\[
\langle f,c\rangle=0
\iff\forall i,\;f_i=0\text{ or }c_i=0.
\]

Consequently `f` and `g` give the same zero answer under every nonnegative
continuation if and only if their supports are equal. One-coordinate pins
prove necessity. This is the lawful decision-only compression at logical CNF
boundaries: multiplicities can be forgotten when all allowed future
operations remain in this nonnegative grammar.

It does not provide a polynomial algorithm for acquiring or representing that
support under all conjunctions and existential eliminations. An exponential
support table is unnecessary for some sources; an efficient representation
with efficient exact operations is the substantive issue.

### Arbitrary signed continuations

Over any field, equality of zero answers under every signed continuation is
equivalent to

\[
\exists\lambda\ne0,\qquad g=\lambda f.
\]

The zero vector is its own class. Two-coordinate tests already characterize
the relation. If a minor is nonzero, the explicit test with coefficients
`f_j` and `−f_i` kills `f` and distinguishes `g`. A common nonzero anchor
fixes `λ=1`, so the normalized signatures must actually agree.

The [sparse continuation construction](decision_push/lean/SparseContinuation.lean)
realizes two selected boundary strings with supplied rational coefficients
using a four-vertex path, EQ4 fanout, equality/negation transports and pins.
All physical states are summed. Its local-cell count is linear in boundary
length; the coefficient bit lengths and the cost of acquiring them remain
separate. An independent actual-graph replay checks 61 physical boundary
assignments, including cancellation and equal selected strings.

The [source-derived example](decision_push/lean/SourceProfileDistinction.lean)
is particularly small. Hide `y` and retain `x` as boundary. The formulas
`¬y` and `x∨y` have partial-count profiles `(1,1)` and `(1,2)`.
Their supports agree, and every nonnegative completion gives the same
existence answer. A concrete signed matching path with continuation `(2,−1)`
returns respectively one and zero.

This does not show that SAT requires counting. It shows exactly why a support
quotient cannot be transported into a larger signed continuation grammar
without another preservation theorem. The logical support route remains lawful.

### Linear dimension is still a restricted conclusion

The [zero-only linear interface theorem](decision_push/lean/ZeroOnlyLinearInterface.lean)
strengthens the retained equality-residual example. If a linear receiver for
each suffix is nonzero exactly on its one matching prefix, the encoded
prefixes are linearly independent even when the nonzero magnitudes differ.
For `n` equality bits this forces dimension at least `2^n`.

The same equality source has a short nonlinear factored description and an
easy decision procedure. The theorem excludes the stated linear interface;
it is not a lower bound against every representation or Turing machine.

## 4. Exact modular precision and a source-level discriminator

The global signed source value is a nonnegative integer:

\[
Z(w)=C(w),\qquad 0\le C(w)\le2^{N+1},\quad N=|w|.
\]

The count is explicitly over the existing bounded variable universe
`Fin(N+1)`. It includes its unused coordinates; malformed words receive
zero. The [modular readout theorem](decision_push/lean/ModularReadout.lean)
chooses the explicit modulus, which need not be prime,

\[
M_N=12\cdot2^{N+1}+1.
\]

Lean proves `gcd(12,M_N)=1`, `M_N>2^{N+1}`, and that its binary bit length is
at most `N+5`. Therefore

\[
C(w)\bmod M_N\ne0\iff w\in\mathrm{CNFSAT}.
\]

There is no prime search, approximation tolerance or unbounded-precision
promise in this specification. It does not evaluate the residue efficiently.

Because `C(w)<M_N`, the complete unscaled residue is exactly `C(w)`.
Computing that entire residue would also compute the model count. The
resolving decision criterion asks only whether it is zero; a polynomial
algorithm returning the full residue would be sufficient, but that stronger
counting output is not a necessary requirement of the P-versus-NP target.

### Actual matching arithmetic over the finite ring

The [coefficient-ring proof](decision_push/lean/MatchingModularArithmetic.lean)
defines the matching recurrence over a commutative semiring and proves that
ring homomorphisms commute with it. It also proves agreement with the
previous rational recurrence. Scaling every edge by `d` multiplies the full
partition by `d^(floor(|V|/2))`; odd partitions vanish, so the theorem covers
odd lists as well.

If `W_uv=12w_uv` is integral, then

\[
Z_W=12^{\lfloor |V|/2\rfloor}Z_w.
\]

Reduce the integer weights into `ZMod M_N`. The scaling factor is a unit,
so a graph already proved to represent the source is zero modulo `M_N`
exactly when the source is unsatisfiable. The proof retains the exact
graph-to-source equality. It uses the integer-to-finite-ring homomorphism;
it never assumes a homomorphism from all rationals to `ZMod M_N`.

The program bridge discharges denominator integrality for the unit-wired
dictionary and uses the allocator's actual graph theorem. Its source
correspondence premise remains explicit. A one-edge counterexample shows
why dropping coprimality would be false: clearing weight one by twelve and
then reducing modulo twelve creates zero.

### Every fixed residue profile can lose the answer

The [count-spectrum construction](decision_push/lean/ExactCountSpectrum.lean)
builds an explicit CNF `T(n,q)` with exactly `q` models whenever `q≤2^n`.
It has at most `n+1` clauses and `n(n+1)` literal occurrences. To construct
`T(n+1,q)`, the recurrence splits on the leading bit. If `q≤2^n`, pin that bit false and use `T(n,q)`
on the remaining coordinates. Otherwise guard `T(n,q−2^n)` by the leading
bit: the false branch is unrestricted, and the true branch contributes the
remaining count. The base cases include both zero and one.

Prescribed-count CNFs are established mathematical tools; the purpose here
is an explicit checked construction for the discriminator, not a claim to
the best size bound. See
[Chandran, Gajjala and Meel, SAT 2025](https://doi.org/10.4230/LIPIcs.SAT.2025.9).

The stronger [padding theorem](decision_push/lean/ModularPadding.lean) adjoins
`T(k,q)` on disjoint variables to any source `F`. For `k=q.size`, it proves

\[
\#(\operatorname{pad}_q F)=q\,\#F,
\qquad \operatorname{SAT}(\operatorname{pad}_q F)\iff\operatorname{SAT}(F)
\quad(q>0).
\]

The padding adds `k` variables, at most `k+1` clauses and at most `k(k+1)`
literal occurrences. Every padded count is zero modulo `q`, irrespective
of the source's satisfiability. For a fixed finite list of positive moduli,
use their product. These are source constructions; no SAT answer is computed
while padding. They refute fixed residue-only readouts, not adaptive
source-dependent moduli or every possible evaluator.

## 5. Current arithmetic results and the exact transfer obligation

The literature was checked against primary sources. The current
[OpenAI arithmetic formalization scope](https://github.com/openai/math/blob/main/lean/docs/379.md)
reports results for exact formal polynomial circuits and distinguishes
formalized statements from stronger paper statements. Its
[VP/VNP comparator](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/VPVNP.lean)
defines nonuniform families of arithmetic circuits with addition, subtraction
and multiplication. The comparator is a statement challenge, not the proof
implementation. Those external proof libraries were not rebuilt in this audit.

The [Anthropic primary README](https://github.com/anthropics/formal-math/blob/main/vp-vnp/README.md)
also explicitly distinguishes its algebraic result from P versus NP. The
revised [Raz paper of December 9, 2026](https://eccc.weizmann.ac.il/report/2026/359/)
concerns noncommutative arithmetic circuits and functions on free
noncommutative rings. The rational scalar weights here commute.

A Boolean SAT machine, even if it existed in polynomial time, would initially
give arithmetic expressions agreeing with its Boolean answers on the Boolean
cube. That is a different requirement from computing a specified hard formal
polynomial. It also decides a predicate of encoded source bits, rather than
returning the count polynomial over assignment variables.

The repository already has a concrete coefficient-projection breaker:
`(x²−x)y` vanishes on the Boolean cube, while its degree-two and block-linear
projections are `−xy`. Such projections do not descend to Boolean-value
equivalence. A short formal multilinear representative cannot be inferred
from a short Boolean-value representation without a further theorem.

Likewise, a tensor's large dimension or geometric price before contraction
does not force a nonzero closed scalar: a linear contraction may cancel it.
Acquiring an exact zero/nonzero scalar invariant efficiently on every source
would supply the missing decision algorithm; its mathematical definition or
existence is not its efficient acquisition.

## 6. What is still required

The next representation obligation is a complete source-to-open-program
compiler with the index/socket incidence proof and a physical construction
cost bound. The new open composition laws make that obligation concrete.

The resolving obligation remains one of the following actual theorems:

- A uniform polynomial-time algorithm for zero on all translated sources,
  with every construction, arithmetic, control and readout cost charged.
  The modular theorem supplies an exact finite-bit target; the nonnegative
  theorem supplies an exact decision-only quotient where that grammar applies.
- An unrestricted proof that every deterministic machine and every
  polynomial clock fails on some encoded source, with the fixed source
  checking relation retained.

Neither theorem is present. The new support/projective distinction prevents
an unnecessary demand for full counting, and the finite-ring construction
removes an unspecified precision issue. They identify lawful operations and
the remaining computation precisely; they do not make that computation free.

## Verification and provenance

The complete application source, all named theorem endpoints, and all
semantic false controls were freshly checked with the pinned Lean 4.36.0
runtime. No custom axiom, admitted proof, or native oracle was introduced.
The transitive axiom union is recorded in the receipt. The upstream PvsNP and
Mathlib dependency closure is pinned and retained; this continuation does not
describe it as newly rebuilt.

The prior Python compiler and its eighteen suites are retained byte for byte.
The new selector graph suite has separate finite exact evidence. Formal
definitions, executable checks, actual runtime bounds, and the external
literature are reported at their own scopes. Historical failed/capped probes
remain available in the preceding checkpoint.
