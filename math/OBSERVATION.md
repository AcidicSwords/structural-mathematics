# Contextual observation, finite representation, and precision completion

This successor separates four questions: which distinctions a specified observer can detect, which distinctions future operations can expose, when the resulting behavior has a finite representation, and whether that representation can be acquired effectively. The same mathematical object can admit several representations, but a change of representation must preserve an explicitly stated observation contract. Finite cardinality, finite dimension, finite description, and finite computation time are different properties.

The main constructive connection is a uniform observation theorem: an equality of integral detector spans preserves observations modulo **every ideal at once**. When the actual detector orbit is realized in a generated finite free module of rank `r` over a local ring, words of length strictly below `r` suffice at every precision, including exact equality. This is a proved structural restriction on the system. Finite output resolution by itself provides no such conclusion.

The records CO.01–05 below retain the earlier project as ancestry. They do not replace FI.05, its shared-probe contract, or the historical AC/RR precision results. Classical behavioral quotients, local-module horizons, Smith normal form, inverse limits, and computability barriers are identified explicitly; no publication novelty or general collapse of infinite computation is claimed.

## Notation and verification scope

For the set-theoretic records, `S` is a state set, `A` an action alphabet, `Y` an output set, `T_a : S → S` a deterministic transition, and `o : S → Y` the protected observation. A word `w=a₁…aₙ` executes `a₁` first, then `a₂`, and so on. Thus `T_(aw)(x)=T_w(T_a(x))`; the empty word acts as the identity. No finiteness or topology is implicit in these types.

For linear observations, `R` is a commutative ring, `V` an `R`-module, and a detector is an `R`-linear functional `f : V → R`. Agreement modulo an ideal `I` means `f(x)−f(y) ∈ I`. A supplied detector module is denoted `D`; its rank is `r`. In the DVR specialization, `O` is a complete discrete valuation ring, `π` a uniformizer, `K` its fraction field, and `q=|O/πO|` is finite. This `q` is a residue-field cardinality, not the rate vector in the earlier spectral records.

The companion Lean modules compile with the pinned Lean 4.19.0 project. Their declarations establish the precise statements indicated below. Written auxiliary theorems and finite Python checks remain distinguished from those kernel-checked statements.

| Record or bridge | Checked declarations | Exact remaining boundary |
|---|---|---|
| CO.01 | `Observation.equivalent_unfold`, `stable_relation_sound`, `realization_kernel_sound`, `canonicalFactor_surjective`, `canonicalFactor_unique`, `canonical_card_le`, `behaviorRealization`, `finite_realization_iff` | No general algorithm to acquire the behavior range or optimal computational representation. |
| CO.02 | `Observation.prefix_succ`, `plateau_exact`, `stream_behavior`, `stream_equivalent_iff`, `stream_prefix_iff`, `no_uniform_stream_horizon` | The finite-index numerical bound, topology, and completion statements below are written proofs, not additional Lean declarations. |
| CO.03 | `ObservableSpan.uniform_ideal_transfer`, `agreesModulo_zero`, `interpreted_run`, `short_detector_span`, `uniform_horizon`, `uniform_future_horizon` | Existence and acquisition of the supplied finite free detector module remain separate. The horizon theorem does not assert a finite state space. |
| CO.04 | CO.03 supplies the conditional horizon principle; `tests/verify_observation.py` independently checks the worked finite instances | The general DVR construction, minimal precision-state formula, Smith calculation, and inverse-limit identification are written corollaries, not fully formalized here. |
| CO.05 | `ObservationBarrier.boundedObservation_prim`, `all_false_iff_not_dom`, `boundedObservation_persistent`, `boundedObservation_eventually_constant`, `not_computable_all_false` | Gödel's second incompleteness theorem and the reduction from a hypothetical model-construction algorithm are explained in prose; they are not new kernel declarations. |
| FI.05 bridge | `Separation.mem_iff_scalar_images`, `exists_strict_additive_separator`, `mem_probeHull_iff_factored_trace`, `probeEquiv_iff_factored_trace_images`, `mem_probeHull_iff_factored_valuation`, `probeEquiv_iff_factored_valuation_profiles` | Tests are represented by explicit factors `Y*X`. Replacing this presentation by the standalone predicate `rank Z ≤ k` and completing OC residue lifting remain separate obligations. |

All declaration names above have prefix `SpectralCertificates.`. Sources are [ContextualObservation.lean](../formal/SpectralCertificates/ContextualObservation.lean), [ObservableSpan.lean](../formal/SpectralCertificates/ObservableSpan.lean), [ObservationBarrier.lean](../formal/SpectralCertificates/ObservationBarrier.lean), and [ValuedSeparation.lean](../formal/SpectralCertificates/ValuedSeparation.lean). A successful build does not enlarge a declaration's hypotheses or conclusion.

## CO.01 — Contextual equality and the canonical sufficient realization

Define the complete behavior of a state by

$$
\mathcal B(x):A^*\to Y,\qquad \mathcal B(x)(w)=o(T_wx).
$$

Two states are contextually equivalent when every permitted future word gives the same observation:

$$
x\sim y\quad\Longleftrightarrow\quad
\forall w\in A^*,\ o(T_wx)=o(T_wy).
\tag{CO1.1}
$$

This relation is equality of behavior functions, hence an equivalence relation. It satisfies

$$
x\sim y\iff o(x)=o(y)\ \text{and}\
\forall a\in A,\ T_ax\sim T_ay.
\tag{CO1.2}
$$

**Proof.** The empty word gives the current observation. A future word after action `a` is the original word `aw`, so equivalence is transition invariant. Conversely, use the current-observation premise for the empty word and the corresponding successor premise for each nonempty word. More generally, any relation preserving observations and preserved by every transition implies contextual equivalence, by induction on the word. The relation need not initially be an equivalence relation for this soundness argument. These are the checked `equivalent_unfold` and `stable_relation_sound` statements.

An exact realization consists of a set `M`, an encoding `h:S→M`, transitions `U_a:M→M`, and an output `p:M→Y`, satisfying

$$
h(T_ax)=U_a(h(x)),\qquad p(h(x))=o(x).
\tag{CO1.3}
$$

Equality of encodings implies contextual equivalence. Indeed, equation (CO1.3) transports every finite execution into the model and then transports its output back. A model may retain extra distinctions, but it cannot identify states with different future behaviors.

The canonical realization is the **attained** behavior set

$$
Q=\mathcal B(S)\subseteq Y^{A^*}.
$$

Its output is `b↦b(ε)` and its transition is the derivative `b↦(w↦b(aw))`. The latter is attained because the derivative of `B(x)` is `B(T_a x)`. The encoding is `x↦B(x)`. Equivalently, this is the quotient `S/∼`.

**Universal minimality theorem.** Every realization (CO1.3) induces a unique surjection

$$
\overline h:h(S)\twoheadrightarrow Q,
\qquad \overline h(h(x))=\mathcal B(x).
\tag{CO1.4}
$$

**Proof.** Encoding equality implies behavior equality, so the displayed rule is well-defined. Every element of `Q` comes from an `x`, so the map is onto. Its value is prescribed on every attained encoding, giving uniqueness. The definitions show it preserves transitions and output. The Lean development uses the behavior of the realized system to define this map without choosing a representative of each encoding; `canonicalFactor_surjective` and `canonicalFactor_unique` check its stated universal property.

**Finite realization theorem.** An exact realization with a finite state set exists if and only if `Q` is finite. One implication follows from (CO1.4); the other uses the canonical realization itself. No finite action alphabet or finite output assumption is required for this existence equivalence. If `Q` is finite, every exact realization has at least `|Q|` attained states. The checked `finite_realization_iff` is an existence theorem, not a procedure for discovering the range of `B`.

For infinite `Q`, cardinality alone is not a sufficient minimality definition. A redundant model `Q×{0,1}` can have the same infinite cardinality as `Q`. The canonical model is characterized by its behavior and factorization property. A shortest program, smallest vector-space dimension, fewest module generators, and cheapest evaluation schedule impose different admissible representation classes and cost functions. None follows automatically from minimum state cardinality.

The statement concerns all initial states in the specified `S`. If only one initial state is allowed, first restrict to its reachable states; the resulting quotient may be smaller. If only a restricted language of future operations is permitted, its continuation rules must be retained, for example by a product with a controlling automaton. Freely allowing all words would change the question.

## CO.02 — Finite-horizon closure, continuous observations, and completion

Define agreement through horizon `n`, including the current observation, by

$$
x\sim_n y\quad\Longleftrightarrow\quad
\forall w,\ |w|\le n\Rightarrow o(T_wx)=o(T_wy).
\tag{CO2.1}
$$

These relations refine monotonically and obey

$$
\sim_{n+1}=\sim_0\cap
\bigcap_{a\in A}(T_a\times T_a)^{-1}(\sim_n).
\tag{CO2.2}
$$

**Plateau theorem.** If `∼_n = ∼_(n+1)` as relations on all admissible states, then `∼_n = ∼`.

**Proof.** Equation (CO2.2) makes `∼_n` transition invariant under the plateau assumption. It also preserves the current observation. Apply CO.01's stable-relation theorem. The reverse inclusion is immediate from the definitions. The quantified equality of relations is the certificate: absence of a split in a finite sample of states does not establish it. This is the exact checked theorem `plateau_exact`.

**Finite-index bound, written.** Suppose `S` is nonempty, the exact relation has `N<∞` classes, and the current observation has `r₀` attained values. Then a plateau occurs at some

$$
n\le N-r_0.
\tag{CO2.3}
$$

Every horizon partition is coarser than the exact partition, so it has at most `N` classes. A strict refinement increases its finite class count by at least one. Starting with `r₀` classes leaves at most `N−r₀` strict refinements; equation (CO2.2) and the plateau theorem then give exactness. For an empty state set every relation is vacuous. This direction needs no finite-alphabet assumption. Conversely, when both `A` and `Y` are finite, every finite-horizon partition has finite index, so a plateau implies a finite exact quotient. Without those finiteness hypotheses, a finite horizon can already distinguish infinitely many classes.

**Binary-stream counterexample, checked.** Let

$$
S=\{0,1\}^{\mathbb N},\qquad
T(s)_i=s_{i+1},\qquad o(s)=s_0.
$$

There is one action and a one-bit output. A word of length `n` reveals exactly `s_n`. Therefore `s∼t` iff `s=t`, whereas `s∼_n t` iff the first `n+1` coordinates agree. For every `n`, take the zero stream and the stream with its single one at coordinate `n+1`. They agree through horizon `n` but differ afterward. The theorems `stream_equivalent_iff`, `stream_prefix_iff`, and `no_uniform_stream_horizon` check these statements for every horizon. The exact quotient is infinite; the finite-horizon class count is `2^(n+1)`.

The same example is a compact continuous dynamical system in the usual product topology. Its observation is continuous into a finite discrete set. Finite resolution at one observation therefore does not entail a finite model when indefinitely many future observations are allowed.

**Uniform sensitivity criterion, written.** Let `S` be a compact metric space, let `Y` be finite and discrete, and assume every context observation `o∘T_w` is continuous. Then `S/∼` is finite exactly when there is a single `δ>0` such that

$$
d(x,y)<\delta\Rightarrow
\forall w,\ o(T_wx)=o(T_wy).
\tag{CO2.4}
$$

If such a `δ` exists, a finite cover by balls of radius smaller than `δ/2` bounds the number of contextual classes. Conversely, finitely many contextual classes can be separated by finitely many context observations: choose one distinguishing word for each pair. Their fibers give the exact partition into finitely many clopen sets. Disjoint compact cells have positive separation; a minimum over the finitely many pairs gives `δ`. This is uniform observational equicontinuity for the discrete output metric. Continuity is necessary for this implication: identity dynamics on `[0,1]` with a threshold detector at `1/2` has two classes but no positive separating distance.

**Observation completion, written.** For finite `A,Y`, let `Q_n=S/∼_n`. Refinement gives surjections `Q_(n+1)→Q_n`, and there is an injective map

$$
S/\sim\ \longrightarrow\ \varprojlim_n Q_n.
\tag{CO2.5}
$$

It sends a state to its compatible sequence of finite observation classes. Its image is dense: any prescribed finite prefix of a compatible sequence is realized by a representative of its deepest class. It is surjective precisely when every compatible nested sequence of classes has a common state. Compactness of `S` and closed horizon fibers suffice, by the finite-intersection property. With continuous finite-valued context observations on a compact Hausdorff space, the behavioral quotient is consequently homeomorphic to this inverse limit.

Without completeness, coherent limiting behaviors can be missing. The eventually-zero binary streams realize every finite binary prefix, but their inverse limit contains all binary streams. Compactness alone also does not suffice for discontinuous detectors: on the circle, doubling dynamics with the binary half-circle detector has coherent all-one prefixes represented by nested half-open arcs approaching the excluded endpoint. Their intersection is empty.

The `Q_n` here are generally finite **observation approximations**, not finite transition models. An action induces `Q_(n+1)→Q_n`; it need not induce `Q_n→Q_n`, because equality through `n` steps may fail after one extra step. Transition quotients require invariance, as in the plateau theorem or CO.04's full-context precision quotients.

Equivalently, let `m(x,y)` be the shortest distinguishing-word length, with `m=∞` for equivalent states. Then `d_beh(x,y)=2^(−m(x,y))`, with `2^(−∞)=0`, is a pseudoultrametric; it becomes a metric on the quotient. A distinguishing word for one pair forces a distinction in at least one of the other two pairs, which proves the ultrametric inequality. Ever later distinguishability corresponds to distance tending to zero. This exact conversion does not identify zero with infinity or erase a distinction at a finite horizon. Transitions can expose a formerly remote distinction, as the stream shift demonstrates.

## CO.03 — Uniform ideal observations from a finite detector span

Let `R` be a commutative ring and `V` an `R`-module. For a set `F` of linear detectors, define

$$
\operatorname{Agree}_I(F;x,y)
\iff\forall f\in F,\ f(x)-f(y)\in I,
\tag{CO3.1}
$$

where `I` is any ideal of `R`. For fixed `I,x,y`, the detectors satisfying this condition form a submodule of the dual module: it is the inverse image of `I` under the linear evaluation map `f↦f(x−y)`.

**Uniform span theorem, checked.** If

$$
\operatorname{span}_R F=\operatorname{span}_R G,
$$

then for every ideal `I` and every `x,y`,

$$
\operatorname{Agree}_I(F;x,y)
\iff\operatorname{Agree}_I(G;x,y).
\tag{CO3.2}
$$

**Proof.** Condition (CO3.1) is equivalent to inclusion of the span of the detector set in the agreement submodule. Substitute equality of the spans. The certificate is independent of `I`; no precision-specific approximation is introduced. For `I=0`, equation (CO3.1) is exact equality of every detector value. For `I=(π^n)` it is equality modulo `π^n`. The checked declarations are `uniform_ideal_transfer` and `agreesModulo_zero`.

Now suppose `R` is a commutative local ring and a finite free module `D` is supplied, together with:

- linear detector transitions `U_a:D→D`;
- a seed set `E⊆D`;
- a linear interpretation `j:D→Hom_R(V,R)`;
- actual linear state transitions `T_a:V→V`;
- the intertwining identity `j(U_a f)=j(f)∘T_a`;
- the generation premise that all detector words from `E` span `D`.

No injectivity of `j` is needed; redundant detector coordinates merely weaken the rank bound. Write `r=finrank_R D`. The existing checked local-module horizon says that words of length `<r` already span `D`, including the zero-rank case. Applying the interpretation and the uniform span theorem yields

$$
\begin{aligned}
&\forall e\in E\ \forall |w|<r,
\quad j(e)(T_wx)-j(e)(T_wy)\in I\\
&\qquad\Longleftrightarrow\quad
\forall e\in E\ \forall w,
\quad j(e)(T_wx)-j(e)(T_wy)\in I,
\end{aligned}
\tag{CO3.3}
$$

for **every** ideal `I` and pair `x,y`. This is `uniform_future_horizon`.

The word convention is part of the proof. Pulling a detector back through chronological detector actions reverses the corresponding state word:

$$
j(U_w e)(x)=j(e)(T_{\operatorname{reverse}(w)}x).
\tag{CO3.4}
$$

Reversal is a bijection on all words and preserves length. `interpreted_run` proves (CO3.4), and `agrees_detectorWords_iff_future` uses it to convert the detector horizon into actual chronological future observations. The module's linearity also proves that running the difference `x−y` gives the difference of the two runs.

The finite-free generation and intertwining premises are substantive. The theorem does not manufacture them from a numerical sample, merely finite-dimensional ambient coordinates, or an asserted approximate fit. With infinite action or seed sets, the horizon is still a length bound but its finite-depth test set need not be finite. With finite actions and seeds it is finite; further selecting a basis can reduce the number of tests. The zero ideal case may have infinitely many contextual classes even though finitely many detector coordinates suffice. Finite dimension and finite state cardinality are not interchangeable.

## CO.04 — Exact DVR precision quotients, Smith counts, and a worked system

This record gives written consequences of CO.03 and standard DVR module theory. Its general construction, minimality count, and completion have not all been formalized in the companion Lean files.

Let `O` be a complete DVR with finite residue cardinality `q`. Fix a finite action alphabet and integral matrices

$$
A_a\in\operatorname{Mat}_d(O),\qquad B\in\operatorname{Mat}_{d,m}(O).
$$

Admissible states are **all** row vectors `x∈O^d`. Action `a` sends `x` to `xA_a`; output is `xB`. At precision `n≥1`, the protected output is `xB mod π^n`, for every future word. Define the column detector module

$$
D=\operatorname{span}_O\{\text{columns of }A_wB:w\in A^*\},
\qquad r=\operatorname{rank}_O D.
\tag{CO4.1}
$$

It is finitely generated because it is a submodule of `O^d` and a DVR is Noetherian. It is torsion-free and hence free. It is invariant under left multiplication by each `A_a`, since prepending an action preserves the set of all words. The local-module horizon gives generation by columns with `|w|<r`; if `r=0`, all outputs vanish.

For `r>0`, choose an `O`-basis of `D` and write it as a `d×r` matrix `P`. One may also select such a basis from the actual tagged columns: reduce the finite spanning list modulo the maximal ideal of the free module `D`, select a residue basis, and apply Nakayama. The selected `r` generators span `D` and are independent. The coordinate basis in the example below is an integral change of such a tagged basis. There are integral matrices `R_a,C` with

$$
A_aP=PR_a,\qquad B=PC.
\tag{CO4.2}
$$

Thus `h(x)=xP` is an exact realization on the image lattice

$$
L=\{xP:x\in O^d\}\subseteq O^r,
\qquad h(xA_a)=h(x)R_a.
\tag{CO4.3}
$$

**Uniform precision theorem, written.** Equality of all future outputs modulo `π^n` is exactly

$$
x\equiv_n y\iff (x-y)P\in\pi^nO^r.
\tag{CO4.4}
$$

**Proof.** Every future detector column is an integral combination of columns of `P`, and every column of `P` is an integral combination of actual future detectors. Each direction of (CO4.4) follows from those integral combinations. This works simultaneously for all `n` and for exact equality. Selecting the tagged basis described above shows that `r` actual scalar observations at specified words characterize every future observation at every precision.

The minimal deterministic realization across all admissible initial states at precision `n` is

$$
Q_n=L/(L\cap\pi^nO^r).
\tag{CO4.5}
$$

The quotient is a genuine transition model: `R_a` is integral and preserves `L`, hence preserves `L∩π^nO^r`. Equation (CO4.4) identifies precisely its behavioral classes, so CO.01 supplies minimality. If one fixed initial state is specified instead, restrict to its reachable image; that may give fewer states.

Since `P` has column rank `r`, the image `L` has full rank in `O^r`. Let its Smith exponents be `s₁,…,s_r≥0`. An integral invertible coordinate change identifies `L` with the row lattice `⊕_i π^(s_i)O` and preserves `π^nO^r`. Hence

$$
\boxed{|Q_n|=q^{\sum_{i=1}^r\max(n-s_i,0)}}.
\tag{CO4.6}
$$

For `n≥max_i s_i`, this becomes `log_q|Q_n|=rn−Σ_i s_i`. Modes below their first detectable precision contribute no states; each subsequently resolved residue digit contributes its actual information cost. This formula counts states, not a runtime or compression ratio against an optimized implementation.

For exact `O`-valued observations, the contextual quotient is `L`. Over the fraction field with all `K^d` initial states, the least dimension of a linear realization is `r`: every sufficient linear encoding must have kernel contained in the annihilator of `D`, which has codimension `r`; `x↦xP` attains that dimension.

Completeness gives the compatible reconstruction

$$
L\ \cong\ \varprojlim_{n\ge1}L/(L\cap\pi^nO^r).
\tag{CO4.7}
$$

Injectivity follows from `∩_n π^nO^r=0`. For surjectivity, compatible cosets are nested nonempty closed subsets of the compact lattice `L`; their intersection is nonempty and uniqueness follows from injectivity. Compactness holds because `O` is complete with finite residue field and `L` is a finite free lattice. The actions on the inverse limit are the compatible finite quotient actions. Unlike CO.02's horizon approximations, these are already full-context transition quotients at each precision.

### Worked example over the 2-adic integers

Take state `(x,y,u,v)∈Z₂^4`, observation `o(x,y,u,v)=x`, and two actions

$$
T_0(x,y,u,v)=(x+4y,y,v,u),
\qquad
T_1(x,y,u,v)=(x,x+y,u+v,v).
\tag{CO4.8}
$$

The last two coordinates evolve but never affect any future observation. The first coordinate alone is insufficient at precision at least three bits: `(0,0,0,0)` and `(0,1,0,0)` currently agree, yet action `0` yields outputs `0` and `4` modulo `8`.

The detector module is exactly

$$
D=Oe_1+O(4e_2).
$$

It contains the current detector `e₁`; subtracting that detector from the detector after action `0`, `e₁+4e₂`, gives `4e₂`. Both generators remain in this module under both action matrices. This proves both inclusions and gives rank `r=2`. The encoding and reduced transitions are

$$
h(x,y,u,v)=(x,4y)=(x,z),
\qquad
U_0(x,z)=(x+z,z),
\qquad
U_1(x,z)=(x,4x+z).
\tag{CO4.9}
$$

Direct substitution verifies `h∘T_a=U_a∘h`. The image is `L=O×4O`, with Smith exponents `(0,2)`. Its exact minimal precision-state count is therefore

$$
\boxed{|Q_n|=2^{\,n+\max(n-2,0)}}.
\tag{CO4.10}
$$

The current output and the output after action `0` already determine `(x,4y)` at every precision. Thus the one-step horizon remains sufficient as precision increases. At one and two bits the second mode is entirely unobserved. From three bits onward its available residue digits matter.

The independent finite checker enumerates all four-coordinate states modulo `2^n`, runs actual partition refinement using the two original transitions and current output, and only then compares the resulting classes with the proposed encoding. It also checks transition intertwining for every enumerated state and refuses the current-output-only candidate at three bits.

| Precision `n` | Enumerated ambient states | Current-output classes | Exact future-behavior classes | Strict partition refinements |
|---|---:|---:|---:|---:|
| 1 | 16 | 2 | 2 | 0 |
| 2 | 256 | 4 | 4 | 0 |
| 3 | 4,096 | 8 | 16 | 1 |
| 4 | 65,536 | 16 | 64 | 1 |

These are executed exact finite instances, recorded in [observation_results.json](../evidence/observation_results.json), using [verify_observation.py](../tests/verify_observation.py). They are not timing claims, a proof of the all-precision formula by enumeration, or evidence for an unrestricted rendering speedup.

## CO.05 — Effective finite observations, eventual constancy, and undecidability

For a program code `c`, fixed input `i`, and natural-number budget `n`, define

$$
b_c(n)=\operatorname{isSome}(\operatorname{evaln}(n,c,i)).
\tag{CO5.1}
$$

Here `evaln` is Mathlib's bounded evaluator for `Nat.Partrec.Code`. Its budget is that evaluator's bound; it is not asserted to count Turing-machine instructions. Every `b_c(n)` is a Boolean value computed by a total primitive-recursive function of the code, input, and budget.

**Checked facts.** Bounded evaluation is sound and complete relative to partial evaluation. Therefore

$$
\forall n,\ b_c(n)=\mathrm{false}
\iff \operatorname{eval}(c,i)\text{ is undefined}.
\tag{CO5.2}
$$

Once `b_c(n)` is true, it remains true at every larger budget. Every resulting stream is eventually constant: if evaluation is undefined it is always false; if evaluation returns a result, completeness supplies a successful budget and persistence supplies an all-true tail. These statements are checked by `all_false_iff_not_dom`, `boundedObservation_persistent`, and `boundedObservation_eventually_constant`.

Nevertheless, for every fixed input `i`,

$$
\neg\operatorname{ComputablePred}
\bigl(c\mapsto\forall n,\ b_c(n)=\mathrm{false}\bigr).
\tag{CO5.3}
$$

**Proof.** An effective decision procedure for the displayed predicate would decide nontermination by (CO5.2). Negating its result would decide termination, contradicting Mathlib's halting theorem. `not_computable_all_false` checks this reduction. The claim is about effective computability of the predicate, not the absence of a classical `Decidable` instance supplied by choice.

Applying CO.02's stream observation system, recognizing whether the stream `b_c` is contextually equivalent to the zero stream is therefore noncomputable from the program code. Every individual finite observation remains executable. Inequivalence can be witnessed by a successful finite budget, while failure to find such a budget does not certify equivalence.

**Finite existence does not ensure effective acquisition, written consequence.** Every stream in this particular family is eventually constant, so the set of its shifted tails is finite. Each individual stream consequently has a finite exact realization. Yet no algorithm can return a correct explicit finite transition graph with an initial state and output for every code in the family. If one could, finite graph reachability would decide whether any reachable state outputs true, deciding termination. This concerns any correct finite realization, not just a minimal one. A proof of eventual constancy supplies an existential statement without a uniform computable stabilization bound.

The obstruction does not apply indiscriminately to structured fragments. An explicit finite transition system can be minimized. A verified plateau supplies a stopping certificate. A generated finite free detector module supplies CO.03's rank horizon. A supplied invariant lattice supplies an algebraic closure obligation. Such hypotheses are the reason finite checking is sufficient in those cases; they cannot be inferred merely from the existence of some finite representation.

**Gödel boundary, written and conditional.** Let `T` be a consistent, computably axiomatized theory strong enough for the usual second-incompleteness theorem and its derivability conditions. A program can enumerate `T`-proofs and halt when it finds a contradiction. Its bounded-observation stream is identically false exactly when `T` is consistent. With the standard arithmetization, a proof within `T` of that universal equality would prove `Con(T)`, which the second-incompleteness theorem prohibits under the stated hypotheses. This argument is not formalized in the companion Lean module.

Turing's result is an algorithmic impossibility across all codes. Gödel's result concerns the limitations of a fixed formal theory satisfying specific assumptions. They do not say that a stronger theory cannot prove a particular claim, that every concrete contextual question is undecidable, or that finite certificates have no value. They distinguish correctness, provability, and effective discovery. The present project makes progress by proving exact claims in specified structural classes, not by treating these distinctions as alternate names for the same object.

## FI.05 successor bridge — valued separation with actual factored trace tests

The new `ValuedSeparation.lean` connects the existing shared-probe hull to scalar valuation observations while preserving the module's internal correlations. It is relevant to FI.05 and the future OC.01–02 formalization, but is not a sixth CO record.

First, let `R` be a PID, let `K` be its fraction field, let `V` be a `K`-vector space, and let `M⊆V` be a finitely generated `R`-submodule. The checked separation statement is

$$
x\in M\iff
\forall f:V\to_K K,\ \exists y\in M,\ f(y)=f(x).
\tag{FIS.1}
$$

The witness `y` may depend on `f`. The forward implication is immediate. For the converse, first separate an `x` outside the `K`-span of `M`. Inside that span, an `R`-basis of the torsion-free finite module is `K`-independent; its coordinate functionals, extended to `V`, detect a nonintegral coordinate. The proof constructs the basis from finite generation and PID assumptions. No full ambient rank, finite-dimensional ambient space, or sandwich by `π^e` is assumed. Zero and rank-deficient source modules are included.

For the valuation ring of an additive valuation, under the explicit PID hypothesis, this becomes the following statement. The companion additive formalization uses `v : K → WithTop ℚ`, meaning rational values together with genuine positive infinity:

$$
x\in M\iff
\forall f\ \exists y\in M,\ v(f(y))\le v(f(x)).
\tag{FIS.2}
$$

A failed membership has an actual functional with `v(f(x))<v(f(y))` for every `y∈M`. The value at zero is genuine infinity, represented by `WithTop`, not a finite sentinel. The proof works through scalar-image membership and scaling; it does not trust a minimum-value oracle.

For finite rectangular matrices and finitely generated operator modules `S`, the existing hull is defined by equality of actual shared-probe images. Separation applied to `XS`, followed by the matrix representation of each scalar functional, proves

$$
A\in\operatorname{Ref}_k(S)\iff
\forall X\in K^{k\times a}\ \forall Y\in K^{b\times k},\
\exists B\in S:\
v(\operatorname{tr}((YX)B))\le
v(\operatorname{tr}((YX)A)).
\tag{FIS.3}
$$

This is `mem_probeHull_iff_factored_valuation`. Both factors of the test are actual matrices. The rows of `X` act on a single operator `B`; there is no independent source choice per row. The source witness may depend on the whole test. The companion `probeEquiv_iff_factored_valuation_profiles` characterizes probe equivalence by agreement of every threshold question

$$
\exists B\in S:\ v(\operatorname{tr}((YX)B))\le t
$$

with the corresponding question for the second module, for all `X,Y,t`. This preserves cancellation and the correlations visible to the specified shared `k`-row probes. It does not assert full operator-module equality for an insufficient probe count.

A matrix of the displayed factor form has rank at most `k`; conversely every matrix of rank at most `k` admits such a factorization over a field. The general mathematical fact motivates FI.05, but the new formal statements deliberately use the explicit factors. The separate formal rank-predicate bridge is still open. So are the complete normalized-dual direction theorem, the residue-lifting theorem, and the rank-metric optimality construction in OC.01–02. The zero-probe hull correction remains in force: zero probe rows give no entry bound; positive probe count is needed for that boundedness consequence.

## Attribution, reproduction, and next proof obligations

The behavioral quotient and minimal-realization principles are classical automata and coalgebra theory. Relevant author sources are Jan Rutten, [*The Method of Coalgebra*](https://www.cs.cornell.edu/courses/cs4810/2022sp/Handouts/Rutten.pdf), especially stream systems and deterministic automata, and Bart Jacobs, [*Introduction to Coalgebra*](https://www.cs.ru.nl/B.Jacobs/CLG/JacobsCoalgebraIntro.pdf). Compact reconstruction from finite discrete observations is related to the [Stacks Project's profinite-space characterization](https://stacks.math.columbia.edu/tag/08ZW); closed fibers and transition compatibility must still be checked in the actual application. The local-module horizon uses [Nakayama's lemma](https://stacks.math.columbia.edu/tag/00DV), already formalized in the project's `Horizon` module. Smith normal form and observable quotient spaces are standard algebraic ingredients. The [finite torsion-free PID module theorem](https://stacks.math.columbia.edu/tag/0AUW) and [completion construction](https://stacks.math.columbia.edu/tag/00M9) specify the algebraic conventions; Sutherland's [Lecture 4](https://math.mit.edu/classes/18.782/2023sp/LectureNotes4.pdf) and [Lecture 5](https://math.mit.edu/classes/18.782/2023sp/LectureNotes5.pdf) give the inverse-limit and valuation conventions for p-adic numbers.

The computability attribution is A. M. Turing, [*On Computable Numbers, with an Application to the Entscheidungsproblem*](https://theory.stanford.edu/~trevisan/cs172-07/turing36.pdf). The conditional proof-theoretic discussion refers to Kurt Gödel, [*On Formally Undecidable Propositions of Principia Mathematica and Related Systems I*](https://academic.oup.com/book/55022/chapter-abstract/422805355), and the standard derivability-condition formulation of the second incompleteness theorem, discussed precisely by [Kurahashi, A note on derivability conditions](https://arxiv.org/abs/1902.00895). The Lean module imports Mathlib's actual halting result, not a custom axiom for either theorem.

Individual module builds can be run from `formal/`:

```sh
lake build SpectralCertificates.ContextualObservation
lake build SpectralCertificates.ObservableSpan
lake build SpectralCertificates.ObservationBarrier
lake build SpectralCertificates.ValuedSeparation
```

The independent worked-example check runs from the repository root:

```sh
python tests/verify_observation.py
```

Next obligations are concrete: construct the detector lattice and its equivariant interpretation from supplied integral matrices; prove the finite actual-basis acquisition; formalize the Smith-state count and compatible completion; complete FI.05's rank-factorization bridge; then prove OC.01 normalized directions and OC.02 residue lifting. The checked statements, written corollaries, independent finite checks, and novelty review should retain separate statuses throughout those steps.
