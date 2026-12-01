# Conditional research, exact boundaries, and contextual reuse

This note gives research a precise consequence calculus. A corpus supplies established facts; conditional theorems supply rules; an unresolved target is represented by its remaining sufficient conditions. Establishing one condition can then simplify many targets, and an interface may be compressed when every permitted future query is preserved.

The construction does not decide arbitrary mathematical truth or promise successful discovery. Its finite computations concern an explicitly supplied vocabulary and rule collection. These are classical foundations assembled into this project's source-bound interfaces; no foundational novelty is claimed.

## RC.01 Certified rules, least closure, and conservative extension

Let $F$ be a type of fully specified facts, $C\subseteq F$ a corpus, and $R$ a collection of rules
$$
 r=(\Gamma_r,q_r),\qquad \Gamma_r\subseteq F\text{ finite}.
$$
The rule means that every premise in $\Gamma_r$ jointly suffices for $q_r$. A fact's meaning can include parameters, sources, witnesses and observation interfaces; a short textual label alone does not establish those meanings.

Write $R;C\vdash q$ for a finite derivation built from two constructors: a member of $C$, or a rule in $R$ together with derivations of all its premises. Given an interpretation $I:F\to\mathrm{Prop}$, define
$$
 \operatorname{Sound}(I,R)
 \iff \forall r\in R,\quad
       (\forall p\in\Gamma_r, I(p))\Rightarrow I(q_r).
$$

**Soundness.** If $\operatorname{Sound}(I,R)$, every fact in $C$ satisfies $I$, and $R;C\vdash q$, then $I(q)$. Induction on the finite derivation proves the assertion. The semantic proofs of the rules and initial facts are hypotheses of this theorem, never consequences of a metadata admission flag.

Define $\operatorname{Cl}_R(C)=\{q:R;C\vdash q\}$. It is the least rule-closed set containing $C$, is monotone in both seeds and rules, and satisfies
$$
 \operatorname{Cl}_R(\operatorname{Cl}_R(C))=\operatorname{Cl}_R(C).
$$
Cut replaces every assumed seed by its actual derivation. Derivability is also equivalent to truth in **every** interpretation validating the rules and corpus: use the closure itself as the interpretation for the reverse implication. This completeness statement does not assert completeness for one particular mathematical interpretation.

For finite $R,C$, set
$$
 X_0=C,\qquad
 X_{n+1}=X_n\cup\{q_r:r\in R,\ \Gamma_r\subseteq X_n\},\qquad
 W=C\cup\{q_r:r\in R\}.
$$
Every stage lies in $W$, so strict growth cannot continue indefinitely. A plateau persists, and
$$
 X_{|W|}=X_{|W|+1}=\operatorname{Cl}_R(C).
$$
Only finite rules and seeds, together with decidable fact equality, are needed; the ambient type $F$ may be infinite. This bounds saturation of a supplied corpus, not acquisition of new theorems. With no seeds and no empty-premise rules, circular implications produce no facts.

**Conservative macros.** Let $R'$ be added rules, each $\Gamma\Rightarrow q$ already having an old derivation $R;\Gamma\vdash q$. Then, for every corpus and target,
$$
 R\cup R';C\vdash q\iff R;C\vdash q.
$$
Expand each macro using cut. A macro that additionally relies on a fixed corpus must retain those premises or explicitly retain that corpus restriction. Separately certified new rules preserve semantic soundness, including at unions of development stages, but may enlarge the consequences accessible to the old finite calculus.

These statements follow the classical least-fixed-point account of logic programs [1]. Their Lean declarations are in `SpectralCertificates.ResearchCalculus`: `semantic_soundness`, `cut`, `closure_least`, `closure_idempotent`, `semantic_completeness`, `sound_union`, `sound_iUnion`, `derived_extension_conservative`, `no_derivation_without_base`, `support_horizon`, `finite_derivability`, `finite_closure`, and `decideDerives_correct`.

## RC.02 Minimal conditional boundaries and their algebra

Let $P\subseteq F$ be a finite palette of optional premises. Let $\operatorname{Good}(A)$ be a monotone predicate on finite premise sets: $A\subseteq B$ and $\operatorname{Good}(A)$ imply $\operatorname{Good}(B)$. The consequence instance is
$$
 \operatorname{Good}(A)\iff R;C\cup A\vdash q.
$$
Define its minimal supports inside $P$ by
$$
 \mathcal S_P(\operatorname{Good})=
 \{A\subseteq P:\operatorname{Good}(A),\quad
                 \forall D\subsetneq A,\neg\operatorname{Good}(D)\}.
$$
For a family $\mathcal S$, write
$$
 \operatorname{Accept}(\mathcal S,B)
 \iff\exists A\in\mathcal S,\ A\subseteq B.
$$

**Exact boundary theorem.** For every $B\subseteq P$,
$$
 \operatorname{Good}(B)
 \iff\operatorname{Accept}(\mathcal S_P(\operatorname{Good}),B).
$$
If $B$ succeeds, choose a successful subset of minimum cardinality. Any proper successful subset would contradict minimality. The converse follows by monotonicity.

This family is finite and is an inclusion antichain. It is the unique antichain of subsets of $P$ with those query answers. Indeed, equality of answers makes each member of one antichain contain a member of the other, which contains a member of the first; antichain minimality forces all three to coincide.

The empty family means that no allowed extension succeeds. The empty **member** means that the target already succeeds without optional premises. Alternatives $\{\{p\},\{r\}\}$ do not manufacture an empty member.

For finite families, let $\operatorname{Min}$ discard strict supersets of retained members. Define
$$
 \mathcal A\oplus\mathcal B=\operatorname{Min}(\mathcal A\cup\mathcal B),\qquad
 \mathcal A\otimes\mathcal B=
 \operatorname{Min}\{a\cup b:a\in\mathcal A,b\in\mathcal B\}.
$$
Evaluation turns these operations into OR and AND. Shared premises occur once in a union. The identities are $0=\varnothing$ and $1=\{\varnothing\}$. Discarding a dominated superset changes no future assumption query: its smaller retained support already suffices whenever the larger one does. This is positive Boolean provenance, with canonical minimal terms [2].

**Newly established conditions.** For $K\subseteq P$, first form the raw residual
$$
 \mathcal S\setminus K=\{A\setminus K:A\in\mathcal S\}.
$$
For every $B\subseteq P$,
$$
 \operatorname{Accept}(\mathcal S_P(\operatorname{Good})\setminus K,B)
 \iff\operatorname{Good}(K\cup B).
$$
The proof is $A\setminus K\subseteq B\iff A\subseteq K\cup B$. Minimizing the raw residual gives the canonical boundary for the remaining problem. Thus a newly proved condition can update all relevant conditional interfaces while preserving their answers. This formula assumes the same predicate and rule/source scope; it does not handle an arbitrary change of theory by subtraction alone.

**Revocation.** For any finite deletion set $D$,
$$
 \neg\operatorname{Good}(P\setminus D)
 \iff \forall A\in\mathcal S_P(\operatorname{Good}),\ A\cap D\ne\varnothing.
$$
Minimal deletion sets yielding failure are therefore minimal hitting sets. If $\operatorname{Good}(P)$ initially holds, these are exactly the minimal revocations that destroy the attained target. An empty support prevents such destruction; an empty support family means the target was already unreachable within the palette.

For example, let $P=\{u,v,w\}$ and let success mean that $w$ is established or both $u,v$ are established. The boundary is $\{\{w\},\{u,v\}\}$. After establishing $u$, the remaining boundary is $\{\{w\},\{v\}\}$. Starting with every optional premise, the minimal destructive revocations are $\{w,u\}$ and $\{w,v\}$. These are exact conditional answers; they do not assert that either remaining acquisition is feasible.

The Lean namespace `SpectralCertificates.ResearchBoundary` proves `minimal_support_exists`, `supports_correct`, `consequence_supports`, `supports_antichain`, `supports_finite`, `antichain_unique`, `empty_support_iff`, `accepts_union`, `accepts_product`, `accepts_residual`, `residual_supports_correct`, and `revocation_iff_hits`. The OR/AND and residual lemmas concern raw families; normalization follows from the written finite-minimality argument. No standalone normalized-provenance implementation theorem is asserted here.

## RC.03 The boundary is an exact contextual interface

Take states to be finite sets $K$ of established conditions. An action is any batch $B\subseteq P$, with
$$
 T_B(K)=K\cup B,\qquad o(K)=\operatorname{Good}(K).
$$
The state need not itself be a subset of $P$; $P$ restricts future additions. A finite word of batches reaches $K$ united with their union. Hence CO contextual equivalence is exactly
$$
 K\sim L
 \iff\forall B\subseteq P,\quad
       \operatorname{Good}(K\cup B)\iff\operatorname{Good}(L\cup B).
$$
Define
$$
 \operatorname{FutureBoundary}(K)
 =\mathcal S_P\bigl(B\mapsto\operatorname{Good}(K\cup B)\bigr).
$$

**Context characterization.** If $\operatorname{Good}$ is monotone, then
$$
 \operatorname{FutureBoundary}(K)=\operatorname{FutureBoundary}(L)
 \iff K\sim L.
$$
The exact boundary theorem converts boundary equality to equality of all future answers. Antichain uniqueness supplies the reverse direction. These are `run_batches`, `batch_equivalent_iff`, and `future_boundary_characterizes` in `ResearchBoundary`.

Together with CO's quotient contract, this identifies a minimal sufficient state representation for the declared observation and action interface. On its realized image, a batch updates the boundary by taking set differences with that batch and minimizing. Observation is acceptance of the empty set. This mathematical realization is not a claim that the Python prototype already constructs the quotient automaton.

**Cost-preserving reuse.** More generally, suppose two states are contextually equivalent under the same total action system and observation. Give each action a fixed cost $c(a)\in\mathbb N$, independent of state, and a word the sum of its action costs. The two states have exactly the same successful words, attainable successful costs, and optimal successful words. Proof: the same word has equal observations and identical cost from both states. The checked declarations are `equivalent_success`, `equivalent_attainable_costs`, and `equivalent_optimal`.

This theorem does not identify arbitrary states with the same current result. Nor does it preserve state-dependent costs, available actions, shared resources, or future targets omitted from the observation. Such features must be included in a stronger interface before quotient reuse is justified.

## RC.04 Finite cost planning and source-bound replay

For independent primitive acquisitions with fixed nonnegative prices $c_p$, the least remaining cost is
$$
 \min_{A\in\mathcal S_P(\operatorname{Good})}\sum_{p\in A}c_p,
$$
with value infinity for an empty support family. This written optimization claim assumes every primitive in the selected support is actually obtainable at its declared price. Conditional sufficiency alone supplies neither attainability nor an effort estimate.

Sharing defeats naive addition of separately optimized prerequisites. Suppose acquiring $e$ costs 10 and derives both $a,b$, while separate acquisitions for $a$ and $b$ each cost 6. If both are needed for the target, the optimal shared route costs 10; adding independent subgoal optima gives 12. Support unions retain the shared premise.

The reference module [research_calculus.py](../src/research_calculus.py) implements a different, explicit model: an admitted rule application is an action with a nonnegative integer cost. A state is the accumulated fact set; an enabled action adds its conclusion. `minimum_plan` uses Dijkstra search over these states. Applications whose conclusions are already present can be omitted because they change no future capability and have nonnegative cost. Every remaining path strictly increases the fact set.

**Written correctness argument.** The supplied palette determines a finite directed graph with nonnegative edge costs. Dijkstra's settled-distance invariant therefore makes the first removed target state minimum-cost among all successful plans in that graph. Omitting no-op edges preserves the optimum. This proves the algorithmic design under the stated model; it is not yet a Lean proof of the Python implementation. Worst-case state search is exponential.

Search reports `found`, `unreachable_in_palette`, or `unresolved` when a supplied expansion cap is reached. Finite exhaustion concerns this palette only. The separate `replay` checks the requested target, initial facts, admitted applications, available premises, declared per-step costs, total cost, and digests binding the supplied problem and rule snapshots. Replay establishes symbolic feasibility and the reported sum, **not global optimality**.

Sources, statements, rules, and contracts have explicit descriptors. The caller must supply current source snapshots; hashes bind supplied data and do not independently authenticate actual source bytes or mathematical truth. Candidate rules are excluded even when their premises are present. An `admitted` descriptor remains an external semantic assumption until connected to genuine proof authority.

`minimal_supports` exhausts optional subsets by increasing cardinality, pruning supersets of discovered supports. A capped result retains individually minimal supports but marks their completeness unresolved. The dedicated [reference tests](../tests/verify_research_calculus.py) exercise independent finite planning/support enumeration, shared capabilities, candidates, caps, and damaged certificates. These executable checks are separate from a Python-to-Lean correspondence theorem, which remains open. No timing or general discovery-performance claim follows.

## RC.05 Research architecture, transfer, and remaining scope

The resulting architecture has three distinct mathematical roles. The corpus records established propositions. Checked conditional rules compose them. Minimal boundaries represent outstanding sufficient conditions and change as premises are established. Discovery proposes new rules, representations, or witnesses; admission still requires the relevant semantic proof. A circular candidate graph cannot supply that proof.

**Interface transfer.** Let $\phi:F\to F'$ translate facts from rules $R$ to rules $S$. Suppose each source rule has a target derivation
$$
 S;\phi[\Gamma_r]\vdash\phi(q_r).
$$
Then
$$
 R;C\vdash q\quad\Longrightarrow\quad S;\phi[C]\vdash\phi(q).
$$
Induction on the source derivation, using cut, proves `ResearchCalculus.derivation_transport`. Injectivity is unnecessary; preservation of each translated rule is essential. Translated supports are sufficient, but completeness requires a separate reflection theorem.

For this project, facts can refer to actual detector generators, integral coefficient domains, tagged spans, precision ideals, and shared-probe operator contracts. CO's horizon can be used only after its finite-free/equivariance hypotheses are supplied. FI's $k$-probe evidence can serve consumers proved to depend on that interface. It does not become full operator equality or permission for larger probes.

Witness identity is indispensable:
$$
 (\exists x,P(x))\land(\exists x,Q(x))
 \not\Rightarrow\exists x, P(x)\land Q(x).
$$
Take $P(x)$ to mean that a Boolean is false and $Q(x)$ that it is true. `independent_witness_breaker` checks this counterexample. A common source, lattice, chart, or uncertainty witness must be retained or justified by a compatibility premise. Logical support sets do not replace the signed operator algebra inside those certificates.

Nor does a sufficient support prove joint feasibility. Contradictory optional premises may imply a target vacuously. A practical acquisition model must respect consistency and actual availability; unknown experimental outcomes need an explicit branching semantics absent from the current prototype.

**Extension and refinement.** A conservative macro preserves closure and the old contextual quotient. An independently certified new rule can change both. With empty corpus, restrict premise states to subsets of $\{p\}$, where $p\ne g$. If no old rule derives $g$, these states are indistinguishable for that target; adding $p\Rightarrow g$ distinguishes $\{p\}$ from the empty state. The compressed boundary must therefore retain its rule, source, target and future-action scope. Rebuilding or a checked transfer theorem is necessary when that scope changes.

**Size limitation.** An $O(mk)$-size Horn counter circuit can derive “at least $k$ of $m$ optional premises,” for $1\le k\le m$. Use a seed $t_{0,0}$, propagation rules $t_{i,j}\Rightarrow t_{i+1,j}$, and increment rules $\{t_{i,j-1},p_{i+1}\}\Rightarrow t_{i+1,j}$ over the valid counter indices. Induction identifies $t_{i,j}$ with at least $j$ selected premises among the first $i$. The target $t_{m,k}$ has every $k$-element subset as a minimal support, giving $\binom mk$ supports. Exact explicit boundaries can therefore be exponentially large. Symbolic provenance or decision diagrams are alternative representations, with their own correctness and cost obligations.

The abstraction perspective is classical [3], and Datalog with equality saturation already combines incremental reasoning, congruence and conditional rewriting [4]. The present contribution is a precisely scoped project integration, not a claim that these foundations were newly discovered.

| Record | Existing formal/executable coverage | Further obligation |
|---|---|---|
| RC.01 | Abstract rule soundness, cut, transfer, conservative extension, finite saturation and Boolean derivability | Bind actual source theorem certificates to the concrete rule loader |
| RC.02 | Exact support representation, uniqueness, raw operations, residual queries and revocation | Verified normalized support constructor and its implementation bridge |
| RC.03 | Exact `futureBoundary` characterization; state-independent cost and optimum transfer | Executable quotient construction for the chosen research model |
| RC.04 | Exact finite Python reference and adversarial tests; written search argument | Lean verification of constructor, parser/replay, and optimality certificate |
| RC.05 | Checked derivation transport and shared-witness breaker | Concrete CO/FI adapters, semantic admission, and extension/refinement checks |

The active proof ledger and retained transcripts determine compilation and axiom status. This table separates available lemmas from the additional system contracts; compiling those lemmas does not close every obligation in their row.

### Primary references

1. M. H. van Emden and R. A. Kowalski, [The Semantics of Predicate Logic as a Programming Language](https://www.doc.ic.ac.uk/~rak/papers/kowalski-van_emden.pdf), 1976.
2. T. J. Green, G. Karvounarakis and V. Tannen, [Provenance Semirings](https://web.cs.ucdavis.edu/~green/papers/pods07.pdf), 2007; positive Boolean provenance and finite distributive lattices.
3. P. Cousot and R. Cousot, [Abstract Interpretation: A Unified Lattice Model for Static Analysis of Programs by Construction or Approximation of Fixpoints](https://www.di.ens.fr/~cousot/COUSOTpapers/POPL77.shtml), 1977.
4. Y. Zhang et al., [Better Together: Unifying Datalog and Equality Saturation](https://effect.systems/doc/pldi-2023-egglog/paper.pdf), 2023.
