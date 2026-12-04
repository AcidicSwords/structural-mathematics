# Goal-directed consequence slicing and optimality certificates

**Research continuation — 2026-12-04.** Source contract: `src/research_calculus.py`, `math/RESEARCH_CALCULUS.md` RC.01–04, `formal/SpectralCertificates/ResearchBoundary.lean` and `ResearchPlanCertificate.lean` in `AcidicSwords/structural-mathematics`. The existing calculus already defines admitted finite Horn rules, persistent facts, finite Dijkstra plans, minimal supports and replay. The result here is a **conservative integration**: an exact bidirectional goal slice, discovered action obstructions, a compositional cut-to-Bellman-potential certificate, and an executable independent checker. Standard ingredients are query-driven Datalog, planning landmarks, shortest-path dual potentials and finite-state planning. No claim that any one ingredient is new.

## 1. Types and consequence contract

Let `F` be a finite set of **fact identifiers**. A rule `a` consists of a finite premise set `P_a ⊆ F`, a conclusion `q_a ∈ F`, and a declared price `c_a ∈ ℕ`. Only *admitted* rules are available. Rule soundness is an external hypothesis about the actual facts; the label `admitted` is not a proof. States are subsets `S ⊆ F`. A rule is enabled if `P_a ⊆ S` and updates the state to `T_a(S)=S∪{q_a}`. Facts cannot be deleted, and a rule's price is independent of the state. A successful word starts at `S₀` and ends containing the goal `g`. Its cost is the sum of executed action prices. Every finite word is checked in chronological order.

All conclusions below are statements about this **finite symbolic model**; they do not infer that a hard theorem is actually true or that a particular proof method will be discovered. The input grammar excludes negative prices, side-effectful actions, and implicit alternatives.

## 2. Theorem G.01 — backward source closure is an exact goal-directed simulation

Define `B_g` as the least subset of facts satisfying:

```
g ∈ B_g,
q_a ∈ B_g  ⇒  P_a ⊆ B_g          for every admitted a.
```

Let `π(S)=S∩B_g`. Whenever `q_a∈B_g` and `a` is enabled at `S`, the same action is enabled at `π(S)` and

```
π(T_a(S)) = T_a(π(S)).
```

Whenever `q_a∉B_g`, then `π(T_a(S))=π(S)`. Moreover `g∈S ⇔ g∈π(S)`.

**Proof.** In the first case each premise is in `B_g` by backward closure and in `S` by enabling, hence in the intersection. Insert/intersection commute because the inserted element belongs to the slice. In the second case the inserted element lies outside the slice, so its intersection is unchanged. The goal is in the slice by definition. Induct on a full source word and delete steps of the second kind to obtain a legal projected word with the same target result; the projected cost cannot exceed the original because every skipped price is nonnegative. Conversely every projected word is a legal source word from the original seed by persistence of facts. Thus

```
minimum_cost_full(S₀,g) = minimum_cost_sliced(S₀∩B_g,g).
```

This is an **optimal-cost equivalence**, not an assertion that individual word histories or all historical path costs agree. If an action outside the slice is arbitrarily required as a physical event, its omission may be invalid; that action must then be represented in the source grammar.

### Forward attainability

Let `C(S₀)` be the least Horn closure of `S₀` under the admitted rules. It is an exact positive reachability certificate: `g∉C(S₀)` iff no legal plan reaches `g`. If `g` is attainable, restricting the backward slice to `B_g∩C(S₀)` and retaining rules with their premises/conclusions inside that intersection preserves every source-reachable goal plan. **Proof:** every reached fact lies in the forward closure, and every rule needed for the goal lies in the backward closure. This restriction is promised relative to the fixed initial `S₀`; it is not universally valid for arbitrary future inserted facts.

Complexity of both fixed-point constructions: `O(|F| |A| p)` under straightforward scanning, with `p` the largest premise count, without enumerating any fact subsets. The subsequent optimal planning search can still be exponential in `|B_g∩C(S₀)|`.

## 3. Theorem G.02 — a missing-rule cut is a universal obligation

For a set `C⊆A` of admitted rules, write `Reach_{A\C}(S)` for the least Horn closure starting at `S` without using any rule in `C`. Define the obstruction

```
b_C(S)=1 if g∉Reach_{A\C}(S),
       0 otherwise.
```

If `b_C(S₀)=1` and the full goal is reachable, `C` is a **mandatory action cut**: every successful plan from `S₀` uses at least one action of `C`. This follows by contradiction: a successful word avoiding `C` would be a derivation entirely in `A\C`.

Importantly, if an action `a∉C` is enabled at `S`, then `b_C(T_a(S))=b_C(S)` whenever `b_C(S)=1`: if the goal were reachable after an allowed move outside `C`, prepending that move would make it reachable beforehand. Hence a blocked value can drop from 1 to 0 **only through an action belonging to the cut**. This is a local, testable law.

### Theorem G.02A — every no-answer has a source-checkable obstruction

For a fixed admitted rule set `R`, source facts `S₀` and target `g`,

```
g is not derivable from S₀
  ⇔  ∃ Z⊆F: S₀⊆Z, g∉Z, and
      ∀a∈R: P_a⊆Z ⇒ q_a∈Z.
```

**Proof.** If such a `Z` exists, induction on the length of any legal sequence shows every attained fact remains in `Z`; hence no sequence derives `g`. Conversely, if `g` is underivable, take `Z` to be the least Horn closure of the seeds. It contains the seeds, is closed under every admitted rule, and excludes `g`. The original repository's `ResearchCalculus.closure_closed` and `semantic_soundness` are sufficient to kernel-check both directions in `GoalConsequence.lean`.

This is a useful dual to successful plan replay: **a goal either has an actual rule-sequence witness, or has an invariant certifying impossibility within the finite admitted palette**. The certificate is not a statement about unconstrained mathematical truth; a newly admitted rule can invalidate it. A witness can be normalized to at most `|F\S₀|` nonredundant additions in the persistent-fact model. A negative certificate is at most `|F|` facts plus the rule/closure checks. Both are polynomially verifiable, although minimum-price planning can be hard.

For each action cut `C`, the same invariant is checked using only rules outside `C`. This is why a missing cut is a genuine obstacle, not an unsolved search branch.

## 4. Theorem G.03 — cut packs become Bellman potentials

Choose certified cuts `C₁,…,C_h` and nonnegative integer weights `λ_i`. Require the **shared-price budget**

```
∀a∈A,  ∑_{i:a∈C_i} λ_i ≤ c_a.       (P)
```

The budget forbids double-charging an action that satisfies several cuts. Define the potential

```
H(S)=∑_{i=1}^h λ_i b_{C_i}(S).
```

Then for every enabled rule `a`:

```
H(S) ≤ c_a + H(T_a(S)).              (B)
```

**Proof.** For each `i`, the indicator `b_{C_i}` can decrease on a step only if that step uses a rule in `C_i`. Therefore

```
λ_i b_{C_i}(S) − λ_i b_{C_i}(T_a(S))
≤ λ_i · [a∈C_i].
```

Sum over `i` and apply the shared-price budget (P). This proves (B). If the state already contains `g`, then `H(S)=0` because the empty continuation reaches the goal without any cut.

For any successful word `w` of total price `c(w)`, telescope (B) along the entire execution:

```
H(S₀) ≤ c(w).
```

Because each cut is mandatory at `S₀`, `H(S₀)=∑_i λ_i`. If a source-replayable witness attains exactly that price, it is **globally minimum cost over all legal words**. The proof of optimality does not require enumerating a single competing word. The certificate consists of each cut's failed Horn closure, the allocation (P), and the replayable successful word.

### A theorem about *where* the optimal route occurs

For a general finite-cost transition system, any `h` satisfying `h(s)≤c(a)+h(T_a s)` and `h=0` on terminal goals bounds every successful word. When a witness `w` has cost `h(S₀)`, every step of that witness must be **tight**: `h(S_j)=c(a_j)+h(S_{j+1})`, because all nonnegative slack terms telescope to zero. Conversely, every legal tight path to a goal attains the lower bound. Hence the optimal route is characterized by a property of its states/operators; the exact claim is conditional on a *feasible potential* and an *attained witness*. An optimal finite walk need not exist on an arbitrary infinite graph or with unbounded negative costs.

## 5. Theorem G.04 — joint cuts strengthen individual obstructions

Any valid plan must hit **every** certified cut. Therefore the minimum cost of an action subset meeting all cuts is another sound lower bound:

```
H_hit = min{ ∑_{a∈U} c_a : ∀i, U∩C_i ≠∅ } ≤ optimum.
```

This bound can be strictly stronger than any nonovercharging linear allocation. It is a weighted hitting-set problem (NP-hard in general); a small interface can be solved exactly, but the existence of a cut family does not guarantee a polynomial optimizer. Conversely, a verified plan with `c(w)=H_hit` is exact. This is a correct integration of *shared premise reuse*: a single action can discharge many obligations while being paid only once.

### Counterexample: three pair purchases

Buy `ab`, `ac`, or `bc` for price 1 each; each purchase grants its two letters through zero-cost derivations. Goal requires `a,b,c`. The minimum plan buys two pairs and costs 2. Each of the three pairs of purchases forms a mandatory action cut. Naively adding their individual price-one bounds gives an invalid price 3 because each purchased item may hit two cuts. The strongest fractional packing assigns weight 1/2 to each cut and yields 3/2, which is still below 2. The integral hitting-set bound returns 2. This is an exact example of why the composition of negative constraints can contain more information than separate scalar bounds, and why the arithmetic domain matters.

## 6. Application: a shared research capability surrounded by irrelevant facts

Use an admitted finite symbolic palette with `seed`, alternatives acquiring `a` and `b` separately at prices 4 and 4, one shared capability `h` priced 5 and two free consequences `h⇒a`, `h⇒b`, then `a∧b⇒goal`. There are 18 additional zero-cost rules producing irrelevant facts, plus one candidate (not admitted) rule that would immediately produce the goal.

The source has 23 declared facts. A full Dijkstra search with a 2,000-state expansion cap returns **unresolved**, because combinations of irrelevant zero-cost facts occupy the frontier before any positive-cost solution. The exact goal slice contains five facts and six admitted relevant rules. Dijkstra on the slice examines only **seven** states and produces the route `shared, reuse_a, reuse_b, finish` at cost 5.

Two source-derived cut certificates suffice:

```
C_a={direct_a,shared},  λ_a=4;
C_b={direct_b,shared},  λ_b=1.
```

Their overlap at `shared` is charged `4+1=5`, precisely its declared price. Each is mandatory: omitting its two listed actions prevents `a` or `b`, respectively, and thus prevents the goal. The attaining four-step plan costs 5, proving **unrestricted optimality within this admitted finite palette** without comparing against the `2^23` abstract fact subsets.

The user of this tool can supply a source-authenticated new fact or rule; the compiler recomputes the forward/backward closures, price allocations and legal plan from the new source digest. It must not treat a source label or a language-model proposal as mathematical warrant. The acquisition prices are declared costs, not estimates of how long actual theorem discovery will take.

### Consequence-relative value of incoming information

For attainable targets, define `Opt(S,g)` as the minimum remaining source-declared price of a successful plan from fact set `S`. If `S⊆T`, every plan from `S` remains executable from `T`, so `Opt(T,g)≤Opt(S,g)`. Thus the *decision value* of learning an admitted fact `f` is `Δ_f(S,g)=Opt(S,g)-Opt(S∪{f},g)≥0` (with suitable treatment of infinite/unreachable cases). The value is defined by changed lawful consequences, not how surprising the new assertion sounds. If `f∉B_g`, then `Δ_f=0` exactly, because the backward closure projects both source states to the same goal-relevant state. The converse does not hold: a fact inside `B_g` can also have zero marginal value under some conditions.

In the shared-capability fixture: acquiring the already supported junk fact changes the optimum from `5` to `5`; receiving `a` as a newly established source fact changes it from `5` to `4`; receiving `h` changes it from `5` to `0`. These are independently replayed source changes, not inferred from language-model confidence. Future information can also change the **operator grammar** by admitting a new rule; then the backward closure and all cut certificates must be recomputed against the changed source digest.

## 7. Relationship to the existing repository and literature

- `RC.01–04` supplies the source-bound rule meanings, antichain of sufficient premises, and state-set Dijkstra. The new code **reuses the exact same Problem, Rule, Plan and replay contracts**; it neither introduces a parallel admission system nor changes the historical proof ledger.
- `CO.01–03`, `ResearchBoundary.lean` and `HankelRealization.lean` justify contextual equality and minimal behavior under a declared future grammar. The slice is goal-specific and price-preserving, not generally the unique smallest quotient.
- `RS.02`, `RankOneGraph.lean` and `SupportingNormal.lean` supply a different but related idea: graph potentials/cycle obstructions replace arbitrary word expansions with local certificates.
- `IG.01–03` demonstrates flow/entropy duality and a signed cancellation boundary; our cut potential concerns worst-case *required cost*, not sums of signed amplitudes.
- The graph `REFLECTION_SCHUR.md` and partition work show how a change in geometry exposes a low-dimensional interaction. Here the geometry is the hypergraph of proof-rule prerequisites and **unavoidable action cuts**.

Known precedents: backward program slicing and Datalog's magic-set transformation; planning landmark and LM-cut admissible heuristics; Bellman's dynamic programming principle and reduced-cost potentials; min-cost proof DAGs with shared subproofs. For example: Zhang et al. `Better Together: Unifying Datalog and Equality Saturation`; Karpas–Domshlak, `Cost-Optimal Planning with Landmarks` (IJCAI 2009); Mohri, `Weighted Automata Algorithms`; Charniak–Husain, `A New Admissible Heuristic for Minimal-Cost Proofs` (AAAI 1991). The proposed contribution is the **source-checked, goal-relative composition of these pieces within the repository's existing conditional proof-calculus**. It is not a claim that the constituent theorems are new to mathematics.

## 8. Honest limits and follow-on

The method is sound for finite **positive Horn** rule systems with persistent facts and nonnegative fixed prices. It preserves the minimum declared acquisition cost, not the cost of a real person's future research time. An unreached target after a capped search is `unresolved`, not impossible. Only a full forward closure excluding the target justifies `unreachable_in_palette`. Candidate rules never become admitted merely because they would shorten a plan.

A cut pack may be loose; an exact hitting set may be exponentially hard; and the goal slice can equal the whole fact set in cyclic, tightly connected problems. The graph of states may remain exponential, and there is no universal polynomial-time theorem for arbitrary mathematical discovery.

Next useful extension: from an actual checked obligation, infer the correct source-typed rule palette automatically (with proof references), then select a proposed inference whose **new discriminator** most changes the certified future boundary. That is a proposal/selection problem; the external checker must still establish the inference before committing it as standing knowledge. The goal is to make each newly learned fact immediately affect both the required conditions and the remaining optimality bounds, without conflating prediction with proof.
