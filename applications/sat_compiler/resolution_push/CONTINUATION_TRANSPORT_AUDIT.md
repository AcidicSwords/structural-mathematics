> Audit-stage note. This review records an independent inspection before the final integration. The subsequent complete-source build and axiom audit passed; see [the current receipt](../evidence/current/consolidation_receipt.json) and [the current report](../CURRENT_RESEARCH.md). Two documentation precision points from the fidelity review are incorporated in that report.

# Continuation transport: what the generalization actually requires

## Finding

Changing future pins is a real escape from a lower bound that requires the same
suffix on both sides. It does not by itself supply an algorithm. The existing
formal development already proves the algebraic composition, shared-circuit
construction, exact decision-to-witness reduction, and machine-level query-loop
composition that would be needed after an efficient decision receiver has been
acquired. A new proof of those facts would duplicate existing work.

This review found no input-only polynomial acquisition bound for arbitrary CNF
and no lower bound covering all deterministic polynomial-time machines.

The source inspected here is the current application `formal/SATFormal.lean`
and upstream `dean-jordan/p-vs-np` commit
`49e7ba37f3762d835585a0624c788021cf3d3259`, restored in
`resolution_work/upstream`. This is a source audit, not a claim of a fresh kernel
replay by this review.

## 1. The useful generalization and its exact burden

For a finite CNF `F`, a prefix `p` defines the residual solution set

\[
X_{F,p}=\{x:F(x)\text{ and }x\text{ extends }p\}.
\]

A same-suffix comparison requires the implication to hold with the same
remaining assignment. A more general continuation certificate can supply a
function

\[
T:X_{F,p}\longrightarrow X_{F,q}
\]

whose output changes later pins. Such maps compose. If their programs are
represented as circuits with shared previous outputs, the construction can pay
for each stage once rather than expanding the stage into a formula tree.

Neither point resolves acquisition. Whenever the target set is nonempty, a
constant function is already a transport from any source set: choose one target
model and ignore the input. The representation of that constant function has
only the model's length, but producing the constant values requires finding the
model. If the source set has a known model, evaluating any acquired transport on
that model produces a target model. If the acquisition process can also correctly
report that the target set is empty, it decides satisfiability.

This separates three questions that must not be merged:

1. Does a short function representation exist?
2. Can the source compiler acquire one, or correctly reject its existence?
3. Can it do so uniformly in polynomial time, including all failed searches,
   proof checking, source reads, and output reconstruction?

The guarded-source construction being formalized separately by the global
resolution reviewer isolates precisely this distinction. No duplicate transport
existence theorem is added here.

## 2. Already established composition and its limits

The complete application formal source already contains the following relevant
results.

| Existing section | What it establishes | What it does not acquire |
|---|---|---|
| `SharedSelector` | Actual `MultiCircuit`/`BooleanCircuit` composition with shared intermediate outputs and additive gate accounting | A SAT decision circuit or a uniform circuit constructor |
| `RelationalPush.CommutingRepairs` | Commuting retractions compose to an intersection retraction; a common model gives commuting fallback repairs; `cnf_sat_iff_commuting_repairs` | A common model or efficient source-derived commuting repairs |
| `PreservationPush.CompatibilityQuery` | Small actual circuit repairs can encode arbitrary UNSAT in the compatibility and preservation predicates | A polynomial procedure for deciding global preservation |
| `PreservationPush.AcquiredExtension` | Sound source-acquired extensions with explicit goals, reconstruction, and distinct unsupported/UNSAT outcomes | Completeness of the successful acquired class |
| `UniversalPush.StalledSourceTranslation` | A universal SAT-preserving source translation on which the conditional source procedure can stall | A polynomial complete source acquisition law |

In particular, a proposed theorem that checking a one-bit future reset is easy
because both sides have explicit models fails. A useful adversarial template is

\[
H(z,p,x)=(\neg z\lor p)\land
  \bigwedge_{c\in G}(\neg z\lor c).
\]

Both `H` and `H ∧ ¬p` have models with `z=false`. Resetting `p:=false`
preserves every `H`-model exactly when `G` is unsatisfiable. If `G` has a model,
set `z=p=true`; the reset violates the first clause. If `G` is unsatisfiable,
every `H`-model already has `z=false`, so the reset is safe. The existing
`CompatibilityQuery` circuit construction already proves a stronger version of
this obstruction, so this audit does not create another formal endpoint for it.

## 3. The constructive converse is already present upstream

`PvsNP/SAT/SearchOracleQuery.lean` defines actual encoded CNF queries. A prefix
query prepends one unit clause per selected bit. Its decoding theorem gives

\[
\operatorname{decode}(\operatorname{prefixQuery}(w,p))
=\operatorname{decode}(w).\operatorname{map}
  (F\mapsto\operatorname{pins}(p)\mathbin{++}F).
\]

Malformed words remain malformed; the reduction does not rely on a promise
that a purported query encodes a formula. The query is satisfiable exactly when
the source formula has a model extending the specified prefix.

`PvsNP/SAT/OracleSearch.lean` then defines `searchWithOracle`. It first queries
the original source and, on success, asks one false-branch prefix query per
assignment position. The false branch is kept if satisfiable; otherwise the
true branch is kept. The defining function records the actual binary words
submitted to the receiver.

For `n = |w|`, the proved statements include:

- `searchWithOracle_sound`: returned words have length `n` and pass the actual
  source assignment checker.
- `searchWithOracle_success_iff` and `searchWithOracle_none_iff`: success and
  failure are exact for `CNFSAT`, provided the supplied Boolean receiver is
  exact for `CNFSAT`.
- `searchWithOracle_query_count`: the recorded query count is `n+1` on a yes
  first answer and `1` on a no first answer.
- `searchWithOracle_query_length_le`: each actual query has length at most
  \(B(n)=n+n(n+5)\).
- `searchWithOracle_charge_le`: if each receiver call is allotted its actual
  clock \(|q|^k+k\), then the total sum of query lengths and call clocks is at
  most
  \[
  (n+1)\bigl(B(n)+B(n)^k+k\bigr).
  \]

The receiver is not secretly a witness oracle. `clockedOracle` reads the actual
state of an actual `Machine Bool` after the declared number of steps.
`searchWithClockedOracle_correct` retains both the global machine-time
hypothesis and the hypothesis that the machine decides `CNFSAT`.

Consequently, adding another finite-CNF self-reduction would add no missing
complexity ingredient. The global polynomial SAT receiver would still be a
premise, not a conclusion.

## 4. Sharing and physical machine composition have also been covered

`PvsNP/SAT/SearchCircuits.lean` unrolls adaptive prefix decisions using shared
outputs. If every decision circuit needed at query length at most `B(n)` has at
most `K` gates, the actual output circuit satisfies

\[
|\operatorname{witnessCircuit}_n|\le n(K+3)+K.
\]

It proves `CNFSAT_mem_PPoly_iff_exists_witnessCircuits`. This is explicitly a
nonuniform circuit theorem. A family selected separately for each length does
not supply a single deterministic polynomial-time Turing machine.

The machine side is stronger than merely assigning a numeric charge to an
abstract call list:

- `OracleWorkspace.lean` proves a loaded call on an actual controller machine
  and preserves its frame and blank exterior.
- `QueryIterationSAT.lean` proves `run_sat_query_iteration`, which appends the
  actual false trial, runs the decider, commits the chosen bit, and restores the
  next feasible query buffer within `satQueryStepBound`.
- `QueryLoop.lean` proves `run_sat_query_loop` by composing those physical runs
  on one continuing tape.
- `QueryLoopProgram.lean` instantiates a concrete cyclic controller and proves
  `run_loopIterationProgram`.

The loop theorem retains all prepared-state conditions: the query buffer,
workspace edge markers, the immutable stopping schedule, and the blank
exterior. It also retains the polynomial SAT decider itself. This audit does
not silently turn prepared-state execution into a raw-input transducer theorem,
nor turn a conditional use of a decider into construction of one.

## 5. Exact unresolved lemma

The sufficient positive theorem is an input-only bound for a single complete
source algorithm, with all source and machine links discharged:

\[
\exists M,C,d\;\forall w,\quad
M\text{ decides }\mathrm{CNFSAT}\text{ on }w
\quad\text{and}\quad
\operatorname{time}_M(w)\le C(|w|+1)^d.
\]

For the existing compiler, a more structural but still sufficient target is a
source-computable continuation acquisition procedure whose complete trace is
bounded by a fixed polynomial for every translated CNF. Every call that expands
or rejects a candidate, every compatibility attempt, and every reconstruction
step must be included. A polynomial-size state or map is not that theorem;
neither is a polynomial bound in the size of an already acquired trace.

The sufficient negative theorem must quantify over every deterministic machine
deciding `CNFSAT` and rule out every fixed polynomial running-time bound. A
same-suffix frontier lower bound, or a lower bound for a particular transport
language, cannot discharge this quantifier after future-changing computations
are allowed.

The audit therefore recommends using the existing decision-to-witness and
machine-composition theorems in the resolution synthesis and spending further
research effort on the acquisition bound itself. No new theorem claiming a
resolution is justified by the material inspected here.
