> Audit-stage note. This review records an independent inspection before the final integration. The subsequent complete-source build and axiom audit passed; see [the current receipt](../evidence/current/consolidation_receipt.json) and [the current report](../CURRENT_RESEARCH.md). Two documentation precision points from the fidelity review are incorporated in that report.

# Global resolution review: exact new results and the unrestricted obligation

## Finding

The representation program has a useful new global composition theorem, and a
precise acquisition obstruction, but it does not yet decide P versus NP. The
new theorem covers every source CNF after an explicit balanced, true-padded
construction. Its representation, readout, growth, and cost hypotheses remain
visible. The obstruction shows that even a requested witness transport with a
linear-size positive representation can retain SAT at the acquisition step.

These results are not competing conclusions. They identify exactly what a
successful source-acquired compiler must supply and what cannot be inferred
from small semantic descriptions alone.

## Stable new Lean modules

All paths below are under
`/workspace/scratch/f6b3199e2100/resolution_work/lean/`.

| Module | New content |
|---|---|
| `WitnessTransportAcquisition.lean` | Actual guarded CNF; requested transport existence iff SAT; finite constant output codes with a decoder; exact source and binary encoding sizes |
| `BalancedClosureGrowth.lean` | Exact composition; separate existence readout; intermediate-size and total charged-work bounds; a materialized Cartesian-product table counterexample |
| `BalancedCNFComposition.lean` | Executable balanced schedule for every CNF; true identity padding; empty-formula handling; explicit all-CNF semantic and charged-work theorems |

Each module compiled successfully with Lean 4.36.0, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The relevant upstream dependencies
`PvsNP.SAT.CNF` and `PvsNP.SAT.BinaryEncoding` were compiled from the restored
source into `lean/review_deps/` for these checks. No live application file was
edited by this review agent.

`GlobalReviewAxiomAudit.lean` checks fourteen central endpoints. Its log contains
only `propext`, `Classical.choice`, and `Quot.sound`; `compile_exact` has no axiom
dependencies. The root agent is separately rebuilding and auditing the combined
full source, so this local audit is not presented as that whole-source audit.

## 1. A small transport can be hard to acquire

For an arbitrary CNF F over variables x, construct the actual CNF

\[
G_F(b,x)=\bigwedge_{C\in F}(\neg b\lor C).
\]

The fresh variable is represented by `Option.none`; old variables become
`Option.some`. There is no disjointness assumption left implicit. The exact
source semantics is

\[
G_F(b,x)\quad\Longleftrightarrow\quad (b=1\Rightarrow F(x)).
\]

The false fiber contains every x, and the true fiber is exactly F. In particular,
G_F is always satisfiable. Define the specifically requested transport property

\[
\operatorname{Transports}_F(r)
\iff
\forall x\,[G_F(0,x)\Rightarrow G_F(1,r(x))].
\]

The module proves

\[
\exists r\,\operatorname{Transports}_F(r)
\quad\Longleftrightarrow\quad
\operatorname{SAT}(F).
\]

The forward implication evaluates r at the all-false assignment. The reverse
implication uses the constant map r(x)=w for any satisfying assignment w of F.
For `Fin n` variables the constant map is encoded by precisely n Boolean values,
and `decode_constantCode` proves that the stored word recovers the map's output.
The supplied constant code is valid iff its decoded assignment satisfies F.

Consequently, short positive transport codes do not yield an acquisition
algorithm. A uniform procedure deciding whether this requested direction has a
transport, or uniformly returning a valid constant code exactly when one exists,
would decide SAT. This is a semantic reduction with an explicit small syntax map;
the module does not silently claim a Turing-machine implementation theorem.

The source size is exact:

\[
\operatorname{size}(G_F)=\operatorname{size}(F)+\#\operatorname{clauses}(F)
\le 2\operatorname{size}(F).
\]

There is also an implementation in the project's actual binary CNF language.
It reserves atom zero for b and renames each old atom v to v+1. Let `encode`
denote that existing language's binary encoding. The proof gives

\[
|\operatorname{encode}(G_F)|
=|\operatorname{encode}(F)|+\operatorname{size}(F)+2\#\operatorname{clauses}(F)
\le4|\operatorname{encode}(F)|.
\]

This has a necessary scope restriction: an arbitrary SAT solver need not perform
the requested hard direction. It can keep the easy false branch of G_F. Thus the
theorem is an acquisition obstruction for unrestricted requested transport,
not a lower bound for all transport policies or all deterministic machines.

It also differs from existing `PreservationPush.CompatibilityQuery` results.
Those show that checking universal preservation or commutation of *supplied*
small circuits can encode UNSAT, despite known common satisfying states. The
new result instead concerns acquiring a requested map and already holds when
every positive instance admits a constant output code.

## 2. A precise global composition theorem

Take a representation R of relations on a common assignment space X. Let
`acquire` compile a leaf, `join` combine representations, and `readout` return a
Boolean answer. The semantic hypotheses are separate:

1. Acquired leaves denote their actual source clauses.
2. A join denotes the intersection of its two input relations on the same X.
3. The readout is true exactly when the represented relation has some witness.

Point 2 requires a common witness. Independently witnessing two children does
not justify their intersection. Point 3 is an existence query, not a model
count and not a free consequence of having an exact representation.

Let w(r) be a representation weight, normally encoded size plus one. Suppose
there are globally fixed c,d,K,e,L,f such that

\[
\begin{aligned}
w(\operatorname{acquire}(a))&\le S,\\
w(\operatorname{join}(r,s))&\le c\,[w(r)+w(s)],\\
2c&\le2^d,\\
\operatorname{cost}_{\rm acquire}(a)&\le A_0,\\
\operatorname{cost}_{\rm join}(r,s)&\le K[w(r)+w(s)]^e,\\
\operatorname{cost}_{\rm readout}(r)&\le Lw(r)^f.
\end{aligned}
\]

For a complete balanced tree with N=2^h leaves, the proofs give

\[
w(\operatorname{compile}(T))\le SN^d
\]

and

\[
\operatorname{work}(T)+\operatorname{cost}_{\rm readout}
\le2N\bigl[A_0+K(2SN^d)^e\bigr]+L(SN^d)^f.
\]

`work` recursively sums the supplied acquisition and join charges for every
leaf and internal node. The final readout charge is added explicitly.

This is a genuine global statement: the representation can grow at each level,
and the proof controls that cumulative growth instead of merely counting the
number of local operations.

### Every CNF is covered

For m clauses, set h=log2(m+1)+1. `sourceTree` explicitly tabulates 2^h leaves.
Actual clause positions have type `Fin F.length`; extra leaves are `Option.none`
with semantics True. An empty clause has semantics False and is never used for
padding. The constructions remain well typed for an empty formula and for an
empty variable type.

The proofs establish

\[
m\le2^h\le2(m+1),\qquad
\#\operatorname{nodes}(T_F)\le4(m+1),
\]

and exactly

\[
\operatorname{relation}(T_F,x)\Longleftrightarrow F(x).
\]

There is therefore no coverage exception for translated SAT formulas. The
all-CNF charged-work bound is

\[
\begin{split}
4(m+1)\bigl[A_0+K\{2S[2(m+1)]^d\}^e\bigr]
\; +\; L\{S[2(m+1)]^d\}^f.
\end{split}
\]

If a single uniform family supplies S<=a(n+1)^p and A0<=b(n+1)^q for input
encoding length n, the displayed expression has a fixed polynomial upper bound.
One available degree is

\[
\max\{q+1,\ e(p+d)+1,\ f(p+d)\}.
\]

This last implication requires constants fixed before quantifying over F.
Instantiating a different exponent or unrelated constant separately for each
formula is insufficient.

### What is still a hypothesis

The theorem does not supply the representation or its algorithms. It does not
automatically charge decoding the source, constructing or traversing the tree,
allocating memory, indexing source clauses, copying encoded data, or executing
the operations on a Turing machine. A complete machine theorem must add a
polynomial preprocessing cost P(n), or explicitly absorb those operations into
the local charges, and prove the charges dominate actual machine steps.

The current result is an exact semantic and charged-composition theorem. It
becomes a P=NP route only after those operations, uniform bounds, and actual
machine realization are constructed for every source CNF. That is the main
unproved obligation, not an administrative last step.

## 3. Why local polynomial closure is insufficient

Balanced recursion alone does not solve intermediate representation growth.
Consider a join that materializes the Cartesian product of two Boolean-row
tables. Its output row count is the product of the two input row counts, which
is at most the square of their sum. Thus each individual join has a polynomial
size bound in its operands.

Starting from the two rows `[false]` and `[true]` at each leaf, the new explicit
list construction satisfies

\[
|\operatorname{fullAssignmentTable}(h)|=2^{2^h},\qquad
\operatorname{rowLength}=2^h.
\]

With N=2^h Boolean coordinates, this is 2^N *materialized list entries*. The
claim is not about the magnitude of a binary-encoded integer: the number 2^N
has only N+1 bits. It also does not establish hard satisfiability. The free
assignment family is trivially satisfiable, and its number of assignments has
a compact binary representation. It establishes the cost of this explicit
table representation and defeats the proposed inference from local polynomial
closure plus logarithmic depth to a polynomial global frontier.

Constant-factor additive growth is a sufficient condition, not a proved
necessary condition for every possible representation. More flexible systems
could use an amortized potential, sharing, cancellation, or another global
bound. Such a replacement must actually bound the total intermediate sizes and
all operations; a local polynomial bound alone cannot do that.

## 4. Audit of the existing unrestricted lower-bound direction

The repository contains a real machine-quantified result, so it would be wrong
to describe every lower bound in it as merely a representation restriction.
`PvsNP.SATCrossing.ValidSource.valid_near_quadratic_at_every_length` quantifies
over every correct machine in the actual Cook single-tape model. For every
N>=3841 it supplies a valid unsatisfiable CNF code of length N and proves, for
its halting time t,

\[
N^2\le743424(\log_2N+1)(|M.\mathrm{State}|+3)(t+N).
\]

There are also arbitrary-long valid-input failures of every proposed linear
clock. These are substantive machine lower bounds. They do not exclude a
quadratic, cubic, or higher fixed polynomial-time SAT machine.

The same source proves the scope limit of its separated-half crossing family:
the left halves are injective; B-bit left halves give at most 2^B rows; the
usable crossing threshold is below B; and the resulting counting target is
bounded by the square of the total input length. Thus simply scaling that same
family does not generate all polynomial exponents. This is a ceiling for that
argument, not a general impossibility theorem for future lower-bound methods.

The repository also already rules out a tempting Cook-tableau feedback shortcut.
In `CookFeedback`, encoding T explicit time rows produces at least 4T+7 bits.
For exponent e>=1 the advertised clock n^e+e on that new code exceeds T.
Padding cannot reverse the inequality. A program-level recursion theorem does
not provide a fixed point of the required finite input word and length bounds.

Finally, `GlobalResolution.Magnification` is conditional. It requires an
operational upper construction with a uniform polynomial across the threshold
family and sufficiently cofinal threshold lower bounds. Neither may be erased
from the theorem statement.

## 5. How the literature constrains the interpretation

The following are primary sources consulted directly.

* **Stephen Cook, The P versus NP Problem (official Clay statement).** The
  target uses finite alphabets of size at least two, deterministic polynomial
  Turing machines, and polynomial-time checking relations with polynomially
  bounded certificates. Fixed-alphabet recoding preserves the question. The
  repository's all-polynomial machine quantifier must be connected to these
  definitions, not to a substituted representation class.
  <https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf>

* **Darwiche and Marquis, A Knowledge Compilation Map.** Their framework
  separately studies representation succinctness, polynomial queries, and
  polynomial transformations. Compilation cost may deliberately be moved to an
  offline phase. That distinction directly applies here: exact compact circuits
  are not a polynomial consistency algorithm, and fast queries on an already
  compiled representation do not bound source acquisition.
  <https://www.cril.univ-artois.fr/~marquis/darwiche-marquis-jair02.pdf>

* **Cook and Reckhow, The Relative Efficiency of Propositional Proof Systems.**
  Polynomially bounded propositional proof systems concern the existence of
  short certificates. In the usual proof-system setting their existence is
  tied to NP=coNP, not an efficient deterministic proof-search algorithm.
  Abbreviations prevent some expression duplication but do not bound proof
  discovery. This matters if preservation laws are certified instead of
  computed: short certificates, checkable certificates, and efficiently acquired
  certificates remain different claims.
  <https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf>

* **Atserias, Kolaitis, and Vardi, Constraint Propagation as a Proof System.**
  They explicitly formulate join, projection, and weakening as semantic
  constraint operations, then study representation classes for implementing
  them. The semantic rule alone does not assign a small syntactic cost. This is
  directly relevant to exact boundary elimination and source-derived repairs.
  <https://www.cs.upc.edu/~atserias/papers/cspref/cspref.pdf>

* **Krajicek, An exponential lower bound for a constraint propagation proof
  system based on ordered binary decision diagrams.** The result even allows
  sound semantic binary derivations, but the lines remain OBDDs. Feasible
  interpolation connects proof size to separators under those hypotheses.
  This is a useful stronger attack on a specified representation calculus;
  it still does not quantify over all deterministic polynomial-time machines.
  A claimed extension must prove an appropriate simulation or interpolation
  theorem for its richer calculus.
  <https://msekce.karlin.mff.cuni.cz/~krajicek/obdd.pdf>

## 6. Concrete next mathematical obligation

For the upper-bound program, the useful next target is a specific representation
with a uniform exact conjunction/boundary-elimination algorithm, a total
amortized size bound at least as strong as the balanced theorem needs, and an
efficient final existence readout. Supplying the original CNF or a Boolean
circuit as an implicit boundary relation only discharges representation, while
leaving the consistency query. Supplying a satisfying witness as the constant
transport only discharges existence, while leaving acquisition.

For the lower-bound program, the useful next target is a mechanism that extends
the existing actual-machine bounds to every fixed exponent. A lower bound for
explicit tables, bounded-width separators, OBDDs, monotone circuits, or a fixed
repair calculus needs a proved simulation of arbitrary polynomial SAT machines
before it can be substituted for that target. No such simulation was found in
the audited source.

Both directions therefore have precise possible continuation lemmas. Neither
currently has the missing global proof. The new formal work narrows the gap and
rejects concrete invalid routes without claiming that those rejections settle
the unrestricted problem.

## Semantic false controls

The four controls in `resolution_work/review_controls/` were executed. Each was
rejected with `Tactic decide proved that the proposition ... is false`:

1. Empty-clause padding equals the actual True-padded empty-formula tree.
2. Separately satisfying x and not-x suffices for one common witness.
3. The materialized Cartesian frontier at sixteen coordinates is at most 16^2.
4. The easy false-fiber witness for an empty source clause automatically
   transports to the true fiber.

`run_false_controls.py` records diagnostics and hashes in
`false_control_results.json`; `false_control_claims.json` contains the proposed
false statements. These controls exercise semantic mistakes, not missing
imports or unavailable declarations.
