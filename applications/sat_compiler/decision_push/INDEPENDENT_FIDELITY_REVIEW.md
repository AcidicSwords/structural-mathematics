# Independent statement-fidelity review

Review scope: the new finite-program graph allocator, contextual zero-readout
modules, exact-count/modular discriminators, and the finite-alphabet target.
This is an independent statement and dependency review. Executed kernel checks
and their source-bound receipts remain separate evidence. No P-versus-NP
resolution is asserted.

## 1. What the new graph theorem actually closes

`AllocatedGraphNetwork` constructs tagged global vertices by Nat.pair,
transports local weight tables, and inserts actual wire edges. It proves the
allocation's injectivity, duplicate-free global vertices, local deletion
signature preservation, and the presence of all typed wire endpoints. The
only remaining incidence hypothesis in the generic theorem is single use of
each socket, and the finite `Program` record stores a proof of this condition.
The comparison with Boolean wire assignments preserves selection multiplicity,
even though the more general list-sum identity does not itself need distinct
wire-list values.

`Program.compile_correct` therefore connects an actual constructed graph with
its **own** full-wire tensor. It permits cycles, disconnection, within-cell
wires and additive weights on an already present base edge. The reused-socket
example correctly discriminates the omitted hypothesis: the actual partition
is zero and the unguided Boolean-wire tensor is one.

The finite dictionary is explicit. Its vertex bound is at most 6m for m cells;
its address magnitude is below (m+7)^2; its full adjacency table has at most
36m^2 entries. With unit wires the scaled edge coefficients lie in one fixed
nine-element palette. These collectively justify a polynomial description
size for that finite-program carrier. They do not prove a physical machine
running-time bound or an efficient partition readout. General arbitrary
rational wire coefficients have separate bit sizes; the generic Gadget's
weight function is not a free encoded oracle for a complexity claim.

**Still separate:** the existing source-dependent `wordNetwork` is a nested
sum definition. No reviewed theorem yet constructs a `Program` from every CNF
and identifies that Program's tensor with this exact nested sum. The new
allocator removes the former generic allocation/renaming gap; it does not
remove this source-to-program incidence and summation correspondence gap.

`OpenGraphNetwork` now supplies the actual open-program interface: external
sockets are distinct and disjoint from internal wire endpoints. For every
external bit assignment, its actual deleted-vertex partition equals the full
internal-wire tensor with the same external deletions. Closing two distinct
free sockets gives the sum of the undeleted minor and the doubly deleted minor
times the wire coefficient. A unit wire therefore introduces one shared
Boolean summation. These statements keep endpoint presence, free-port and
single-use conditions explicit. They permit signed coefficients and closing
within a cell. The invalid example that deletes internal wire endpoints has
actual partition one and naive tensor two, showing why deletion disjointness
cannot be dropped.

The remaining compositional constructor starts with disjoint union and its
product semantics. Then reify the existing fanout, transport, fixed functional
OR and clause-chain recursions using disjoint union and the proved closing
operation, and close source-variable ends. This preserves the existing 27-cell
OR recipe and every auxiliary multiplicity without introducing new gates.
Every nested bound bit must correspond to exactly one wire, with explicit
boundary ordering. Empty clauses, empty formulas and unused variables must
pass through the same proof. The open deletion and closing laws alone do not
already furnish this all-source constructor or its physical running cost.

## 2. Which continuations the quotient theorem covers

`ContextualZero` proves two distinct, correct classifications:

* For nonnegative rational signatures and all nonnegative continuations,
  contextual zero equivalence is exactly equality of supports.
* For field-valued signatures and all signed continuations, contextual zero
  equivalence is exactly nonzero scalar proportionality, including zero as its
  own class.

Sparse two-coordinate tests suffice for the latter theorem. Their coefficients
may require the signature's actual values; the theorem does not bound the cost
of acquiring these values. The selector network implements them using a
weighted path and existing local gadgets, summing all physical bit states.
Its arbitrary rational weights enlarge the continuation grammar beyond plain
logical CNF completion. The projective requirement must **not** be imposed on
nonnegative logical completion without an additional grammar-realization proof.

`SourceProfileDistinction` is appropriately concrete: the open profiles of
not-y and x-or-y are (1,1) and (1,2). They have equal supports and identical zero
answers against every nonnegative continuation. The actual four-vertex signed
path with weights (2,-1) distinguishes them. This proves a signed-gluing
failure of support-only replacement, not that SAT decision must compute model
counts. The selector's universal global graph allocation remains a separate
correspondence; the Python replay is finite evidence, not a substitute theorem.

`ZeroOnlyLinearInterface` assumes a vector-space state and a linear readout
for every suffix. Normalizing the nonzero diagonal proves linear independence
and the stated dimension lower bound. This is a lower bound for that linear
interface contract. Symbolic and nonlinear encodings are not covered, and the
underlying equality source still has a compact nonlinear representation.

## 3. What modular readout proves

`ExactCountSpectrum` constructs a finite CNF with exactly any specified count
m between 0 and 2^n. The count, clause and occurrence bounds are proved from
the recursive source construction. Its fixed-modulus counterexamples are
actual finite CNFs translated through the full-CNF tensor semantics.

`ModularReadout` proves that the scalar of every binary input word is a natural
number at most 2^(|w|+1). Its explicit modulus Q=12·2^(|w|+1)+1 is larger than
the count, coprime to 12, and needs at most |w|+5 bits. Thus count mod Q has the
same zero answer as the source SAT instance. The numerical modulus is large;
its bit description is small. No efficient residue evaluator follows merely
from this range theorem.

The failure theorem for fixed moduli does not apply to that source-dependent
large modulus. The positive product of any fixed finite set of moduli can be
realized as a count by a compact threshold CNF. `ModularPadding` goes further:
joining the threshold source on fresh variables multiplies every source's count
by q, preserves nonzero for q>0, and forces residue zero modulo q. It does not
assume knowledge of the original source's answer. All required q≤2^k and q>0
premises occur in the relevant statements. The final `binaryPad` chooses
k=q.size constructively and discharges q≤2^k. Its exact count and zero-residue
theorems cover q=0 as well, while preservation of satisfiability correctly
retains q>0. Its overhead bounds are at most k+1 clauses and k(k+1) literal
occurrences in addition to the existing source.

`MatchingModularArithmetic` closes the local coefficient-transfer obligation
by a valid integer route. It generalizes the actual recurrence to commutative
semirings and proves compatibility with ring homomorphisms. It separately
proves agreement with the previous rational recurrence. Scaling every edge by
d scales the partition by d^(floor(|V|/2)); the formula also holds for odd
vertex lists, whose partitions vanish, and for zero scale. No duplicated-vertex
or multiplicity simplification is inserted in this recurrence proof.

It then casts integers into the rationals to prove exact denominator clearing,
and casts integers into ZMod Q to prove exact modular reduction. There is no
assumed unital map from the rational field into ZMod Q. The coprimality
hypothesis makes the clearing factor a unit even when Q is composite. The
single-edge example correctly shows failure if that hypothesis is dropped.

`MatchingWordReadout` composes these facts with the actual word-count range.
Its graph-to-wordNetwork correspondence and Integral12 hypotheses are explicit.
Thus it proves a semantic modular graph readout for a graph already known to
represent its source; it does not assume that a universal source allocator
has already been built. `AllocatedModularReadout` then discharges the
denominator premise for the actual finite dictionary and every unit-wired
program. Its proof covers all Nat addresses, including addresses outside the
declared local vertex lists. Addition of arbitrary wires preserves Integral12
when their coefficients satisfy it; UnitWires supplies that property without
a source assumption. `Program.compile_correct` discharges graph-to-tensor
correspondence. The final actual-program modular theorem retains just the
explicit source-to-tensor equality and UnitWires, in addition to the program's
stored single-use proof.

Evaluating the generic recurrence is still not given a polynomial bound. The
ring transfer is an exact arithmetic theorem, not an algorithmic elimination
of the exponentially indexed contraction. The modulus is not required to be
prime or composite: 12·2^(N+1)+1 can be prime (N=2 gives 97).

## 4. Actual finite-alphabet clocks

`AlphabetProjection` is original code and imports no experimental paired-input
file. It lifts a Cook machine through a total letter map using tagged raw and
work symbols. Projection commutes with the entire transition and initial tape,
so states agree at every physical tick. Input embeddings remain injective even
when the letter map is not. A letter retraction yields the reverse simulation,
with word length and polynomial exponent unchanged.

For every finite alphabet with at least two letters, the projected signed SAT
representative therefore has a polynomial decider exactly when the pinned
binary P and NP classes are equal. The same module proves the exact negation
with every machine and every polynomial clock quantified before a failing word.
This is a faithful equivalent target over the requested alphabets. It is not a
new proof of the general NP-over-arbitrary-alphabet checker recoding theorem;
that distinct class-identification result is not silently claimed.

## 5. Remaining decisive obligations

1. A source-to-open-program/closed-program constructor with the exact incidence
   correspondence described above, completing the graph realization of every
   translated word rather than only generic typed programs.
2. A physical polynomial-time source constructor if a composed solver is to
   use the new graph encoding as an intermediate machine input.
3. A uniform polynomial zero/nonzero readout for every translated instance,
   including its arithmetic and bit costs, or an obstruction that defeats
   **every** deterministic machine at **every** polynomial clock.

The new allocation theorem, small-modulus description, interface lower bound
and finite-alphabet simulation do not replace obligation 3. The final reports
should retain that distinction and should not turn source-dependent signatures,
semantic sums or independently supplied correctness proofs into free machine
operations.

## Review conclusion

No false formal proposition or weakened-definition substitution was found in
the reviewed sources. The material is suitable for publication with the exact
scope above. The report and code must continue to distinguish description size,
source construction, contraction evaluation, signed continuation grammar and
the unrestricted machine target. The external arithmetic results have been
scope-audited, not imported or replayed as new proof authority.

The final research draft was checked against these scopes. Its one mathematical
wording issue is now corrected: it calls the modulus explicit and says that it
need not be prime, rather than claiming it is composite. The corresponding
`MatchingWordReadout` documentation comment was corrected too. Reconstructing
the earlier comment reproduces the previously reviewed source hash exactly;
only that comment changed, and the other fourteen reviewed sources are
unchanged. No hypothesis or proof body changed in this correction.

No implementation-proof claim is made for an external comparator challenge
file; the current arithmetic results are not represented as an unrestricted
Boolean-machine lower bound. The combined build's disabling of the style
linter `unusedSectionVars` does not change theorem statements or proofs;
kernel-replay success remains separate evidence to be recorded by the combined
build rather than inferred from this statement review.
