> Research-stage review. This records independent inspection of the modular sources. The integrated complete-source replay and current scope are recorded in [the report](../CURRENT_RESEARCH.md) and [the receipt](../evidence/current/consolidation_receipt.json).

# Exact signed tensor representation of the actual CNFSAT language

Final module status: frozen and compiled on 2026-12-11 under Lean 4.36.0.

## Main theorem and its cost scope

For every binary word `w`, `SignedSourceAdapter.wordNetwork w` is zero on
malformed input and otherwise denotes a tensor contraction made from the
concrete signed perfect-matching gadgets. The theorem
`word_nonzero_iff_CNFSAT` proves

\[
\operatorname{wordNetwork}(w)\ne0
\quad\Longleftrightarrow\quad
w\in\mathrm{PvsNP.CNFSAT}.
\]

With `N = w.length`, the structural description bounds are

\[
\#\text{local cells}\le31N+1,
\qquad
\text{local gadget vertex upper bound}\le122N+2.
\]

These are bounds on the representation, not on evaluating its contraction.
They do not assert a polynomial Turing-machine evaluator, or identify a
particular globally relabeled graph with the tensor network. Generic graph
gluing is provided by a separate module; applying it to one concrete global
vertex/port allocation remains a separate formal bridge.

## Why the full Boolean-port theorem is valid

The local OR gadgets have the intended Boolean table only when both ports
encoding one logical value agree. It would therefore be insufficient to
sum only over paired inputs and describe that as a physical-wire theorem.
The final construction does not make that restriction.

`SignedTensorAssembly.copyLayer_exact` proves that a product of actual EQ4
chains and EQ2 end wires is exactly a delta function on the complete
occurrence-port assignment. Both components of every pair are independent
in the summation domain. Every unpaired or inconsistent assignment has zero
weight. `copyLayer_eliminate` allows an arbitrary receiver at all those
states; it assumes nothing about the receiver on invalid states.

`SignedFactorNetwork.wireLayer_exact` similarly proves exact delta semantics
for the actual EQ2/NEQ2 literal-transport cells. It transports both ports and
permits their pre-transport values to be independent. `network_exact` then
eliminates the complete source copy and transport layers.

The fanout chain itself is not assumed to obey equality. `fanout_exact`
derives its complete boundary table by Boolean contraction of the evaluated
six-vertex EQ4 gadget and the EQ2 edge gadget. A chain with `d-1` side pairs
has `2d` external ports and `d-1` EQ4 cells, plus the end EQ2 wire. The closed
source construction uses one EQ4 per paired occurrence and one EQ2 end wire
per source variable. Variables with no occurrences retain their two values,
which is required for exact model counting.

## Arbitrary clauses, including their internal states

The functional gate `z = x OR y` is the product

\[
\mathrm{OR3}(x,y,\neg z)\,
\mathrm{OR2}(\neg x,z)\,
\mathrm{OR2}(\neg y,z).
\]

`SignedCNFTensorNetwork.rawOrGate` realizes this relation as an actual open
network of the local matching signatures. Its three logical inputs are six
external ports. It contains seven EQ4 cells, three EQ2 end wires, fourteen
literal-transport cells, and three OR cells: twenty-seven local cells in
total, with a local vertex upper bound of 108.

The theorem `rawOrGate_unpaired_output` shows that an output pair with unequal
bits vanishes. `rawOrGate_eliminate` sums over all four independent output-pair
states and proves that exactly one paired output, with weight one, survives.
The arbitrary-width clause construction connects these gates in a chain and
ends in OR1. Its internal pair assignments are therefore eliminated exactly,
without a satisfiability-only argument or an unnoticed multiplicity factor.
An empty clause has scalar zero.

`fullCNFNetwork_eq_modelCount` proves, for every finite CNF `f` with an explicit
variable universe `Fin n`,

\[
\operatorname{fullCNFNetwork}(f)=\#\{a:\mathrm{Fin}(n)\to\mathrm{Bool}
 :a\models f\}.
\]

`fullCNFNetwork_nonzero_iff` derives existence from that exact count theorem.
Local matching existence is not substituted for a signed sum: the earlier
six-vertex example proves that such a substitution can be wrong.

Writing `L` for literal occurrences and `m` for clauses, the nested-gate
construction has at most `30L+n+m` local cells and local vertex upper bound
`120L+2n+2m`. These constants describe this particular formal construction;
they need not equal the constants for a separately optimized executable
compiler.

## Connection to the actual encoded source

`SignedSourceAdapter` imports the existing compiled `SATFormal` baseline.
Its finite literal translation maps upstream positive and negative literals
to the concrete signed-network syntax. It proves satisfaction equivalence
for every assignment and exact preservation of finite model counts.

For a source `PvsNP.CNF.Formula Nat`, the adapter uses the existing
`GlobalPush.QuadraticCircuit.boundedFormula`. The finite universe has size
`N+1`, where `N` is the actual `CNFCode.encode` length. The existing theorem
proves that every occurring source index lies within the encoded-length
bound and that bounding preserves satisfiability. The existing size theorem,
together with map-length preservation, supplies

\[
L+m\le N.
\]

Substitution yields the bounds `31N+1` and `122N+2`. The word-level wrapper
uses the actual complete decoder. Failed decoding produces zero; successful
decoding supplies `w = CNFCode.encode f`, which transfers the size bounds.
Malformed words are therefore rejected at the language boundary.

The exact counted domain for a Nat-variable source is the bounded universe
`Fin (N+1)`. The adapter does not claim a finite count of all Nat-indexed
assignments. Its connection to the original source is an exact
satisfiability equivalence, and its finite-domain count theorem states the
counted universe explicitly.

## Verification and remaining obligations

Seven new source modules compile, and every public theorem has been audited.
The 86 public endpoints use only `propext`, `Classical.choice`, and
`Quot.sound`; no admitted or computation-oracle axiom appears. The ledger
`evidence/discriminator_source_ledger.json` contains exact source hashes,
endpoint names, counts, and compile status. The complete output is
`evidence/discriminator_public_axioms.log`.

The surviving missing work is concrete and separate:

1. Instantiate the generic signed graph-gluing theorem with one collision-free
   global allocation of these local vertices, blocks, and wire endpoints,
   identifying its matching partition with this tensor contraction.
2. Verify the operational construction and arithmetic costs in the intended
   encoded machine model, beyond structural local-cell counts.
3. Supply a uniform polynomial exact readout for this complete translated
   family, if pursuing P = NP, or an unrestricted machine lower bound if
   pursuing P ≠ NP.

The first two items connect representation semantics to a concrete compiler;
the third is the unresolved complexity content. Neither the small local
gadgets nor the linear-size representation establishes it.
