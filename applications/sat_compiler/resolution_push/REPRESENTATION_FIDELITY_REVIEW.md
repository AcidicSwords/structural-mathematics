> Audit-stage note. This review records an independent inspection before the final integration. The subsequent complete-source build and axiom audit passed; see [the current receipt](../evidence/current/consolidation_receipt.json) and [the current report](../CURRENT_RESEARCH.md). Two documentation precision points from the fidelity review are incorporated in that report.

# Independent representation and composition fidelity review

## Verdict

I inspected `WitnessTransportAcquisition.lean`, `BalancedClosureGrowth.lean`,
`BalancedCNFComposition.lean`, and `CURRENT_RESEARCH_DRAFT.md` as source. I found
no mathematical statement error in the three modules. The report accurately
retains the conditions that prevent these results from constituting a solution
of P versus NP. This review is independent source inspection; the separate
consolidation run is responsible for compilation and axiom evidence.

No additional Lean syntax example is needed. Existing CNF syntax already
realizes exact, inexpensive leaf acquisition and additive conjunctive
composition. Its existential readout is SAT itself. The sharp unresolved
obligation is a uniformly efficient exact existence receiver that remains
compatible with efficient source acquisition and composition.

## Two precision corrections

1. **The `n`-bit transport code is measured against the ambient finite domain.**
   `sat_iff_n_bit_constant_transport` uses `F : Formula (Fin n)` and proves
   precisely that the stored output word has length `n`. It does not prove
   `n ≤ |encode F|`. A formula can mention no variables while its declared
   `Fin n` domain is arbitrarily large. In the report, “short” should mean
   “linear in the declared finite domain,” or be accompanied by the need for
   dense occurring-variable normalization before claiming polynomial code
   length in the source encoding. The binary guarded-source length theorem is
   separate and has no such defect.

2. **A generic numerical weight is not yet an encoding size.**
   The balanced theorem accepts any `weight : R → Nat`, and its cost functions
   are arbitrary supplied functions. An algorithmic application must link the
   weight to the length of a concrete finite encoding and link costs to actual
   execution. Choosing a small number as the weight or setting costs to zero
   satisfies no runtime claim by itself. The draft already explains the
   physical-cost gap; one explicit sentence about faithful encoding size would
   close the remaining possible ambiguity.

These are documentation precision points, not requests to alter the proved
statements.

## Module assessment

### WitnessTransportAcquisition

The guarded source is an actual CNF. The fresh `none` atom, and separately
fresh zero with successor renaming, prevent collision with old variables.
Its false fiber contains every original assignment; its true fiber is exactly
the original relation. Applying a requested transport to the all-false
assignment produces a model, and a supplied model supplies a constant
transport. Both directions therefore preserve the intended quantifiers.

The result concerns a specifically requested false-to-true direction. It does
not force a solver for the always-satisfiable guarded formula to choose that
direction. The draft states this limitation correctly. The binary identity

`|encode(source F)| = |encode F| + size F + 2*F.length`

and its factor-four consequence concern actual encoded output length. No
physical transducer runtime is proved here, and the draft does not claim one.

The result is an elementary semantic reduction and an explicit certificate
representation, not a new unrestricted complexity lower bound. Relative to
the prior commuting-repair and compatibility theories, its concrete value is
the requested source-fiber direction together with the output code and actual
binary length accounting. Existence is preserved; counts are not. The
one-variable example with a two-element source fiber and a one-element target
fiber accurately demonstrates that distinction.

### BalancedClosureGrowth

The semantic join theorem uses one shared assignment `x` throughout:

`denote(join a b) x ↔ denote a x ∧ denote b x`.

It does not replace this with two independent existential witnesses. The
separate `hReadout` condition is essential and is visible in the statement.
An exact denotational representation with a cheap assignment checker does not
yet give an efficient existential receiver.

The size recurrence and arithmetic bound are sound. Fixed-factor additive
growth at each logarithmic level gives `S*N^d` with `N=2^h`. The work recurrence
sums each declared leaf and merge charge once and adds the supplied final
readout charge. It is an abstract charged fold, not the runtime of evaluating
the Lean definitions, nor a physical-machine implementation of a shared fold.
Failed internal acquisition or compatibility attempts are included only if the
instantiating acquisition/merge charges actually include them.

The `productGrowth` and actual list-table constructions sharply refute the
inference “polynomial local growth implies polynomial global growth.” The
counterexample is exponential in the number of leaves and materialized list
entries. It is not a SAT lower bound, because the represented unrestricted
relation has a compact alternative description. The draft distinguishes these
claims correctly.

### BalancedCNFComposition

The source tree covers every actual clause and uses `Option.none` as `True`
padding. It does not use the false empty clause as an identity. Its treatment
of zero clauses, repeated clauses, empty clauses, and shared variables is
correct. The logarithmic schedule and linear node bound provide universal
syntactic coverage without a width promise.

The cost theorem is parameterized by the particular formula and supplied
functions and constants. Those parameters may vary with the formula unless a
later uniform theorem prevents that. Even a bounded per-formula representation
does not supply one procedure or fixed exponents before all inputs.

The theorem also starts with the source tree as mathematical data. Parsing,
source normalization, indexing, allocating and traversing the padded schedule,
and any encoding of intermediate objects need actual runtime accounting. They
can be included inside the local costs or in a separately proved preprocessing
and execution term. The draft identifies this explicitly.

## Novelty and remaining obligation

The useful contribution is a clean conjunction of three scoped facts: a
requested transport can contain the SAT answer; balanced additive growth gives
an explicit total charged bound under its hypotheses; and every finite CNF has
a linear-size schedule to which the conditional theorem applies. These are
source-bound formal integration and scope clarification, rather than a newly
discovered general complexity principle.

The report should continue to lead with its current non-resolution statement.
The balanced representation theorem does not instantiate the current matching
compiler with uniformly bounded representations or polynomial existential
readout. The positive resolution still requires fixed source algorithms,
faithful finite encodings, globally fixed polynomial parameters, complete
physical cost realization, and an exact cheap existential receiver for every
source. The negative direction still requires quantification over every
deterministic polynomial-time machine. None of these obligations is removed
by the new conditional arithmetic theorem.
