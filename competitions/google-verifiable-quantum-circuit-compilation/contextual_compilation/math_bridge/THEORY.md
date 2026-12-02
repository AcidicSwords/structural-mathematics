# Quantum coherence from a contextual certificate

## Status and actual target

This note develops an executable, precisely scoped bridge from the repository's
contextual-observation methodology to the actual Kickmix inverse-square-root
circuits. It does not claim a new quantum principle, a quantum speedup, or a
kernel-checked theorem. The implementation is an independent exact Python
checker with the pinned Kickmix parser in its trust base.

The affine engine below is the first, deliberately restricted implementation.
The completed adaptive extension and its all-record proof are in
`RECORD_POLYNOMIAL_THEOREM.md`; it accepts the actual stronger public 44-qubit
circuit. `CORE_AUDIT.md` records current results and the continuation contract.

The inspected mathematical repository is
`AcidicSwords/structural-mathematics`, commit
`9f707f42fb523d8d30a129b2862f31a52e506eb4`. Its immutable release check passed
166 files. Its current `docs/workbench_ledger.json` records 95 indexed contracts
and 4,768 replayed declarations, including principal CO, FI, OC, RS, and RC
statements. The original manuscripts and `PROOF_STATUS.md` preserve earlier
release-date status and are not the current proof ledger. No fresh Lean build
was performed for this investigation.

## 1. What transfers from the repository

CO.01 defines equivalence by all permitted future observations and requires an
encoding that commutes with transitions. CO.03 closes a specified detector span,
provided its exact linearity, generation and intertwining premises are proved.
These principles apply to quantum dynamics only after specifying the actual
quantum carrier and protected observations.

For a finite Hilbert space, embed density matrices in the real vector space of
Hermitian operators. A quantum channel acts linearly on that space; future
measurement effects pull back under its adjoint. If a finite real operator
subspace contains the protected effects and is invariant under every permitted
adjoint channel, agreement of states on a basis of that subspace preserves all
those future expectations. The proof is linear span induction, a direct complex
or real-field analogue of the exact detector construction. It does not imply
that the reduced coordinates themselves are a physically implementable quantum
state or that the reduced maps are completely positive.

FI/OC establish a different equivalence: equality of possible shared-probe
images of operator modules and worst-case valued tests. They do not say that a
particular quantum operator can be replaced by any member of a smaller
operator family. Their non-Archimedean valuations are not real gate-error
norms. Their product congruence permits independent source choices at different
occurrences; it does not replace repeated use of one correlated operator.

For arbitrary coherent continuations, all density-matrix entries can matter.
The identity and a dephasing channel agree on computational-basis inputs and
their output probabilities, but act differently on a superposition. This is
the mandatory breaker for a basis-probability-only interpretation of the repo.

## 2. Exact all-outcome theorem for the affine-record fragment

Let D be the specified finite set of basis inputs. Scratch qubits start at zero.
Consider a Kickmix circuit satisfying these checkable conditions:

1. Quantum bit trajectories are independent of measurement records: reversible
   bit operations and HMR occurrences are unconditional, or have conditions
   that simplify to a constant.
2. Every R operation acts on a qubit whose Boolean value is identically zero
   over D.
3. Classical bits are affine Boolean functions of fresh, independently named
   HMR outcomes. Reusing a classical storage slot does not reuse its old random
   variable.
4. Every record-dependent phase is a sign with an affine classical condition.
   Nonintegral Z_POW rotations are record-independent. Unsupported products or
   record-controlled bit operations are refused rather than approximated.

For a fixed input x, write the phase in half turns as

    Phi(x,r) = phi(x) + sum_j r_j g_j(x)  (mod 2).

The g_j are Boolean functions on D. If final data equals x, final scratch is
zero, and every g_j is identically zero, the physical circuit coherently realizes

    |x>|0> -> exp(i*pi*phi(x)) |x>|0>

on every superposition supported on D, for every measurement record. The phase
function phi still needs its separate numerical specification check.

### Proof

Inductively, every quantum wire contains a deterministic Boolean function of x.
Classical bits have the stated affine representation: HMR writes a fresh
variable; BIT_INVERT adds its affine condition; conditional stores preserve
affinity only when their exact Boolean product is affine. The checker refuses
other cases. HMR on a wire g(x) contributes r_j*g(x) to the phase and sets that
wire to zero. A sign gate under affine condition c(r) contributes c(r) times its
Boolean activation predicate. Therefore the displayed phase form is preserved
through every instruction. Fixed-angle unconditioned rotations contribute only
to phi.

Every intermediate classical quantum-wire map is injective on D. Otherwise
two distinct inputs would merge and all later record-independent bit evolution
would keep them merged, contradicting the final restoration of x. In particular,
when HMR erases a qubit, its value is a function of the retained quantum state
on the reachable support. Thus each branch is a valid measurement-uncomputation
trajectory; on that support its Kraus operator has the common magnitude
2^(-m/2), where m is the number of HMR operations. Clean R operations have no
effect.

With all g_j=0, every branch has the same linear action D_phi and its outcome
amplitude is independent of x. The joint output factors as D_phi|psi> times an
input-independent environment state. Tracing out the environment gives exactly
the stated unitary channel. This also preserves entanglement with an arbitrary
external reference by linearity. No state-vector simulation is required. QED.

For physical channel equivalence, constant g_j can be harmless branch-global
phases. Our checker requires g_j=0, matching the stricter trajectory phase
contract and avoiding an unrequested relaxation.

## 3. Why the implementation checks exponentially many records

For each quantum wire, one Python integer holds its exact Boolean truth table
over every allowed x. Bitwise XOR, AND, and selection implement actual classical
reversible gates simultaneously on all inputs. This exploits a finite, explicit
22-bit task domain; it is not an efficient algorithm for arbitrary input width.

For classical record dependence, bit zero of an integer is the affine constant
and bit j represents fresh HMR outcome j. The checker keeps one Boolean truth
table g_j for each nonzero phase coefficient. Local phase corrections cancel and
delete coefficients. The observed peak number of simultaneously nonzero
coefficients is 69 for the original precision28 candidate and 61 for the new
quadratic candidate, although they have 2,481 and 2,257 HMR occurrences.

This representation never enumerates the 2^m measurement records. Its cost is
controlled by the actual instruction count, full basis-domain size, and live
coefficient work. In the worst case, the full input truth table is exponential
in the number of input qubits. There is no general polynomial-time quantum
equivalence claim.

The implementation consumes the complete canonical text of the actual binary
circuit, not a regenerated source-level model. Reports bind the circuit bytes,
canonical text, checker bytes, Kickmix binary identity/version, and Python
environment. A changed circuit or checker is refused during verification.

## 4. Boundary theorem for a larger, useful fragment

The first checker refuses the stronger public 44-qubit circuit because its
quantum data changes temporarily under measurement conditions. This refusal is
not evidence that that circuit is invalid.

The appropriate contextual boundary is an entire balanced block. Suppose a
block has external quantum inputs z, known-zero local ancillas a, and an external
classical guard c. For every admissible local basis input and every internal
measurement branch, suppose its net behavior restores z and a and adds the same
sign (-1)^F(z). Suppose every classical location written by the block is dead
afterward until a definite overwrite; alternatively its exact outgoing classical
interface must be retained. Then the guarded block can be replaced for the
remaining checker by the guarded diagonal sign (-1)^(c F(z)).

Proof: pad skipped internal HMR instructions with unused fair outcomes as in
`RECORD_POLYNOMIAL_THEOREM.md`. The local branch-independent result gives the
same coherent diagonal channel at the boundary by the Kraus argument, with
input-independent environment. The external guard either selects that channel
or the identity.
Dead internal classical writes cannot affect any permitted continuation.
Composition with the actual suffix preserves the complete external channel.
The known-zero assumptions must be checked against actual global wire functions
at the entry, and F must be interpreted on those actual correlated functions;
it must not be fed independently guessed values. QED.

This is the repo's contextual reasoning in a useful computational form: retain
the exact block-boundary channel rather than demand that every internal wire
have the same representation at every internal step. The currently separate
macro checker must prove its finite coverage, scratch assumptions, global source
binding, classical liveness, and exact phase function before this theorem can
be used. A collection of sampled local traces would not suffice.

## 5. Prior art and novelty boundary

- Khattar et al., the supplied competition paper, arXiv:2610.23832v2,
  explicitly gives Kickmix trajectory semantics, HMR phase kickback, and the
  coherent error bound under its injectivity and sampling assumptions.
  https://arxiv.org/abs/2610.23832v2
- Gidney, *Halving the cost of quantum addition*, Quantum 2, 74 (2018), gives
  temporary logical-AND measurement uncomputation.
  https://quantum-journal.org/papers/q-2018-06-18-74/
- Amy, *Towards Large-scale Functional Verification of Universal Quantum
  Circuits* (QPL 2018), develops symbolic path-sum circuit semantics and rewriting.
  https://www.mathstat.dal.ca/~mamy/Papers/pathsum.pdf
- Kliuchnikov, Paetznick, da Silva, *Phased outcome-complete simulation*,
  arXiv:2603.24717, handles symbolic rotations and measurement outcomes in a
  different, stabilizer-based structural fragment.
  https://arxiv.org/abs/2603.24717
- Jeon, Huang, Cai, *Measurement-Based Uncomputation from an Error Correction
  Perspective*, arXiv:2609.31605, already develops syndrome and affine-rank
  descriptions of garbage support and measurement phase correction. Calling
  such rank compression a new discovery would be wrong.
  https://arxiv.org/abs/2609.31605
- Grigoletto, Tao, Ticozzi, Viola, *Exact Model Reduction for Continuous-Time Open
  Quantum Dynamics*, Quantum 9, 1814 (2025), develops observable/reachable
  operator reduction with additional conditions for physically valid reduced
  models. Observable reduction itself is established work.
  https://arxiv.org/abs/2412.05102
- The public `nasir26/vqcc-kaggle` repository already includes
  `tasks/invsqrt/prove_vs_model.py`, which invokes an all-input/all-HMR proof
  engine. Its source references an external `whole_text_symbolic` dependency.
  Our checker is an independent, self-contained implementation for its declared
  fragment, not the first all-outcome verification claim in this competition.
  https://github.com/nasir26/vqcc-kaggle

The substantiated contribution of this pass is a small reproducible verifier,
its generalized adaptive-record extension, and actual circuit certificates.
The contextual block interface also supplies a sound target for local rewrite
search. Significant new compilation results require new candidates that beat
strong public baselines under the complete official cost.
