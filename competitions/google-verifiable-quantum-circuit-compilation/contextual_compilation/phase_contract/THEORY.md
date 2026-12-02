# The exact observation contract: what can and cannot be compressed

This note derives application-specific statements from the actual inverse-square-root contract in Khattar et al., arXiv:2610.23832v2, Section III.A.3. These are written proofs with exact integer checks, not new Lean declarations or a claim of publication novelty.

## 1. A useful obstruction on the actual benchmark

Put B = 2^24 and epsilon = 1/B. The accepted phase interval for integer x is

    I_x = [(1-epsilon)/sqrt(x), (1+epsilon)/sqrt(x)] modulo one turn.

For consecutive positive integers x and x+1, before wrapping, the intervals are disjoint exactly when

    (1+epsilon)/sqrt(x+1) < (1-epsilon)/sqrt(x).

All quantities are positive. Squaring and clearing denominators gives the exact equivalent condition

    4 B x < (B-1)^2.                                      (1)

The right side minus the left side decreases with x. Consequently one integer comparison at x = 3,133,451 proves disjointness of every adjacent pair in the competition domain 1 through 3,133,452. Monotonic ordering then proves disjointness of every pair. The x=1 interval wraps around one turn; its small segment near zero also stays disjoint because

    (1-epsilon)/sqrt(3,133,452) > epsilon,

equivalently (B-1)^2 > 3,133,452. The same real-interval ordering handles its segment near one.

**Corollary.** Suppose an implementation selects its phase entirely from a retained classical label h(x): theta(x) = g(h(x)). Every input meets the stated tolerance only if h is injective on this domain. It needs at least 3,133,452 distinct labels, or at least 22 bits in a fixed-length binary encoding.

Proof: if h(x)=h(y), the single selected phase must belong to both disjoint intervals, a contradiction.

This is not an additional-ancilla or Toffoli lower bound. The original x register already has 22 qubits. A circuit may compute a phase directly without constructing any new value register, and may keep x available alongside a noninjective intermediate label. The conclusion applies only when the phase factors through that label alone. It rules out a particular proposed quotient, not every cheap implementation.

The bound is sharp for the adjacent-interval test: the last strictly disjoint pair is (4,194,303, 4,194,304), and (4,194,304, 4,194,305) has overlapping real intervals. `verify_phase_separation.py` records the exact integer premises and this boundary.

## 2. An actual bridge from residue observations to quantum phases

For integer P and Q,

    exp(2 pi i P / 2^b) = exp(2 pi i Q / 2^b)
      iff P-Q belongs to 2^b Z.                            (2)

This is the kernel of the additive character Z -> U(1). It gives a legitimate use of the repository's ideal-observation language: an exact divisibility certificate can certify equality of a dyadic phase. It does not identify a small 2-adic value with a small real error.

Addition and multiplication preserve congruence modulo 2^b. Right shifts, division, comparisons, and branching generally need stronger premises. For example 0 and 2^b have the same residue, but after exact division by two their phases with denominator 2^b differ by a sign. A compiler must propagate the observation backwards through the actual continuation before deleting precision. Carry behavior and division are obligations, not exceptions to the rule.

For a supplied linear transition system x -> x A_a with a supplied detector chart P satisfying

    A_a P = P R_a,       B = P C,

the encoding xP preserves all future B observations. Equation (2) then transports an exact integral congruence proof to phase equality. This uses the repository's CO.01/CO.03 intertwinement pattern. It does not authorize erasing unknown quantum coordinates: a quantum implementation must preserve the input, reversibly retain enough information, or prove an appropriate instrument identity for its measurement cleanup.

## 3. Coherent cleanup requires more than basis-value agreement

Suppose a measured circuit has branch operators K_r. A sufficient exact condition for implementing a unitary U on an allowed input subspace S is

    K_r |_S = alpha_r U |_S,       sum_r |alpha_r|^2 = 1.  (3)

For every density operator rho supported on S, including when S is entangled with a reference,

    sum_r K_r rho K_r^dagger = U rho U^dagger.

This follows by substituting (3) and summing the scalar squared magnitudes. Equation (3) concerns the same U for every branch; branch-dependent, input-dependent phases generally leave which-input information in the measurement record and dephase superpositions.

For the affine-record Kickmix fragment checked in `math_bridge/check_all_branches.py`, the basis output has the form

    2^(-m/2) exp(2 pi i theta(x))
        (-1)^(sum_j r_j g_j(x)) |f(x)>.

The bits f(x) are independent of r. Each classical record bit is an affine function of the fresh outcomes r_j. Exact checking establishes f(x)=x with scratch zero and g_j(x)=0 for every j and every admissible x. Therefore (3) holds for the diagonal unitary with phase theta(x).

Input restoration has an additional role. Since subsequent quantum bits depend only on the current quantum bits in this fragment, two distinct initial inputs cannot have merged at an intermediate erasure: they could not subsequently be restored to distinct final inputs. Each erasure is therefore injective on the reached basis support, ensuring the uniform branch weights used in the argument. The checker refuses measurement-conditioned data mutations instead of silently applying this argument to them.

The phase-accuracy checker is a separate obligation on the same circuit bytes. If it checks one execution for every x and the independent record-cancellation certificate holds, its phase results apply to every outcome record. The two reports must bind the same circuit, source and parser/dependency identities.

## 4. Compositional extension to adaptive blocks

The 44-qubit public circuit contains measurement-controlled compute/phase/uncompute blocks. Its raw quantum trajectories are not independent of the record, so the affine checker alone must refuse it.

A valid extension is to prove a local region's complete instrument contract on its actual boundary. Let u be its live quantum input, z its specified clean workspace, c its classical control, and omega its internal measurement record. A sufficient local summary is

    K_(c,omega) |u,0_z> = alpha_(c,omega)
                           (-1)^F_c(u) |u,0_z>,          (4)

where alpha_(c,omega) is independent of u and its squared magnitudes sum to one for each c. The classical outputs omitted by the summary must be dead before the next read, or else their exact live-out relation must also be supplied. The entry conditions z=0 must be proved at every occurrence. All branch phases must match the intended verifier convention; arbitrary global-phase relaxation cannot be inserted into a stricter interface.

By (3), replacing this region by its controlled diagonal phase preserves arbitrary surrounding quantum contexts on the certified boundary subspace. This justifies composition even when the region temporarily has outcome-dependent data. A gate sequence with only k local quantum input bits and m internal measurement outcomes can be checked over at most 2^(k+m) local assignments, rather than all global circuit inputs times all global measurement records. The local phase can then be represented as its exact Boolean truth table or algebraic normal form.

This is the repository's contextual reasoning applied to an actual quantum boundary: private internal differences may be forgotten only after their effect on every permitted continuation is proved absent. Replacing a live classical output by an arbitrary bit, assuming a borrowed ancilla is zero, or testing one branch invalidates the composition argument.

For a fixed finite input domain, an exact bit-parallel checker can combine these region summaries with the remaining global Boolean execution. This remains exponential in the number of unconstrained input bits and in local cut width; it is not a polynomial-time solution to arbitrary quantum equivalence. Branch enumeration also needs the physical Kraus amplitudes or the justified uniform-measurement model, not signs alone on a fabricated gate language.

## 5. Reachable-state ideals and alternative phase languages

Let D be the exact reachable subset of a block's Boolean input cube, and let
A = F2[z_1,...,z_k]/(z_i^2-z_i). The evaluation map A -> F2^D has kernel
I(D), the polynomials vanishing at every point of D. Therefore sign phases
(-1)^P and (-1)^Q agree on every allowed boundary state if and only if
P-Q belongs to I(D). The same holds under a classical guard, provided all
entry-state, quantum restoration and live-classical-output conditions are
preserved. This is an equality of boundary channels, not an excuse to erase
unknown quantum information.

For a chosen feature language, evaluating its features on D gives an exact
binary linear system. A solution is a representative with a replayable equality
witness. An inconsistent row combination proves impossibility only in that
language. Adding another live wire can add a nonlinear function of the old
coordinates and change what is cheaply expressible. Creating a new feature has
an acquisition and uncomputation cost, even if its later use is a Clifford gate.

In the actual tested public circuit, twenty-six prefix cuts gave no cheaper
local representative in the tested quadratic and sparse coordinate-cubic
families. Two all-44-live-wire quadratic systems were also inconsistent, with
retained actual-input XOR witnesses. The four-AND macro has degree six on its
full eleven-bit local cube. A sum of products of three affine forms has degree
at most three, so arbitrary affine-parity CCZ phases cannot replace that local
function there. That obstruction does not apply automatically after extending
the language with live nonlinear features outside the original cut.

An impossible state is excluded by the proved contract, whereas a rare state
is assigned a small measure by a specified distribution. Only the former can
be removed from exact verification without an error budget. A finite outcome
count alone does not determine probability unless a distribution is supplied.

The generalized sparse-record engine now supports measurement-conditioned
quantum trajectories directly. Its exact per-gate algebra, unique multilinear
phase representation and conditional-measurement padding theorem are written
in `../math_bridge/RECORD_POLYNOMIAL_THEOREM.md`. This supersedes the need to
certify the complete circuit through local summaries alone, while the summaries
remain useful optimization targets.

## 6. What would constitute a significant next contribution

The research target is a compiler that discovers cheaper implementations of these boundary contracts and emits independently replayable certificates. Verification is the admission gate, not itself a quantum resource reduction. A successful result needs a lower actual competition cost on a current strong circuit, with the same runtime classical masks, input domain, cleanup, synthesis margin and component cost model.

The known ingredients must be credited: contextual quotients and observer pullback are classical; phase polynomials and path sums are established quantum methods; measurement-error syndrome compression and outcome-complete verification have recent dedicated papers; public competition code already contains all-outcome proof wrappers. The integration, supported adaptive fragment, actual replay scale, and optimizations discovered through it are the specific experimental claims to establish.

### Primary sources

- Khattar et al., *Leveraging verifiable structure in quantum circuits to find more efficient compilations with agentic AI*, arXiv:2610.23832v2, Sections II.C, III.A.3 and IV.
- Repository `structural-mathematics`, commit `9f707f42fb523d8d30a129b2862f31a52e506eb4`, `math/OBSERVATION.md` CO.01 and CO.03; `math/RESEARCH_CALCULUS.md` RC.01/RC.05. The retained workbench ledger, rather than historical README status, governs existing formal coverage.
- Kliuchnikov, Paetznick and da Silva, *Phased outcome-complete simulation*, https://arxiv.org/abs/2603.24717.
- Jeon, Huang and Cai, *Measurement-Based Uncomputation from an Error Correction Perspective*, https://arxiv.org/abs/2609.31605.
- Vilmart, *Completeness of Sum-Over-Paths for Toffoli-Hadamard and the Dyadic Fragments of Quantum Computation*, https://doi.org/10.4230/LIPIcs.CSL.2023.36.
- Public participant proof wrappers: https://github.com/nasir26/vqcc-kaggle/tree/2d3f1d617fbdfceca11bf119984bc66e502c0a10/tasks/invsqrt.
