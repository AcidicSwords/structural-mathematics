# DQI: compile the required character, with the representation boundary explicit

## Result and recommendation

The actual task is unusually well matched to observation-directed compilation:
it asks for one Boolean character of a decoded word, not that word itself.
However, several of the most attractive transformations have already been
published. Phase-only Forney recovery, a reciprocal polynomial valid only on
locator roots, in-place syndrome-to-evaluator conversion, tower-field arithmetic,
and compact reversible decoding histories are existing strong baselines.

The defensible contribution developed here is an exact algebraic bridge and a
set of sharply scoped opportunities and obstructions. It is **not a new decoder,
a measured competition gain, a state-of-the-art claim, or a Lean proof**.

`verify_dqi_bridges.py` runs without third-party dependencies. It produces
`algebraic_results.json`, which binds the execution to its source SHA-256.
It certifies a field/basis/mask transfer, checks the syndrome mask quotient,
checks every nonzero trace-pairing rank in the actual field, tests a root-scan-free
reformulation, and retains a counterexample to an invalid BCH shortcut.

The most promising research objective is a compiler that pulls the required
phase functional backwards through arithmetic, uses algebraic relations only
under their exact guards, and emits an independently checkable transformation
certificate. Individual identities below are standard finite-field algebra;
novelty would have to be demonstrated in the compiler's capabilities and results
against current real circuits.

## 1. The actual contract

The supplied paper, Section III.B, fixes q=4096, m=4095, n=70 and error weight
at most 35. Field symbols are encoded in the polynomial basis for

    p(X) = X^12 + X^6 + X^4 + X + 1 = 4179.

Let a be the residue of X and let a_j=a^j. The syndrome is

    S_i = sum_j e_j a_j^(i+1),  i=0,...,69.

For an arbitrary runtime classical bit mask c of length 49140, the circuit must
implement the relative phase

    |S>|0> -> (-1)^(c dot bin(e(S))) |S>|0>.

It preserves all 840 syndrome qubits and clears its workspace. Its score is
R(epsilon_upper) Q^2 T, so arithmetic counts alone do not determine success.
The error symbols are arbitrary nonzero GF(4096) elements, not binary errors.

The public `andigu/uncompute` benchmark is a useful but different contract:
its field modulus is 4331, its phase mask is fixed at compile time, and it
prices TQ rather than the competition's confidence-adjusted Q^2T. A successful
run under that contract is not a competition verification receipt.

## 2. What is already known, and how strong the baseline is

Gu et al., arXiv:2610.22367, and its Apache-2.0 repository report a DQI decoder
with 442397 Toffolis and 1837 qubits, with 7 wrong signs in 100000 tests. It uses
Berlekamp-Massey, phase-only trace pairing, and a precomputed reciprocal locator
derivative. Its root scan costs 23 Toffolis at each of 4024 retained points.
These reported results have not been independently reproduced here.

A current participant repository by Nasir Ali reports a public 897-qubit
SomeJoint decoder and approximately 70-fold DQI score gains over the competition
reference in its later portfolios. These are participant reports, not an
official leaderboard independently retrieved in this investigation. They show
why beating the older 1893-qubit reference would not establish a new frontier.
The mandatory 840 input qubits bound pure qubit-count improvement from an
897-qubit circuit by (897/840)^2 = 1.1403227, with T and R held fixed.

The November 2026 revision of Khattar et al., arXiv:2510.10967, also develops
a compact transition-history representation for Euclidean algorithms, including
direct application to vectors without explicitly materializing Bezout
coefficients. A small-matrix transition representation is therefore a relevant
precedent, not evidence of novelty by itself.

## 3. Exact field and phase-mask transfer

Let F be the competition field and G the field used by Gu's published code.
An isomorphism phi:F->G is a binary linear map M. The exact certificate found
here chooses

    phi(a) = 82 = gamma^3196,

where gamma is the polynomial-basis generator of G. Since 3196 is coprime to
4095, j -> 3196j mod4095 permutes the nonzero evaluation points.

To port the field representation, transform

    S_i' = M S_i,
    e'_(3196j mod4095) = M e_j,
    c'_(3196j mod4095) = M^(-T) c_j.

**Proof.** Field homomorphism and the evaluation-point permutation give

    phi(S_i) = sum_j phi(e_j) gamma^((3196j)(i+1)).

The dual action gives

    (M^(-T)c_j)^T(M e_j) = c_j^T e_j.

Thus both the syndrome and required sign transfer exactly. Apply M before the
foreign-basis subroutine and M^-1 afterwards to restore the required external
syndrome representation. A reversible binary linear map uses CNOT and SWAP only,
so the basis changes need zero Toffolis and zero additional quantum workspace.
They do have Clifford-gate cost; this claim does not mean zero physical cost.

The script checks the 144 binary basis-product identities. Both product maps
are bilinear, so this is a finite exact certificate for all 16777216 input
pairs. It also checks all 4096 basis-map inputs, the actual linear gate sequence,
49152 basis-mask pairings, and 100 sparse-error cases using the real parameters.
The report contains the matrices, inverse, dual mask map, and gate sequence.

**Boundary.** This does not turn fixed-mask compiled code into a runtime-mask
circuit. Mask-specialized tables and optimizations must be replaced by legal
classical-bit operations and controls. Failure-rate assumptions and cost metrics
also require fresh verification.

## 4. The free quotient lives in mask space

Write the syndrome map as a binary matrix H with 840 rows and 49140 columns.
For any mask c and binary vector d,

    (c + H^T d) dot e = c dot e + d dot S.

The last term is a product of classically selected Pauli Z operations on the
syndrome. Consequently masks differing by row(H) are equivalent up to a known
Clifford phase. The residual mask quotient has dimension

    49140 - 840 = 48300 bits.

The rank is exactly 840. Over F, any 70-position restriction of the syndrome
matrix is an invertible diagonally scaled Vandermonde matrix: all points are
distinct and nonzero. Restriction of scalars multiplies rank by 12.

Equivalently write c_j dot bin(e_j)=Tr(kappa_j e_j) using the trace-dual basis.
Choose d_0,...,d_69 so that

    kappa_j' = kappa_j + sum_i d_i a_j^(i+1)

vanishes at any 70 designated positions. This is one nonsingular 70-by-70
classical solve. The removed phase is Tr(sum_i d_i S_i), which is Clifford.
For uniformly random masks, each of the other 4025 positions is additionally
zero with probability 1/4096; the expected number of extra zeros is about one.
Our deterministic sample had 71 zero positions. Seventy is the unconditional
guarantee; 71 is not a theorem for every mask.

This can reduce a scan by about 1.7%, before accounting for other work. It is
already present in the fixed-mask published construction. A runtime-mask
implementation must pay for its classical preprocessing and legal controls,
even where the competition's non-Clifford metric makes them free.

## 5. Why one output bit does not automatically make decoding easy

Suppose the same retained internal representation q(S) must support the phase
for **every** mask c. If q(S)=q(S') then all these characters must agree. If
e(S) differs from e(S'), select a unit mask at a differing bit. The two phases
then disagree. Hence q must distinguish all distinct correctable errors.

Correctable errors have distinct syndromes: the difference of two weight-35
errors has support at most 70, and the corresponding Vandermonde columns are
independent. Thus the common exact observational quotient identifies no two
distinct valid syndromes. It may still admit a more compact injective encoding;
this argument is not a lower bound of 840 bits on arbitrary internal encodings.
It is also not a complexity lower bound on a mask-specific phase algorithm.

A useful separate obstruction concerns field multiplication. For every
nonzero kappa, the bilinear form

    B_kappa(x,y) = Tr(kappa x y)

has binary rank 12. If x!=0, choose z with Tr(z)=1 and set y=z/(kappa x);
then B_kappa(x,y)=1. Thus the left kernel is zero, giving full rank.
The checker confirms rank12 for all4095 nonzero coefficients.

**This is not a Toffoli lower bound.** The ungated phase
(-1)^Tr(kappa x y) is a quadratic Boolean phase and is implementable with CZ
and CNOT gates, hence zero Toffolis. A further quantum root flag makes the
phase cubic. Gu's root-controlled pairing uses12 scalar products plus11
Toffolis for the root test. Arithmetic tensor rank and quantum phase cost must
remain distinct in any transfer from the repository's operator mathematics.

## 6. A lawful route that removes the root scan algebraically

This identity is worth retaining even though its straightforward implementation
is not competitive.

Let the actual error locations be A={a_j:e_j!=0}, of size w<=35, and let

    rho(X) = product_(a in A) (X-a)

be the monic locator in location coordinates. It is the reversed usual
constant-normalized locator: rho(X)=X^w sigma(X^-1).
For any classical phase coefficients kappa_j, interpolate the unique polynomial
q of degree at most4094 satisfying

    a_j q(a_j) = kappa_j  for all4095 nonzero field points.

Let r=q mod rho, of degree less than w. Then

    sum_j kappa_j e_j = sum_(k=0)^(w-1) r_k S_k.

Here S_k is the competition's zero-based syndrome, so S_k=sum_j e_j a_j^(k+1).
Taking the field trace yields the required Boolean phase.

**Proof.** For every occupied location a_j, q(a_j)=r(a_j). Therefore

    sum_j e_j a_j q(a_j)
      = sum_j e_j a_j sum_k r_k a_j^k
      = sum_k r_k sum_j e_j a_j^(k+1).

For w=0, rho=1 and r=0, giving zero phase as required. This needs neither
Forney magnitudes, a derivative inverse, nor an explicit scan of candidate roots.
The script checks the full degree4094 form for every weight0 through35.

**Cost barrier.** The modulus rho depends on the quantum syndrome, so the
remainder is not free classical preprocessing. Direct monic long division at
w=35 has up to (4095-35)*35=142100 field products, before reversibility and
workspace cleanup. Pricing each generic product at42 Toffolis gives about
5.97million forward Toffolis, already far above the existing92,552-Toffoli
root scan plus reciprocal preparation. This estimate is a diagnostic of one
implementation, not a lower bound: some early products have classical factors.
Fast or transposed modular-remainder algorithms might change the balance, but
their quantum workspace and cleanup costs must be included. No gain is claimed.

The precise research question is whether one can compile only the final
syndrome pairing through this parameter-dependent remainder map, avoiding
materializing r and achieving a favorable Q^2T tradeoff. The repository's
fixed-operator compression theorems do not automatically answer it: rho is
quantum data, so treating its companion matrix as a fixed operator would change
the problem.

## 7. A rejected shortcut with an exact breaker

For binary BCH errors one often exploits S_(2i)=S_i^2. That relation fails for
arbitrary GF(4096) symbols. A single error e=2 at location1 gives S_1=S_2=2,
while S_1^2=4. The valid relation squares the error symbols as well:

    (sum_j e_j a_j^i)^2 = sum_j e_j^2 a_j^(2i).

Replacing70 supplied syndromes by35 using the binary relation would therefore
silently change the competition's error model. This breaker is retained in the
machine-readable results.

## Sources and provenance

- Supplied paper2610.23832v2, SectionIII.B: actual competition contract and score.
- https://arxiv.org/html/2610.22367v1 : Gu et al.; existing phase-only decoder.
- https://github.com/andigu/uncompute/tree/64b5a13aa249f1360846657392e6c66817b26d0f/tasks/dqi-reed-solomon : source and exact task differences.
- https://arxiv.org/html/2510.10967v2 : Khattar et al.; November18 revision and transition-history representation.
- https://github.com/nasir26/vqcc-kaggle/tree/2d3f1d617fbdfceca11bf119984bc66e502c0a10 : participant-reported contemporary circuits and scores.
- https://github.com/MaricelPS/verifiable-quantum-compilation/tree/bdae1291ed3bb468a0dfbaf17ef17ac5d1835aed/dqi : another public runtime-mask implementation and tower-field baseline.

The `upstream-uncompute/` checkout is inspection material, not part of this
research deliverable. The standalone checker imports none of it. No official
competition assets, credentials, submissions, or claimed leaderboard results
were obtained or produced by these experiments.
