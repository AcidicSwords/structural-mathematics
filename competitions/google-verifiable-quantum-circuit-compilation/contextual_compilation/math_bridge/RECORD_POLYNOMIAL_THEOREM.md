# Exact adaptive-record certificates for the real 44-qubit circuit

## What was accomplished

`check_record_polynomials.py` independently checks the stronger public
inverse-square-root circuit, SHA-256
`d0227f3c548ae7f1a409159a143cf4a401de56a2414a5230a3efc4b38e0a8160`.
It handles its actual measurement-conditioned data operations, nested guards,
classical record reuse, conditional measurements, and quarter-half-turn phases.
It does not assume that internal quantum trajectories are independent of the
records. The exact input domain is the official integers 1 through 3,133,452.

This is a written general soundness argument and an executed Python reference.
It has not been formalized in Lean. The canonical Kickmix parser, Python integer
arithmetic, and the reference implementation are in the trusted computing base.
Independent audit and negative controls are recorded separately. No novelty
claim is made: symbolic/path-sum and all-outcome verification have substantial
prior art, including a public all-outcome proof wrapper for this same circuit.

## 1. The correct representation

Let D be the finite admitted input set. Let r_1,...,r_m be fresh independent
formal Boolean variables, one for every syntactic HMR occurrence. If an HMR is
skipped by its classical guard, that variable is ignored. Storage-slot reuse is
separate from variable identity.

Quantum wire values belong to the Boolean-function algebra

    A = Fun(D,F_2)[r_1,...,r_m] / (r_j^2-r_j for all j).

Its elements have unique multilinear normal forms

    q(x,r) = XOR_S a_S(x) product_(j in S) r_j.

Each coefficient a_S is stored as an exact full-input truth table, bit-packed
into one Python integer. Record monomials are finite sets of variables, encoded
as integer masks. Classical bits are the subalgebra with constant-in-x
coefficients. No relationship among the actual input-dependent functions is
discarded: products of their truth tables are pointwise ANDs.

All supported classical reversible and conditioned data operations have exact
polynomial interpretations. For a guard c and target q:

    conditional X:     q' = q + c
    conditional CX:    q' = q + c a
    conditional CCX:   q' = q + c a b
    conditional HMR:   q' = (1+c)q
                       b' = (1+c)b + c r_new.

These identities are in characteristic two. Conditional swaps use
`delta=c(a+b)` and add delta to both wires, with an additional quantum-control
factor for CSWAP. A condition stack stores the evaluated guard function at push
time, rather than a live alias to a subsequently overwritten classical slot.

The implementation refuses a reset whose scheduled target value is nonzero.
This conservative rule matches the cleanup contract and prevents hidden dirty
resets from being accepted.

## 2. Why Boolean arithmetic alone is insufficient for the phase

A quantum sign is an element of the multiplicative group {+1,-1}; its exponent
is naturally modulo two. The stronger circuit also uses quarter-half-turn
phases, so its record-dependent phase must instead be represented in

    B = Fun(D,Z/8Z)[r_1,...,r_m] / (r_j^2-r_j for all j).

One unit means one quarter of a half turn. A sign is four units. Boolean XOR is
not integer addition in this phase ring. For Boolean-valued terms t_i, the exact
lift is

    XOR_i t_i = sum_i t_i - 2 sum_(i<j) t_i t_j
                + 4 sum_(i<j<k) t_i t_j t_k  (mod 8).

Proof: the integer identity
`1-2 XOR_i t_i = product_i (1-2 t_i)` follows by checking that each t_i is zero
or one. Expand the product and divide by -2. Terms involving four or more t_i
have coefficients divisible by eight. The identity remains valid when the terms
share record variables or are equal on only part of D.

Every coefficient in B is represented by three input truth tables, its three
binary digits. Addition uses exact bitwise carry propagation modulo eight.
Boolean products multiply record monomials by set union and input masks by AND.
The normal form is unique over Z/8 despite its zero divisors: evaluation on the
Boolean cube has a triangular zeta matrix with diagonal entries one, whose
inverse is the integral Mobius transform. Therefore a polynomial function is
zero on every record precisely when all its coefficients are zero in B.

The record-constant coefficient, divided by four, contributes to the
deterministic phase theta(x) measured in half turns; theta also includes all
record-independent fine-angle contributions. This total theta is not checked
against the target function in this verifier. Fine-angle Z_POW gates
are admitted only when their activation is independent of records. If their
activation depends on records and their angle is not a quarter-half-turn
multiple, the checker refuses. No phase is rounded.

## 3. All-record coherence theorem

Suppose the interpreter accepts a circuit on D. It has established by exact
operation-by-operation evaluation that for every x and every padded record r:

1. The final quantum bits are the original x and zero scratch.
2. The total phase is the same theta(x) in half turns, because every nonconstant record coefficient
   in B vanishes.
3. Every executed reset is clean.

Then the quantum channel on the subspace spanned by the admissible basis states
is exactly the diagonal unitary

    U_theta |x> = exp(i*pi*theta(x)) |x>.

### Proof, including adaptive measurement schedules

For a fixed record, an HMR has Kraus action

    |x,q> -> 2^(-1/2) (-1)^(r q) |x,0>.

When a conditional HMR is inactive, pad the record with an independent unused
fair bit. This is the identity instrument with two Kraus operators I/sqrt(2).
Such padding changes neither the physical channel nor any subsequently read
classical location: the actual destination retains its old value on that branch.
After padding every syntactic occurrence, all record strings have the same
formal Kraus prefactor 2^(-m/2). This is an exact representation of the adaptive
channel; it is not an assumption that the number of executed measurements is
constant.

Kickmix's classical control bits are functions only of these records. Fixing r
therefore fixes all guards. The remaining operations map each basis input to a
single basis state times its tracked phase. The interpreter proves that its
final branch operator is `2^(-m/2) U_theta` on the whole admissible subspace.
Consequently summing `K_r rho K_r*` over all padded records gives
`U_theta rho U_theta*`. Equivalently, a coherent record dilation factors as the ideal
output times an input-independent record state.

This argument includes off-diagonal coherences and arbitrary entanglement with
an external reference. It does not use computational-basis output probabilities
as a substitute for phase-sensitive equality. If desired, final injectivity also
implies injectivity of every prefix basis map for each fixed record; otherwise
two merged inputs could never be separated by the fixed remaining operations.
Thus all erased values are functions of the retained reachable state for their
particular branch. QED.

## 4. Composing the two actual checks

The present checker proves record independence and complete cleanup. A separate
same-artifact phase check proves that the deterministic phase meets the required
inverse-square-root tolerance. Combining them is justified only when the circuit
hash and exact input domain match.

If for every x in D one sampled record passed the exact phase test, and the
present theorem proves all records have that same phase, every record passes
that phase test. This closes the earlier measurement-sampling limitation for
that circuit in the ideal Kickmix semantics. It does not establish the official
score, finite physical rotation-synthesis error, arbitrary out-of-domain inputs,
or a result for a modified artifact.

The target phase tolerance and the phase-label lower bound are developed in
`../phase_contract/THEORY.md`. That result rules out reducing the number of
exact output phase labels for the full contest domain; it does not bound gate
count or require a full numerical inverse-square-root register.

## 5. Real complexity, limits, and the next research question

The actual 44-qubit source has 1,266 syntactic HMR occurrences. Its measurement
record space has 2^1266 padded assignments. During the executed proof, no quantum
wire required more than seven record monomials, and the maximum observed record
degree was four. The phase accumulator reached 365 nonzero record monomials.
The report records the exact runtime and source bindings.

This is a representation gain in verification: the engine retains the relations
needed to prove the final channel instead of enumerating record strings. It is
not a claim that all adaptive quantum programs remain sparse. The input truth
table is exponential in input width, and record-polynomial expansion can also
be exponential. Explicit term, parity-lift and wall-time caps refuse larger
instances.

The next useful question is whether compact local certificates can replace full
input truth tables while preserving the actual reachable-state ideal and the
adaptive phase relations. That would let the method scale beyond a small input
register. A valid answer needs proof-producing Boolean relations or exact local
instrument summaries; finite samples, guessed low rank, or untracked classical
live outputs do not supply those premises.
