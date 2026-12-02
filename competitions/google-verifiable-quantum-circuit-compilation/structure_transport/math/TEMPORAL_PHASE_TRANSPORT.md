# Deferred repair as a phase function on the actual circuit history

## Purpose and status

This investigation targets the actual acquired inverse-square-root circuit
whose SHA-256 is
`4c903fac94428b7f3c6754b6867766ea5c3452c20a5a649815bc8b0494ea4e09`.
The binary has 36 qubits, 1,609 HMR occurrences, and 35,503 canonical text
lines. It is the artifact referenced by the current Ozertuu notebook; a notebook
description saying 37 qubits does not override the binary. The source is retained under `../reference_inputs/invsqrt.kmb`; its
complete-domain certificate is `../evidence/invsqrt_full_certificate.json`. Current search reports, rather than this theoretical
note, determine whether a cheaper candidate was actually found.

The original release verifier again passed all 166 preserved files before this
new evidence was generated. No historical mathematics, central formal ledger,
or earlier manifest-bound competition package was modified. These are written
theorems and executed search/reference code, not new Lean-checked declarations.

## 1. Transport equation

Fix the actual input domain D and a padded sequence r of fresh measurement
outcomes. Let q_t(x,r) be the complete quantum basis value immediately before
source instruction t, and b_t(r) its classical storage state. Slot reuse does not
identify two different fresh outcome variables.

Suppose an exact local instrument summary allows a quantum-identity repair
region to be removed, with its only surviving effect a sign

    (-1)^E(x,r).

For instance, E(x,r)=c(r)F(x), where c is the value of the actual guard at the
region's entry. Written classical outputs must either be preserved or be dead
until a definite overwrite. Internal erased outcomes must be independent of
the retained state, as established by the local instrument summary. During
proposal search these premises may be inferred on samples; final acceptance
must not rely on that inference.

Choose legal later insertion cuts and Boolean functions g_t of the quantum and
classical values available at those cuts. If

    E(x,r) = XOR_t g_t(q_t(x,r),b_t(r))

for every admitted x and every padded r, inserting the corresponding signs at
those cuts restores the exact original final branch action. The functions may
be simple at different times even when E has no simple description at a single
cut.

### Proof

For fixed x,r, diagonal sign gates multiply the branch amplitude but change no
basis values. Their product is the sign of the XOR of their Boolean exponents.
The displayed equality therefore cancels the removed region's sign exactly.
The remaining basis trajectory and its classical control decisions are
unchanged. Equality holds for every basis vector and record, so it holds
linearly on arbitrary superpositions and with an arbitrary reference system.
Discarding genuinely private internal outcomes is justified by the separate
instrument summary. Alternatively, the whole emitted candidate can be checked
directly against the desired diagonal-unitary contract, as our implementation
does. QED.

This is an equality of coherent branch operators. Computational-basis output
probabilities alone would not establish it.

## 2. A local gradient can be a cheaper temporal description

For a Boolean function G and target bit t, define its Boolean derivative

    Delta_t G(q) = G(q with q_t=0) XOR G(q with q_t=1).

Because every Boolean function is affine in each individual Boolean variable,
write G=G_0 XOR q_t G_1, with G_0 and G_1 independent of q_t. If an existing
gate changes q_t to q_t XOR h(q) and h is independent of q_t, then

    G(q_after) XOR G(q_before) = h(q_before) Delta_t G(q_before).

Proof: substitute q_t XOR h into G_0 XOR q_t G_1; the two copies of G_0 and of
q_t G_1 cancel. This is exact over the Boolean quotient ring, not a numerical
approximation or an independent-variable relaxation.

For an already required CCX with controls a,b and target t, take
G(q)=q_t q_j for any other unchanged wire j. The identity becomes

    q_t(before) q_j XOR q_t(after) q_j = q_a q_b q_j.

Thus a cubic sign can be implemented by a CZ before and a CZ after an existing
Toffoli, rather than by introducing a new CCZ/Toffoli resource. Both CZs can be
conditioned on the same saved measurement record. The existing Toffoli is
retained. The opportunity is an interaction with an actual nonlinear update;
it does not exist in a static single-cut Clifford description.

If j equals a control, the expression reduces by idempotence and may already
be quadratic. If the target gate is classically conditioned, h includes that
actual guard; it cannot be discarded. Our first structured search conservatively
uses unconditional CCX updates and quantum probes whose entire sampled
record-polynomial is record-independent.

For a path of updates sigma_t, phase potentials satisfy the telescoping law

    XOR_t [G_{t+1}(q_{t+1}) XOR G_t(q_t)]
      = G_final(q_final) XOR G_initial(q_initial).

The intermediate cancellation is meaningful only with each term evaluated on
the same actual trajectory. No claim that high-degree functions are generally
easy follows: finding useful potentials and paying for their realizations are
separate problems.

## 3. Combining repairs can save more than optimizing each separately

Suppose several pending repairs have exponents c_i(r)F_i(x). At a causally valid
set of later cuts, let Q denote the space of available cheap sign functions.
Assume exact relations

    F_i = Q_i XOR XOR_j A_ij H_j,       Q_i in Q, A_ij in F_2.

Then

    XOR_i c_i F_i
      = XOR_i c_i Q_i XOR XOR_j (XOR_i A_ij c_i) H_j.

This follows by distributivity and keeps every original correlation among the
c_i. The expensive repair functions H_j need be implemented once per surviving
class, controlled by a computed classical parity. For example, if
F_1 XOR F_2 is cheap, then two expensive repairs can share one expensive
function plus a cheap residual. Neither repair need be independently removable.

The relevant rank is the rank of the actual repair classes modulo the available
cheap temporal observation space. It is not the rank of the raw quantum state,
an arbitrary uncertainty alphabet, or the number of possible measurement
strings. The lowest-rank basis need not minimize physical cost; gate costs,
causal availability and classical-storage lifetimes constrain synthesis.

If quantum probes themselves depend on records, the equations must be solved
in the joint input/record-function algebra. Treating their values as independent
Boolean inputs can destroy the very cancellation being sought.

## 4. Implementable optimizer

The following pipeline is implemented as an actual-source search, with the
unmodified full-domain verifiers as its acceptance gate:

1. Acquire the canonical current circuit and bind its bytes. Find bounded
   repair intervals whose quantum map returns to its entry value and whose
   sign delta factors through an actual live guard. Preserve the dominance/dead
   checks for changed classical storage.
2. Capture that guard into fresh classical storage at the original entry:
   `BIT_STORE0 b_new; BIT_INVERT b_new if b_old`. This preserves the value when
   the old slot is later overwritten. No quantum ancilla is introduced.
3. Use actual-input samples and every formal measurement record to propose
   phase identities. The tracer runs the frozen polynomial interpreter with
   read-only snapshots; it does not edit its source or promote a sample to a
   certificate.
4. Form a cheap basis at the first legal later cut and augment it with
   quadratic-potential gradients around already existing CCX instructions in a
   bounded future window. Each gradient carries its two exact source positions.
5. Solve for the removed phase in this space, cancel duplicate inserted signs,
   emit a binary candidate, and measure its actual operation counts.
6. Accept only after the complete 3,133,452-input all-record checker and the
   independent exact deterministic-phase checker both accept the same emitted
   binary. A sampled local model, linear solver success, or a good gate count is
   not sufficient.

`record_trace.py` provides the actual trajectory interface. The initial
`fit_temporal_phase.py` tested an unrestricted temporal span on the older 44Q
source. `fit_temporal_gradients.py` restricts the feature class to explicit
potentials around existing nonlinear updates on the actual current 36Q source.
`fit_temporal_z4.py` extends the admitted language with causal single-wire S
and inverse-S phases. The exact carry characterization and its arithmetic
conditions are in `DYADIC_RELATION_LIFT.md`. The tested current-circuit sign
and Z4 families produced no accepted cheaper repair; the bounded evidence and
precise scope are retained in `README.md` and the source-bound search receipts.

The older search revealed an important empirical obstruction: roughly 170,000
distinct sampled temporal functions saturated all 521 sample dimensions. The
resulting dense interpolants were overfits. Nine emitted candidates failed the
complete-domain record check, with retained witness inputs 6,5,10,9,11,13,14,20,12.
This is why a successful sampled span membership is only discovery evidence.
A failed membership, by contrast, can refute the precisely specified feature
family if the finite evaluated feature list and a separating witness are
retained: a universal identity would also hold on those actual sample points.

## 5. Exact blockers

- **Record causality.** A guard-dependent phase cannot be emitted before the
  guard exists. A useful quantum function available only before its HMR does
  not solve that problem.
- **Storage reuse.** A late read of the same slot name may refer to a different
  measurement. Preserve the original value explicitly.
- **Missing conjugation.** Moving CZ(t,j) through CCX(a,b,t) unchanged loses the
  cubic sign a*b*j. The gradient identity records that debt; it does not make
  ordinary commutation valid.
- **Independent outcomes.** Two copies of F controlled by independent outcomes
  do not cancel. Their controls become the XOR of the outcomes; deleting both
  is valid only if that parity is actually zero or F is irrelevant under a
  proved contract.
- **Fractional phase.** Boolean XOR is suitable for signs. Quarter-half-turn
  phases require the exact Z/8 carry/lift rules already implemented in the
  verifier. A sign-only delta model must refuse non-sign residuals.
- **Internal records.** Quantum restoration alone does not justify deleting a
  region if its classical outputs remain observable by the suffix.
- **Global phases.** The contest trajectory contract can distinguish a
  record-dependent global sign even when a channel contract would not. The
  constant feature is therefore emitted as conditional NEG when needed.
- **Source cost.** A Clifford replacement may increase classical storage,
  latency or instruction count. Its actual contest cost and other task files
  still need the official evaluation workflow.

The current notebook's reported exhaustive failures of single-gate edits and
small cubic windows do not rule out this multicut feature class. Those reports
are author-supplied prose rather than executable certificates in the acquired
notebook, so they should be cited with that qualification.

## 6. Connection to the repository and prior art

The relevant checked source mathematics is precise and limited:

- `ContextualObservation.stable_relation_sound` proves that a relation preserved
  by all admitted transitions and current observations is sound for every
  future word. Here the carrier must include the phase debt and live classical
  record; dropping either changes the protected observation.
- `ContextualDegree.mobius_mixed` and
  `bounded_degree_iff_reconstruction` retain chronological substitutions and
  characterize a bounded interaction expansion. Their actual cube hypotheses
  are essential. They do not declare arbitrary quantum functions low degree.
- `ResearchCalculus.derived_extension_conservative` requires each new macro
  to derive from its own premises under old rules. A phase rewrite needs its
  source-specific semantic certificate; a cached name or sample match is not
  that derivation.

Phase transport and nonlinear relational optimization are established ideas.
The contribution sought here is an exact, reproducible improvement of the
specific competition artifact under its full contract, not novelty for the
abstract transport equations:

- Amy and Lunderville, *Linear and non-linear relational analyses for Quantum
  Program Optimization*, POPL 2025, studies phase folding through classical
  control, affine and nonlinear relations, and Boolean polynomial ideals:
  https://arxiv.org/abs/2410.23493
- Yang and Yuan, *MBUndo: Sound, Automatic, and Efficient Measurement-Based
  Uncomputation for Quantum Circuits* (2026), gives static lifetime analysis
  and in-place phase repair of uncomputation intervals after an ancilla's last
  use: https://arxiv.org/abs/2611.02345
- Amy and Ross, *Phase-state duality in reversible circuit design*,
  supplies phase/state tradeoffs for reversible computations and measurement
  uncomputation: https://doi.org/10.1103/PhysRevA.104.052602
- The original supplied competition paper and Kickmix semantics remain the
  operational specification. The previous full-domain record and phase
  checkers are independent acceptance gates, not an official leaderboard
  submission.

Primary-source comparison already prevents calling generic deferred repair,
phase folding, Boolean-ideal optimization, or measurement-based uncomputation
a new discovery. Any novelty claim must identify the actual transformed source
region, a stronger permitted feature class or certified synthesis algorithm,
and the measured improvement over the acquired current baseline.
