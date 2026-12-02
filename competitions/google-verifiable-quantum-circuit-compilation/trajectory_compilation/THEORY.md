# Compilation through reachable encodings and measurement histories

## Status and protected consequence

This note gives written algebraic proofs and specifies the contracts used by
the executable experiments in this directory. These are not new Lean
declarations or a claim of a new general quantum-computing theorem. The
competition still requires the complete circuit, its accepted inputs,
measurement branches, phases, outputs, and charged resources. A local identity
or smaller intermediate representation does not by itself improve a score.

The useful interpretation of a computation's history is a **known encoding**
and a **classical measurement record**. An unobserved physical environment is
not automatically an accessible computational resource. Learning that
environment is a different system-identification problem.

## 1. A known intermediate encoding is sufficient

Let H be a logical Hilbert space, and let E_t:H→K_t be isometries describing
the encodings actually reached at program boundaries. Let U_t be the desired
logical unitary at step t. A physical operation V_t is sufficient when

    V_t E_t = E_(t+1) U_t.

The equality is required on all of H, including phases. Multiplying the
equalities gives

    V_(T-1) … V_0 E_0 = E_T U_(T-1) … U_0.

Thus an endpoint decoder D with D E_T=E_out recovers the required output.
There is no requirement that each intermediate encoding be a collection of
clean scratch wires. There *is* a requirement to implement each transition
and the endpoint decoder, and to include their resources in the cost.

When all encodings are square unitaries, a possible transition is
V_t=E_(t+1) U_t E_t†. This formula is a correctness identity, not a cheap-gate
construction. For proper isometries it specifies the operation only on the
reached image; a physically valid extension remains necessary.

For a measured computation, replace V_t by branch Kraus operators K_(t,m).
A particularly useful sufficient contract is

    K_(t,m) E_(t,h) = a_(t,h,m) E_(t+1,hm) U_t,

where a_(t,h,m) is independent of the logical input and
Σ_m |a_(t,h,m)|²=1. The same telescoping argument works separately for each
history. A competition that tracks an absolute phase may require correction
of a history-dependent scalar phase even when that phase would be invisible
in an uncontrolled physical experiment. The checks here preserve the stated
competition phase contract.

## 2. Exact reachable charts authorize contextual identities

Let S⊆F₂ⁿ be the set of computational-basis configurations reached at a
boundary. Let C_S be the span of {|s⟩:s∈S}. If two linear operations have the
same output vector, with the same phase and branch amplitude, on every |s⟩,
they agree on C_S by linearity. They also agree when C_S is entangled with a
reference system: tensoring this equality with the reference identity
preserves it.

Consequently, for classical reversible data maps accompanied by phases, an
exhaustive truth-table equality on an independently certified S can be a
quantum replacement certificate. Checking just measured output distributions,
or just the classical value map, is insufficient.

In the Boolean ring

    R_n = F₂[x₁,…,xₙ]/(x₁²−x₁,…,xₙ²−xₙ),

define I(S)={f:f(s)=0 for every s∈S}. Functions f and g can be interchanged
on the chart precisely when f−g∈I(S). This is the algebraic form of using
information forced by the preceding trajectory. The quotient R_n/I(S) can
still be exponentially large; the equality gives no automatic efficient
description or circuit.

An over-approximation S′⊇S is safe: an identity proved on S′ holds on S.
The DQI local experiment uses this direction. A source-wide conservative
analysis certifies that only twelve local input wires may be nonzero;
all 4,096 assignments to those wires are checked. No independence of their
actual quantum functions is assumed.

## 3. Updating a quotient-invariant direction gives a reversible extension

Let A∈GL_n(F₂), V:F₂ʳ→F₂ⁿ be linear, c∈F₂ⁿ, and S⊆F₂ⁿ. Suppose the
required value map on S is

    F(x)=A x + V f(x) + c.

Set B=A⁻¹V, W=im(B), and let π:F₂ⁿ→F₂ⁿ/W be the quotient. Suppose a
function g:F₂ⁿ/W→F₂ʳ satisfies

    V f(x)=V g(πx)  for every x∈S.

Then

    H(x)=x+B g(πx)

is an involution on the entire ambient cube. Indeed πH(x)=πx, and hence
H(H(x))=x+B g(πx)+B g(πx)=x. Therefore

    F_tilde(x)=A H(x)+c

is a permutation of F₂ⁿ and agrees with F on S.

The executable compiler reduces V to a basis of its image. A CNOT change of
coordinates makes each update direction a distinct target coordinate. If the
components of g are quadratic in the remaining coordinates, their products
can be factored into ANDs of linear forms. X, CNOT, and Toffoli gates then
realize an explicit ambient reversible extension. The product controls do
not depend on any of the target coordinates, so the target updates commute.
The output affine map and constant are then applied.

The code also permits a singular initial A when a linear correction can be
moved from V f into A to make A invertible. Both sides of the corrected
identity must still agree on every chart point. A failed coordinate
completion or quadratic fit rules out only that tested representation.

**Additional obligations.** The source's measurement-dependent phases must
match the candidate; quantum and classical output interfaces must match;
discarded classical records must be dead before any use. The value-map
theorem alone discharges none of those obligations. `contextual_multi.py`
explicitly rejects a nonzero residual phase and leaves record liveness to
the source-level caller.

## 4. Relocating a functional measurement

Suppose a valid source block acts on a code basis as

    |x⟩ → |F(x)⟩ |g(x)⟩,

where F is injective on the permitted domain and the measured bit g is a
function of the retained coherent information. Measuring the second register
in the X basis, recording m, and resetting it to zero gives the branch map

    |x⟩ → 2^(-1/2) (-1)^(m g(x)) |F(x)⟩ |0⟩.

The probability of either outcome is 1/2 for every input state supported on
the code. One may instead obtain m earlier by X-basis measurement of a clean
zero qubit, perform a reversible extension of F, and apply exactly the same
diagonal phase (-1)^(m g(x)), expressed either in the input or output chart.
This produces the same branch map, not only the same basis-state output.

If m has later classical consumers, those consumers must receive the same
record at the same logical point. A conditional original measurement also
requires preserving the old classical value on inactive branches. A fresh
classical bit can store the pre-sampled record until that point; deleting
or setting m to zero is not this transformation.

The injectivity/functional hypothesis matters. If erasing the measured bit
merges distinct retained configurations, an X-basis measurement need not be
an input-independent fair coin on coherent inputs. A basis-only sampler
would miss this obstruction. Likewise, moving the record does not remove
the cost of synthesizing g or F, and a delayed phase may remain expensive.

## 5. Where the analogy with physical memory stops

A known frame can encode the effects of a history without retaining a
literal path. Distinct histories may have the same action on the protected
code. Conversely, different residues can matter later even when a present
measurement cannot distinguish them. A proposed quotient is valid only
against all downstream observations required by the task.

Physical device memory is described by multi-time processes and their
response to interventions. Characterizing it can improve control, but does
not permit reading an arbitrary unknown quantum history without disturbance,
or reconstructing every microscopic path from one response. The ideal
Kickmix competition does not supply an unspecified environment as a free
resource. Our compiler uses the explicitly represented coherent functions,
phases, and measurement records in its source circuit.

## Prior art and attribution

These principles connect established reversible synthesis, subspace-aware
program reasoning, measurement-based uncomputation, and process theory. The
work here is their source-bound application to the retained competition
circuits; novelty of a particular compiler construction requires separate
comparison and a demonstrated result.

- Craig Gidney, *Halving the cost of quantum addition*, Quantum 2, 74 (2018),
  https://doi.org/10.22331/q-2018-06-18-74.
- Thomas Häner, Torsten Hoefler, Matthias Troyer,
  *Assertion-Based Optimization of Quantum Programs*,
  https://arxiv.org/abs/1810.00375 and https://doi.org/10.1145/3428201.
- Robert Rand, Jennifer Paykin, Dong-Ho Lee, Steve Zdancewic,
  *ReQWIRE: Reasoning about Reversible Quantum Circuits*,
  https://arxiv.org/abs/1901.10118.
- Matthew DeCross, Eli Chertkov, Megan Kohagen, Michael Foss-Feig,
  *Qubit-Reuse Compilation with Mid-Circuit Measurement and Reset*,
  https://doi.org/10.1103/PhysRevX.13.041057.
- Gregory A. L. White et al., *Demonstration of non-Markovian process
  characterisation and control on a quantum processor*,
  https://doi.org/10.1038/s41467-020-20113-3.
- Official benchmark and verification contract:
  https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation/.
