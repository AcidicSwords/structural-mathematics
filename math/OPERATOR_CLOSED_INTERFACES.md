# Operator-closed sufficient interfaces

This is the maintained continuation of the [arithmetic, factoring, gauge, and absorption foundations](RELATIONAL_FOUNDATIONS.md). It develops the supplied interface proposal against the actual repository sources. Source acquisition, admitted ports, arithmetic precision, nonlinear closure, and attainment are retained as separate obligations.

The six records below have complete written statements and proofs. Their reproducible implementations and exact verification scopes are in [the application guide](../applications/sufficient_interfaces/README.md). Cross-branch premises are pinned in [the connection map](../docs/sufficient_interface_connections.json); they are not silently treated as imported Lean dependencies. New auxiliary Lean proofs have their own fresh audit. The existing core workbench transcripts remain historical evidence and were not rebuilt as part of this continuation.

## SI.01 — Sufficient interfaces, source acquisition, and completion

## Operator-closed sufficient interfaces: acquisition, memory, and attainment

This continuation develops the supplied proposal inside the existing structural-mathematics project. The common object is an interface sufficient for specified observations under specified future operations. The new contribution is a set of exact acquisition, composition, and completion mechanisms, with worked sources and executable certificates. It does not identify all source systems with one linear vector space, and it does not infer low computational cost from a small formula alone.

### The strengthened common statement

For states \(X\), allowed maps \(A_j:X\to X\), and an observer \(q:X\to O\), a code \(C:X\to Z\) is sufficient if there are updates \(T_j\) and a decoder \(d\) such that

\[
CA_j=T_jC,\qquad q=dC.
\]

Word induction proves preservation of every future output. This is CO.01's existing contextual-realization law. In a linear setting, annihilating the span of all future observation rows gives the minimal quotient. On a nonlinear promised carrier, polynomial or rational decoders can require exponentially fewer coordinates than the full linear observation span. The repository's AG.05 already gives an exact example; the Gaussian/Pfaffian family below supplies a different, analytically structured realization.

The important extension is how the code becomes trustworthy and usable:

1. **Acquire from the source.** A recurrence proposal from a finite prefix must be closed by an actual source law or dimension bound. A spectral tail, probability floor, or dual slack must likewise come from the stated source.
2. **Retain every admitted port.** A compressed autonomous evolution may cease to be sufficient after a new input, initial state, feedback loop, or joint observation is allowed.
3. **Carry the required response data.** Depending on the receiver, these include multiplicative normalization, a memory kernel, a physical metric, arithmetic precision, or an exact feasibility witness.
4. **Price the computation.** Observation calls, algebraic operations, coefficient lengths, precision, and output representation are separate. A logarithmic number of arithmetic operations does not print an integer with an exponential number of digits.
5. **Force attainment.** A relaxed optimum, a valid factorization, or a candidate spectrum becomes the requested answer only through its appropriate completion certificate.

### Five concrete gains from combining the mathematics

#### Residual acquisition removes exactly the already-explained modes

If a scalar source sequence has minimal annihilator \(\mu\), applying a candidate filter \(p\) produces a residual sequence with minimal annihilator

\[
\mu_{\rm residual}=\frac{\mu}{\gcd(\mu,p)}.
\]

This is an exact law for learning only what a current representation misses. It connects Hankel acquisition to the repository's FI.02 receiver-directed return objective and to removing the old factor of an arithmetic tower before acquiring the new one. Reconstructing an integral projector can require more precision than merely applying the polynomial filter, so the valued receiver contract remains active.

#### A compact closed family can survive full linear rank

Local invertible holographic changes preserve boundary matrix ranks. Yet Gaussian/Pfaffian signatures can have exponentially large flattening rank while being described and composed by a quadratic number of parameters. Their tractability comes from closure under a particular contraction grammar. A four-port quartic residual detects the first failure of that closure; a small number of such defects admits an exact branch expansion with a stated cost.

#### Positivity and parity together force a discrete optimum

An SDP dual slack gives an exact expression for the continuous relaxation gap. When the original states are signs, an integer factorization of that slack places the residual in a constrained parity lattice. A lower bound on this discrete residual strengthens the relaxation. A sign assignment attaining the strengthened bound proves the combinatorial optimum. The worked graph family requires both the positive and arithmetic parts of the certificate.

#### The derivative of an eliminated response preserves a different consequence

The passive-network response derivative is reconstructed capacitance. The negative Hamiltonian Schur derivative is reconstructed Hilbert norm. The Markov return derivative records elapsed time. Equality of the static response alone does not preserve those quantities. This connects the earlier Yang–Mills return certificate, the new cable calculation, and the absorption program through an exact differentiable elimination law.

#### Excursion order controls real sensitivity and arithmetic precision

A perturbation linking a boundary-visible sector to a hidden sector enters a closed return twice, but an input already inside the hidden sector needs only one crossing. The same source therefore has a second-order boundary-response change and a first-order hidden-input response. Over the reals this determines a resolvent error bound; over a prime-power ring it determines which observation loses a factor witness. A fixed positive paired block has an especially strong certificate: vanishing of its quadratic Gram coefficient forces exact transparency at every admissible coupling.

### Why the proposed three-regime classification needs a more precise replacement

Finite linear rank, analytic approximation, and exponential growth are useful phenomena, but they are not an exhaustive computational classification. Four questions must be kept independent:

| Question | A useful certificate | What it does not establish alone |
|---|---|---|
| Does a finite linear realization exist? | Finite observer/reachable rank and actual closure equations | Cheap discovery of the rank or source entries |
| Does a compact nonlinear family close? | Local algebraic identities and an exact gluing rule | Small linear rank, arbitrary-network tractability, or cheap chart discovery |
| Can omitted dynamics be bounded? | A residual norm, resolvent margin, controlled tail, or source-dependent approximation theorem | Uniformity over time in neutral modes or over a continuum limit |
| Does a compressed or relaxed answer attain the original target? | Integral witness, exact dual equality, lattice separation, or physical reconstruction | Automatic truth merely from a successful optimizer or kernel build |

In particular, an invertible basis change cannot reduce intrinsic linear Hankel rank. Singular-value decay depends on the chosen norms and conditioning. Exponential state count does not by itself prove an exponential query lower bound. Planar Pfaffian closure and the repository's nonlinear polynomial decoders supply constructive routes outside a rank-only classification.

### How this returns to Yang–Mills and factoring

The new material sharpens the two existing targets without changing their status.

For **factoring**, apply source-defined polynomial filters to the observer or return sequence, then acquire only the remaining literal distinctions. Distinct hidden-component annihilators, ranks, or vanishing depths can make a pivot noninvertible and yield a gcd factor. A finite prefix is only a proposal; arithmetic denominators and prime-power multiplicities remain part of the certificate. The general challenge is a broadly cheap source/filter selection law.

For **Yang–Mills**, a boundary response must remain valid after physical blocks are coupled. Input/output factorization gives an exact finite-dimensional gluing criterion; the Schur response and its derivative specify the spectral equation and reconstructed norm. The paired-excursion estimate supplies a controlled local perturbation law, while the phase example explains why stable omitted modes alone do not control every neutral consequence. The remaining major theorem is a physical-scale-uniform response/coercivity estimate for the actual coupled gauge system.

For **hard combinatorial problems**, first test whether local sources lie in a family closed under the required contractions. If they do not, retain their actual defects. A useful representation can then be parameterized by the number and interaction of those defects instead of the full assignment space. If a convex relaxation is used, acquire the arithmetic conditions for lifting its conclusion back to the discrete source.

These are applications of one research discipline: retain the distinctions that can affect the requested consequence under the allowed grammar, prove the representation remains closed, and carry a certificate for every discarded direction.

## SI.02 — Certified recurrences and acquisition of the unexplained factor

## Source-certified acquisition and the recurrence of the remaining defect

### Result and connection to the repository

The supplied operator-closed interface language is already represented in the repository by `ContextualObservation.lean`, `HankelRealization.lean`, `Horizon.lean`, and the FI.02 port-return construction. Its useful next step is to make the distinction between a proposed finite model and an acquired all-future certificate executable.

The new positive result developed here is an exact defect-isolation law:

\[
\boxed{\text{minimal recurrence of }qA^k f(A)v
=\frac{\mu}{\gcd(\mu,f)},}
\]

where \(\mu\) is the minimal observable recurrence of \(qA^kv\). A previously acquired factor can therefore be removed before acquiring the remaining behavior. The residual represents only the still-unexplained observable modes, with their multiplicities. A source-derived closure certificate for this residual completes a global recurrence without a full ambient operator algebra.

This is a composition of established cyclic-module and recurrence algebra with the repository's receiver-first acquisition discipline. No claim of publication priority is made. The source-based algorithm, exact examples, and separate formal kernel below state what has actually been acquired.

### 1. The correct scope of Hankel–Krylov reconstruction

Let \(h_k=qA^kv\) over a field \(K\), and suppose the reachable-and-observable quotient has finite dimension \(r>0\). Its state is cyclic because it is generated by one vector under one operator. Its dual is cyclic because one scalar receiver and its continuations separate the quotient. Hence

\[
v,Av,\ldots,A^{r-1}v
\quad\text{and}\quad
q,qA,\ldots,qA^{r-1}
\]

are bases of the corresponding minimal state and dual spaces. The leading Hankel matrix

\[
H_r=(h_{i+j})_{0\le i,j<r}
\]

is consequently invertible, and every larger leading Hankel matrix has rank \(r\). With \(H_r^+=(h_{i+j+1})\), the exact realization in the Krylov basis is

\[
\bar A=H_r^{-1}H_r^+,
\qquad \bar v=e_0,
\qquad \bar q=(h_0,\ldots,h_{r-1}).
\]

These are exact reconstruction statements **when the global rank is known or independently certified**. They do not allow the rank to be declared from a finite plateau of measured Hankel ranks.

#### A source-realized counterexample to premature rank detection

The first six observations

\[
(1,2,5,12,29,70)
\]

fit \(h_{k+2}=2h_{k+1}+h_k\), with

\[
H_2=\begin{pmatrix}1&2\\2&5\end{pmatrix},
\quad H_2^{-1}=\begin{pmatrix}5&-2\\-2&1\end{pmatrix},
\quad \bar A=\begin{pmatrix}0&1\\1&2\end{pmatrix}.
\]

Let \(J_7\) be the nilpotent shift on basis \(e_0,\ldots,e_6\), \(J_7e_i=e_{i+1}\) for \(i<6\) and \(J_7e_6=0\). The direct-sum source

\[
A'=\bar A\oplus J_7,
\quad v'=e_0\oplus e_0,
\quad q'=(1,2)\oplus e_6^T
\]

has observations

\[
h'_k=h_k+\mathbf1_{k=6}.
\]

It agrees on all six displayed terms, and its leading \(3\times3\) Hankel matrix still has rank two because that matrix uses only \(h_0,\ldots,h_4\). Nevertheless \(h'_6=170\), whereas the proposed recurrence predicts \(169\). Both are honest finite-dimensional linear sources. The nine-dimensional delayed source has minimal polynomial \(x^7(x^2-2x-1)\).

The executable reference therefore calls the output of a finite prefix a `Proposal`. It becomes an accepted recurrence only after a source certificate is supplied.

### 2. Finite certificate from a known source dimension

Let an explicit source \((A,q,v)\) have dimension \(D\), and propose

\[
f(x)=x^r-\sum_{i=0}^{r-1}c_ix^i.
\]

Define its scalar recurrence residual

\[
e_k=qA^kf(A)v
=h_{k+r}-\sum_{i=0}^{r-1}c_i h_{k+i}.
\]

**Theorem A — Source-conditioned recurrence certificate.** If \(e_0,\ldots,e_{D-1}\) are zero, then every \(e_k\) is zero. If they are not all zero, their first nonzero index \(j\) gives the actual observation \(h_{j+r}\) that first disagrees with the candidate initialized from \(h_0,\ldots,h_{r-1}\).

**Proof.** Cayley–Hamilton gives an order-\(D\) recurrence for \(qA^kw\) for every fixed \(w\), in particular \(w=f(A)v\). A recurrence with its determining initial window zero remains zero by induction. If the first nonzero residual occurs at \(j\), all earlier predictions agree by the same induction, so the nonzero residual is an actual discrepancy at time \(j+r\). ∎

This needs \(D+r\) consecutive source observations, not an enumeration of all future times. If the known observable dimension is bounded by \(d<D\), that bound replaces \(D\). If a smaller source-derived residual realization has dimension \(s\), only \(s\) residual tests are needed. The proof requires the bound; it does not infer it from an arbitrary successful prefix.

The certificate is receiver-relative. For example, take

\[
A=\operatorname{diag}(2,3,7,11),\quad
v=(1,1,1,1)^T,\quad q=(1,1,0,0).
\]

The filter \(f(x)=(x-2)(x-3)\) has

\[
f(A)v=(0,0,20,72)^T\ne0,
\qquad qA^kf(A)v=0\quad\text{for every }k.
\]

Requiring full vector annihilation would acquire two irrelevant directions. The scalar certificate accepts the exact order-two observable interface.

### 3. The recurrence of the remaining defect

Let

\[
\operatorname{Ann}(h)=
\{p\in K[x]:qA^kp(A)v=0\text{ for every }k\ge0\}.
\]

This is an ideal. When the scalar behavior has finite rank, it has a unique monic generator \(\mu\), the minimal observable polynomial. The zero behavior has \(\mu=1\).

**Theorem B — Exact residual annihilator.** For any polynomial filter \(f\), let \(e_k=qA^kf(A)v\). Then

\[
\boxed{\operatorname{Ann}(e)
=\left(\frac{\mu}{\gcd(\mu,f)}\right).}
\tag{1}
\]

In particular, the minimal residual dimension is

\[
\boxed{r_{\rm residual}=\deg\mu-\deg\gcd(\mu,f).}
\tag{2}
\]

**Proof.** Since polynomials in \(A\) commute,

\[
p\in\operatorname{Ann}(e)
\iff pf\in\operatorname{Ann}(h)
\iff \mu\mid pf.
\]

Write \(g=\gcd(\mu,f)\), \(\mu=g\mu_0\), \(f=gf_0\), so \(\gcd(\mu_0,f_0)=1\). Euclid's lemma gives

\[
\mu\mid pf
\iff\mu_0\mid pf_0
\iff\mu_0\mid p.
\]

Thus the residual ideal has generator \(\mu_0\). ∎

This retains multiplicity. With

\[
\mu=(x-2)^3(x-3)^2,
\qquad f=(x-2)^2(x-7),
\]

the residual polynomial is

\[
(x-2)(x-3)^2,
\]

not merely the product of the distinct surviving eigenvalues. Jordan depth is consequential information.

#### Completing a proposed recurrence from the residual

Suppose an independently certified residual recurrence has monic polynomial \(g\). Then

\[
g(A)f(A)v
\]

is invisible to every future receiver, so \(fg\) is a global annihilator of the original observation sequence. If \(g\) is the minimal residual polynomial, then

\[
fg=\frac{f\mu}{\gcd(f,\mu)}=\operatorname{lcm}(f,\mu)
\]

for monic \(f\). It equals the minimal original polynomial only when \(f\mid\mu\). An extraneous candidate factor can therefore make the completed realization sufficient but nonminimal; it must not be declared minimal without a further rank certificate.

If \(r=\deg f\), \(s=\deg g\), the resulting recurrence has order \(r+s\). Its coefficients and first \(r+s\) values determine all later outputs. Conditional on an acquired bound \(s\), the first \(2s\) residual moments can be obtained from the first \(r+2s\) original moments. Their source cost is separate from arithmetic on those scalars.

#### Executed residual acquisition

For

\[
h_k=2^k+3^k+5^k,
\qquad f(x)=(x-2)(x-3)=x^2-5x+6,
\]

the residual is

\[
e_k=h_{k+2}-5h_{k+1}+6h_k=6\cdot5^k.
\]

In the explicit diagonal source, \(f(A)v=(0,0,6)^T\), and the literal source identity

\[
A f(A)v=5f(A)v
\]

certifies the one-dimensional residual law. The completed polynomial is

\[
f(x)(x-5)=x^3-10x^2+31x-30.
\]

The point is not that this elementary exponential sum is difficult. It exhibits the acquisition rule exactly: preserve the explained factors, acquire only the remaining response, and compose the certificates. It is the one-letter analogue of closing the simulation-defect module in the prior anchored residual construction.

### 4. The arithmetic tower gives a nontrivial instance of the same filtering law

The earlier source calculation for \(C_4:y^2=1-x^8\) over \(\mathbb F_3\) acquired

\[
\det(I-TF)
=(1+3T^2)(1-2T^2+9T^4).
\]

Consequently its Frobenius characteristic polynomial is

\[
\chi_F(t)=(t^2+3)(t^4-2t^2+9).
\tag{3}
\]

The map \(C_4\to C_2\), \((x,y)\mapsto(x^2,y)\), supplies the old elliptic factor. Filtering by \(F^2+3I\) kills that factor. Equation (1) identifies the remaining annihilator as \(t^4-2t^2+9\), including the exact multiplicities and coefficient field. This is a source-certified geometric factor removal, not a guess from finitely many point counts.

For even-time traces \(a_k=\operatorname{tr}(F^{2k})\), the minimal polynomial reduces further to

\[
\mu_{
m even}(x)=(x+3)(x^2-2x+9)
=x^3+x^2+3x+27.
\]

The checked initial traces are

\[
(a_0,a_1,a_2,a_3)=(6,-2,-10,-146).
\]

Applying the inherited-factor filter \(S+3\) to the shift \(S:a_k\mapsto a_{k+1}\) gives

\[
e_k=a_{k+1}+3a_k,
\qquad(e_0,e_1,e_2)=(16,-16,-176),
\]

and the remaining recurrence is exactly

\[
e_{k+2}=2e_{k+1}-9e_k.
\]

The full point count is then

\[
\#C_4(\mathbb F_{3^{2k}})=3^{2k}+1-a_k.
\]

The executable check evaluates this consequence at \(k=10^{18}\) modulo \(10^9+7\), and independently checks it by exponentiation in \((\mathbb Z/(10^9+7))[\sqrt{-2}]\). This uses the previously acquired Frobenius data at the known prime three. It is not an oracle for an unknown prime factor of a composite integer.

#### Filtering is cheaper in precision than reconstructing every projector

Let \(f(t)=t^2+3\), \(g(t)=t^4-2t^2+9\). Their exact Bézout identity is

\[
\boxed{g(t)-(t^2-5)f(t)=24.}
\tag{4}
\]

The rational old and new spectral projectors are therefore

\[
P_{\rm old}=\frac{g(F)}{24},
\qquad
P_{\rm new}=-\frac{(F^2-5I)(F^2+3I)}{24}.
\tag{5}
\]

The filter \(f(F)\) itself uses no division. It annihilates the old sector and is invertible on the new sector over characteristic zero. Reconstructing the new state from that filtered output by the displayed formula introduces division by \(24\). At the Tate prime \(\ell=2\ne3\), the generic formula needs three extra binary digits to retain a prescribed output precision. This is a sufficient precision budget for that formula, not a universal lower bound.

The source geometry supplies a better interface. Let \(\tau(x,y)=(-x,y)\) be the deck involution. Then

\[
P_{\rm old}=\frac{I+\tau^*}{2}.
\tag{6}
\]

On the old sector \(g(F)=24I\), and on the new sector \(g(F)=0\). Hence

\[
\boxed{g(F)=12(I+\tau^*).}
\tag{7}
\]

The extra source operator \(\tau^*\) certifies the cancellation in the spectral numerator. Its projector formula needs only one extra binary digit under the same generic error accounting. The actual optimal precision depends on the lattice and may be better still.

This is a concrete way in which weaving the theories together improves the acquisition problem: a Frobenius-only spectral formula and a geometric deck-transformation formula determine the same rational projection, while their available source certificates expose different integral precision costs. The geometry does useful work beyond merely predicting the eigenvalues.

Reducing (4) modulo two merges the factors: \(f=(t+1)^2\) and \(g=(t+1)^4\). A rational spectral splitting must therefore not be silently reduced to an integral splitting. The repository's Smith/valuation records supply the correct bookkeeping.

### 5. Huge-index consequences and their real cost

Once a monic recurrence

\[
h_{k+r}=\sum_{i<r}c_i h_{k+i}
\]

is certified, compute

\[
x^K\equiv\sum_{i<r}b_i x^i\pmod{x^r-\sum_{i<r}c_i x^i}.
\]

Then \(h_K=\sum_{i<r}b_i h_i\). Binary exponentiation uses \(O(\log K)\) polynomial products; the reference implementation uses \(O(r^2\log K)\) coefficient operations. More sophisticated polynomial multiplication changes the arithmetic cost, not the need to acquire and certify the recurrence.

For the Pell observations, the executed result is

\[
\boxed{h_{10^{18}}\bmod 1{,}000{,}000{,}007=757{,}426{,}027.}
\]

The run uses 83 polynomial products, of which 59 are squarings; the exponent has 60 binary digits. Independent matrix exponentiation confirms the value.

Expanded integer output has a different cost. Since \(h_0=1\) and \(h_{k+1}\ge2h_k\),

\[
h_k\ge2^k.
\]

Thus \(h_{10^{18}}\) has at least \(10^{18}+1\) binary digits. Sixty-bit exponentiation control does not make writing that integer cheap. A modular value, a recurrence, or an arithmetic circuit is a different requested consequence with a different output size.

Over \(\mathbb Z/N\mathbb Z\), the monic remainder computation uses no division. If recurrence coefficients were acquired over \(\mathbb Q\), their denominators must be units modulo \(N\) before transport; a nonunit denominator supplies a gcd test or invalidates that transported coordinate chart. This is exactly where the preceding factoring and precision work attaches.

### 6. Multiple operators and the price of knowing that the interface closes

For a finite alphabet, a single scalar sequence is replaced by the word series \(f(w)=qA_wv\). Forward/backward closure and source-tagged counterexamples are classical weighted-automaton constructions. For explicit source and candidate state dimensions \(D,r\), a nonzero difference series has an actual distinguishing word of length at most \(D+r-1\). The proof applies the reachable-space horizon to the block-diagonal difference realization.

The repository's stronger existing construction avoids acquiring the complete difference algebra: it uses actual prefix anchors, closes only the simulation residuals, and reconstructs an actual source-word counterexample from scalar coset receipts. Its prime-power version retains presentation relations and Smith valuations. The one-letter theorem (1) makes that residual refinement algebraically transparent: it identifies the part of the observable minimal polynomial that the candidate has not removed.

There is no universal cost law depending only on final behavioral rank. The previous source-query theorem already gives a zero-output behavior whose exact verification requires \(D-1\) scalar matrix queries. The query transcript must exclude alternative source operators that reveal a later distinction. A rank-zero output is cheap to represent and can still be expensive to establish.

Accordingly, the proposed three-regime table should become a list of **conditional capabilities**:

| Available structure | Valid conclusion | Additional acquisition obligation |
|---|---|---|
| Certified finite recurrence/word closure | All future requested outputs follow from the finite interface | Source evaluation, closure certificate, coefficient precision |
| Uniform approximation theorem in a fixed norm/window | A stated error target can be met with the resulting number of modes | Mode acquisition and a certified tail bound |
| Explicit family of indistinguishable source completions | Query lower bounds for the specified oracle | A proved adversary/information argument |

Finite rank by itself is not a complexity theorem. One small Hankel singular value by itself does not control the full tail. Exponential decay \(\sigma_j\le C\rho^j\), an appropriate system-error theorem, and efficient mode acquisition are needed for a logarithmic approximation claim. A change of basis can change singular values unless the norm and its conditioning are transported as well.

### 7. Verification and formal scope

`certified_recurrence.py` implements finite-prefix proposals, exact source-conditioned certificates, known-dimension reconstruction, and monic modular evaluation. It uses only the Python standard library. The independent check script uses SymPy to compare algebraic minimal polynomials and modular matrix powers.

The executed record includes:

- The exact Pell Hankel extraction and its actual delayed-source counterexample.
- A receiver-valid certificate with a nonzero full-state residual.
- Literal rank-one acquisition of the missing \(5^k\) mode.
- A repeated-pole multiplicity example.
- 100 seeded exact rational tests of the annihilator gcd law.
- 63 independently checked modular consequences over prime and composite moduli.
- The C4/C2 even-Frobenius filtering law, projector Bézout identities, and a huge-index modular point count.

`CertifiedRecurrence.lean`, using the repository's Lean 4.19.0 version and only `Std`, checks eight declarations: finite determinacy under a supplied recurrence law, a zero-residual certificate, a short residual witness, window-map transport, delayed-prefix ambiguity, and the Pell output-size floor. Only the three standard Lean axioms occur in the audited dependencies; one declaration has an empty dependency list. The polynomial gcd theorem, Hankel reconstruction, and acquisition complexity are written proofs with exact tests, not claims of Lean formalization in this module.

### Repository integration map

| Existing source | What it already establishes | What this extension adds |
|---|---|---|
| [`ContextualObservation.lean`](https://github.com/AcidicSwords/structural-mathematics/blob/232ff5d8a8a52066a463f5a96506d974e49406d3/formal/SpectralCertificates/ContextualObservation.lean) | Future equivalence, canonical factor, global plateau closure | A proposal/certificate distinction in executable recurrence acquisition |
| [`HankelRealization.lean`](https://github.com/AcidicSwords/structural-mathematics/blob/232ff5d8a8a52066a463f5a96506d974e49406d3/formal/SpectralCertificates/HankelRealization.lean) | Universal additive realization, rational rank, integral horizon and Smith image | Exact removal of already explained observable polynomial factors |
| [`Horizon.lean`](https://github.com/AcidicSwords/structural-mathematics/blob/232ff5d8a8a52066a463f5a96506d974e49406d3/formal/SpectralCertificates/Horizon.lean) | Finite invariant-space word horizons | A source-dimension recurrence certificate and explicit delayed breaker |
| [`INTERFACES.md`](https://github.com/AcidicSwords/structural-mathematics/blob/232ff5d8a8a52066a463f5a96506d974e49406d3/math/INTERFACES.md) | FI.02 complete returns and actual arithmetic costs | Residual recurrence as a smaller receiver-specific return acquisition target |
| [`FI02_DIRECT_RETURN_ACQUISITION.md`](https://github.com/AcidicSwords/structural-mathematics/blob/17d3d8753538c9be629c99a7ff9aba8a6516d7c2/math/FI02_DIRECT_RETURN_ACQUISITION.md) | Actual-word local lattices, exchange, marked returns, receiver precision | The distinction between filtering a factor and reconstructing a prime-sensitive projector |
| [`AC_and_positive.md`](https://github.com/AcidicSwords/structural-mathematics/blob/232ff5d8a8a52066a463f5a96506d974e49406d3/research/reconstructed/AC_and_positive.md) | AC.05 recurrence completion and AC.06 rational response | Exact residual minimal polynomial and a receiver-dependent completion workflow |

### Primary literature

1. Stefan Kiefer, *Notes on Equivalence and Minimization of Weighted Automata* (2020), especially propositions 2.1–2.2 and theorem 2.3. [Author preprint](https://arxiv.org/pdf/2009.01217). Actual-word basis acquisition and short inequivalence witnesses are established results.
2. Erich Kaltofen and Zhi-Hong Yang, *Early Termination for Sparse Interpolation of Polynomials in Chebyshev Bases*, Journal of Symbolic Computation 134 (2026). [Author manuscript](https://kaltofen.math.ncsu.edu/bibliography/25/KY25.pdf). The paper distinguishes false early termination from rank guarantees and discusses quadratic Berlekamp–Massey and \(O(M(r)\log r)\) fast Hankel methods. The unqualified claim that ordinary Berlekamp–Massey costs \(O(r\log^2 r)\) should be replaced by a specified fast algorithm and multiplication model.

The general recurrence and module identities above are classical algebra. The work here establishes their concrete composition with this corpus's source-bound residuals, arithmetic tower, projector precision, and executable certificates.

## SI.03 — Open-system closure, memory, physical metrics, and phase correction

## Dynamic interfaces: memory, physical norms, ports, and neutral phase

### Scope and the useful new connection

The operator-closed interface principle applies exactly to passive compartmental models and to specified oscillator models. Its force comes from preserving the operations and observations of the model. It is not evidence that an arbitrary biological neuron or cortical circuit has a globally finite exact quotient.

Three positive extensions make the connection operational:

1. A symmetric dendritic source has an exact two-state quotient. Eliminating its remaining internal state instead produces an exact memory kernel. These are two representations of the same boundary response, with different state and history requirements.
2. The derivative of a passive-network Schur response is the original capacitance metric pulled back through the reconstructed state. This is the direct counterpart of the previously derived Yang–Mills identity \(-F'(E)=J_E^*J_E\).
3. A transverse mode may be exponentially stable while its repeated influence on a neutral phase accumulates. Keeping one amplitude variable or a proved frequency correction repairs an explicit example. The repair is a sufficient interface, not an appeal to transverse stability alone.

Compartmental modeling has the source form described in the original network paper of Perkel and Mulloney and in the authors' *Neuronal Dynamics* text [D1–D2]. Phase/isostable reductions that retain off-cycle response and memory are developed by Wilson–Moehlis, Wilson–Ermentrout, and Shirasaka–Kurebayashi–Nakao [D3–D5]. All formulas and proofs below are derived for the displayed sources; the classical ingredients are not claimed as new inventions.

### D1. A passive source and its exact two-dimensional quotient

Let \(S,D_1,D_2\) be voltage deviations from rest in one soma and two passive branches. Fix capacitances \(C_S,C>0\), leak conductances \(g_S,g>0\), and axial conductance \(a>0\). The source equations are

\[
\begin{aligned}
C_S\dot S&=-(g_S+2a)S+a(D_1+D_2)+I_S,\\
C\dot D_1&=aS-(g+a)D_1+I_1,\\
C\dot D_2&=aS-(g+a)D_2+I_2.
\end{aligned}
\tag{D1}
\]

Put \(d=g+a\), \(D_+=(D_1+D_2)/2\), \(D_-=(D_1-D_2)/2\), and \(I_\pm=(I_1\pm I_2)/2\). Then

\[
\begin{aligned}
C_S\dot S&=-(g_S+2a)S+2aD_++I_S,\\
C\dot D_+&=aS-dD_++I_+,\\
C\dot D_-&=-dD_-+I_-.
\end{aligned}
\tag{D2}
\]

**Theorem D1 (acquired symmetric quotient).** For the fixed symmetric source and the soma observer, \((S,D_+)\) is an exact sufficient state for every input history once the inputs are represented by \((I_S,I_+)\). Initial \(D_-\) and the entire antisymmetric input \(I_-\) do not affect the soma output. The quotient is minimal among linear time-invariant state realizations that retain arbitrary initial states.

**Proof.** Let \(A=-M^{-1}G\) be the homogeneous generator, where

\[
M=\operatorname{diag}(C_S,C,C),\qquad
G=\begin{pmatrix}g_S+2a&-a&-a\\-a&d&0\\-a&0&d\end{pmatrix}.
\]

For

\[
\Pi=\begin{pmatrix}1&0&0\\0&1/2&1/2\end{pmatrix},\qquad
\bar A=\begin{pmatrix}-(g_S+2a)/C_S&2a/C_S\\a/C&-d/C\end{pmatrix},
\]

direct multiplication gives \(\Pi A=\bar A\Pi\). The soma row is \((1,0)\Pi\), so the source semigroup and every forcing integral factor through this quotient. The original observer \(W=(1,0,0)\) and \(WA\) are independent because \(a>0\), while their span annihilates \((0,1,-1)\) and is invariant under right multiplication by \(A\). Thus the all-future observer span has rank exactly two. ∎

The reduced physical capacitance is \(\operatorname{diag}(C_S,2C)\), not \(\operatorname{diag}(C_S,C)\): two equal branch voltages store twice one branch's capacitive energy. The original energy decomposes as

\[
\frac12 C_SS^2+\frac12 C(D_1^2+D_2^2)
=\frac12 C_SS^2+C D_+^2+C D_-^2.
\]

Consequently a sufficient soma-output quotient need not preserve the total stored energy. If total energy becomes a required observer, the deleted antisymmetric mode must be represented. This is a concrete distinction between an output quotient and an isometry of the entire physical state.

### D2. Eliminating a state creates memory; it does not remove its effect

For zero initial data, Laplace transformation of (D1) gives the soma response

\[
Y_{\rm eff}(s)S(s)=I_S(s)+\frac{a}{Cs+d}(I_1(s)+I_2(s)),
\]

\[
\boxed{Y_{\rm eff}(s)=C_Ss+g_S+2a-\frac{2a^2}{Cs+d}.}
\tag{D3}
\]

With arbitrary initial data, the right-hand side must additionally contain

\[
C_SS(0)+\frac{aC}{Cs+d}(D_1(0)+D_2(0)).
\tag{D4}
\]

These terms are part of the interface. Deleting them would silently change the experiment.

The equivalent time-domain law, with \(\lambda=d/C\), is

\[
\begin{aligned}
C_S\dot S(t)={}&-(g_S+2a)S(t)
+\frac{2a^2}{C}\int_0^t e^{-\lambda(t-\tau)}S(\tau)\,d\tau+I_S(t)\\
&+\frac{a}{C}\int_0^t e^{-\lambda(t-\tau)}(I_1(\tau)+I_2(\tau))\,d\tau
+a(D_1(0)+D_2(0))e^{-\lambda t}.
\end{aligned}
\tag{D5}
\]

The reduced soma law therefore remembers one exponential convolution. The two-state system (D2) is a finite Markovian realization of that memory. A one-state autonomous equation for \(S\) alone cannot be exact: equal initial soma voltages with unequal \(D_+(0)\) have different \(\dot S(0)\).

The zero-frequency consequence is

\[
Y_{\rm eff}(0)=g_S+\frac{2ag}{a+g}.
\]

The first dynamic correction is an effective capacitance,

\[
Y'_{\rm eff}(0)=C_S+\frac{2a^2C}{d^2}.
\tag{D6}
\]

For real \(\omega\), an exact remainder identity gives

\[
Y_{\rm eff}(s)-Y_{\rm eff}(0)-sY'_{\rm eff}(0)
=-\frac{2a^2C^2s^2}{d^2(d+Cs)},
\]

\[
\left|Y_{\rm eff}(i\omega)-Y_{\rm eff}(0)-i\omega Y'_{\rm eff}(0)\right|
\le\frac{2a^2C^2\omega^2}{d^3}.
\tag{D7}
\]

This is a quantitative windowed interface. It is derived from the actual pole \(-d/C\); no generic claim of exponential Hankel singular-value decay is needed. Equal DC response does not establish equal transient response. For example, changing \(C\) leaves \(Y_{\rm eff}(0)\) unchanged and changes (D6).

### D3. The derivative of a boundary response is the missing physical metric

Let a finite passive network have a positive block-diagonal capacitance matrix

\[
M=\begin{pmatrix}M_B&0\\0&M_I\end{pmatrix}>0
\]

and symmetric conductance matrix

\[
G=\begin{pmatrix}G_B&B\\B^T&G_I\end{pmatrix}\succeq0,
\qquad G_I>0.
\]

Boundary and interior are indicated by subscripts \(B,I\). Set

\[
D_s=G_I+sM_I,\qquad
Y(s)=G_B+sM_B-BD_s^{-1}B^T,
\]

\[
J_sx=\begin{pmatrix}x\\-D_s^{-1}B^Tx\end{pmatrix}.
\tag{D8}
\]

**Theorem D2 (response derivative as pullback capacitance).** For real \(s\ge0\),

\[
\boxed{Y'(s)=M_B+BD_s^{-1}M_ID_s^{-1}B^T=J_s^TMJ_s.}
\tag{D9}
\]

**Proof.** Differentiate \(D_s^{-1}\) to obtain \(-D_s^{-1}M_ID_s^{-1}\). The block-diagonal form of \(M\) then makes the second equality immediate. ∎

There is also a preservation theorem for complex frequency. If \(\Re s\ge0\), the interior block is invertible and

\[
\Re\bigl(x^*Y(s)x\bigr)
=(J_sx)^*G(J_sx)+(\Re s)(J_sx)^*M(J_sx)\ge0.
\tag{D10}
\]

Indeed the interior coordinates of \((G+sM)J_sx\) are zero, so the quadratic form reduces exactly to \(x^*Y(s)x\). Thus elimination preserves passivity.

The memory interpretation is equally exact. Put

\[
H_I=M_I^{-1/2}G_IM_I^{-1/2}>0,\qquad U=BM_I^{-1/2}.
\]

Then

\[
BD_s^{-1}B^T=U(H_I+sI)^{-1}U^T
=\int_0^\infty e^{-st}K(t)\,dt,
\qquad K(t)=Ue^{-tH_I}U^T.
\]

Accordingly,

\[
Y'(s)=M_B+\int_0^\infty t e^{-st}K(t)\,dt.
\tag{D11}
\]

The same derivative is therefore both a reconstructed physical metric and a time-weighted memory response. This is the exact point of contact with two earlier results:

| Source | Reduced response | Its derivative retains |
|---|---|---|
| Passive cable/network | \(Y(s)=G_B+sM_B-BD_s^{-1}B^T\) | Capacitance of the reconstructed state; time-weighted internal response |
| Hamiltonian/gauge spectrum | \(F(E)=A-E-B(D-E)^{-1}B^*\) | \(-F'(E)=J_E^*J_E\), the norm of the reconstructed state |
| Markov return process | \(R(z)=zA+z^2B(I-zD)^{-1}C\) | \(R'(1)\), return-weighted elapsed time \(\mathbb E[\tau;\text{return to the specified state}]\), when finite |

The parameters and signs differ; the mathematical operation is differentiation of the same eliminated return response. An output value, a normalized physical state, and the time cost of producing that output are distinct consequences.

### D4. A source edit reveals the dormant direction, and the visible order depends on the ports

Change the branch leaks to \(g+\delta\) and \(g-\delta\), where \(|\delta|<g\). In the coordinates \((S,D_+,D_-)\), the generator is

\[
A_\delta=\begin{pmatrix}
-(g_S+2a)/C_S&2a/C_S&0\\
a/C&-d/C&-\delta/C\\
0&-\delta/C&-d/C
\end{pmatrix}.
\tag{D12}
\]

**Theorem D3 (exact latent-direction acquisition).** For \(\delta\ne0\), the soma observer has full rank three. In fact, for \(W=(1,0,0)\),

\[
\det\begin{pmatrix}W\\WA_\delta\\WA_\delta^2\end{pmatrix}
=-\frac{4a^2\delta}{C_S^2C}\ne0.
\tag{D13}
\]

An initial difference \((0,0,z)\) has identical soma voltage and first derivative but

\[
\Delta\ddot S(0)=-\frac{2a\delta}{C_SC}z.
\tag{D14}
\]

**Proof.** The first two observer rows are \((1,0,0)\) and \((-(g_S+2a)/C_S,2a/C_S,0)\). The third coordinate of \(WA_\delta^2\) is \(-2a\delta/(C_SC)\). Their triangular determinant is (D13), and evaluation on the initial difference gives (D14). ∎

The previous quotient is invalid after this source edit. Its nonzero defect is explicit:

\[
\Pi A_\delta^{\rm original}-\bar A\Pi
=\begin{pmatrix}0&0&0\\0&-\delta/(2C)&\delta/(2C)\end{pmatrix}.
\]

Nevertheless, for symmetric input and initial ports, the boundary response is insensitive at first order. Write \(d_s=d+Cs\). Direct elimination gives

\[
Y_\delta(s)=C_Ss+g_S+2a-\frac{2a^2d_s}{d_s^2-\delta^2},
\]

\[
\boxed{Y_\delta(s)-Y_0(s)
=-\frac{2a^2\delta^2}{d_s(d_s^2-\delta^2)}.}
\tag{D15}
\]

For real frequency,

\[
|Y_\delta(i\omega)-Y_0(i\omega)|
\le\frac{2a^2\delta^2}{d(d^2-\delta^2)}.
\tag{D16}
\]

The asymmetric current port contributes instead

\[
\frac{2a(d_sI_+-\delta I_-)}{d_s^2-\delta^2},
\tag{D17}
\]

which detects \(I_-\) at first order in \(\delta\). Initial antisymmetric branch charge has the same first-order effect after the initialization terms are included.

This is an explicit connection to the repository's marked-interaction calculus. The perturbation toggles the symmetric and antisymmetric sectors. A symmetric source-to-soma path must cross it an even number of times; one crossing suffices when the source is already in the antisymmetric sector. The zero first-order response depends on the endpoints as well as the interior operator. An interface for one set of boundary ports cannot be reused for an arbitrary larger set.

### D5. A port condition that makes contextual gluing lawful

Let an open linear system be

\[
\dot x=Ax+Uu,\qquad y=Vx.
\]

Suppose the proposed compression \(C\) satisfies

\[
CA=\bar AC,\qquad CU=\bar U,\qquad V=\bar VC.
\tag{D18}
\]

**Theorem D4 (feedback congruence).** For every compatible static feedback matrix \(K\),

\[
\boxed{C(A+UKV)=(\bar A+\bar UK\bar V)C.}
\tag{D19}
\]

If an external dynamic controller obeys \(\dot z=A_cz+B_cy\), \(u=C_cz+D_cy\), then \(\operatorname{diag}(C,I)\) intertwines the full interconnected generators and preserves the exposed outputs.

**Proof.** Substitute (D18) into \(C(A+UKV)\). For dynamic feedback, write the full generator

\[
\begin{pmatrix}A+UD_cV&UC_c\\B_cV&A_c\end{pmatrix}
\]

and apply the three identities to each block. ∎

The theorem states the exact guarantee a component needs before another component may use it. A pointwise DC response is insufficient for a dynamic controller. Equality of a rational response at every frequency can preserve zero-initial input/output behavior in well-posed interconnections, but arbitrary initial behavior additionally needs the initial-state map (D4). Adding a new port that reads an eliminated direction invalidates (D18).

For the symmetric cable, \(D_1+D_2\) is an admitted branch port; \(D_1\) alone is not. Wiring another component directly to the first branch changes the observation grammar and requires acquiring the antisymmetric state. This is a concrete implementation of the repository's rule that contextual equivalence depends on which continuations are permitted.

#### D5.1 A rotational preparatory buffer with an exact future discriminator

The supplied three-coordinate population example is an exact linear model of delayed observability. Let

\[
A=\begin{pmatrix}0&\omega&0\\-\omega&0&0\\0&0&-\lambda\end{pmatrix},
\qquad W=(1,0,0),\qquad\omega,\lambda>0.
\]

Since \(WA=(0,\omega,0)\) and \(WA^2=-\omega^2W\), its complete observer span is \(\operatorname{span}\{e_1^T,e_2^T\}\), and its all-future unobservable space is \(N=\operatorname{span}\{e_3\}\). Starting from \((0,1,c)\) gives

\[
x(t)=(\sin\omega t,\cos\omega t,ce^{-\lambda t}),
\qquad y(t)=\sin\omega t.
\]

Thus \(e_2\) is immediately output-null but becomes visible under the allowed rotation; \(e_3\) remains invisible under this grammar. This supplies the precise decomposition into current output \(\operatorname{span}\{e_1\}\), latent future output \(\ker W\cap N^\perp=\operatorname{span}\{e_2\}\), and permanent unobservability \(N\), using the stated Euclidean inner product.

Now admit the additional linear action \(E_{13}\). Then \(WE_{13}=e_3^T\), and the determinant of the three observer rows \(W,WA,WE_{13}\) is \(\omega\ne0\). The full three-dimensional state becomes observable. Equivalently, the invertible pulse \(I+E_{13}\) exposes the third coordinate by comparing its output with the original one. A previous quotient cannot discard that coordinate once this operation is allowed.

This is a proved toy model for the supplied preparatory-buffer intuition, not empirical evidence that a particular cortical population has these dynamics. Its exact contribution is the distinction between immediate nullity, latent enabling information, and all-future nullity.

### D6. Exact phase reduction and the neutral direction that transverse contraction cannot bound

For a smooth attracting hyperbolic limit cycle with a differentiable asymptotic phase map \(\Theta\), the unforced identity is

\[
D\Theta(x)F(x)=\omega,\qquad
e^{i\Theta(\phi_t(x))}=e^{i\omega t}e^{i\Theta(x)}.
\tag{D20}
\]

The isochrons are nonlinear fibers of \(\Theta\). Their tangent spaces vary with \(x\); they are not generally a single fixed vector-space kernel of the type in a linear quotient theorem.

Under additive forcing \(\dot x=F(x)+\varepsilon u(t)\), the chain rule gives the exact equation

\[
\dot\Theta=\omega+\varepsilon D\Theta(x(t))u(t).
\tag{D21}
\]

Replacing \(D\Theta(x(t))\) by its value on the cycle at phase \(\Theta(t)\) is an approximation. It is not the same exact equation. If the transverse displacement is \(O(\varepsilon/\lambda)\), the instantaneous error can be \(O(\varepsilon^2/\lambda)\). Its integral in the neutral phase direction can grow linearly with elapsed time.

#### An exact counterexample with a fixed stable Floquet multiplier

Consider the cylinder \((\vartheta,r)\in S^1\times\mathbb R\), with a lifted phase when timing is measured, and unforced equations

\[
\dot\vartheta=\omega-\lambda r^2,\qquad
\dot r=-\lambda r,\qquad\lambda>0,\quad\omega>0.
\]

The limit cycle is \(r=0\), and its asymptotic phase is

\[
\Theta=\vartheta-\frac12r^2\pmod{2\pi}.
\]

Its transverse multiplier after one cycle is \(e^{-2\pi\lambda/\omega}<1\). Add the constant forcing \((0,\varepsilon)\). Then

\[
\dot r=-\lambda r+\varepsilon,\qquad
\dot\Theta=\omega-\varepsilon r.
\tag{D22}
\]

For \(r(0)=0\),

\[
r(t)=\frac{\varepsilon}{\lambda}(1-e^{-\lambda t}),
\]

\[
\boxed{\Theta(t)=\Theta(0)+\omega t
-\frac{\varepsilon^2}{\lambda}
\left(t-\frac{1-e^{-\lambda t}}{\lambda}\right).}
\tag{D23}
\]

The phase response on the original cycle to this radial input is zero, so first-order phase-only reduction predicts \(\Theta(0)+\omega t\). The phase error has nonzero asymptotic rate \(-\varepsilon^2/\lambda\). It is not uniformly \(O(\varepsilon^2/(1-e^{-\lambda T}))\) for all time. Even the bounded circular observation \(e^{i\Theta}\) eventually differs by order one; its boundedness does not restore a small uniform error.

#### Two lawful repairs

First, retain one amplitude state. With arbitrary scalar input \(u(t)\),

\[
\dot r=-\lambda r+\varepsilon u(t),\qquad
\dot\Theta=\omega-\varepsilon u(t)r
\tag{D24}
\]

is exact for the same source. On the unwrapped phase cover, the affine state \((\Theta,r,1)\) has the closed bilinear control form

\[
\frac d{dt}\begin{pmatrix}\Theta\\r\\1\end{pmatrix}
=\left[
\begin{pmatrix}0&0&\omega\\0&-\lambda&0\\0&0&0\end{pmatrix}
+\varepsilon u(t)
\begin{pmatrix}0&-1&0\\0&0&1\\0&0&0\end{pmatrix}
\right]\begin{pmatrix}\Theta\\r\\1\end{pmatrix}.
\tag{D25}
\]

The forcing generator takes the phase observer first to the amplitude observer and then to the constant observer. Those three directions close. Circular phase is obtained by the final nonlinear observation \(e^{i\Theta}\); no claim is made that the entire complex Koopman algebra has rank three.

Equivalently, eliminating \(r\) yields a quadratic causal memory functional,

\[
\begin{aligned}
\Theta(t)=\Theta(0)+\omega t
&-\varepsilon r(0)\int_0^t u(s)e^{-\lambda s}\,ds\\
&-\varepsilon^2\int_0^t\int_0^s
u(s)e^{-\lambda(s-\tau)}u(\tau)\,d\tau\,ds.
\end{aligned}
\tag{D26}
\]

This is the same one-pole memory mechanism seen in the passive cable. The second-order phase effect comes from two uses of the forcing operation with an intervening stable return. Its order is explained by the allowed operator words.

Second, for the constant input alone, absorb the secular part into the proved effective frequency

\[
\omega_{\rm eff}=\omega-\frac{\varepsilon^2}{\lambda}.
\]

Equation (D23) becomes

\[
\Theta(t)=\Theta(0)+\omega_{\rm eff}t
+\frac{\varepsilon^2}{\lambda^2}(1-e^{-\lambda t}).
\]

The remaining error relative to the frequency-corrected ray is uniformly bounded by \(\varepsilon^2/\lambda^2\). This correction is source-specific; it is not a general assertion that one constant frequency captures arbitrary driven oscillators.

### D7. A general center/stable repair for intertwining defects

Let \(E=CL-TC\) for bounded operators, and suppose \(W=W_c\oplus W_s\) is a \(T\)-invariant bounded splitting. Write its projections as \(P_c,P_s\) and restrictions as \(T_c,T_s\). Assume for all \(m\ge0\),

\[
\|L^m\|\le M_L,\quad
\|T_c^m\|\le M_c,\quad
\|T_s^m\|\le M_s\rho^m,\qquad0\le\rho<1.
\]

The telescoping identity is

\[
CL^m-T^mC=\sum_{j=0}^{m-1}T^{m-1-j}EL^j.
\tag{D27}
\]

Consequently the stable error obeys

\[
\|P_s(CL^m-T^mC)\|
\le\frac{M_sM_L}{1-\rho}\|P_sE\|.
\tag{D28}
\]

For the center, a useful certificate is a source-acquired bounded map \(K:V\to W_c\) satisfying the cohomological or coboundary equation **together with a quantitative smallness bound**

\[
\boxed{P_cE=KL-T_cK,\qquad
\|K\|\le\kappa\|P_cE\|.}
\tag{D29}
\]

The same telescope then gives

\[
P_c(CL^m-T^mC)=KL^m-T_c^mK,
\]

\[
\|P_c(CL^m-T^mC)\|
\le(M_L+M_c)\|K\|
\le\kappa(M_L+M_c)\|P_cE\|.
\tag{D30}
\]

Moreover \(P_cC-K\) is an exact intertwiner. If \(d_c:W_c\to Y\) is the required linear output decoder, changing the code by \(K\) changes its immediate output by \(d_cK\). Exact consequence preservation therefore additionally requires \(d_cK=0\), or a justified compensating decoder/port adjustment; an approximate claim must budget \(\|d_cK\|\le\|d_c\|\|K\|\). The input and feedback conditions of (D18) must also be checked for the corrected code.

Mere existence of a bounded coboundary is automatic here: \(K=P_cC\) satisfies the equation and can erase the entire center code. That choice supplies no useful small-error or output-preservation result. The nontrivial requirement in (D29) is acquiring a quantitatively small, correctly normalized correction that obeys the decoder and port contract.

Without that quantitative cancellation, the telescoping estimate can grow like \(m\|P_cE\|\) until it reaches the ambient bound \(\|P_cC\|(M_L+M_c)\). Under the stated power-bounded hypotheses the raw linear discrepancy is bounded; what can fail is a time-uniform bound proportional to a small defect. The unwrapped forced-phase example in D6 is outside those power-bounded linear assumptions and has a literal secular drift. Equations (D28) and (D30) distinguish the mechanisms that yield perturbatively small uniform error: dissipation or an acquired small correction whose consequences are still accounted for.

An exact scalar diagnostic is \(L=e^{i(\omega+\eta)}\), \(T_c=e^{i\omega}\), \(C=1\). Both operators are unitary and \(|E|=|e^{i\eta}-1|\) tends to zero with \(\eta\). If \(\eta\notin2\pi\mathbb Z\), the coboundary equation forces \(K=1\); it admits no small correction. Taking \(\eta=\pi/n\) gives \(|CL^n-T_c^nC|=2\) while \(|E|\to0\). Correcting by \(K=1\) produces the zero code and loses the output. Thus bounded evolution alone supplies no uniformly well-conditioned repair.

In finite Hilbert spaces, a constructive normalization is available. Form the linear Sylvester map on matrices,

\[
\mathcal S(K)=KL-T_cK.
\]

First verify compatibility \(P_cE\in\operatorname{ran}\mathcal S\). Choose \(K_0\perp\ker\mathcal S\) in the Hilbert–Schmidt inner product. If a certified smallest nonzero singular value is \(\sigma_*>0\), then

\[
\|K_0\|_{\rm HS}\le\frac{\|P_cE\|_{\rm HS}}{\sigma_*}.
\]

This is the inverse bound on \(\mathcal S\) restricted to its kernel complement. It is a source-dependent conditioning certificate; a numerical singular-value estimate alone is insufficient. For an actual residual compatibility follows from \(K=P_cC\), but the lower singular-value bound and the output/port constraints remain separate obligations. If \(\mathcal S=0\), compatibility forces \(P_cE=0\) and no correction is needed. Exact decoder preservation may impose additional linear conditions on \(K\); their feasibility is not implied by the Sylvester solve alone.

### D8. Repository connections and concrete consumption rules

This development uses actual repository objects rather than a parallel vocabulary. Paths below were read at main commit `232ff5d`.

| Existing source | Exact connection here | What the next consumer must retain |
|---|---|---|
| `formal/SpectralCertificates/ContextualObservation.lean`, `Observation.Realization`, `realization_kernel_sound` | The soma/sum map is a realization for the symmetric source and admitted inputs; the forcing-enabled phase map needs the amplitude | Actual transition grammar and output/port maps |
| `formal/SpectralCertificates/ObservableSpan.lean`, `uniform_ideal_transfer`, `interpreted_run`, `uniform_horizon` | The rows \(W,WA\) close in the symmetric cable; the edited source needs \(WA_\delta^2\) | Source and action binding; the map changes with the source |
| `math/INTERFACES.md`, FI.01–FI.02 | Eliminated dendrites retain a complete boundary return; finite memory states realize its response | Initial sources, input ports, full transfer parameter rather than only DC value |
| `formal/SpectralCertificates/ContextualInteraction.lean`, `marked_layers_mul`, `contextual_powers` | Antisymmetric coupling toggles sectors; symmetric-to-symmetric response first appears with two marks | Shared \(\delta\), actual endpoint sector, chronological context |
| `math/INTERFACES.md`, FI.05 congruence | Feedback theorem (D19) supplies a typed open-system congruence | Every exterior-readable port must factor through the retained interface |
| Previous RWLC extension, Hamiltonian return section | Formula (D9) is the passive-network metric counterpart of \(-F'(E)=J_E^*J_E\) | Derivative metric when a normalized state or stored energy is requested |
| Previous RWLC extension, Markov return section | Formula (D11) records time-weighted memory just as the return generating derivative records duration | Timing is a distinct observable from eventual output |

The retained-state and memory-response representations can be composed because (D18) states the ports explicitly. The quadratic-versus-linear response distinction is an analytic realization of the repository's interaction-degree principle. The neutral-mode counterexample identifies the extra cocycle or amplitude that must be acquired for a uniform time-dependent claim.

### Exact checks and limitations

`dynamics_checks.py` passed 53 exact checks: source-to-quotient intertwining, exact all-input Schur solves, the derivative metric on both one- and two-port networks, the observability determinant after symmetry breaking, odd marked-layer cancellation, the even-layer witness, feedback congruence, the rotational preparatory buffer and its grammar-change breaker, and the exact forced-oscillator solutions. Its machine-readable record is `dynamics_checks.json`.

These are exact symbolic and rational checks for the displayed models. The general propositions have the written proofs above. No statement here estimates actual neuron parameters, establishes a cortical computation from measurements, proves a universal low-rank law for neural dynamics, or treats an oscillator relaxation as an exact solver for an arbitrary hard discrete problem.

### Primary sources

- **D1.** D. H. Perkel and B. Mulloney, *Electrotonic properties of neurons: steady-state compartmental model*, Journal of Neurophysiology 41(3), 621–639 (1978), DOI 10.1152/jn.1978.41.3.621. [Primary abstract and bibliographic record](https://pubmed.ncbi.nlm.nih.gov/660228/).
- **D2.** W. Gerstner, W. M. Kistler, R. Naud, L. Paninski, *Neuronal Dynamics*, §3.4, compartmental source equations and modeling scope. [Authors' online text](https://neuronaldynamics.epfl.ch/online/Ch3.S4.html).
- **D3.** D. Wilson and J. Moehlis, *Isostable reduction of periodic orbits*, Physical Review E 94, 052213 (2016). [DOI](https://doi.org/10.1103/PhysRevE.94.052213).
- **D4.** D. Wilson and B. Ermentrout, *Greater accuracy and broadened applicability of phase reduction using isostable coordinates*, Journal of Mathematical Biology (2018; online 2017). [Author PDF](https://volweb.utk.edu/~dwilso81/order2.pdf).
- **D5.** S. Shirasaka, W. Kurebayashi, H. Nakao, *Phase-amplitude reduction of transient dynamics far from attractors for limit-cycling systems*, Chaos 27 (2017). [Author preprint](https://arxiv.org/abs/1701.05428).

## SI.04 — Paired excursions, positivity, and prime-power distinguishability

## Paired excursions, arithmetic precision, and the observation grammar

The new cable calculation, the earlier Pell factor witness, the gauge self-energy, and the repository's coloured interaction modules share a precise structural distinction: a disturbance supplied *inside* a hidden sector can cross the boundary once, whereas a response launched from and observed at the same boundary must make a round trip. The two measurements can have different orders of vanishing. The following block calculation makes that distinction explicit without identifying their different physical or arithmetic meanings.

### A general three-block return theorem

Let

\[
H_\delta=\begin{pmatrix}
A&B&0\\
B^*&D&\delta E\\
0&\delta E^*&F
\end{pmatrix},
\qquad K=EF^{-1}E^*,\quad D_\delta=D-\delta^2K.
\]

For a real parameter \(\delta\), assume the displayed inverses exist. Matrices are finite dimensional, and \(*\) means transpose over the reals or adjoint over the complex numbers. The algebraic identities also hold over a commutative ring with transpose, provided the required matrices are invertible there.

Eliminate the last two coordinates while retaining the first. The exact boundary operator is

\[
S_\delta=A-BD_\delta^{-1}B^*.
\]

In particular,

\[
\boxed{S_\delta-S_0
=-\delta^2BD_\delta^{-1}EF^{-1}E^*D^{-1}B^*.}
\tag{P1}
\]

**Proof.** Solve the third row for \(z=F^{-1}(g-\delta E^*y)\), then solve the second row using \(D_\delta\). The inverse identity

\[
D_\delta^{-1}-D^{-1}
=D_\delta^{-1}(D-D_\delta)D^{-1}
=\delta^2D_\delta^{-1}KD^{-1}
\]

gives (P1). No commutation of the blocks is assumed. This also proves that elimination in two stages agrees with direct elimination of the combined interior. ∎

The boundary response is an even function of \(\delta\). This has a source-level explanation: changing \(z\) to \(-z\) conjugates \(H_\delta\) to \(H_{-\delta}\) while fixing the observed boundary. The response therefore cannot distinguish the signs under this grammar.

### The hidden source is a different observation contract

For the full system

\[
H_\delta(x,y,z)^T=(f,h,g)^T,
\]

the exact reduced equation is

\[
\boxed{S_\delta x
= f-BD_\delta^{-1}h
+\delta BD_\delta^{-1}EF^{-1}g.}
\tag{P2}
\]

Thus a freely supplied hidden input \(g\) can have a first-order effect even when the boundary-to-boundary response changes only at second order. Retaining \(S_\delta\) alone is sufficient only for its stated source/initial-state contract. The hidden-source transfer in (P2) must be retained when that port is allowed. This is the concrete linear-system version of CO.01's all-future observer condition and CR.06's latent enabling distinction. A pair of systems that agree under boundary-only probing can cease to agree after a new source port is admitted.

### Real positivity supplies a quantitative certificate

Assume \(A=A^*\), so the boundary responses are self-adjoint, and

\[
D\succeq dI>0,\qquad F\succeq fI>0,
\qquad \delta^2\|E\|^2<df.
\]

Then

\[
D_\delta\succeq
\left(d-\frac{\delta^2\|E\|^2}{f}\right)I>0,
\]

and inversion reverses positive order, so \(S_\delta\preceq S_0\). The exact residual has the norm bound

\[
\boxed{\|S_\delta-S_0\|
\le
\frac{\delta^2\|B\|^2\|E\|^2}
{fd\left(d-\delta^2\|E\|^2/f\right)}.}
\tag{P3}
\]

This follows directly from (P1), the bounds on the three inverses, and submultiplicativity. The first nonzero Taylor coefficient, when it is nonzero, is

\[
-BD^{-1}EF^{-1}E^*D^{-1}B^*
=-(F^{-1/2}E^*D^{-1}B^*)^*
 (F^{-1/2}E^*D^{-1}B^*).
\]

Consequently it vanishes exactly when \(E^*D^{-1}B^*=0\). In this positive fixed-block pattern, vanishing proves more than the absence of a quadratic term: it forces **exact equality at all admissible couplings**. Indeed \(KD^{-1}B^*=0\), whence \(D_\delta D^{-1}B^*=B^*\) and \(D_\delta^{-1}B^*=D^{-1}B^*\). Thus \(S_\delta=S_0\), and by adjoint symmetry the hidden-source forcing term in (P2) also vanishes. This implication uses positivity to turn a zero Gram matrix into a zero vector map; it must not be transported to finite fields.

A small coupling is not enough near a residual resonance: the denominator in (P3) states the quantitative condition that prevents that failure. In a gauge Hamiltonian the energy dependence of \(D\) and \(F\) must remain in this condition; it cannot be replaced by a fixed formal power count.

For the scalar source \(A=10,B=3,D=5,E=2,F=7,\delta=1/2\), the complete matrix is positive definite and

\[
S_0=41/5,\quad S_\delta=277/34,
\quad S_\delta-S_0=-9/170,
\quad \delta BD_\delta^{-1}EF^{-1}=3/34.
\]

These are two different retained consequences of one exact source.

### Prime-power precision measures the same excursion order differently

Over a discrete valuation ring, the scalar choice

\[
A=2,\quad B=D=E=F=1
\]

gives

\[
S_\delta-S_0=-\frac{\delta^2}{1-\delta^2},
\qquad T_{g\to\mathrm{rhs}}=\frac{\delta}{1-\delta^2}.
\tag{P4}
\]

If \(v_p(\delta)=k>0\), the denominator is a unit. Therefore

\[
v_p(S_\delta-S_0)=2k,
\qquad v_p(T_{g\to\mathrm{rhs}})=k.
\]

Modulo \(p^{2k}\), the boundary-response difference disappears, while the hidden-source transfer remains a nonzero nonunit. For example, with \(p=11,k=1,N=121\),

\[
S_{11}-S_0=0\pmod{121},
\qquad T_{g\to\mathrm{rhs}}=11\pmod{121},
\qquad \gcd(11,121)=11.
\]

Here \(T_{g\to\mathrm{rhs}}\) is the forcing transfer into the reduced equation; the actual output is \(x=S_\delta^{-1}T_{g\to\mathrm{rhs}}g\) when \(S_\delta\) is invertible. In this scalar example the output transfer is \(\delta/(1-2\delta^2)\), with the same valuation and the same residue modulo \(p^{2k}\). This is an exact arithmetic illustration, not a factoring algorithm whose input somehow already knows \(p\). A useful algorithm still has to acquire the separating coefficient from \(N\), as the earlier Pell/Cayley constructor does. The theorem identifies why discarding a first-order port in favor of a closed return can lose a factor witness.

The positive all-order transparency implication has a sharp finite-field boundary. Over \(\mathbb F_5\), take \(A=2,B=D=1,F=I_2,E=(1,2)\). Then \(EF^{-1}E^*=1+4=0\), so \(S_\delta=S_0=1\) for every \(\delta\). Nevertheless the hidden-source forcing is \(\delta(g_1+2g_2)\), which need not vanish. A complete return can erase a genuinely available source distinction because the finite-field quadratic form has nonzero isotropic vectors. The extra source port and the coefficient field are both part of the lawful interface.

The relationship with the Pell identity

\[
(a-1)(a+1)=Db^2
\]

is the shared order of vanishing: a closed scalar return can square a transverse coordinate. The relation with the asymmetric cable is the symmetric-to-antisymmetric-to-symmetric excursion. CR.01 tracks the first admissible interaction word; contextual jet and valuation records track its coefficient and precision. These are compatible uses of the same algebra, with separate hypotheses for positivity, invertibility, and valuation.

### What this adds to the corpus

1. **A source check before discarding a mode.** List initial, input, and output ports. A mode invisible to a boundary-to-boundary return may be visible through an admitted interior source.
2. **A quantitative real certificate.** The response error is second order only together with the residual resolvent bounds in (P3).
3. **An arithmetic certificate.** Under unit-denominator conditions, first-order and second-order observations require different prime-power precision.
4. **A lawful composition rule.** The response, source-transfer maps, and their relevant parameter derivatives must be composed together. Equality of the static Schur complement alone is a narrower equivalence.

The Schur and inverse identities are classical. The contribution here is their exact use to connect the existing return, precision, latent-observer, and source-acquisition contracts; no independent priority claim is made.

## SI.05 — Nonlinear Gaussian interfaces and source-local quartic defects

## Puzzle interfaces: Gaussian closure, arithmetic slack, and exact completion

This extension develops the supplied Ising and hyperspherical-optimization proposals through the repository's existing observer, quartic-boundary, parity, and exposed-face mathematics. It gives two positive constructions: a locally acquired Gaussian defect with an exact bounded-defect evaluator, and a source-derived arithmetic/coercive certificate that proves optimal cuts without solving the entire semidefinite relaxation or reconstructing every assignment.

All algebra below is over the rationals or reals unless a different coefficient system is named. General statements have written proofs. The companion implementation uses exact rational arithmetic; it is not a numerical optimization benchmark and does not claim an efficient certificate for every instance.

### 1. The repository premises actually used

The relevant source snapshot is `research/graded-wave-observer` at commit `17d3d8753538c9be629c99a7ff9aba8a6516d7c2`. These records also occur in `competition/quantum` at `25f1e77b3a1ba2b40e1db8184029dc70ef9dcba4`. Main at `232ff5d8a8a52066a463f5a96506d974e49406d3` contains the core observation framework but not all of these later continuations.

| Source premise | Exact content used | What this extension adds |
|---|---|---|
| `math/ALGEBRAIC_OBSERVER.md`, AG.05 | A polynomial decoder can preserve every permitted continuation even when the minimal linear observation module is exponentially larger | A concrete Gaussian/Pfaffian family with exponentially large boundary rank and a polynomial-size nonlinear chart |
| `math/QUARTIC_BOUNDARY.md`, JP.20–25 | Exterior coefficient identities, singular Schur elimination, quartic defects, and the sharp full-response cut rank \(2^r\) | A source-local four-leg admissibility residual, a crossing breaker, and a defect-count evaluation parameter |
| `math/QUARTIC_BOUNDARY.md`, JP.27 | A dual optimum exposes the exact optimal matching face through tight source edges | A PSD slack exposes the exact optimal SDP face; small corank gives an explicit sign-completion procedure |
| `math/JET_PORTS.md`, JP.15–19 | Flow/cut certificates, shared parity constraints, and exact target-syndrome gluing | A positive quadratic slack combined with an arithmetic parity image gives a stronger discrete optimum bound |
| `math/CONDITIONAL_BOUNDARY.md`, CB.02–03 | Support, genuine attainability, and shared witnesses cannot be replaced by independent relaxed choices | A graph with ten locally optimizable triangles where the ten local optimum conditions cannot all be attained by one sign vector |
| `formal/SpectralCertificates/TensorMoments.lean` | Tensor lifting preserves actual-word moments and the same underlying operator choices | The tensor change of basis below preserves the scalar contraction; it does not replace correlated choices by independent ones |

The new source checker verifies a supplied certificate against the original weighted edge list. It does not trust a separately supplied reduced objective as a surrogate source.

### 2. What the Ising rotation does exactly

Let \(G=(V,E)\) be a finite graph. Edge \(e=ij\) has interaction

\[
G_e=\begin{pmatrix}a_e&b_e\\b_e&a_e\end{pmatrix},
\qquad
Z=\sum_{\sigma\in\{0,1\}^V}\prod_{e=ij}(G_e)_{\sigma_i,\sigma_j}.
\]

There is no external field. The normalized Hadamard matrix

\[
M=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}
\]

gives \(M^TG_eM=\operatorname{diag}(a_e+b_e,a_e-b_e)\). For a vertex of degree \(d\ge1\), its equality tensor transforms as

\[
M^{\otimes d}(=_d)=2^{1-d/2}\,\mathrm{EVEN}_d.
\]

Indeed the transformed component with Hamming weight \(r\) is

\[
2^{-d/2}(1+(-1)^r).
\]

An isolated vertex has two spin states and contributes the scalar 2; this is the degree-zero convention. Multiplying all vertex factors, including those isolated-vertex factors, yields the exact all-graph identity

\[
\boxed{
Z=2^{|V|-|E|}
\sum_{S\subseteq E\,\mathrm{even}}
\prod_{e\notin S}(a_e+b_e)
\prod_{e\in S}(a_e-b_e).
}
\tag{P1}
\]

Here “even” means every vertex meets an even number of edges of \(S\). Equation (P1) is valid without planarity. For the triangle with constant edge parameters,

\[
Z=(a+b)^3+(a-b)^3=2a^3+6ab^2.
\]

The additional planar theorem is that the ordered even-subgraph contraction admits a Pfaffian or Kac–Ward representation. This needs the embedding and the correct signs. It does not follow from parity constraints alone on arbitrary graphs. The standard zero-field formulas and their extensions are developed in Chelkak–Cimasoni–Kassel [P1] and Cimasoni [P2]; Gaussian matchgate contraction is developed in Bravyi [P3].

A dense exact Pfaffian elimination gives a conservative polynomial arithmetic bound \(O(M^3)\) for a matrix of order \(M\), with bit costs additional. Faster planar bounds require a specified decorated graph, separator construction, and elimination strategy. The proposed numerical exponent \(N^{1.19}\) is therefore not used as a general unconditional cost claim. A generic nonzero field also changes the local tensor class: the transformed vertex has both parity sectors, so its membership in the same matchgate family must be proved separately.

### 3. Local invertible lenses preserve boundary rank

#### Proposition P1 — Boundary rank invariance

For a tensor \(T\in\bigotimes_{i=1}^n V_i\), fix a cut \(I\mid J\) and its matrix flattening \(T_{I\mid J}\). If each leg is changed by an invertible map \(M_i\), then

\[
T'_{I\mid J}
=\left(\bigotimes_{i\in I}M_i\right)
T_{I\mid J}
\left(\bigotimes_{j\in J}M_j\right)^T,
\]

so \(\operatorname{rank}T'_{I\mid J}=\operatorname{rank}T_{I\mid J}\).

**Proof.** The displayed equality is the tensor-coordinate transformation rule. Both multiplying matrices are invertible, so neither the image dimension nor the kernel dimension changes. ∎

The planar Ising speedup is consequently not an automatic collapse of every boundary flattening rank. It uses a family whose members have compact nonlinear descriptions and whose permitted compositions remain in that family.

#### Proposition P2 — Exponential linear rank with a small Gaussian description

Take \(2k\) anticommuting variables in their fixed order and nonzero weights \(a_1,\ldots,a_k\). Define

\[
F(\theta)=\prod_{i=1}^k(1+a_i\theta_i\theta_{2k+1-i}).
\tag{P2}
\]

Across the cut between the first and last \(k\) variables, its coefficient flattening has rank exactly \(2^k\), although the source uses only \(k\) weights.

**Proof.** A nonzero coefficient chooses the same subset of matched pairs on both sides. With the second side ordered in reverse, the flattening is diagonal, with one nonzero entry \(\prod_{i\in S}a_i\) for each subset \(S\subseteq[k]\). Reversing that order only permutes columns and changes possible signs. Thus the rank is \(2^k\). ∎

This is a special case of the full exterior rank calculation already present in JP.25. Its role here is to place Gaussian compression inside AG.05's nonlinear-decoder alternative: the coefficients need not be acquired as a linear list. The parameter matrix and a Pfaffian decoder determine them.

### 4. Gaussian closure is the same elimination law in a different algebra

For an alternating matrix \(Q\), let

\[
\mathcal E(Q)=\prod_{i<j}(1+Q_{ij}\theta_i\theta_j).
\]

Its coefficient on an even set \(S\) is \(\operatorname{Pf}(Q_S)\). This divided exponential is a finite polynomial, not an approximation to an ordinary exponential. Over characteristic zero it equals \(\exp(\tfrac12\theta^TQ\theta)\).

Let a source alternating kernel split into boundary and interior variables:

\[
K=\begin{pmatrix}A&B\\-B^T&D\end{pmatrix},
\qquad D\text{ invertible}.
\]

Then eliminating the even-dimensional interior yields

\[
\boxed{
[\eta_{\mathrm{all}}]\mathcal E(K)
=\operatorname{Pf}(D)\,
\mathcal E(A+BD^{-1}B^T).
}
\tag{P3}
\]

**Proof.** Congruence by

\[
P=\begin{pmatrix}I&0\\D^{-1}B^T&I\end{pmatrix}
\]

has determinant one and gives

\[
P^TKP=\operatorname{diag}(A+BD^{-1}B^T,D).
\]

The Pfaffian congruence identity supplies every boundary principal-minor coefficient. Equivalently, finite exterior coefficient extraction gives the Gaussian integral with its displayed scalar factor. ∎

The skew sign differs from the symmetric quadratic Schur complement because the off-diagonal block is \(-B^T\). Both are exact instances of boundary response after elimination. The retained state includes the scalar \(\operatorname{Pf}(D)\), ordering sign, and new boundary kernel. Discarding the scalar would preserve some zero sets but change the partition function.

If \(D\) is singular, this chart is unavailable. JP.21's partial alternating pivots retain forced modes; Bravyi's canonical matchgate form similarly includes auxiliary linear Grassmann factors. A failed pivot is not a zero answer.

### 5. A four-leg source certificate measures exactly when closure fails

Write an even four-leg signature as

\[
f=c+\sum_{i<j}p_{ij}\theta_i\theta_j+t\theta_1\theta_2\theta_3\theta_4,
\qquad c\ne0.
\]

Let \(P=(p_{ij})\) be alternating, and define

\[
\Delta(f)=ct-\operatorname{Pf}(P)
=ct-p_{12}p_{34}+p_{13}p_{24}-p_{14}p_{23}.
\tag{P4}
\]

#### Theorem P3 — Exact Gaussian/residual decomposition

\[
\boxed{
f=c\,\mathcal E(P/c)+\frac{\Delta(f)}{c}\,
\theta_1\theta_2\theta_3\theta_4.
}
\tag{P5}
\]

Thus \(f\) is in this Gaussian chart exactly when \(\Delta(f)=0\).

**Proof.** The constant and degree-two coefficients agree. The Gaussian top coefficient is \(c\operatorname{Pf}(P/c)=\operatorname{Pf}(P)/c\), whose difference from \(t\) is \(\Delta(f)/c\). There are no other even degrees. ∎

This is a source-local admissibility check: all eight even coefficients of a listed four-leg tensor are read and an exact equality is verified. Odd coefficients and the chart \(c=0\) are explicit separate cases. The implementation does not remove them silently. For an arbitrary black-box tensor of unbounded arity, low-degree coefficients alone do not certify Gaussianity; a source promise or a complete structural certificate is needed.

#### A literal breaker already latent in JP.24

The repository's eliminated quartic example is

\[
f=2-\theta_1\theta_2-\theta_3\theta_4+
\theta_1\theta_2\theta_3\theta_4.
\]

Here \(\Delta=1\), and the discarded term in a naive Gaussian replacement is exactly \(\tfrac12\theta_1\theta_2\theta_3\theta_4\).

For any exterior context \(g\) on those four legs,

\[
[\theta_{1234}]fg-
[\theta_{1234}]\bigl(c\mathcal E(P/c)\bigr)g
=\frac{\Delta(f)}c\,g_{\varnothing}.
\tag{P6}
\]

So a context with \(g_{\varnothing}=0\) cannot see this particular defect, while the context \(g=1\) sees it immediately. This gives both an exact local residual and a distinguishing continuation. Future-stable deletion requires proving that every permitted future context still has zero response to the top monomial; present invisibility alone is insufficient.

#### Ordinary crossing is a quartic defect

For four legs in cyclic order, the ordinary wire-crossing tensor enforces \(x_1=x_3\), \(x_2=x_4\). Its generating polynomial is

\[
f_\times=1+\theta_1\theta_3+\theta_2\theta_4+
\theta_1\theta_2\theta_3\theta_4.
\]

It has \(\Delta(f_\times)=2\). The corresponding fermionic crossing has top coefficient \(-1\), and has zero defect. This computes the precise local sign that an unrestricted routing step introduces into the Gaussian family. Planarity is therefore part of the composition contract, not a graphical convenience. In characteristic two the residual \(2\) vanishes; that computes a parity consequence, not the full integer counting consequence. One cannot infer an integer count or existence from its value modulo two without a separate certificate.

#### Theorem P4 — Evaluation parameterized by actual non-Gaussian defects

Suppose a planar, consistently ordered tensor network has a supplied local Gaussian/matchgate representation except at \(k\) listed even four-leg vertices with nonzero constants. Compute (P5) at each such vertex. Let \(k'\) be the number with nonzero \(\Delta\). Then the exact scalar contraction is a sum of at most \(2^{k'}\) admissible matchgate contractions, each computable by the corresponding Pfaffian machinery in polynomial arithmetic cost.

**Proof.** At each defective vertex choose either its Gaussian summand or its top-monomial summand. Multilinearity expands the network over all subsets of defective vertices. A top monomial pins the four incident bits and is itself a matchgate signature in a zero-constant chart. Each term therefore has the same planar embedding and admissible local matchgates, with its exact scalar and ordering signs retained. Sum the resulting scalars. ∎

This is a concrete acquisition-and-composition gain over counting every syntactic quartic: zero residuals are removed by exact local checks, while nonzero residuals are kept as a measurable parameter. It specializes JP.20's expansion to defects acquired from the actual local source. It is not a universal small-\(k'\) theorem; JP.22–24 already show that general quartic systems can retain hard higher interactions. A nonplanar source may be planarized by adding ordinary crossing defects, at the cost of increasing \(k'\); separate bounded-genus methods can give better bounds.

## SI.06 — Arithmetic coercivity, optimal faces, and shared cut witnesses

### 6. The rank-deficient optimization theorem is an SDP certificate

For a symmetric real matrix \(C\), consider

\[
\min\{\langle C,X\rangle:X\succeq0,\ \operatorname{diag}X=\mathbf1\},
\qquad X=YY^T.
\]

If a row-unit \(Y\) is a second-order stationary point and \(\operatorname{rank}Y<p\), the supplied argument is correct: with \(S=C-\operatorname{Diag}\lambda\), first-order stationarity gives \(SY=0\). A nonzero \(v\in\ker Y\) makes \(uv^T\) tangent for every \(u\). The second-order condition gives

\[
0\le\|v\|^2u^TSu,
\]

so \(S\succeq0\). Primal feasibility, dual feasibility, and \(SY=0\) prove global SDP optimality. The generic theorem for \(p(p+1)/2>n\), under the regular smooth-manifold hypotheses, concerns almost every cost matrix and exact stationarity; it is not a uniform finite-time claim for every discrete graph instance. These are the classical results of Boumal–Voroninski–Bandeira [P4, P5].

For nonnegative weighted MAX-CUT, Goemans–Williamson hyperplane rounding guarantees the familiar expected factor approximately \(0.87856\) [P6]. This is an approximation guarantee for the cut objective; the same relative ratio cannot be attached without qualification to an arbitrary shifted quadratic minimization objective. Calling the factor unconditionally optimal among all possible polynomial algorithms would require additional complexity assumptions. The constructions below instead verify exact instance-specific certificates.

### 7. The optimal face is an acquired consequence interface

For weighted MAX-CUT let

\[
\operatorname{Cut}(\sigma)=\frac14\sigma^TL\sigma,
\quad \sigma\in\{-1,1\}^n,
\]

where \(L\) is the actual weighted graph Laplacian. Let

\[
S=\operatorname{Diag}\mu-\frac14 L\succeq0,
\qquad U=\sum_i\mu_i.
\]

For every cut,

\[
\boxed{U-\operatorname{Cut}(\sigma)=\sigma^TS\sigma.}
\tag{P7}
\]

For every feasible SDP matrix \(X\), \(U-\langle L/4,X\rangle=\operatorname{Tr}(SX)\ge0\). If \(X\) attains \(U\), positivity implies \(\operatorname{ran}X\subseteq\ker S\): factor the two PSD matrices to see that trace zero is a zero squared norm. Conversely a feasible \(X\) with range in \(\ker S\) attains \(U\).

This is the PSD counterpart of JP.27's exposed matching face. The arithmetic question is now whether that face contains a literal sign vector. It is not answered by the existence of a PSD Gram point.

#### Proposition P5 — Exact sign completion in the acquired kernel

Suppose \(S\) is rational with corank \(r\). Choose a rational basis \(V\in\mathbb Q^{n\times r}\) of \(\ker S\), and choose \(r\) independent rows \(I\). Every sign vector in the kernel is obtained by

\[
\sigma=VV_I^{-1}\varepsilon,
\qquad \varepsilon\in\{-1,1\}^r,
\]

and checking that every coordinate of \(\sigma\) is a sign.

**Proof.** Every kernel vector is \(Va\). Its entries on \(I\) equal \(V_Ia\), so a sign vector determines \(a\) from its \(r\) signs there. Conversely every accepted candidate is visibly in the kernel and has the required coordinates. ∎

The procedure tests at most \(2^r\) candidates after exact rational elimination. It either acquires a cut attaining the SDP upper bound or proves that no cut attains that particular bound. Absence from this face does not decide the best lower cut value. The certificate cost includes acquiring \(S\), its positivity proof, and its kernel; a small final corank alone is not a free oracle.

#### Triangle versus weighted square

For the unweighted triangle,

\[
L=3I-J,\quad \mu_i=3/4,\quad S=J/4,\quad U=9/4.
\]

The feasible matrix \(X=\tfrac32I-\tfrac12J\) has rank two and \(SX=0\), hence attains the SDP optimum. No three-sign vector lies in \(\ker S\), since the sum of three signs is odd. Thus even a globally optimal continuous factor need not encode an integral optimum.

For a weighted four-cycle with edge weights \(2,3,5,7\), the source signless-Laplacian factor gives \(\ker S=\operatorname{span}(1,-1,1,-1)\). The kernel completion returns the two opposite cuts, each of value \(17\), and certifies global optimality.

### 8. Arithmetic slack forces optima beyond the SDP face

The triangle also suggests a positive way past the missing-integrality boundary: a cut need not attain the continuous optimum to have a short exact optimality certificate.

#### Theorem P6 — Parity/coercivity completion certificate

Suppose the actual source Laplacian has an exact factorization

\[
\operatorname{Diag}\mu-L/4
=F^T\operatorname{Diag}(w_1,\ldots,w_m)F,
\tag{P8}
\]

where \(F\in\mathbb Z^{m\times n}\) and \(w_j\ge0\) are rational. Set

\[
\epsilon_j=\left(\sum_iF_{ji}\right)\bmod2\in\{0,1\},
\qquad \ell=\sum_j w_j\epsilon_j.
\]

Then every cut satisfies

\[
\boxed{\operatorname{Cut}(\sigma)\le U-\ell.}
\tag{P9}
\]

If an actual sign vector \(\sigma_*\) attains \(U-\ell\), it is a globally optimal cut.

**Proof.** Since every sign is congruent to one modulo two,

\[
(F\sigma)_j\equiv\sum_iF_{ji}\pmod2.
\]

Thus \((F\sigma)_j^2\ge\epsilon_j\). Multiply by the nonnegative \(w_j\), sum, and substitute into (P7)–(P8). An attaining sign vector matches a valid upper bound. ∎

This certificate requires only the source identity, nonnegative rational weights, arithmetic parity, and a literal cut witness. It does not require computing an SDP optimum, exact second-order stationarity, or rounding a fractional optimizer.

**Rational rows and content.** If \(F_j\) is rational, first write it as \(a_jz_j\), with \(z_j\) a primitive integer row. Replace \(w_j\) by \(w_ja_j^2\). This preserves (P8) and retains the valuation scale. Using parity on an unnormalized rational or even-content row would be either meaningless or unnecessarily weak. The implementation performs this normalization and checks the source identity exactly.

#### The full retained arithmetic object

The parity test is a cheap relaxation of a stronger shared lattice:

\[
F\sigma\in F\mathbf1+2F\mathbb Z^n.
\tag{P10}
\]

Any certified lower bound \(\ell_*\) for \(z^TWz\) on this coset gives the stronger cut bound \(U-\ell_*\). The rowwise parity proof forgets correlations between the rows. A shortest-vector or closest-vector computation in the retained lattice may improve it, but its acquisition and computation cost must be counted. A lattice point attaining the bound is still not a cut witness unless it lifts to an actual sign vector; the actual attaining \(\sigma_*\) supplies that final obligation.

This is a direct connection between real coercivity and arithmetic residue information. A positive quadratic form makes residual size meaningful, and a discrete arithmetic coset keeps the residual from approaching zero continuously.

#### A separate scalar quantization certificate

If all edge weights are integer multiples of \(g>0\), cut values lie in \(g\mathbb Z\). Any certified upper bound \(U\) and actual cut \(W\) with

\[
U<W+g
\]

prove optimality of \(W\). For the triangle \(9/4<2+1\) already closes the problem. This scalar observation is weaker than (P9) on the larger family below.

An approximate PSD certificate can also be made exact: if a proved matrix bound is \(S\succeq-\eta I\), replace \(\mu\) by \(\mu+\eta\mathbf1\). The upper bound becomes \(U+n\eta\). A numerical eigenvalue estimate alone is not a proof of this hypothesis; a rational enclosure or explicit PSD factor is required.

### 9. Source-derived certificates for weighted clique assemblies

Let the graph be specified as a sum of weighted cliques \(C_j\subseteq[n]\), with nonnegative weights \(a_j\). Shared edges receive the sum of their weights. Write \(v_j=\mathbf1_{C_j}\). The actual clique Laplacian identity is

\[
L=\sum_j a_j\left(|C_j|\operatorname{Diag}v_j-v_jv_j^T\right).
\]

Therefore the source itself supplies

\[
\mu_i=\frac14\sum_{j:i\in C_j}a_j|C_j|,
\quad F_j=v_j^T,
\quad w_j=a_j/4.
\]

The parity/coercivity upper bound is

\[
\boxed{
\operatorname{Cut}(\sigma)
\le\sum_j a_j\left\lfloor\frac{|C_j|^2}{4}\right\rfloor.
}
\tag{P11}
\]

A common sign assignment balancing every clique attains it. The word “common” is essential: independent local balancing choices need not glue to a global witness.

#### Completed family: \(k\) triangles sharing one vertex

Use the actual cliques \(\{0,2j+1,2j+2\}\), \(0\le j<k\), all of weight one. The source certificate has

\[
U=9k/4,\qquad \ell=k/4,\qquad U-\ell=2k.
\]

The explicit signs

\[
\sigma_0=1,\qquad
\sigma_{2j+1}=-1,\qquad
\sigma_{2j+2}=1
\]

attain \(2k\). Hence the exact maximum cut is \(2k\) for every \(k\ge1\).

The SDP upper bound \(9k/4\) is also attained: assign the shared vertex one unit planar vector and assign each pair the other two unit vectors at angles \(120^\circ\) and \(240^\circ\). Each triangle's vector sum is zero. Thus the relaxation gap really is \(k/4\); it is not numerical failure of the SDP solver.

At \(k=5\), the continuous optimum is \(45/4=11.25\), while the exact cut is \(10\). Scalar integer rounding of the SDP bound gives only \(11\); the five acquired odd-row residuals force the missing \(5/4\) and prove \(10\).

The executable checker also certifies \(k=50\): 101 vertices, 150 edges, and optimum \(100\), despite \(2^{101}\) sign assignments. No enumeration of those assignments or SDP optimization is performed for that certificate. Its source and witness are generated from the clique assembly. This is a tractable structured family, not a practical general MAX-CUT benchmark.

#### Shared-row obstruction and lawful regrouping on the same graph

Take all ten triples on five vertices as unit-weight cliques. The resulting graph is \(K_5\) with edge weight three. Treating the ten odd rows independently gives an upper bound \(20\). The actual optimum is \(18\); no common sign vector realizes all ten local triangle maxima.

The same source graph is also one five-vertex clique with weight three. This lawful regrouping supplies the sharper certificate

\[
U=75/4,\quad \ell=3/4,\quad U-\ell=18.
\]

The sign vector \((1,1,-1,-1,-1)\) attains \(18\). The exact checker verifies equality of the two source Laplacians before accepting the regrouped certificate.

Algebraically, for the ten-triple incidence matrix \(F\),

\[
F^TF=3I+3J.
\]

Its diagonal part contributes a fixed amount on signs. Extracting that constant leaves the single shared row \(\mathbf1^T\), whose odd parity supplies the remaining bound. This is a concrete example where retaining the relation between residual rows improves the result beyond independent local bounds.

### 10. Executed verification and remaining claims

`puzzle_interfaces.py` provides reusable exact routines for:

- acquiring clique-derived dual factors from the source;
- verifying rational PSD-factor/parity cut certificates against the edge list;
- preserving row denominator and content scales;
- enumerating sign points on an acquired rational kernel;
- acquiring the four-leg Gaussian residual;
- exact exterior coefficient multiplication and an independent recursive Pfaffian.

`check_puzzle_interfaces.py` passed **382 exact checks**. They include 20 all-graph parity identities, full-rank Gaussian boundaries through 16-by-16 flattenings, 80 four-leg residual/context cases, 30 full-boundary Gaussian elimination cases, the ordinary-crossing defect, source-damaged certificate rejection, exact triangle and weighted-square faces, rational-row normalization, exhaustive small clique-assembly comparisons, the 101-vertex certificate, and the shared-row/regrouping example. The JSON records the exact rational bounds.

These checks support the implementations and explicit examples; the universal proofs are the arguments above. No new Lean proof is claimed by this puzzle module. The existing repository's general kernel-checked transport modules remain relevant, but they do not automatically certify the newly written PSD or Pfaffian theorems.

The continuation is now specific. On the counting side, acquire a closed nonlinear family and its actual defects from the source; local basis rotation alone cannot alter full boundary rank. On the optimization side, acquire a source-derived positive slack and its arithmetic attainable residuals; a continuous optimum alone does not supply an integral witness. In both cases the unresolved cost is acquiring a useful family or certificate for less structured inputs, not checking a supplied finite identity.

### Primary references

[P1] D. Chelkak, D. Cimasoni, A. Kassel, *Revisiting the combinatorics of the 2D Ising model*, Ann. Inst. Henri Poincaré D 4 (2017), 309–385. https://arxiv.org/abs/1507.08242

[P2] D. Cimasoni, *A generalized Kac–Ward formula*. https://arxiv.org/abs/1004.3158

[P3] S. Bravyi, *Contraction of matchgate tensor networks on non-planar graphs*, Contemporary Mathematics 482 (2009), 179–211. https://arxiv.org/abs/0801.2989 and https://arxiv.org/html/0801.2989v1

[P4] N. Boumal, V. Voroninski, A. S. Bandeira, *The non-convex Burer–Monteiro approach works on smooth semidefinite programs*. https://arxiv.org/abs/1606.04970

[P5] N. Boumal, V. Voroninski, A. S. Bandeira, *Deterministic guarantees for Burer–Monteiro factorizations of smooth semidefinite programs*, Communications on Pure and Applied Mathematics. Theorem 1.4 and Proposition 3.1. https://arxiv.org/html/1804.02008v2

[P6] M. X. Goemans, D. P. Williamson, *Improved approximation algorithms for maximum cut and satisfiability problems using semidefinite programming*, JACM 42 (1995), 1115–1145. https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf

The Schur/Pfaffian and SDP duality ingredients are classical. The contribution of this continuation is the source-bound composition with the repository's existing nonlinear observers, explicit residuals, shared witnesses, and arithmetic precision, together with reusable exact certificate checks. No independent priority claim is made.

