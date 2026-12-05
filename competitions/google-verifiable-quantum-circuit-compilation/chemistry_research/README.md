# FeMoCo factorization and resource experiments

## How many of the incumbent orbitals can be discarded?

At least **1,046 of the 1,143 two-body orbital projectors** are required when the representation can retain any subset of these projectors, permute them, form arbitrarily many square factors, and freely mix coefficients across all groups. This also grants arbitrary signed symmetric pair-space coefficients. The verified error floor after removing any 127 projectors is **21.889 mHa**, above the 20 mHa limit. After any 195 removals the floor is **25.795 mHa**. These bounds exclude both an $8\times127$ reuse of the same rays and the 948-ray budget for a ten-bit address after accounting for the 76 one-body rows. At nine groups the incumbent’s inner-preparation cost would first drop a full sixteen-entry block at 111 rays per group. That proposal retains at most 999 rays. The lower bound leaves room to fit new orbital directions. [Certificate and rounding bounds](atom_capacity.json) · [Independent checker](atom_capacity.py) · [Positive witness weights](atom_capacity_weights.npz)

**Proof.** Pack each symmetric orbital projector as a vector, with off-diagonal entries scaled by $\sqrt2$ to preserve the Frobenius norm. Let $T$ be the fixed shifted FeMoCo tensor, $S$ the span of the packed projectors and $H=\Pi_S T\Pi_S$. For any proposed matrix $K$ on surviving rays,

$$
\|T-K\|_F^2=\|T-H\|_F^2+\|H-K\|_F^2.
$$

Choose a unit dual vector $f_i$ orthogonal to every ray except $i$, and the unit response $v_i=Hf_i/\|Hf_i\|$. Put $B_i=(f_iv_i^{\mathsf T}+v_if_i^{\mathsf T})/2$. Removing ray $i$ forces $\langle K,B_i\rangle=0$. For positive scale factors $s_i$, the Gram matrix of the scaled observations has entries

$$
G_{ij}=\frac{s_i s_j}{2}\big[(f_i^\mathsf T f_j)(v_i^\mathsf T v_j)
                        +(f_i^\mathsf T v_j)(v_i^\mathsf T f_j)\big].
$$

If a set $D$ of rays is removed, then $\sum_{i\in D}s_i^2\langle H,B_i\rangle^2\le\lambda_{\max}(G)\|H-K\|_F^2$. Summing the smallest $|D|$ responses gives a common lower bound over all choices of $D$. Bessel’s inequality supplies the collective constraint that the individual ray tests miss. The checker reconstructs the finite arrays from the pinned factorization, bounds leakage of each numerical witness on every surviving span, encloses the orthogonal-projection error, and checks an upper spectral bound by a shifted Cholesky factor with a forward-error allowance. The leakage bound assumes error at most 100 mHa. Any larger error already exceeds the displayed floors. [Fixed reference and normalization](normalization_floor.json)

The same geometry also limits a proposed simplification of the one-body table. Making every one-body orbital a coordinate vector forces the reconstructed matrix to be diagonal. The compensating one-body shift from all square factors lies in the span of the two-body projectors, even with the identity offsets free. Projecting the off-diagonal target onto the complement of that entire span leaves over **136 mHa**. Thus a coordinate-only one-body table violates the 20 mHa gate on this dictionary.

**Can a new dictionary recover an exact symmetry sector?** Consider a simultaneous choice of signs on the 76 input orbitals. The pair coordinate indexed by orbitals $a,b$ acquires their product sign. For a two-body tensor invariant under this action, entries connecting unlike pair signs must vanish. Assign an edge to each unordered pair $a,b$ and give it the squared mass of reference entries containing exactly these two labels an odd number of times. Those entries have pair indices $(ab,kk)$ for every $k$ and $(ak,bk)$ for $k$ distinct from $a,b$, plus their transposes. Each entry has a unique edge. Every sign cut therefore forces squared error at least the sum of the weights of its crossing edges. The checker rounds edge weights down to integer capacities and independently verifies feasible flows from orbital zero to each of the other 75 orbitals. Each flow has value at least 113,683 in units of $10^{-7}$. Every nontrivial cut separates the root from at least one destination. Its physical error is at least **106.622 mHa**, even with unrestricted new projectors and coefficients. This rules out splitting the original orbital indices by any nonconstant diagonal sign symmetry. Rotating the underlying coordinate basis changes the family of symmetries under test. [Flow certificate](atom_capacity.json)

The exact best sign sector isolates orbital zero (zero-based). Projecting the target onto the invariant tensors deletes the two rectangular blocks of entries connecting unlike pair signs and retains the other entries. Its error is **108.4476753 mHa**. To certify the minimizer over all $2^{75}-1$ nontrivial cuts, let $L$ be the integer-capacity graph Laplacian and $n=76$. Exact fraction-free elimination verifies all 76 leading principal minors of $n(L-83000 I)+83001\mathbf1\mathbf1^{\mathsf T}$ are positive. Thus the physical graph Laplacian has eigenvalue greater than 0.0083 on the complement of the constants. A centered indicator of a size-$k$ cut has squared norm $k(n-k)/n$. For $2\le k\le74$ this gives an error above **127.134 mHa**. Checking the 76 singleton projections puts every other singleton above **145.870 mHa**. The optimal projection attains the stated value among arbitrary symmetric tensors with that symmetry. Every invariant physical factorization inherits its lower bound. The numerical singleton bounds and the graph use the verifier's reconstructed binary64 reference. [Sharp symmetry certificate](atom_capacity.json)

**A positive trial with fewer square factors.** At nine groups and 127 rays per group, reducing the copies per group from 45 to 44 saves 81 preparation gates at the same qubit allocation. At equal normalization that allows an increase below 40.5 mean ANGLE gates per traversal. An integer geometry search lowered the 44-copy two-body error from **20.545804 to 20.311133 mHa** by changing 7,202 of the seven-bit words. The result still exceeds the 20 mHa constraint. The 81 gates are a conditional resource saving. [Physical and resource replay](copy_budget.json) · [Independent checker](copy_budget.py) · [Integer word changes and factor weights](copy_budget_trial.npz)

To change rays while preserving their old observable components, write $P$ for one full-row-rank group dictionary, $P^+=P^{\mathsf T}(PP^{\mathsf T})^{-1}$ and $P'$ for the trial dictionary. If $A=P'P^+$ is invertible, set $W'=A^{-\mathsf T}W$. Then $W'^{\mathsf T}P'\Pi_{\mathrm{row}(P)}=W^{\mathsf T}P$ exactly, since $P'\Pi_{\mathrm{row}(P)}=AP$. This removes the within-span part of a proposed move from its physical price. The search screened both adjacent seven-bit values of every two-body word, 171,450 trial changes per round. It paired compatible updates using inner products of their Gram changes and refitted the 44-dimensional positive eigenspace of each group. The receipt uses an independent reconstruction of the final Hamiltonian in the organizer’s Linux environment.

Run both checkers against the output of the full-XOR projective build below.

```sh
OPENBLAS_NUM_THREADS=2 python atom_capacity.py --data /host run/dfthcsos/submission.npz
OPENBLAS_NUM_THREADS=2 python copy_budget.py --data /host run/dfthcsos/submission.npz
```

## The paper's XOR oracle on every target register

Equation (72) specifies the action on $|a,z\rangle$ for arbitrary target
words $z$. The host exercises two target words per address in each window,
one from each traversal. On the previous full-merit portfolio, its public
chemistry loaders passed that test on all 78,016 shots. Fourteen of the 15
violate Equation (72) outside those contexts. At address 3, the first two
packed word batches are 29,565,550,140 and 8,080,507,358. Their XOR is
30,125,375,458. The second loader, applied to zero, actually gives
31,883,212,896. This was reproduced on the organizer's native simulator
with 64 shots. [Organizer paper, §III.C, Eq. (72)](https://arxiv.org/abs/2610.23832) · [Results and component hashes](total_xor_replay.json)

The replacement has the **same 15 word tables on the original traversal**
and implements the XOR for **all $2^{35}$ initial target words on all 1,219
valid addresses**. This includes the phase for every possible measurement
transcript and zero workspace at exit. The checker represents each wire as
a square-free polynomial in the 35 arbitrary bits, with one binary truth
column over the addresses per coefficient. AND multiplies polynomials in
the Boolean ring. Each X-basis reset contributes its erased value to the
phase exponent for its outcome bit. The checker verifies that every such
coefficient cancels before reuse of the outcome bit or circuit exit.
Equality on all those basis states with the same zero phase extends to
their superpositions by linearity. The measured circuit retains Aaron
Flouro's loader structure and Goodpjw2008's published chemistry weights.
[Independent symbolic checker and native counterexample](check_total_xor.py) · [Input credits](AARON_BUNDLE.md)

| Compiled chemistry component | Eq. (72) windows passing | Static ANGLE gates per pass | Fresh organizer component cost |
|---|---:|---:|---:|
| Earlier full-merit source | 1 / 15 | 3,225 | 244,296,642.64 |
| Rebuilt from the delta tables using banked lookups | 15 / 15 | 4,752 | 302,258,260.62 |
| Rebuilt using changes of affine coordinates | 15 / 15 | 3,694 | 261,643,055.73 |
| Affine coordinates with direct quadratic phase corrections | 15 / 15 | **3,651** | **260,011,662.50** |

All four components passed the organizer's full shot check on the same
local salt. The final component uses 405 qubits, with at most 128 in any
loader. Its mean whole-component gate cost is 13,700.0250. The static
single-pass count includes phase corrections that execute only on the
corresponding measurement outcome. A fresh Linux build reproduced all
16 final component members exactly.

**How to recover the missing controls.** The five parities between bit
planes 5 and 6 in the five streamed words are the following functions of
address on the traversed inputs:

$$g=(a_0a_1,a_0a_2,a_1a_2,a_0a_3,a_1a_3).$$

For arbitrary target data those five parity wires must preserve their
unknown contents. Follow the source CNOT and X operations as an invertible
affine change of coordinates. The inverse linear map gives the update
direction for each source nonlinear gate. Every such direction vanishes
on the five hidden coordinates and the four low address coordinates.
The compiler checks that property at each gate and checks restoration of
the protected coordinates in the final affine map.

Encode the available coordinates $u$ physically as $u+Tg$. A desired
parity $p u + b g$ can be read as $p(u+Tg)$ precisely when $pT=b$;
the implementation fixes the four low address rows of $T$ to zero. Thus a
block of controls shares one encoding exactly when its linear equations
are consistent. Changing one column of $T$ on any number of wires costs
one CCX. Use CNOTs from a chosen destination to the others, add the
monomial to that destination and reverse the CNOTs. The common increment
has been broadcast. An exceptional product of three raw address bits uses
a restored dirty bit for the update or one conditional CCZ for a phase.

A single parity used only by a measurement-conditioned Z phase admits a cheaper implementation. If the available frame omits a bit `aᵢaⱼ` from that parity, apply a CZ on the original address coordinates under the same measurement condition. Multiplication of the two phase signs restores the required phase. Each missing term can be applied independently, eliminating the corresponding encoding constraint. The option `--fold-z-phases` makes this substitution and removes 43 static Toffolis per traversal. Both affine constructions were clean-built separately, with all 16 members identical to their original builds.

Within the fixed gate order and these individual column changes, choose
the longest feasible consecutive interval for each of the five binary
systems. Feasibility passes to every subinterval, so extending the first
interval to its latest feasible endpoint cannot increase the number needed
for the remaining suffix. Induction gives the minimum number of intervals.
The initial encoding is zero and the final change can be absorbed into
the output coordinate map. This schedule argument charges separate column
changes and fixes the treatment of the exceptional cubic gates. The
unrestricted multiplicative complexity of these word tables is open.
[Compiler](total_xor_frame.py) · [Builder](build_total_xor.py)

With NumPy and the organizer's Linux Kickmix and verifier packages on the
Python path, run these from this directory. Use a fresh component output
path. The independent banked construction uses the builder's `--banked`
option.

```sh
python build_total_xor.py "$FULL_MERIT_ZIP" "$RUN/dfthcsos" --fold-z-phases
python check_total_xor.py "$FULL_MERIT_ZIP" "$RUN/dfthcsos"
python "$DATA/verifiers/dfthcsos/verify.py" "$RUN/dfthcsos" --salt structural-mathematics-local-replay-2026-12-02
```

## A sharp deletion bound over the full physical sign freedom

For an active angle with original word `w`, write `D = w XOR (−w mod 128)`. If the incoming and two outgoing signs relative to the original row are `s,l,t`, then the physically equivalent word is

```text
w XOR ((l XOR t) · D) XOR ((s XOR l) · 64).
```

This follows from the sine and cosine formula below. Each bit of the new word is affine in the signs. Inactive subtrees admit arbitrary words. Hence the full fibre of a fixed-tree physical projector is an affine binary code, even when low bits change. The same remains true of its streamed difference tables, by linearity of XOR.

Fix an address-only implementation of the 15 native nonlinear histories. Call a paid product *terminal* if its formal contribution reaches an output but reaches no later nonlinear control, measurement or phase. Keep the nonterminal address functions. Delete any subset of terminal functions and allow every retained native product to contribute to any output bit with an arbitrary binary coefficient. Each output bit may also receive an arbitrary function of the high address bits plus an arbitrary function of the four low bits. In this class exactly **two** of the **1,682** terminal products can be removed simultaneously while retaining the physical projectors. The statement allows all windows to change together.

For a six-bit mask `u`, the parity `u · w` is fixed on every active angle satisfying `u · D = 0`. At sites meeting this condition on both consecutive windows, the same parity of the streamed XOR is fixed under every projective choice. Put these sites on the bipartite graph of the high and low address values. The XOR around each cycle cancels every allowed high-plus-low correction. Its remaining value is a homogeneous binary equation on the deletion indicators. Over all masks, lanes and windows the equations have rank **1,680**. The two remaining coordinate directions are native boot products 243 and 244, indexed from zero. For arbitrary output remapping, form a second cycle matrix whose columns contain every native product truth function. On a rigid parity the change in its coefficient vector belongs to the kernel. If coordinate j vanishes throughout that kernel and the source parity has coefficient one there, the new representation must still use product j. Such separating parities force 1,680 distinct terminal functions. The surviving pair agrees in both calculations. [Independent cycle-rank calculation](projective_loader.py) · [Ranks for all windows](projective_loader.json)

The matching construction removes the two boot writes for `a₀a₃` and `a₁a₃`. For each function choose an internal sign at every tree node. Equate the two outgoing signs so that only a half-turn can change. Fix the initial five half-turns to the removed write. If a later window lacks a frame change for that function, require its five half-turn decisions to equal the previous five. Binary elimination finds both schedules. At each remaining transition the existing address-product broadcast can also toggle any of the five protected output bits by the same function. This costs zero additional Toffolis because the broadcast has a single nonlinear gate. The emitted circuit changes 6,080 words, proves the full XOR interface on all 15 windows and passes 78,016 organizer shots at **259,935,107.76**. A clean build reproduced all 16 files. Changing the nonlinear address functions themselves opens a larger search space. [Constructor, schedules and organizer cost](projective_loader.json)

```sh
python projective_loader.py "$FULL_MERIT_ZIP"
python projective_loader.py "$FULL_MERIT_ZIP" --build "$RUN/dfthcsos"
python "$DATA/verifiers/dfthcsos/verify.py" "$RUN/dfthcsos" --salt structural-mathematics-local-replay-2026-12-02
```

### A shallower implementation with 126 loader qubits

Split the eleven address bits into a high bank `h` and four low bits `l`. For a scalar output plane `F`, the mixed table is `M(h,l)=F(h,l)+F(h,0)+F(0,l)+F(0,0)` in GF(2). Its kernel on output parities gives all combinations representable as the sum of a high-only and a low-only lookup. Gaussian elimination produces these combinations simultaneously. Across the native source tables, 140 independent window parities are separable. This reduces the 126-wire banked compiler from 4,752 to 4,280 static Toffolis.

The physical affine code permits further rank reductions. For a chosen output parity and an even-weight vector `u` on the sixteen low indices, impose that `Σₗ uₗ F(h,l)` be constant across complete banks. This is exactly a right-kernel condition on the mixed table restricted to those banks. Under the sign formula it is linear in the physical choices. To test a new condition, fix the current shared low-coordinate parameters. In one bank the target sixteen-bit row ranges through an affine set `vₕ+Sₕ`. If `u` annihilates `Sₕ`, this bank requires the common bit to equal `u·vₕ`. Every other bank can realize either bit. Thus a candidate succeeds exactly when the forced values agree on that fixed boundary. Intersecting the constraints and backtracking computes all word choices. Greedy binary basis selection on priced one- and two-output parities selects the circuit's output basis.

The saved witness trades some of the separable observations for **361** mixed-table kernel constraints. The exact tree optimizer finds zero mismatched bits against the fitted table. Its circuit uses **4,231** Toffolis per pass and **126** loader qubits, with an organizer reaction depth of **165**. The full 78,016-shot chemistry cost is **282,482,227.24**, compared with **284,342,161.28** for the 4,280-gate banked baseline on identical physical factors. The 128-wire projective implementation above has a lower competition cost and reaction depth 1,867. Each fitted XOR was checked symbolically for every input target. [Witness checker and builder](banked_gauge.py) · [Compressed physical and rank certificate](banked_gauge.npz) · [Organizer receipts](projective_loader.json)

```sh
python build_total_xor.py "$FULL_MERIT_ZIP" "$BASE/dfthcsos" --banked-separable
python banked_gauge.py "$FULL_MERIT_ZIP" "$FIT/dfthcsos"
python banked_gauge.py "$FULL_MERIT_ZIP" --rank-audit
```

**Optimality within this implementation.** Give all functions of the bank and all functions of the low address for free. Charge one product of two sums of such functions, written to a single chosen output coordinate. Do not feed a product back as a control or share its write across different output coordinates. The mixed matrix of one product has rank at most two. Conversely, two rank-one terms can be paired in one product by absorbing the resulting pure-bank and pure-low terms into the free functions. Thus a scalar mixed matrix of rank `r` costs exactly `ceil(r/2)`. The last bank has only three valid cells. Its mixed prefix extends inside the span of the complete rows exactly when that prefix lies in the restricted row span; otherwise it increases the rank by one.

An arbitrary invertible output basis can be audited without scanning its entire parity space. Quotient out the separable output parities and write `M(v)` for the mixed matrix represented by coefficient vector `v`. Its fifteen columns correspond to the nonzero low differences. For each of the 32,767 nonzero low vectors `u`, Gaussian elimination lists every nonzero `v` in the kernel of the linear map `v ↦ M(v)u`. If a particular `v` appears `b` times, rank-nullity gives `rank M(v) = 15 − log₂(b+1)`. Every unseen nonzero vector has rank 15. The resulting weighted vector matroid gives the minimum-price basis by increasing-cost independent selection. Lower bounds on complete banks and constructive upper bounds on all valid cells agree in every window.

For the fitted table the optimum is **3,031 output products** over *all* output bases. The prescribed address-monomial preparation costs 1,200 additional gates, giving the measured 4,231. On the unfitted parameter table the same model gives 3,079 output products. Fourteen original windows have full mixed rank on every nonzero output form; the ninth-indexed window has one deficient form. Cascaded nonlinear helpers and shared product writes enlarge the circuit class. The underlying matrix spaces are binary rank-metric codes; the incidence count here keeps the identity of each deficient form to optimize an implementation basis. [Delsarte on bilinear forms and rank distance](https://doi.org/10.1016/0097-3165%2878%2990015-8) · [Byrne, Cotardo and Ravagnani on rank-metric moments](https://arxiv.org/abs/1912.01928)

## A normalization floor for every admissible factorization

The organizer fixes the symmetry shift and the system constant
$c=E_{\rm upper}-E_{\rm core}+\eta\beta_1=-559.1324731485\ldots$.
Let $g$ be the SOS gap and $e_j$ the signed eigenvalues of the decoded one-body matrix.
For each square column, write $o_k$ for its native offset and
$m_k=|o_k+\sum_b w_{bk}|+\sum_b|w_{bk}|$ for its charged mass. The triangle
inequality gives $m_k\ge |o_k|$. Subtracting the organizer's gap formula
from twice its LCU normalization gives the exact identity

$$2\Lambda-g=-c+2\sum_j\max(e_j,0)+\tfrac12\sum_k(m_k^2-o_k^2).$$

Both sums are nonnegative. Since $g>3.914898$, every accepted mathematical
factorization obeys $\lambda_{\rm eff}^2=g(2\Lambda-g)>3.914898(-c)$,
independently of the orbital geometry, ranks and bit precision. Equality in the
second-factor bound requires every $e_j\le0$ and all signed summands in the
triangle inequality $o_k=(o_k+\sum_b w_{bk})-\sum_b w_{bk}$ to align within
each column. The strict gap and the separate Hamiltonian accuracy tests still apply.
[Three Lean lemmas](NormalizationFloor.lean) · [Input-bound checker](normalization_floor.py)

The floor is **46.78617959** in the organizer's units. The measured full-merit
component has normalization **46.86152787**. At 405 qubits and 12,872
Toffolis, the exact-real cost floor is **243,903,840.00**. Holding the other
two components at their measured costs requires chemistry cost at most
211,721,922.50 to match 35.26648 on the local reference. Hence every single-component
improvement that reaches that target must reduce the product of qubits and mean
Toffolis below **4,525,309.07**. At 405 qubits and 6,422 fixed preparation and
Givens gates, this leaves under **2,375.81 ANGLE Toffolis per pass** versus
the measured 3,225. The checker reconstructs the fixed shift, hashes the
organizer inputs, tests 3,125 exact signed cases and evaluates the price
thresholds from the recorded portfolio. The theorem concerns the declared
real-arithmetic price. The scorer separately checks floating-point and
high-precision consistency. [Threshold calculation](normalization_floor.json) · [Portfolio replay](../leaderboard_run/evidence/full_merit_replay.json)

## What information must a shorter loader discard?

Fix one of the 15 five-word windows and its **2,438** contexts. Each of the
1,219 addresses occurs with the input words for both forward and reverse
traversal. Each wire is a binary truth column on those contexts. Let $A$
span the constant, 11 address columns and 35 input columns over
$\mathbb F_2$. Let $E$ additionally span the 35 required output columns.
Both directions use the same circuit. The native reader recovered its
forward words and checked reverse words, address equality and clean
workspace on all contexts. A fresh organizer chemistry run separately checked
the phase and restoration on 78,016 shots and scored 244,296,642.64.

**The native arithmetic history has minimum price 3,225.** Consider
fixed-schedule binary computations with affine updates, clean scratch and
single-product updates. An AND, CCX or controlled swap adds at most one
dimension to the span of all columns seen during the computation. For a
controlled swap of $a,b$ with control $s$, both increments equal $s(a+b)$.
A zero reset adds no dimension. The native circuits have fixed value
updates even when measurement outcomes control a phase correction.
Fix any transcript on which the value operations have these properties.
Starting at $A$, $t$ products permit at most $t$ new dimensions.
Every native CCX product is a linear reading of the wire immediately
before and after its target update. Elimination found that all 3,225
products, summed over distinct windows with their required resets, are
independent modulo their respective input spans. Consequently every such
implementation from whose complete history all native products can be
linearly recovered needs at least 3,225 products per traversal. The native
one attains equality. Each saved product costs at least one independent
native history direction in this model.

**The boundary alone forces at least 470 products per traversal.** One
product can add one dimension, so the immediate rank bound is
$d=\dim E-\dim A$. If a circuit attained $d$, every intermediate column
would belong to $E$. Starting with $U=A$, enlarge $U$ by
$E\cap\operatorname{span}\{u v:u,v\in U\}$ until stable, where products
are pointwise. Pairwise products of a basis suffice by bilinearity, and
$u^2=u$. At the fixed point every single admissible product within $E$ is
already in $U$. Induction therefore traps every envelope-preserving circuit
inside $U$. A proper fixed point forces at least $d+1$ products. Window
zero has dimensions $47\to52<82$, and each of the other fourteen stalls at
$47<77$. Summing gives $36+14(31)=470$, up from the output-rank count of
455. This is a lower bound for the specified fixed interfaces. Sufficiency
at 470 and the optimum with different physical word representatives remain
open. [General closure theorem](../inverse_research/RootClosure.lean) · [Truth columns and exact elimination](native_product_rank.py) · [Per-window results and actual circuit hashes](native_product_rank.json)

Run `python native_product_rank.py PORTFOLIO.zip` with the organizer's
Linux Kickmix and NumPy. The analyzer checks both directions on canonical
KMX decoded from each member of the supplied archive.

The current verified component costs **244,313,545.68936** on the organizer’s chemistry metric. It refits Aaron Flouro’s 33.62172 bundle and removes 121,489 CNOTs. Its score improvement over that source is 4,557.09464 at 405 qubits and 12,872 Toffolis. A clean Linux build reproduced all 16 files byte for byte. [Attribution, fitting method, measured limits and rebuild instructions](AARON_BUNDLE.md)

The newer V4 fixed-H1 fit costs **249,034,677.98899922**, 0.18175 below its public source. The organizer also accepted a physically identical reordering of 608 rows at the original price and a 306-row nonlinear reordering for two additional forward Toffolis. The address study gives exact GF(2) restrictions on reusing the 15 native loaders. [V4 results, code and measured limits](ADDRESS_RELABEL.md)

The organizer’s chemistry verifier accepted the released weights on the published 15 optimized angle loaders. The chemistry cost fell from 249,035,835.81753036 to **249,035,835.68716118**. Both use 405 qubits and 13,108 Toffolis. This 0.13037 reduction is smaller than one displayed portfolio-score digit. The [full local verification receipt](official_local.json) contains the errors, resource counts and circuit-set digest.

The later public version 4 passed at **249,034,678.1707479** with the same priced circuit counts. Its 426 word edits and new square coefficients are the newer comparison point. The reproducible candidates below pin their stated source releases. [Version 4 dataset](https://www.kaggle.com/datasets/konradbhopenottaken/qcc-light-mu-selector-dqi/versions/4) · [Comparison and rank studies](v4_experiments.json)

The coarse-angle study proves that three rotation bits are necessary and sufficient for a passing FeMoCo component. It includes an exact transfer from seven-bit projectors and a compiler that removes 81.8% of the six-bit reference loader's priced gates at fixed batch size. Its best six-bit chemistry cost is 11.24 billion. Five bits give the lowest cost for that physical construction and compiler at 11.10 billion. [Constructions, experiments and reproduction commands](SIX_BIT.md)

A compact seven-bit experiment reduced one priced transition plane from eight standalone mixed products to two across all 1,219 addresses. It passed the full verifier at a chemistry cost of 271,555,145.08. A second fit changed exactly 215 words in one bit and kept the first 14 loaders. Its native final loader and fitted normalization bring the complete cost to **250,746,544.05**, 0.687% above its seven-bit source. [Paid transition and circuit measurements](SIX_BIT.md#a-priced-transition-with-two-mixed-products) · [Native compiler and receipt](SIX_BIT.md#a-sparse-replacement-inside-the-shared-loader)

## Rebuild the checked component

From this directory, create a new component directory with the standard-library command below. The builder reads the [published loader archive](../structure_transport/outputs/chemistry_candidate.zip), replaces two named arrays with the pinned [weight update](weight_update.npz) and checks the final SHA-256. The other arrays and all 15 loaders come from the published source. The [upstream attribution and license notices](../structure_transport/NOTICE.md) apply to the inputs.

```sh
python materialize.py /path/to/new/dfthcsos
PYTHONPATH=/host/kickmix:/host/verifiers python /host/verifiers/dfthcsos/verify.py /path/to/new/dfthcsos
```

The new `submission.npz` has SHA-256 `5dcc040397c2f2645232591147081eb4732fd75692a41d23455da20f71a9df43`. The complete competition ZIP also requires inverse-square-root and DQI circuits.

## Observable preserved by the update

For group `r`, let `w_r` contain the basis coefficients, `o_r` contain the native identity offsets and `P_r` contain the decoded orbital projectors as rows. The one-body Hamiltonian depends on the weights through the contraction `P_rᵀ w_r o_r`. The energy gap also depends on the squared norms of the offsets. The update keeps each `o_r` and `w_r o_r` fixed to floating-point precision. This gives a search over the two-body error and normalization without changing the one-body Hamiltonian in exact arithmetic.

Write `D` for the initial two-body residual, `K_rs = P_r P_sᵀ` and `Δ_r = w′_r w′_rᵀ − w_r w_rᵀ`. The exact squared Frobenius objective on this family is

```text
||D||² + 2 Σ_r ⟨P_r D P_rᵀ, Δ_r⟩ + Σ_rs ⟨Δ_r, K_rs Δ_s K_sr⟩.
```

The [refit implementation](fit_weights.py) projects normalization descent onto the fixed contractions and the tangent to the residual boundary. It adjusts the step along the residual gradient and checks the nonlinear objective. This is a finite numerical optimization on these data. The protected observation follows from matrix algebra. For fresh experiments with the organizer’s Linux runtime, use the public source parameters with SHA-256 `33cf4f887c305dd999c2c878fe0492ee89110f7a9b6b41f6ffd602600c971aec`. Floating-point solver and BLAS choices can vary the final coefficients. The published weight update pins the checked output.

```sh
OPENBLAS_NUM_THREADS=2 python fit_weights.py --data /host source/dfthcsos/submission.npz new-weights.npz
python rank_bounds.py --data /host source/dfthcsos/submission.npz
```

## How far the rank can fall

Each of the nine public groups **needs exactly 127 orbital atoms** to preserve its own two-body Gram matrix. This applies to both the original geometry and the December 2 version 4. The certificate uses the true seven-bit Givens angles and the submitted binary floating-point weights in exact finite-field arithmetic. It allows arbitrary replacement orbitals and any number of square factors for each group. Moving a contribution between groups or accepting physical error changes the question. [Dictionary proof and approximation margins](SIX_BIT.md#exact-orbital-rank-of-the-public-groups) · [Nonzero determinants for both releases](dictionary_rank.json)

The shifted FeMoCo two-body target is a symmetric matrix on 2,926 unordered orbital pairs. The off-diagonal pair coordinates carry a factor of √2 so the matrix Frobenius norm equals the organizer’s four-index norm. Each of the `R C` factors contributes one positive-semidefinite outer product. Keeping the largest positive eigenvalues gives the best possible Frobenius approximation at each rank. For a prescribed projector span, the residual outside that span adds in quadrature.

| Search space | Largest excluded rank | Minimum error there (Hartree) | Next rank and minimum error |
| --- | ---: | ---: | --- |
| All positive-semidefinite factors | 289 | 0.0201873081093 | 290, 0.0198584258132 |
| Span of the current 1,143 decoded projectors | 303 | 0.0200535639662 | 304, 0.0198407030013 |

These give necessary rank conditions for the 0.020 threshold. Locality of the nine dictionaries, one-body accuracy, normalization and circuit costs impose further constraints. The [rank report](rank_bounds.json) gives eigensystem residuals for the float64 calculation. The original 9 × 46 factorization has 414 factors.

The address compiler naturally splits each index into a bank of 16 and a four-bit column. Removing an entire aligned bank from a dictionary would preserve the low address bits. There are 63 full banks contained in individual two-body dictionaries. For each, projecting the target onto the span of all surviving projectors gives a lower bound on the two-body error for every possible refit of those weights. The smallest among all 63 is 0.02070029 Hartree. Even a single such removal exceeds the threshold with the remaining public projectors. Run `rank_bounds.py` with `--check-aligned-banks` to reproduce the per-group minima.

## Trading precision for a simpler angle table

At the input to each tree rotation, the magnitude of its parent amplitude determines how strongly an angular error moves the decoded orbital. The [angle experiment](simplify_angles.py) rounds odd words upward to the next even word on small-amplitude two-body branches. It retains every one-body word and refits both the two-body factors and identity offsets. The offset contraction fixes a chosen one-body Hamiltonian. Each group then takes the leading positive eigenmodes of the remaining projected two-body residual, subject to that contraction.

With an entering-amplitude threshold of 0.003, this clears the least-significant bits of **1,509 originally live two-body words**. The organizer’s physical evaluation gives errors 0.01999632451 and 0.01999465959 Hartree, gap 3.91489810, and effective normalization 47.46581568. [Physical evaluation receipt](even_words.json)

```sh
OPENBLAS_NUM_THREADS=2 python simplify_angles.py --data /host source/dfthcsos/submission.npz --threshold .003 --output rounded-physics.npz
```

Rounding the same odd words downward changes only the least-significant bit. The 15 original circuits can therefore retain their existing high-bit controls. The [banked correction compiler](compile_even_words.py) factors each changed output plane into functions of the high address bits and the four low address bits. Two terms `H₁L₁ + H₂L₂` need one Toffoli because `(H₁ + L₂)(H₂ + L₁)` differs from their sum by the separate bank function `H₁H₂` and column function `L₁L₂`. Here the additions are XORs. The compiler builds both monomial bases once per changed batch and releases temporary qubits by measurement with phase correction.

| Loader for the downward-rounded table | ANGLE Toffolis per pass | Total Toffolis | Qubits | Chemistry cost |
| --- | ---: | ---: | ---: | ---: |
| Published loaders with a reference QROM correction | 12,392 | 31,284 | 405 | 601,349,999.7374 |
| Published loaders with a banked correction | 5,005 | 16,510 | 405 | 317,359,944.2419 |

The banked candidate passed all 78,016 organizer shots with errors of 0.01999535541 and 0.01999496940 Hartree. The retained entry at the top of this page still costs 249,035,835.6872. [Full banked-circuit receipt](even_down_compiled.json)

```sh
OPENBLAS_NUM_THREADS=2 python simplify_angles.py --data /host source/dfthcsos/submission.npz --mode even-down --threshold .003 --sweeps 115 --output rounded-down.npz
python compile_even_words.py --data /host new/dfthcsos rounded-down.npz banked/dfthcsos
PYTHONPATH=/host/kickmix:/host/verifiers python /host/verifiers/dfthcsos/verify.py banked/dfthcsos
```

`new/dfthcsos` is the component built by `materialize.py` above. Both its 1,219-address source table and all 15 loaders are used. The build checks every loaded word and its reverse traversal before writing the component. The organizer verifier then performs its full independently seeded shot check.

## Sharing a basis between two square factors

Two noncommuting real symmetric matrices can share a nonorthogonal rank-one dictionary when a signed sum `T = sA + tB` is positive definite, with `s,t ∈ {−1,+1}`. Whiten `T` to the identity and diagonalize `T⁻¹ᐟ² (sA) T⁻¹ᐟ²`. In that basis the whitened `tB` has complementary eigenvalues. Multiplication by `T¹ᐟ²` and normalization of each column produce one common set of orbital projectors. Each signed matrix is recovered by applying its own 76 real weights. The original identity offsets can travel with the recovered factors, preserving both Hamiltonians and the energy gap in exact arithmetic.

The [matching and reconstruction experiment](pair_dictionaries.py) finds a definite pencil for every one of 207 disjoint pairs among the source’s 414 matrices. The largest matrix reconstruction error was below `5e-15` in Frobenius norm. The two-body normalization fell from 270.04516421 to 270.03748513. At seven-bit precision the organizer’s preparation and Givens estimate falls from 6,500 to 5,156 Toffolis, while the address table grows from 1,219 to 15,808 vectors. Direct seven-bit rounding gives one-body and two-body errors of 0.53058 and 0.15439 Hartree. The construction supplies a continuous change of representation. Its measured rounded form exceeds the 0.020-Hartree accuracy limits.

```sh
OPENBLAS_NUM_THREADS=2 python pair_dictionaries.py --data /host source/dfthcsos/submission.npz --check-rounded --output paired-continuous.npz
```

## Optimizing equivalent rotation tables on a fixed tree

An address picks one real orbital vector. The Hamiltonian uses its rank-one projector, so either overall sign gives the same physical contribution. The rotation tree gives a complete description of the different seven-bit word tables that realize this projector. This description yields exact optimization over a physical equivalence class.

Represent the ordered tree of rotations as a binary splitting tree. A node sends an amplitude `r` to `r cos(2πw/128)` and `r sin(2πw/128)`. Fix the signs of the nonzero physical leaf amplitudes up to one common sign. Choose sign bits `s,l,t` for the incoming amplitude and its two outgoing amplitudes relative to the original table. The word representing this choice is

```text
w' = (−1)^(l XOR t) w + 64 (s XOR l)    mod 128.
```

The identity follows by taking cosine and sine on both sides. Conversely, the squared norm of the leaves below a tip equals the squared incoming amplitude. Two tables with the same projector therefore have equal tip magnitudes. Their signs give the stated equation at every active split, since cosine and sine together determine the angle modulo a full turn. A zero incoming amplitude makes the entire subtree unobservable. All its words can be chosen freely. A common root sign accommodates equality of projectors. This proves completeness, including axis-aligned splits.

For arbitrary local costs `cᵢ(w')`, store at each active node the two minima conditioned on its incoming sign. Minimize the sum of its local cost and its two child minima over the four choices of outgoing signs. At an inactive subtree take each local minimum independently. At a nonzero leaf fix the sign relative to the chosen oriented vector, and at the root take the smaller cost over both signs. Conditional independence of the child subtrees proves this recurrence by induction. Backtracking constructs an optimizer using linear work per address for fixed word precision. The implementation specializes the local cost to Hamming distance from a supplied reference word.

The original fixed tree has 2,329 inactive rotation entries. With a zero reference, an explicit one-hot address lookup uses one controlled bit write per set bit of the **absolute** word table. Across all 1,219 addresses the optimum over the entire projector fibre is **226,841**, down from 308,694. A separate exact enumeration in the cyclotomic ring `Z[x]/(x^64 + 1)` checks every pair of seven-bit words on both three-leaf tree shapes against two reference tables, giving 65,536 independent optimum checks. The competition prices Toffolis on consecutive XOR tables. This direct controlled-write optimum concerns a different resource.

Two consequences give useful tests before circuit synthesis.

- Every prescribed most-significant bit at every split can be realized simultaneously. Work from leaves to root. Once child signs have been chosen, toggling the incoming sign adds 64 and selects the desired bit. Prescribing all zero changes 57,724 words on the competition instance. The reconstructed projective coordinates agree within `6.67e-16`.
- Every active split preserves the parity of its word under the formula. Across the instance, 43,488 active entries are odd and all 1,219 rows contain at least one. Consequently exact six-bit preparation on this same tree fails for every row. A different tree or a permitted change of the physical projectors leaves this obstruction's scope.

For a fixed table, let `A` be the space of affine functions of the eleven address bits restricted to valid addresses and `F` the set of all its output bitplanes. A single lookup followed by free affine decoders needs exactly `dim(span(A ∪ F)) − dim(A)` new feature bits. Necessity is the dimension bound, and storing representatives of a quotient basis attains it abstractly. On the source the minimum is **455**, and all 1,219 full traces are distinct. Prescribing all high bits zero reduces the minimum to 450. Streaming nonlinear decoders use a different resource.

```sh
python projective_tree.py source/dfthcsos/submission.npz
```

[Exact optimizer and exhaustive checker](projective_tree.py) · [Measured result and source hash](projective_tree.json)

## Rank-tight shared receiver acquisition

[DA.03–04](../../../math/DEFORMATION_ACQUISITION.md) acquires common rank-two mixed products from actual row/column intersections and inverse pairings. The partial bank is restored by a shared linear solve on its valid addresses. Enable `--receiver-fiber` in `build_joint_loader.py`; the old mixed-product plan is retained as a fallback. The balanced synthetic split uses 414 rather than 527 mixed terms; this is not an improvement over every address split or a real organizer measurement. The source-bound all-target/phase checker and portfolio pricing remain mandatory.
