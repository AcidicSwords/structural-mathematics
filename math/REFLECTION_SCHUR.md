# Reflection–Schur: exact wave interfaces for gluing, absence, and geometry

**Research continuation, 4 December 2026.** Integrates the existing structural-mathematics sources rather than asserting a new foundation. The relevant existing records include GS/MatrixTree (with AU historical corrections), FI.01/05 (exact noncommuting finite-rank return operators), RR.01/CO.01–04 (least contextual observation), CB.01–03 (boundary elimination and nonnegative/Gram constraints), and IG.01–04 (positive occurrence-flow and cancellation distinctions). The mathematical ingredients below—Kirchhoff's matrix-tree theorem, effective resistance, Sylvester's determinant identity, graph cut/cycle decomposition, the transfer-current determinantal process, and the path-graph discrete cosine transform—are **classical**. The contribution tested here is their *exactly certified composition*: geometric enlargement to a periodic cover; small observer-side defect reconstruction; complementary cut/cycle zero certificates; signed interaction formulas; and modular Fourier plus integer CRT for a concrete family of large graph puzzles. Do not claim the constituent identities or the general result to be new to the literature.

## 0. Typed problem: carrier, lawful changes, receiver, and cost

Let `G=(V,E)` be a connected simple unweighted undirected graph on `N=|V|≥2` vertices, with an arbitrary orientation of its `M=|E|` edges. Let `B : ℤ^E → ℤ^V` be its incidence map: the column for `(u,v)` is `e_u−e_v`. Write `L=B Bᵀ` for the Laplacian. Define `H={x∈ℝ^V:1ᵀx=0}`. The restriction `L_H:H→H` is positive definite and invertible, with inverse `G_H` (equivalently the Moore–Penrose inverse `L⁺` extended by zero on constants).

A lawful **interface change** consists of `r` distinct unordered pairs `e_i=(u_i,v_i)`, and integer changes `w_i` to their weights. An existing edge starts with weight one and a new pair with weight zero. Require all final weights nonnegative (the final graph is a nonnegative weighted multigraph); the omission case is `w_i=-1` for existing edges. Let `b_i=e_{u_i}−e_{v_i}`, `U=[b_1 … b_r]:ℝ^r→H`, and `W=diag(w_i)`. The updated Laplacian is `L'=L+U W Uᵀ`. The receiver requires the exact integer weighted spanning-tree count `τ(G')`, or whether it vanishes. For unweighted deletions, it can also ask for number of connected components.

The core relational response is the `r×r` interface matrix

```
K = Uᵀ L⁺ U = Uᵀ G_H U.                              (RSB.1)
```

It represents how the fixed interior graph responds to the only edge differences the future modification can impose. The ordinary `N×N` Laplacian inverse, if explicitly constructed, contains more information than this receiver can use.

## 1. Main exact gluing theorem: a bigger graph through a smaller interface

**Theorem RSB.01 (exact determinant response).** Under the data above,

```
τ(G') = τ(G) det(I_r + W K).                           (RSB.2)
```

The formula remains true when `G'` is disconnected, in which case both sides vanish. For deleting existing edges `F` (`w_i=-1`) it becomes

```
τ(G−F)/τ(G) = det(I_r−K_F).                          (RSB.3)
```

**Proof.** All incidence columns belong to `H`, so on that space `L'_H=L_H+U W Uᵀ`. Since `L_H` is invertible, Sylvester's determinant identity gives

```
det(L'_H)=det(L_H) det(I_r+W Uᵀ L_H^{-1}U).
```

The matrix-tree theorem gives `det(L_H)=N τ(G)`. It gives `det(L'_H)=N τ(G')` even if the updated graph is disconnected, because then both sides are zero. Divide by the nonzero `N τ(G)`. No probabilistic independence or approximation is assumed. ∎

**Theorem RSB.02 (full solution reconstruction across a small boundary).** Let `L:V→V` be invertible over any field (or an invertible linear map over any commutative ring), `G=L^{-1}`, `B:W→V`, `C:V→W`. There is an explicit linear bijection

```
ker(L−B C)  ↔  ker(I_W−C G B),
    x       ↦   Cx,
    z       ↦   G B z.                              (RSB.4)
```

In particular the two kernels have equal dimension over a field. **Proof.** If `(L−BC)x=0`, then `x=GBCx` and `Cx=CGB(Cx)`. Conversely, if `z=CGBz`, then `(L−BC)GBz=B(z−CGBz)=0`. The two maps are mutual inverses on the kernels. The map from `z` is injective on its kernel because `GBz=0` implies `z=CGBz=0`. ∎

The Lean companion `research/graded_wave/ReflectionSchur.lean` formalizes the more general *set-theoretic fixed-point equivalence* under an arbitrary bijection `L`, without assuming linearity. The determinant and graph specializations are distinct mathematical obligations and are not falsely attributed to that declaration.

## 2. Expand the carrier to separate complementary zeros

Now restrict to an interface `F⊆E` consisting only of **existing graph edges**. Let `J_F:ℝ^r→ℝ^M` insert its coordinates into the full edge space. Define

```
P = Bᵀ L⁺ B ∈ℝ^(M×M),      K_F = J_Fᵀ P J_F.     (RSB.5)
```

**Theorem RSB.03 (Hodge projector).** `P²=P=Pᵀ`. Its range is the gradient/cut space `im Bᵀ`, and its kernel is the circulation/cycle space `ker B`; `I−P` projects orthogonally onto the cycle space.

**Proof.** By the Moore–Penrose identities, `L⁺ L L⁺=L⁺`. Hence `P²=Bᵀ L⁺ (B Bᵀ) L⁺ B=P`. Symmetry is clear. The range of `P` is contained in `im Bᵀ`; conversely, for a gradient `Bᵀx`, one has `PBᵀx=BᵀL⁺Lx=Bᵀx`, since `L⁺L` projects onto `H` and `Bᵀ1=0`. Orthogonality gives `ker P=(im Bᵀ)^⊥=ker B`. ∎

For `z∈ℝ^r`, since `J_F` is an isometry,

```
zᵀ K_F z = ||P J_F z||²,
zᵀ(I_r−K_F)z = ||(I−P)J_F z||².   (RSB.6)
```

Both matrices are positive semidefinite and satisfy `0 ≤ K_F ≤ I_r`. This fact holds for an actual subset of original edges; it is **not** asserted for newly added chords (their effective resistances can exceed one).

**Theorem RSB.04 (two complementary zero certificates).** For a selected original edge set `F`,

```
ker K_F ≅ {cycle flows supported on F},
ker(I_r−K_F) ≅ {gradients supported on F}.

nullity K_F = |F|−N+c(V,F),
nullity(I_r−K_F) = c(G−F)−1,                       (RSB.7)
```

where `c(V,F)` is the component count of the spanning subgraph with *only* edges `F`, including all isolated vertices; `c(G−F)` is the component count after deletion.

**Proof.** The first identity in (RSB.6) vanishes exactly when `P J_Fz=0`, which is equivalent to `BJ_Fz=0`, i.e., to a circulation supported on `F`. The second vanishes exactly when `J_F z∈im Bᵀ`, i.e., when some vertex potential is constant along all edges not in `F`. Such a potential is constant on each connected component of `G−F`, and quotienting by global constant potentials removes one dimension. The first nullity follows from the incidence-rank identity `rank B_F=N−c(V,F)`. ∎

**Corollaries, exact and complementary.**

```
det K_F = 0    ⇔ F contains a cycle,
det(I−K_F) = 0 ⇔ G−F is disconnected.          (RSB.8)
```

These zeros mean different things: the first forbids a spanning tree containing *all* of `F`, and the second forbids a spanning tree containing *none* of `F`.

The four logically possible combinations should not be conflated: a selected edge set can contain a cycle, form a disconnecting cut, have both properties, or have neither. Zero is informative only relative to which operator/test produced it.

### A fully exact four-edge contrast

Number the vertices of the `4×4` grid by `4x+y`. Its tree count is `100352 = 2¹¹·7²`.

* Cycle: `F_c={(5,6),(6,10),(9,10),(5,9)}`. The transfer matrix `K_c` has eigenvalues `0,3/4,5/7,5/7`. Hence `det K_c=0`, while `det(I−K_c)=1/49` and there remain `100352/49=2048` spanning trees.
* Vertex cut: `F_s={(1,5),(4,5),(5,6),(5,9)}`. These edges surround vertex 5. `K_s` is nonsingular but has eigenvalue 1. Hence `det(I−K_s)=0` and there are no spanning trees after removing these edges.

The equal count of four edges does not imply an equal structure. One four-edge relation is a closed circulation; the other is a cut separating a vertex from the rest. The zeros discriminate those exact geometries without listing possible trees.

## 3. Probability, signed overlap, and forced subtraction

**Theorem RSB.05 (complete finite-subset inclusion/exclusion).** Let `T` be a uniform random spanning tree of the original graph. For an original-edge set `F`,

```
Pr(F⊆T) = det K_F,
Pr(F∩T=∅) = det(I−K_F).                         (RSB.9)
```

The second formula is RSB.03 and a uniform count. To prove the first, introduce formal edge multipliers `w_e` and apply RSB.01. The coefficient of `∏_{e∈F} w_e` is the number of spanning trees containing `F`, divided by `τ(G)`. The same coefficient of `det(I+diag(w)K)` is `det K_F`. ∎

For two **different** edge directions `u,v`, including possible *new* shortcuts, put `k_uv=b_uᵀL⁺b_v`. The two-weight update is

```
τ(w_u,w_v)/τ(G)
 = (1+w_u k_uu)(1+w_v k_vv)−w_u w_v k_uv².  (RSB.10)
```

This is the exact interference correction. Its sign and magnitude follow from geometry, not from an assumption of independence. If `k_uv=0`, the two modifications factor exactly. When `w_u,w_v>0`, the correction is nonpositive; when one weight increases and the other decreases, the correction changes sign. For original edges, inclusion covariances are `−k_uv²`, expressing the known negative dependence of uniform-spanning-tree edges.

**A numerical test on the same 4×4 graph:**

* Add shortcuts `(0,15)` and `(3,12)`. The transfer matrix is `diag(13/7,13/7)`; the directions are orthogonal. Their combined number of trees is `819200`, exactly the product of the independent growth factors times `100352`.
* Add shortcuts `(0,15)` and `(0,3)`. Here the transfer is
  `[[13/7,13/14],[13/14,181/112]]`. Independent multiplication would suggest `750080` trees; the exact answer is `663552`, smaller by `100352(13/14)²=86528`.
* Remove the two original edges `(0,1)` and `(0,4)`. Each removal alone leaves `30016` trees, but both together isolate the corner and leave **zero** trees. The exact transfer matrix is `[[157/224,67/224],[67/224,157/224]]`; `det(I−K)=0`. This is an explicit two-condition interaction that no independent per-edge success test preserves.

**Theorem RSB.06 (rank controls highest possible interaction).** For `r` modifications, the complete response polynomial is

```
τ(w)/τ(G) = ∑_{S⊆[r]} det(K_S) ∏_{i∈S}w_i.     (RSB.11)
```

If `rank K=s`, every coefficient of degree `>s` is zero. The polynomial may contain exponentially many monomials in `r`, but no order above `s` can influence the result. **Proof.** Expand the determinant of `I+diag(w)K` by choices of identity versus matrix entries. The coefficient on `S` is `det K_S`. All minors larger than the rank vanish. ∎

For the four edges of a square, `rank K=3`, so the full fourth-order interaction vanishes. For the four edges of an interior star, `rank K=4`, but deletion reaches a *different* zero: an eigenvalue one. The integers three and four here describe different dimensions of a *relation*, not numerological coincidences.

### Presence and absence are exact inverse descriptions

For any candidate set F of original edges and each subset S⊆F, let
U(S)=Pr(S⊆T)=det(K_S) and D(S)=Pr(S∩T=∅)=det(I−K_S) for a uniform
spanning tree T. Then the complete Boolean truth tables obey

```
D(S) = ∑_{H⊆S} (-1)^|H| U(H),
U(S) = ∑_{H⊆S} (-1)^|H| D(H).             (RSB.11b)
```

**Proof.** Expand det(I−K_S) by principal minors for the first
identity. It is the Boolean zeta transform of
a(H)=(-1)^|H|U(H); the inverse is Möbius inversion.
The existing checked `ContextualDegree.mobius_zeta` proves the abstract
inversion. The experimental `ReflectionSchur.deletion_to_inclusion`
specializes it under the explicitly supplied graph-response premise.
The second formula follows by multiplying the degree-S inverse by
(-1)^|S|. No independent-edge assumption is involved.

The zero pattern is informative: rank(K)=s forces U(S)=0 for every
|S|>s, so *all* absence probabilities can be reconstructed from
degree-at-most-s inclusion interactions. In the 4-cycle example
rank(K)=3 and the fourth-order mixed weight derivative is zero;
the four-edge star has full rank but a zero full-deletion response.
These zeros express different principles.

Reversing orientations of selected edges conjugates K to J K J,
where J is diagonal with entries ±1. Every diagonal weight matrix
W commutes with J, so
det(I+W J K J)=det(J(I+W K)J)=det(I+W K).
Thus the determinant-only receiver is blind to orientation gauge:
literal response matrices need not be equal to be identical under
every permitted edge-weight experiment.

The reference tests verify both Boolean transforms on all 16 subsets
of each four-edge example and the top mixed finite difference. This
links the graph application to the repository's contextual-degree
calculus rather than adding a disconnected notation.

## 4. Enlarging a grid to a periodic wave geometry

Let `P_a` be a length-`a` path and `C_{2a}` the periodic second-difference operator on `2a` positions. Reflect a function across the half-integer endpoints using

```
(E_a f)(x)=f(x)              for 0≤x<a,
(E_a f)(x)=f(2a−1−x)        for a≤x<2a.
```

**Theorem RSB.07 (reflection-consequence equivalence).** `L_{C_{2a}}E_a=E_a L_{P_a}`. The image of `E_a` consists exactly of functions even under reflection `x↦2a−1−x`. Thus the path Laplacian is exactly the restriction of the larger translation-invariant periodic Laplacian to the reflection-even functions. For the `a×b` grid, `E_a⊗E_b` embeds the entire `ab`-vertex problem into the reflection-even sector of a `2a×2b` torus.

**Proof.** At an interior path vertex, both Laplacians are `2f_x−f_{x−1}−f_{x+1}`. At `x=0`, periodic extension gives `f_{−1}=f_0`, so the result is `f_0−f_1`, the path boundary Laplacian. The same holds at `x=a−1`. Reflection-evenness is exactly the condition defining the image of `E_a`; restrictions to `0,…,a−1` provide its inverse. Tensoring the operator identity gives the grid statement. ∎

The larger periodic object is easier to understand because its characters diagonalize the operator. The **enlargement has not changed the observable physics**: the original boundary condition is preserved exactly by the even-subspace constraint. It replaces a less symmetric boundary problem with a symmetry sector of a more symmetric problem.

Over `ℝ`, an orthogonal basis is

```
u_j(x)=√((2−δ_{j0})/a) cos(πj(x+1/2)/a),
λ_j^(a)=2−2cos(πj/a),  j=0,…,a−1.
```

The grid's eigenmodes are `u_j(x)v_k(y)` with eigenvalues `λ_j^(a)+λ_k^(b)`. Therefore for any interface directions `b_e` and `b_f`,

```
K_ef = Σ_{(j,k)≠(0,0)}
    ⟨b_e,u_j⊗v_k⟩⟨u_j⊗v_k,b_f⟩/(λ_j+λ_k),  (RSB.12)
```

and the unmodified count is

```
τ(P_a□P_b)=(1/(ab)) ∏_{(j,k)≠(0,0)}(λ_j+λ_k). (RSB.13)
```

Equations (RSB.12–13) are classical spectral expressions, and they are **exact algebraic identities**. Floating-point evaluations are not sufficient certificates for large integer answers; the implementation below uses finite fields and integer CRT instead.

## 5. Exact finite-field Fourier plus integer reconstruction

Let `q=lcm(4a,4b)` and choose a prime `p≡1 (mod q)` with `p>ab`, so the necessary roots of unity exist in `F_p`. Let `ζ_a,ζ_b` be primitive `4a`-th and `4b`-th roots. Define unnormalized reflected characters:

```
ψ_j^(a)(x)=ζ_a^{j(2x+1)}+ζ_a^{-j(2x+1)},
Λ_j^(a)=2−ζ_a^{2j}−ζ_a^{-2j},
ν_j^(a)=4a  (j=0),   2a  (j>0).                  (RSB.14)
```

The `ψ` are pairwise orthogonal; `Σ_x ψ_i(x)ψ_j(x)=δ_ij ν_i`. They solve the path Laplacian eigenvalue equation **including the reflected endpoints**, without dividing by two or taking numerical cosine approximations. Require every nonconstant `Λ_j^(a)+Λ_k^(b)` nonzero in `F_p`; an unsuitable prime is discarded. Since the product of those eigenvalues equals `ab τ(P_a□P_b)` as an integer algebraic identity, any prime that avoids this nonzero integer is suitable once the required roots exist.

For a pair `e=(u,v)` set

```
D_e(j,k)=ψ_j(u_x)ψ_k(u_y)−ψ_j(v_x)ψ_k(v_y).
```

Then the exact finite-field response is

```
K_ef ≡ Σ_(j,k)≠(0,0)
 D_e(j,k)D_f(j,k) /
 [(Λ_j+Λ_k)ν_j^(a)ν_k^(b)]     (mod p).       (RSB.15)
```

Compute the base tree count via (RSB.13), and compute each updated count via `det(I+W K)` in `F_p`.

**Theorem RSB.08 (integer reconstruction certificate).** For a final graph with nonnegative integer edge weights, its reduced Laplacian is positive semidefinite. If `d_v` denotes its weighted vertex degree, Hadamard's inequality yields

```
0 ≤ τ(G') ≤ ∏_{v≠root} d_v.                  (RSB.16)
```

The unmodified grid also obeys `τ(G) ≤ 4^(ab−1)`. Thus if the product `M` of pairwise distinct admissible primes exceeds

```
H = max(4^(ab−1), ∏_{v≠root} d_v),
```

and both tree counts have been computed correctly modulo all those primes, **their unique residues in `[0,M)` are exactly the original nonnegative integers**. This is a complete CRT certificate: no rational approximation, no rounding, and no unjustified inference from a finite collection of prime checks. ∎

The Python reference uses deterministic Miller–Rabin for primes below `2^64`; the demonstrated sizes stay far below that limit. Acquisition and bit-complexity costs are separate from the count of ring operations. At fixed number `r` of modified edges, a prime evaluation uses `O(ab·r²+a²+b²)` field arithmetic operations for the spectral interface, plus `O(r³)` for its determinant and the cost of finding primitive roots. The code is a reference implementation, not an established optimal bit-complexity algorithm for arbitrary graphs.

## 6. Results of independent exact verification

Run from the repository root:

```
python -X utf8 tests/verify_reflection_interface.py
```

The reference verifies:

* 34 exact base/deletion grid cases against independent fraction-free integer Laplacian cofactors;
* 60 randomly chosen signed-weight modifications, including chord additions and lawful deletions, against integer Laplacian cofactors;
* 15 independent brute enumerations of spanning-tree edge subsets on small grids;
* exact reflection identities and character orthogonality over finite fields for five dimensions;
* exact finite-field transfer entries against separately computed rational Green functions;
* exact Hodge cut/cycle rank and singularity certificates for the four-edge examples;
* large `20×20` and `30×30` modified grids, reconstructing **188-digit** and **434-digit** exact spanning-tree counts using **28** and **62** modular primes, respectively, with explicit uniqueness bounds and the applied modifications recorded in JSON.

The large cases do not enumerate trees. Their exactness follows from the formula proofs, modular computations, and CRT bound, while the independent small-size oracles test implementation mistakes. The `evidence/reflection_interface.json` retains the full large integers, primes, and small certified counterexamples.


## 6A. Terminal incidence bounds the possible interaction degree

**Theorem RSB.09 (exact source-level degree and acquisition).** Suppose r optional
weighted changes have both endpoints in a set of t terminal vertices of a
connected graph. Let F(w) be the tree-count ratio relative to the unedited
graph. Every edit incidence vector belongs to the (t−1)-dimensional
zero-sum subspace supported on the terminals. Thus the transfer Gram K
has rank at most t−1, and

\[
F(w)=\sum_{\substack{S\subseteq[r]\\|S|\le t-1}}
       c_S\prod_{i\in S}w_i,\qquad c_S=\det(K_S).
\tag{RSB.17}
\]

No higher-order interaction contributes. The coefficients follow from
at most \(\sum_{j=0}^{\min(r,t-1)}\binom rj\) Boolean interventions:

\[
c_S=\sum_{T\subseteq S}(-1)^{|S|-|T|}F(\mathbf1_T).
\tag{RSB.18}
\]

**Proof.** The incidence span is a subspace of zero-sum terminal vectors
of dimension t−1. Since \(K=U^\mathsf TL^+U\), its rank is at most t−1.
The principal-minor expansion of \(\det(I+W K)\) expresses \(c_S\)
as \(\det K_S\), and every larger minor vanishes. Evaluating at
indicator weights is the Boolean zeta transform of the coefficients.
The existing repository theorem ContextualDegree.mobius_zeta
inverts it. Sharpness follows by choosing t−1 edges forming a tree
on the t terminals; the corresponding incidence vectors are
independent and their Gram is positive definite. ∎

For six possible shortcuts among the four corners of the 4×4 grid,
the source endpoints alone prove degree at most three. Exactly
42 low-order Boolean evaluations suffice to reconstruct all 64
Boolean choices and arbitrary weighted choices. This degree
certificate does not establish that obtaining the 42 query answers
is cheap on an arbitrary graph.

## 6B. Full terminal reconstruction from pairwise effective resistances

**Theorem RSB.10 (complete edit-response signature, and its converse).**
Let G be a connected, finite, positively weighted undirected
multigraph, with nonzero spanning-tree weight \(\tau_0\).
Fix t distinct terminals \(v_0,\ldots,v_{t-1}\).
The legal future operations are finite sequences of integer or
rational conductance updates joining pairs of named terminals.
Set

\[
R_{uv}=(e_u-e_v)^\mathsf TL^+(e_u-e_v),\qquad
M_{ij}=\frac{R_{v_0v_i}+R_{v_0v_j}-R_{v_iv_j}}2
\quad(1\le i,j<t).
\tag{RSB.20}
\]

For any future edit sequence, represent the signed terminal differences
in the anchored basis \(q_i=e_{v_i}-e_{v_0}\).
Put their column coordinates into C and their conductance increments
in diagonal W. Then

\[
\boxed{\tau(G+\text{edits})
=\tau_0\det(I_{t-1}+MCWC^\mathsf T).}
\tag{RSB.21}
\]

Thus the entire edit-response function is determined by one baseline
count and \(\binom t2\) pairwise effective resistances.
Each resistance is obtained from one unit-edge experiment:

\[
R_{uv}=\frac{\tau(G+\text{unit edge }uv)}{\tau_0}-1.
\tag{RSB.22}
\]

**Exact converse.** Two possibly non-isomorphic and differently sized
source graphs with the same named terminals have equal tree-count
responses for every legal future terminal edit **if and only if**
their baseline tree counts and all terminal resistances coincide.

**Proof.** Restrict the Laplacian to the vertex zero-sum subspace H,
where \(L_H\) is invertible. For anchored incidence Q,
\(M=Q^\mathsf T L_H^{-1}Q\).
Polarization of that symmetric bilinear form gives RSB.20.
An edit adds \(QCWC^\mathsf TQ^\mathsf T\) to L.
The matrix-tree theorem and Sylvester's determinant identity yield

\[
\frac{\tau(G+\text{edits})}{\tau_0}
 =\det(I_H+L_H^{-1}QCWC^\mathsf TQ^\mathsf T)
 =\det(I_{t-1}+MCWC^\mathsf T).
\]

The single-edge case is RSB.22. The empty and all singleton
continuations recover \(\tau_0,R_{uv}\) from the response function;
their equality conversely preserves every future via RSB.21. ∎

The phrase **seven measurements** in the four-terminal example refers
to this explicit acquisition protocol, not to a universal bit- or
oracle-query lower bound.

**Executed four-terminal test.** Six terminal pairs among
the four 4×4-grid corner vertices correspond to six optional edges.
From the baseline 100352 and six independent single-edge additions,
the implementation reconstructs a 3×3 Gram and the complete 6×6
interaction matrix, including its signed cross terms. The same
signature exactly predicts all 64 subsets and 25 separately tested
nonnegative weighted settings. This improves RSB.09's 42 Boolean
queries to **7 acquisition observations** by using the stronger
quadratic geometry.

**Physical enlargement is sometimes observationally invisible.**
Attach a new unit-weight pendant tree at a nonterminal vertex.
Every spanning tree must contain all the pendant edges; the total
tree count is unchanged. No terminal injection sends current through
a pendant subtree, so terminal effective resistances are unchanged.
The enlarged graph and the original are thus indistinguishable under
the entire specified tree-count edit grammar, even though their
physical vertex counts differ.

## 6C. Exact composition across a disconnected state

**Theorem RSB.11 (singular-safe terminal deformation).**
Fix the original connected graph and its signature \((\tau_0,M)\).
A finite edit history is represented by the accumulated terminal
change matrix

\[
D=\sum_e w_ec_ec_e^\mathsf T
\in\operatorname{Sym}_{t-1}(\mathbb Z).
\tag{RSB.23}
\]

Each lawful edit acts by \(D\mapsto D+wcc^\mathsf T\).
The exact tree-count output at every prefix is
\(\tau_0\det(I+MD)\), by RSB.21.
This representation remains defined even when a prefix graph becomes
disconnected and the current graph's Green inverse is undefined.

For connected intermediate graphs, a moving Gram chart can use the
Sherman–Morrison update

\[
\tau'=\tau(1+w c^\mathsf TMc),\qquad
M'=M-\frac{wMc\,c^\mathsf TM}{1+w c^\mathsf TMc}.
\tag{RSB.24}
\]

At a zero denominator the moving chart fails, but the fixed-reference
D-chart still represents the same lawful consequence.

**Exact counterexample to permanent-zero reasoning.** On the 4×4 grid,
delete the four edges incident to interior vertex 5 and then restore
edge (5,9). The five prefix counts are exactly

\[
43456,\quad16080,\quad5100,\quad0,\quad5100.
\]

A temporary zero is not a proof that later editing cannot reconnect
the graph. The fixed-reference 4×4 response calculates through it
without taking an inverse of a disconnected Laplacian.

**Arithmetic precision boundary.** Polarization determines twice
a cross coupling. If an even integer numerator is known modulo
\(2^{b+1}\), its half is determined modulo \(2^b\);
its value modulo \(2^b\) alone need not suffice.
The exact rational chart avoids that loss; the finite-field Fourier
implementation uses odd primes. This is the same distinction between
algebraic equality and insufficient modular precision found in the
repository's PrecisionCompletion and graded-wave records.

The underlying effective-resistance, Kron-reduction, polarization
and matrix-tree determinant identities are classical. Their
specific use here is a **source-derived, bidirectionally characterized,
singular-safe continuation grammar**, not an assertion of foundational
novelty. Relevant independent sources include Devriendt, 2022,
https://doi.org/10.1016/j.laa.2022.01.002, and Klee–Stamps, 2020,
https://doi.org/10.1080/00029890.2020.1708171.

## 7. Relation to the existing checked corpus and the next obligations

| Corpus component | Actual mathematical bridge | What this continuation does *not* prove |
|---|---|---|
| `GS.MatrixTree` plus historical `AU` corrections | Determinant expansion identifies tree-contributing subgraphs, with cycle terms canceled | Not a novel proof of Kirchhoff or validation of historical unreviewed GS claims |
| `FI.01`, `FI.05`, `OC.03` | Compress the full ambient operator into a small response visible at the receiver; preserve correlated cross-edge responses | Not a general polynomial compiler for arbitrary low-rank module sources |
| `CO.01–04`, `RR.01` | The interface response is sufficient for the **specified** edge-update and tree-count grammar | Not equality of full graph states, nor a universal smallest encoding for all graph queries |
| `CB.01–03` | Eliminate internal vertices while preserving boundary consequences; retain support and sign/positivity hypotheses | Not exact recovery of every interior graph labeling from `K_F` |
| `IG.01–04`, `TensorMoments` | The tree-counting sum is positive on lawful unweighted graphs, while the determinant expansion exhibits cancellation and compact algebraic certificates | Not a general signed arithmetic-circuit identity-testing algorithm |
| `ReflectionSchur.lean` in this branch | Formal fixed-point reconstruction between large and small carriers, for arbitrary bijective `L` | Does not yet kernel-check the Laplacian pseudoinverse, matrix-tree, projector, Fourier, or CRT theorems |

**Decisive next Lean target:** construct the finite graph incidence map and the projector `P=BᵀL⁺B` over a finite-dimensional real inner product space; prove `ker K_F=ker B_F` and `ker(I−K_F)` corresponds to gradients constant on the remaining connected components. Then add the matrix determinant identity with the explicit `H` restriction, and a finite-field Fourier certificate. These constitute actual missing proofs, not reasons to claim the current verified numerical outputs are Lean theorems.

**External precedence:** Kirchhoff and effective resistance are standard spectral graph theory; Burton–Pemantle transfer-current identifies the determinantal UST kernel; path Laplacians have the DCT-II spectrum; the reflection-even cycle lift is a standard mirror boundary construction; the exact modular CRT evaluation is an implementation of these classical identities. Independent citations and recent research must distinguish the date of the specific source publication from its first historical attribution.

## 8. Boundary against overgeneralization

This construction is not a universally smaller representation. If the receiver requests every edge potential, the small `r×r` response may be insufficient. If the defect set has size `r≈|V|`, interface savings diminish. A matrix determinant may be hard to evaluate without the grid symmetry. A graph with negative final edge weights lacks the tree probability and positivity interpretation, though its signed determinant identity still makes algebraic sense. If the finite-field modal denominator vanishes, one must choose another prime or use a non-spectral exact method. A zero determinant modulo one prime alone is **not** a proof of disconnection: the integer count could be divisible by that prime. Only the exact real/rational theorem or a fully reconstructed integer zero warrants that conclusion.

The generalizable reasoning pattern is: **enlarge geometrically to make an operation homogeneous, diagonalize or identify its exact invariant sector, restrict to the consequential boundary, and certify reconstruction there.** The amount of information retained is determined by the specified future receiver, not by how many coordinates were introduced in the temporary description.


---

## RSB.20–28 — A universal two-terminal response across graph theory, probability, and waves

**Research scope (4 December 2026).** This section extends the reflection–Schur interface, not the immutable historical proof ledger. The Fortuin–Kasteleyn/random-cluster and series–parallel identities below are established mathematics (Sokal 2005; Bencs, Huijben & Regts 2024). The new research task is to make their *source-bound composition* a checked translation between the prior graph/wave/observation machinery, with explicit scope of each receiver. The independent graph-subset and spin oracles are in [verify_two_terminal.py](../tests/verify_two_terminal.py); the constructive solver is in [two_terminal.py](../src/two_terminal.py). The algebraic interface theorems are in [TwoTerminal.lean](../research/graded_wave/TwoTerminal.lean). No graph-source theorem is claimed to be Lean-complete merely because the algebraic identities check.

### RSB.20 — Typed source and two consequential boundary relations

Let \(G=(V,E,s,t)\) be a finite undirected multigraph with **two distinct named terminals**, with every edge a separately labeled element. For \(A\subseteq E\), let \(\kappa(A)\) count all components of the spanning subgraph \((V,A)\), including isolated vertices. Let \(b(A)=1\) if \(s,t\) belong to the same component and \(b(A)=2\) otherwise. Then \(\kappa(A)\ge b(A)\), and both exponents below are nonnegative. In the polynomial semiring \(\mathbb N[q,\{v_e\}_{e\in E}]\) define

\[
C_G=\sum_{A:\ s\leftrightarrow_A t}q^{\kappa(A)-1}\prod_{e\in A}v_e,\qquad
D_G=\sum_{A:\ s\not\leftrightarrow_A t}q^{\kappa(A)-2}\prod_{e\in A}v_e.
\tag{RSB.20}
\]

The full multivariate Tutte/random-cluster partition function is
\(Z_G=qC_G+q^2D_G\). The single-edge source with activity \(v\) has \((C,D)=(v,1)\).

Two source blocks may be glued **in series** by identifying exactly the sink of the first and the source of the second, or **in parallel** by identifying their two respective terminal pairs. Other vertices and labeled edges must remain disjoint. No additional crossing constraint is allowed unless it is represented on the public boundary.

**Theorem RSB.20 (exact source composition).** Under these hypotheses:

\[
\begin{aligned}
(C,D)_{\rm series}
 &= (C_1C_2,\ C_1D_2+D_1C_2+qD_1D_2),\\
(C,D)_{\rm parallel}
 &= (C_1C_2+C_1D_2+D_1C_2,\ D_1D_2).
\end{aligned}\tag{RSB.21}
\]

**Proof.** Each edge subset of the composite is uniquely a pair of subsets in the source edge sets. In parallel, the terminals are disconnected exactly in the \(DD\) case; all other pairs connect them. The number of internal (non-boundary) components is additive. In series, the ends are connected only in the \(CC\) case. For \(CD,DC\), the ends are disconnected with no new internal component. For \(DD\), the common middle-terminal component becomes an **additional internal component**, so the result acquires one extra factor \(q\). Multiplication of source monomials preserves the individual edge tags. This is a coefficientwise combinatorial bijection and therefore survives specialization to every commutative semiring. \(\square\)

The pair is a boundary *type*, not a promise of constant bit cost. Each entry is a polynomial that can contain many monomials. A small geometric intersection can communicate an enormous consequence without implying that its full information has a constant-size numerical encoding.

### RSB.21 — Each gluing operation becomes trivial in different coordinates

Define two maps:

\[
\Phi_s(C,D)=(C,\ C+qD),\qquad
\Phi_p(C,D)=(D,\ C+D).
\tag{RSB.22}
\]

Expanding (RSB.21) proves

\[
\Phi_s(G_1\ {\rm series}\ G_2)
 = \Phi_s(G_1)\odot\Phi_s(G_2),\qquad
\Phi_p(G_1\ {\rm parallel}\ G_2)
 = \Phi_p(G_1)\odot\Phi_p(G_2),
\]

where \(\odot\) denotes componentwise multiplication. This is the mathematical angle: **one operation is best represented by one chart, the perpendicular operation by another**. The original pair can switch between them without losing its integral provenance. But neither chart is automatically invertible: at \(q=0\), the two entries of \(\Phi_s\) collapse onto \(C\), erasing \(D\). A lost degree is consequential unless the receiver is proved unable to distinguish it. Over formal polynomials, retaining the first \(q\)-jet gives \(D(0)=\partial_q(C+qD)|_0-\partial_qC|_0\); one must retain *both* derivative terms.

At \(q=2\), define the fixed terminal spin responses \(U=C+D\) (same spin) and \(V=D\) (opposite spins). Parallel composition is pointwise multiplication:
\((U,V)_p=(U_1U_2,V_1V_2)\).
Series composition is binary group convolution:

\[
(U,V)_s=(U_1U_2+V_1V_2,\ U_1V_2+V_1U_2).
\tag{RSB.23}
\]

The unnormalized two-point Walsh chart \((U+V,U-V)=(C+2D,C)\) makes **series** componentwise. Its inverse requires division by two and is not lawful over every modular ring; forward identities require no division. This joins the two-terminal graph interface to the repository's exact modular wave/interference proofs.

### RSB.22 — Five source-justified translations

**Weighted spanning trees and two-forests.** Put \(v_e=z w_e\), evaluate at \(q=0\), and extract \(z^{|V|-1}\) from \(C\) and \(z^{|V|-2}\) from \(D\). The two coefficients are respectively the weighted spanning-tree sum \(\tau_G\) and the weighted two-component forest sum \(F_G\) separating the terminals. The reason is explicit: at \(q^0\) the first has precisely one component and the second precisely two; their lowest possible edge degrees force acyclic forests. This does not hold for arbitrary higher coefficients, where cycles may be present.

The induced gluing algebra is

\[
(\tau,F)_s=(\tau_1\tau_2,\tau_1F_2+F_1\tau_2),\qquad
(\tau,F)_p=(\tau_1F_2+F_1\tau_2,F_1F_2).
\tag{RSB.24}
\]

The involution \(J(\tau,F)=(F,\tau)\) interchanges these two operations exactly. If the graph is connected and its conductances are positive, \(R_{\rm eff}(s,t)=F_G/\tau_G\) by the matrix-tree theorem and its single-edge update. Thus the same algebra proves familiar resistance rules: resistances add in series, conductances add in parallel.

**Bond percolation.** At \(q=1\) and \(v_e=p_e/(1-p_e)\) for \(0\le p_e<1\),

\[
\Pr(s\leftrightarrow t)=\frac{C_G(1,\mathbf v)}{C_G(1,\mathbf v)+D_G(1,\mathbf v)}.
\tag{RSB.25}
\]

**Zero-field two-state Ising model.** At \(q=2\), with edge factor \(1+v_e\mathbf1_{\sigma_u=\sigma_v}\), summing the interior spins yields the fixed-terminal weights \(U=C+D\) and \(V=D\), hence

\[
\langle\sigma_s\sigma_t\rangle
 = \frac{U-V}{U+V}
 = \frac{C_G(2,\mathbf v)}{C_G(2,\mathbf v)+2D_G(2,\mathbf v)}.
\tag{RSB.26}
\]

The positive-real denominator is required for this probability statement. Reducing two partition sums modulo a prime does not produce a real probability.

**Shortest paths with multiplicity.** Set \(q=1\) and \(v_e=z^{\ell_e}\) with all integer lengths \(\ell_e>0\). The smallest nonzero \(z\)-degree in \(C\) is exactly the shortest \(s,t\) path length, because every connected edge subset contains a path. Its coefficient counts shortest paths: every additional edge strictly raises the total grade. If zero-length edges are allowed, that last multiplicity statement can fail.

**Sensitivity and probability by enlargement.** Evaluate the tree/forest operations in the nilpotent coefficient algebra \(\mathbb Z[\epsilon]/(\epsilon^2)\), replacing a chosen edge weight by \(1+\epsilon\). The constant coefficient of \(\tau\) counts all spanning trees; its \(\epsilon\) coefficient counts trees containing the chosen edge. After dividing by positive \(\tau\), their ratio is the uniform spanning-tree inclusion probability. Adding one formal degree to the coefficient ring eliminates the need to enumerate the contributing configurations. This is classical dual-number differentiation, used here as an exact source-preserving translation.

These translations are **not reversible in general**. For example, attaching a unit pendant edge to an interior vertex of \(K_4\) leaves \((\tau,F)=(16,8)\) unchanged, but multiplies the \(q=2,v=1\) response \((C,D)=(60,24)\) by three, yielding \((180,72)\). Tree-context equivalence does not justify an Ising-context substitution.

### RSB.23 — The exact converse: acquiring the necessary boundary distinction

Attach one extra parallel edge with formal activity \(\lambda\) to the unknown block. The receiver's *connected* response is

\[
r(\lambda)=C+\lambda(C+D).
\tag{RSB.27}
\]

Over any commutative **ring**, the two lawful tests \(\lambda=1,2\) reconstruct the entire pair:

\[
C=2r(1)-r(2),\qquad D=2r(2)-3r(1).
\tag{RSB.28}
\]

Therefore two blocks are indistinguishable under all such connected boundary contexts **if and only if** their full \((C,D)\) pairs agree. The forward direction is the composition theorem; the reverse direction is this two-query reconstruction. The use of subtraction is explicit; cancellation cannot be assumed in an arbitrary semiring.

For the spanning-tree receiver, a parallel unit path of length \(L\) has \((\tau,F)=(1,L)\), and gives \(t(L)=L\tau+F\). Testing \(L=1,2\) reconstructs

\[
\tau=t(2)-t(1),\qquad F=2t(1)-t(2).
\tag{RSB.29}
\]

This is a complete finite discriminator grammar for the specified two-terminal contexts, independent of how complex the interior is.

### RSB.24 — An impossible goal and a constructive solution

For \(K_4\) with two marked vertices, direct edge-subset enumeration gives \(\tau=16,F=8\), hence \(R_{\rm eff}=1/2\).

For **any** internally disjoint two-terminal network \(H\), glued in parallel,

\[
\tau(K_4\parallel H)=16F_H+8\tau_H=8(2F_H+\tau_H).
\tag{RSB.30}
\]

Consequently a goal of 121 spanning trees is **impossible under these lawful attachments**; no enumeration of \(H\) is required. The obstruction is necessary, not a characterization of every attainable multiple of eight.

A unit path of length seven has \((\tau,F)=(1,7)\), so
\(\tau(K_4\parallel P_7)=16\cdot7+8=120\). The independent ten-vertex graph-subset oracle returns 120. Thus the same two-number relation supplies an impossibility certificate on one target and a constructive witness on its neighbor.

### RSB.25 — A trillion-edge source described by twenty recursive operations

Let \(G_0\) be one unit edge and
\(G_{d+1}={\rm parallel}({\rm series}(G_d,G_d),{\rm series}(G_d,G_d))\).
The expanded graph has \(4^d\) edges and \((2\cdot4^d+4)/3\) vertices, but the repeated source DAG has only \(O(d)\) nodes.

The two-forest and tree counts coincide at every depth and obey

\[
\tau_d=F_d=4^{(4^d-1)/3},\quad
R_{\rm eff}(G_d)=1.
\tag{RSB.31}
\]

Its shortest path has length \(2^d\) and there are \(2^{2^d-1}\) shortest paths.
For independent half-surviving edges and for the \(q=2,v=1\) spin model, respectively,

\[
p_{d+1}=2p_d^2-p_d^4,\quad p_0=1/2;\qquad
r_{d+1}=\frac{2r_d^2}{1+r_d^4},\quad r_0=1/3.
\tag{RSB.32}
\]

At depth one: four spanning trees, resistance one, two shortest paths,
percolation \(7/16\), and Ising correlation \(9/41\). At depth two: 1024 trees,
resistance one, eight shortest paths of length four, percolation
\(22687/65536\), and Ising correlation \(136161/1416161\). These figures were independently tested with explicit graph-subset, spin-assignment, and path-counting oracles.

By induction \(0<r_d\le \tfrac12(2/3)^{2^d}\); the inequality is not an equality. The **exact rational** recurrence first crosses \(10^{-6}\) between depths four and five. It remains strictly positive, demonstrating that a receiver's finite resolution must not be confused with actual zero.

At depth 20, the virtual graph has **1,099,511,627,776 edges**. In 20 modular ring recurrences, its spanning-tree count modulo \(1,000,000,007\) is **717277496**, independently confirmed by the closed formula. The number of shortest paths modulo that prime is **18110523**. A single tagged-edge derivative computed in the dual-number algebra gives **897829525** modulo the same prime. This agrees with the exact inclusion probability
\((2\cdot4^d+1)/(3\cdot4^d)\), derived independently from edge transitivity and the fact that each spanning tree has \(|V|-1\) edges.

These are **ring-operation counts on a succinct input DAG**, not constant-bit-cost claims for printing an enormous integer. The full tree-count output has \(\Theta(4^d)\) bits, and an arbitrary expanded graph may not have a small source grammar.

### RSB.26 — Why a small intersection can carry extensive consequences

With \(t\) named terminals, an edge subset induces a set partition of the terminal set. The number of possible partitions is the Bell number \(B_t\): \(B_2=2\), \(B_3=5\), \(B_4=15\). These count *types of relational connectivity*, not independent physical dimensions or fixed bit lengths. A source may realize fewer partitions; a restricted receiver may merge several. Composition of larger interfaces needs exact partition-join bookkeeping for newly internal components.

The two-terminal interface is a useful, fully explicit case. Its value is that the number of **kinds** of boundary consequences is bounded independently of the interior size. The cost of acquiring, representing, and decoding the coefficients remains a separate theorem.

### RSB.27 — Literature and verification boundary

The graph-subset formulas are classical Fortuin–Kasteleyn/Tutte mathematics: A. D. Sokal, *The multivariate Tutte polynomial (alias Potts model)* (2005), and Bencs–Huijben–Regts, *Approximating the chromatic polynomial is as hard as computing it exactly* (2024), §2.2. They are not claimed as new. The project-specific research contribution is the exact typed combination with contextual observations, modular Fourier charts, the prior Schur interface, source-relative acquisition and breakers.

The source program, independent tests, and evidence are at
[src/two_terminal.py](../src/two_terminal.py),
[tests/verify_two_terminal.py](../tests/verify_two_terminal.py), and
[evidence/two_terminal.json](../evidence/two_terminal.json).
The pinned Lean module checks algebraic associativity, both multiplication charts,
the \(q=2\) binary convolution, two-probe faithful reconstruction, and tree/forest
series–parallel duality. **A full Lean proof of the source graph-subset
correspondence and all probability specializations remains outstanding**.


### RSB.28 — Discovering the grammar from an actual non-series–parallel graph

A certificate derived from a supplied series–parallel expression is not enough: the source may arrive as a graph, with no proposed decomposition. The executable producer [compile_graph_interface](../src/two_terminal.py) implements a sound *local acquisition* procedure:

1. Begin with each actual physical edge represented as its full two-port response \((v_e,1)\).
2. Merge parallel edges by the exact parallel law (RSB.21), retaining the resulting edge response.
3. At a nonterminal vertex of degree exactly two, with distinct remaining neighbors, remove the vertex and merge its two incident edges using the exact series law.
4. Repeat until no such reduction exists. The resulting irreducible skeleton \(K\) has edges labeled by entire two-terminal source blocks, not by numerical "effective conductances" obtained through unsafe division.

If source interiors are edge- and internally vertex-disjoint, with intersections precisely at the skeleton endpoints, the following source-to-interface theorem determines the *complete* response of the remaining core.

**Theorem RSB.28 (residual-core partition).** For every edge \(e\) of the skeleton, let \((C_e,D_e)\) be the two-port response of its source block. For \(S\subseteq E(K)\), let \(\kappa_K(S)\) count connected components of the spanning subgraph of \(K\), and \(b_K(S)\in\{1,2\}\) record whether the distinguished skeleton terminals are connected. The global connected/separated output pair is obtained by summing the terms

\[
q^{\kappa_K(S)-b_K(S)}
\prod_{e\in S}C_e
\prod_{e\notin S}D_e,
\tag{RSB.33}
\]

assigning each term to \(C\) or \(D\) according to the terminal connectivity of \(S\).

**Proof.** An actual edge subset in the expanded network uniquely selects an actual edge subset within each source block. These local choices induce a skeleton state \(S\): an edge belongs to \(S\) exactly when its source block connects its two boundary vertices. The total number of connected components *not meeting the global boundary* equals the sum of the numbers of components internal to individual blocks, plus \(\kappa_K(S)-b_K(S)\). The former contributions are already weighted in \(C_e,D_e\); the latter supplies the displayed power of \(q\). The edge monomials multiply because every physical edge belongs to exactly one block. Summing over the independent local choices proves the equality coefficientwise. The result is valid over any commutative semiring and does not divide by any boundary response. \(\square\)

The producer evaluates (RSB.33) by enumerating **only the residual skeleton's \(2^r\) connectivity patterns**, with \(r\) its residual edge count. For arbitrary graphs \(r\) may remain large; no polynomial-time guarantee is claimed. The current simple reduction search may also spend quadratic work scanning source edges; the bounds should be stated in terms of the **acquired source representation**, not advertised as a universal graph algorithm.

**A non-series–parallel validation.** Glue \(K_4\), which remains irreducible under series/parallel reduction, to the recursively expanded 64-edge depth-three diamond. The resulting source graph has 46 vertices and 70 physical edges. The compiler removes 42 degree-two vertices and combines parallel edges, ending with the **six-edge \(K_4\) skeleton**. It then evaluates only 64 skeleton patterns rather than the \(2^{70}\) original edge subsets.

Its exact spanning-tree count is

\[
\tau(K_4\parallel G_3)
=16F_{G_3}+8\tau_{G_3}
=24\cdot 2^{42}
=\boxed{105553116266496}.
\tag{RSB.34}
\]

The independent verifier [verify_two_terminal_core.py](../tests/verify_two_terminal_core.py) checks the full symbolic \(q,z\) boundary polynomial against the alternative explicit block composition. It also constructs the **entire 45-by-45 integer Laplacian cofactor** of the 46-vertex graph and checks its determinant against (RSB.34) without using the two-terminal transfer rules. Across 80 additional randomly composed source graphs, it compares acquired full polynomials with a separately implemented all-edge-subsets oracle. This establishes the finite test results, not a new kernel-checked general graph theorem.

**What does not transfer?** A receiver asking to inspect an eliminated *interior vertex* is outside this grammar. A source graph containing an external factor coupling interior vertices in two supposedly separate blocks also violates the disjoint-interface hypothesis. In either case the six-edge skeleton response is not a sufficient replacement; the missing factor or added probe is a concrete discriminator.

**Next proof obligation:** formalize the edge-subset-to-skeleton component-count bijection over a typed finite graph (including multiple edges and isolated vertices) and make the producer emit a replayable sequence of series/parallel moves. The algebraic interfaces are already in [TwoTerminal.lean](../research/graded_wave/TwoTerminal.lean); a complete source certificate requires this additional bridge rather than a redefinition of the target.
