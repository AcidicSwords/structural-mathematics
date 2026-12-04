# An exact conditional optimum for the DQI phase

On an explicit affine family of $2^{65}$ valid syndromes, the minimum number of executed Toffoli-like operations is **zero or 62**, determined by one parity of the runtime classical mask. One circuit attains both minima with the organizer's required 840 syndrome qubits. For a uniform mask its exact mean is 31. The lower bound allows unlimited ancillary qubits, arbitrary classical preprocessing of the mask and every HMR outcome. It assumes exact correction on the whole specified family. [Circuit generator](majority_chart.py) · [Native run and comparison](majority_chart.json)

## Which errors the syndrome can distinguish

Use the organizer's $F=\mathrm{GF}(4096)$, with $H_{ij}=x_j^{i+1}$ for $0\le i<70$ and $x_j=\alpha^j$. Any 70 columns are independent by the Vandermonde determinant. Choose 71 distinct positions, ordered $0,\ldots,70$ within this selection. The unique field relation up to scale has coordinates
\[
w_j=\left(x_j\prod_{k\ne j}(x_j-x_k)\right)^{-1}.
\]
All are nonzero. Lagrange interpolation of each monomial of degree at most 69 gives $Hw=0$ by reading its coefficient at degree 70. The competition corrects at most 35 errors. Any two such words with the same syndrome coincide because their difference would be a nonzero kernel word of weight at most 70. [Reed and Solomon](https://doi.org/10.1137/0108018) · [Organizer's DQI specification, §III.B](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation)

Choose $y\in\{0,1\}^{70}$, use the first 70 coefficients $w_j y_j$, and give the last site coefficient zero. Call this word $u(y)$. The syndrome $Hu(y)$ is injective in $y$. When $|y|\le35$, $u(y)$ itself is the physical error. Otherwise $u(y)+w$ has the same syndrome and weight $71-|y|\le35$. Writing $c$ for the arbitrary runtime mask, the required sign exponent is consequently
\[
\langle c,u(y)\rangle+\kappa[|y|\ge36],\qquad
\kappa=\langle c,w\rangle ,
\]
with the organizer's little-endian binary inner product. Fix $y_{65},y_{66},y_{67}=1$ and $y_{68},y_{69}=0$, using zero-based indices. The remaining 65 bits range independently, and the threshold becomes their strict majority. This derives the scalar observation directly from the syndrome and the quotient relation.

The binary affine family has a larger field-valued extension. Its separate native circuit below accepts arbitrary amplitudes at these 71 sites.

## Why 62 charged operations are necessary

Fix a mask and a complete random tape for the DQI instruction set. Classical guards are now fixed. HMR writes an input-independent random bit, adds that bit times the old qubit value to the sign exponent and resets the qubit. R similarly adds a random linear sign and resets. DQI forbids Z_POW. The other diagonal terms have arities zero, one, two or three. Three-qubit CCZ is charged. CCX introduces a product of two current value bits. A controlled swap similarly introduces one product of the control with the XOR of the swapped bits. [Kickmix gate semantics, §II.A](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation/data)

Name each new value product by a Boolean symbol. All value wires are affine in the original inputs and earlier symbols. A free diagonal sign has degree at most two in these symbols and inputs. Replace a product symbol by the product of its two earlier affine forms, working backwards. Boolean monomials are square-free, so each substitution increases the total degree by at most one. If the branch executes $m$ charged operations, a free diagonal sign has input degree at most $m+2$. A CCZ sign starts at degree three but has at most $m-1$ preceding charged value updates. It satisfies the same bound. XOR of these signs and restriction to the affine input family preserve the upper bound.

In the square-free polynomial for $[|y|\ge t]$, every monomial of size $k\ge t$ has coefficient $\sum_{j=t}^k {k\choose j}={k-1\choose t-1}$ modulo two. This is Boolean Möbius inversion followed by Pascal cancellation. For $t=33$ on 65 bits the coefficient at size 64 is odd, and the coefficient at 65 is even. Thus the degree is exactly 64. When $\kappa=1$ the desired phase has degree 64 on the specified family on every tape, forcing **$m\ge62$**. When $\kappa=0$ the phase is affine. The argument concerns exact deterministic sign on each transcript, including correct coherent behavior up to a transcript-dependent constant phase. The statistical leaderboard permits errors and has different quantifiers. [Classical multiplicative complexity of symmetric functions](https://doi.org/10.1007/11821069_16)

## A circuit attaining the bound

Row-reduce the $840\times70$ binary generator of $Hu(y)$ by reversible CNOTs. The first 70 coordinates now hold $y$ and the other 770 are zero on the family. Apply the affine mask phase with conditioned Z gates. Compute $\kappa$ in a classical bit and enable the following block only when it is one.

Compress triples $a,b,c$ into a sum bit $a+b+c$ and a carry $a+(a+b)(a+c)$, with one CCX for the carry. To compare weight $h$ with threshold $t$, it suffices to compare $\lfloor(h+(t\bmod2))/2\rfloor$ with $\lceil t/2\rceil$. The reduced sum consists of the carries and, at odd threshold, the single leftover parity bit when the input count is odd. Starting at $(65,33)$ gives $(33,17),(17,9),(9,5),(5,3),(3,2)$. These rounds need $32+16+8+4+2=62$ carries. The last majority of three is $ab+ac+bc$, directly available as three free CZ phases. Undo linear temporaries, erase each carry with HMR and its classically controlled quadratic phase correction, and undo the CNOT frame. The workspace lies entirely in the 840 required syndrome wires. The proof works with arbitrary superpositions on the stated affine family because every branch implements the same relative sign and restores those wires.

The same construction gives the exact optimum $2^k-2$ for the phase of strict majority on $2^k+1$ independent bits ($k\ge1$), given clean workspace and the same gate prices. Its degree is $2^k$ and the carry stages total $2^{k-1}+\cdots+2$. This general statement distinguishes the cost of applying the phase from the cost of returning a classical majority bit.

## What the result transfers to general DQI

### One majority suffices for every amplitude on 71 known sites

Let $m_j$ be the runtime twelve-bit mask at selected site $j$, and let $W_j$ be the binary linear map for multiplication by $w_j$ in the organizer's polynomial basis. Given the 70 syndrome words, the first 70 columns of $H\operatorname{diag}(w)$ form an invertible field matrix. Its inverse provides a unique normalized representative $\xi$ with $\xi_{70}=0$. Every possible error on these sites has entries $W_j(\xi_j+\lambda)$ for a common field symbol $\lambda$. An error of weight at most 35 exists exactly when one symbol occurs at least 36 times among the 71 coordinates of $\xi$. That symbol equals $\lambda$. This characterizes the promise from either side.

Compute $u_j=W_j^{\mathsf T}m_j$ and $h=\sum_j u_j$ in the classical mask register. The desired binary exponent is
\[
   \sum_{j<70}\langle u_j,\xi_j\rangle+
   \operatorname{Maj}_{71}\big(\langle h,\xi_0\rangle,\ldots,
                                  \langle h,\xi_{70}\rangle\big).
\]
Indeed, the affine term removes the normalized representative, leaving $\langle h,\lambda\rangle$. Every one of the at least 36 occurrences of $\lambda$ gives that same projected bit. Thus one binary majority suffices, including when the twelve componentwise observations differ elsewhere. The last projected bit is zero, so the test is a 36-of-70 threshold. For $h=0$ the affine term is the whole answer. For $h\ne0$ choose any $b$ with $\langle h,b\rangle=1$. Restricting to $\xi_j=b y_j$ embeds the full 70-bit threshold family at this fixed mask. This embedding and the projection above both use free linear gates and affine phases. With clean ancillary qubits available, the minimum worst-branch charged count on the full field promise therefore **equals** the minimum for the binary 36-of-70 phase. The bias bound below and the circuit put this common integer between 64 and 66. Under independent uniform masks, conditioning on the first 70 masks leaves $h$ uniform because $W_{70}$ is invertible. The circuit's exact mean is then $66\cdot4095/4096$.

The compiler puts all 840 syndrome qubits into the normalized field coordinates using 149,352 CNOTs in each direction. For $h\ne0$ it chooses a set bit of $h$ classically and changes the basis of every field word reversibly to expose its projected bit. Each ternary addition stores the parity in an original wire and the carry in a clean wire. After applying the three final CZ phases it reverses the parities, erases the 66 carries with corrected HMR, and restores both coordinate frames. The emitted circuit uses **906 physical qubits and zero or 66 charged gates**. The promise contains $\sum_{i=0}^{35}\binom{71}{i}4095^i$ distinct syndromes, a 488-bit count.

The reloaded KMB ran on 288 directed inputs, eight for each weight from zero to 35, with two independent HMR seeds. All 576 executions restored every qubit and returned the correct phase. On 49 of the 216 nonzero-$h$ cases the majority correction flipped the result. A single error at site 0 and a mask reading only that site supplied an explicit out-of-support failure, with exact qubit restoration. To reproduce, run `python field_majority.py "$RUN/field.json" --emit "$RUN/field.kmb"` in the organizer environment below. [Circuit generator](field_majority.py) · [Fresh native receipt](field_majority.json) · [Strict-majority observation theorem](FieldMajority.lean)

Fix the same 70 base columns, and take each of the 4,025 remaining columns in turn. Normalize its extra coordinate to one in its unique 71-site relation. These kernel words are field-independent, by their private extra coordinates, and form a basis by rank-nullity. Their twelve binary basis multiples span the binary kernel. Hence every mask outside the binary row space of $H$ separates at least one scaled relation. Applying the 65-variable restriction there proves a **62-operation lower bound on every exact general decoder** at that mask. Every mask in the binary row space gives a linear function of the syndrome alone and admits a zero-charge phase. The numerical checker verifies all $4{,}025\cdot70=281{,}750$ syndrome coordinates of the unscaled relations.

One fixed set of 71 locations contains a uniform weight-35 support with probability $\binom{71}{35}/\binom{4095}{35}=9.852\cdot10^{-67}$. Even granting arbitrary amplitudes, a fixed-cover strategy therefore needs at least $1.015\cdot10^{66}$ such sets to cover every weight-35 support, by counting. An approach that uses this reduction across the full distribution needs a way to derive or combine appropriate supports without enumerating a fixed cover.

### The exact summary when the mask arrives later

Suppose the encoder receives an arbitrary promised syndrome before it knows the mask, emits a fixed-length binary string, and the receiver must answer **every** later mask using that string alone. The minimum is **707 bits**. Distinct correctable errors have distinct syndromes. A single-bit mask distinguishes any two errors differing at that bit. The summary must therefore distinguish all
\[
L=\sum_{w=0}^{35}\binom{4095}{w}4095^w
\]
errors. Exact integer arithmetic gives $2^{706}<L\le 2^{707}$.

Conversely, partition $[0,L)$ into intervals of the indicated sizes, one per weight. For sorted zero-based positions $p_1<\cdots<p_w$, the support has colexicographic rank $\sum_{i=1}^w\binom{p_i}{i}$. Follow that index with the $w$ base-4095 digits given by the nonzero field symbols minus one. Division recovers the two indices, and greedily extracting the largest available binomial recovers the positions in reverse order. The receiver can reconstruct the error and evaluate the requested dot product. The bijection passed all 1,156 errors in a reduced domain and 252 full-parameter round trips across every weight. It exhibits 133 bits of information redundancy in the mandatory 840-bit syndrome. Transforming the syndrome into this rank within a competitive reversible gate budget remains open. [Executable rank and inverse](error_ranking.py)


## Native checks

### A stronger lower bound on the 70-variable family

Fix a separating classical mask and a complete tape of random outcomes. For a Boolean phase $f$ on an affine cube of dimension $n$, set $S=\sum_x(-1)^{f(x)+Q(x)}$, where $Q$ is any quadratic Boolean phase, including any affine correction. Whenever $S\ne0$, every exact DQI circuit with $m$ executed charged operations on that tape satisfies $m\ge n-2v_2(S)$.

To prove this, split the input cube at each charged gate according to one of its control wires. All value wires are affine on each current branch. A CCX or CSWAP becomes an affine value operation after this split, and a CCZ contributes at most a quadratic sign. With fixed outcomes each reset or HMR also preserves affine values and adds at most a linear sign. Every nonempty leaf is consequently an affine subspace of dimension $s\ge n-m$ with a quadratic sign. For a quadratic $q$ on that leaf, square its signed sum and substitute $y=x+h$. Summing first over $x$ kills all $h$ outside the radical of its polar form. On the radical the residual sign is a character, so the sum is zero or has absolute value $2^{s-r/2}$, where $r$ is the even polar rank. Each leaf sum is divisible by $2^{\lceil s/2\rceil}$. Adding the leaves proves the bound for $m<n$; the remaining case is immediate.

On the 70-bit chart, take $Q$ to cancel the affine mask term. Complementing the input pairs weights below and above 35, leaving $S={70\choose35}=112186277816662845432$. Its 2-adic order is three, so the separating branch requires **at least 64** charged gates. The native upper bound is 66. This also supplies a second proof of the eleven-gate lower bound for a product of thirteen independent bits, whose bias is $2^{13}-2$. [Arithmetic and small complete tests](phase_divisibility.py) · [Related value-circuit lower bounds for symmetric functions](https://www.nist.gov/publications/tight-bounds-multiplicative-complexity-symmetric-functions)

The binary was serialized in KMB, reloaded, and run on 264 legal shots, with four masks per Hamming weight of the 65 free bits. Both the phase and register restoration passed. The 132 shots of each mask parity took exactly zero and 62 charged operations respectively. The previously scored general DQI member averaged 316,089.89 charged operations on the same 264 deliberately selected inputs and failed restoration on 120. These shots span physical weights 3 through 35 with a structured support. They have different weights and amplitudes from a typical organizer draw. On a separate control of 256 ordinary organizer-distributed shots, the conditional circuit failed restoration on 133 and the phase on 62 more. It does not qualify for an unrestricted submission.

Use the organizer's Linux Kickmix, NumPy and verifier paths. Select fresh output names. The comparison KMB is the digest-pinned circuit from the previous [full portfolio](../../CONDITIONAL_OPTIMA.md). To verify the larger 70-variable promise, pass --dimension 70. On that family the generator emits 66 charged operations on the separating branch. Its exact minimum is between 64 and 66.

~~~sh
export PYTHONPATH="$DATA/kickmix:$DATA/verifiers"
python majority_chart.py "$RUN/majority.json" --emit "$RUN/majority.kmb" --comparison "$GENERAL_DQI"
~~~
