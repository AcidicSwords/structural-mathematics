# Optimality at a competition boundary

Santa puzzle **scored_0892 has minimum length 16** on the organizer's machine. The quantum decoder contains a finite-field code whose best possible scan saving on a legal mask can be **any prescribed integer from 2 through 4,026**. The complete portfolios scored **125,224** and **33.6236526887** locally. A Santa certificate rules out every shorter legal program for its puzzle. The quantum calculation fixes a decoder and two gauge coordinates before optimizing.

[Shortest Santa program](#santa--a-shortest-program-on-a-real-scored-puzzle) · [Construct a mask with a prescribed optimum](#which-optimal-values-can-a-legal-mask-force) · [Compare exact decoders](#decode-from-pairs-when-the-interface-is-small) · [Quantum score and required saving](#how-far-the-verified-quantum-changes-move-the-portfolio) · [Replay instructions](COMPETITION_REPLAY.md)

The shared question is whether an extension can improve an attained value. Keep the input, the permitted operations, the observable and its price in the same statement. A maximizer with value $b$ is certified when every allowed extension has value at most $b$. For minimization, reverse the inequality. A short program gives the attained value. An exhaustive exclusion gives the other inequality. The project's boundary calculus specifies which changes preserve a receiver's observation. These tests also keep the cost of producing it. [Boundary calculus](../math/CONDITIONAL_BOUNDARY.md) · [Earlier competition results](STRUCTURAL_SWEEP.md)

## Santa · a shortest program on a real scored puzzle

Start with $5,7,17$. The targets are $85,87,119,128,467,1253,1692,789432$, the limit is $1{,}239{,}978$, and the machine has 48 registers. The following writes give a 16-instruction construction. A value may be used after the target it represents has been credited.

| Write | Value | Arithmetic | Write | Value | Arithmetic |
|---:|---:|---|---:|---:|---|
| 1 | 85 | $17\cdot5$ | 9 | 1564 | $92\cdot17$ |
| 2 | 119 | $17\cdot7$ | 10 | 1692 | $1564+128$ |
| 3 | 92 | $85+7$ | 11 | 179 | $87+92$ |
| 4 | 87 | $92-5$ | 12 | 1253 | $179\cdot7$ |
| 5 | 595 | $119\cdot5$ | 13 | 640 | $128\cdot5$ |
| 6 | 460 | $92\cdot5$ | 14 | 732 | $640+92$ |
| 7 | 467 | $460+7$ | 15 | 790164 | $1692\cdot467$ |
| 8 | 128 | $595-467$ | 16 | 789432 | $790164-732$ |

**Why 15 is impossible.** Eight first writes must produce the eight distinct targets. In 15 instructions there is room for at most seven distinct new values outside the targets, called helpers. From a persistent set $S$, repeatedly generate all one-step targets until none can be added. This closure is the least fixed point above $S$. Any legal program projects to such a persistent search by first appearances. Eager target production preserves all the operands that could have been used later. Conversely, a successful search with $k$ helpers gives a program of length at most $|T\setminus S|+k$ whenever all its distinct values fit in registers. Here even the displayed construction needs only 19 registers.

For any fixed successful helper set, take the **smallest currently obtainable helper** belonging to that set. It can move to the front. Adding it earlier preserves the legality of every later step, and its later occurrences can be removed. Induction gives a canonical sequence. Thus, if a branch chooses $x$, every smaller *currently obtainable* helper passed over can be excluded from that branch. Helpers that become obtainable later stay eligible. This partitions the search at the root and removes repeated orders below it. Monotone enabling is essential to the permutation proof. The upper-bound construction separately observes register capacity. [Lean exchange theorem](santa-2026/certificates/HelperExchange.lean)

**The last two helpers.** Let $C$ be the current closed set and let $t$ be a missing target. Temporarily grant all other targets as free operands, giving $B_t=C\cup(T\setminus\{t\})$. Let $P_t(A)$ mean that two operands in $A$ produce $t$ by one legal instruction. If $P_t(B_t)$ fails, any two additional helpers $x,y$ must satisfy at least one of

$$
P_t(B_t\cup\{x\}),\qquad P_t(B_t\cup\{y\}),\qquad
t=x\mathbin{\mathrm{op}}y,\qquad t=y\mathbin{\mathrm{op}}x .
$$

The disjunction follows by classifying the two actual operands of the first write of $t$. It accounts for repeated operands, exact division and both subtraction orders. For fixed $x$, invert each equation over the positive integers. For example, $t=a/y$ requires $t\mid a$ and gives $y=a/t$. Self-products require a square, and self-sums require an even target. Intersect these finite sets of possible $y$ over the unsupported targets. Then test whether $x$ is obtainable now, whether $y$ is obtainable after $x$ and target closure, and whether the resulting closure reaches everything. If $x$ alone suffices, accept as well. These forward checks are necessary. From $\{2\}$, the targets $3,5$ can justify each other through $5-2$ and $3+2$, yet neither can be the first target written.

On scored_0892 the first closure adds 85 and 119. There are **34** possible first helpers. Exhausting every branch with a total allowance of seven helpers took **69,405,472** recursive visits across the partition. Every branch failed. Together with the witness above, this proves the optimum and raises the project's number of individually certified scored optima from 16 to **17**. On a separate finite domain an independent reachable-set enumerator agreed on **7,056** positive and negative decisions. Across the 1,000 puzzles, completed exclusions improved 37 individual lower bounds. Their sum with the earlier bounds raises the corpus floor from **33,569 to 33,680**. A node-limit result adds zero to the proof. [First-helper counts and corpus decisions](santa-2026/certificates/helper_frontier.json) · [C++ search](santa-2026/certificates/helper_cut.cpp) · [Corpus bound](santa-2026/certificates/helper_floor.py)

The fresh organizer run scored the previous portfolio at **125,226** and the released CSV at **125,224**. Both saved instructions come from ishankarnick's public frontier, one each on scored_0293 and scored_0511. The new optimality proof concerns puzzle 892. The two-for-one dictionary search and the additional cone searches produced no accepted saving on the public incumbent in the runs recorded here. The dated public leader scored **122,629**, a gap of **2,595** instructions. [Organizer replay and failing control](santa-2026/certificates/certified_portfolio_replay.json) · [Frontier and credits](https://www.kaggle.com/datasets/ishankarnick/santa-2026-frontier-programs) · [Public leaderboard](https://www.kaggle.com/competitions/santa-2026/leaderboard)

### When removing an instruction costs a register

Fix the value-producing definitions and their order. Retain each value's first definition, then delete definitions unused by any target or retained operand. Let $b(v)$ be the first write of $v$, with starts born at zero, and $d(v)$ its last read. Immediately at write $j$ every old value with $b(v)<j<d(v)$ must survive, and the new result needs its own register. An operand whose last read is at $j$ may be overwritten after that read. Hence the minimum width for the resulting once-only order is

$$\max\left(|S|,\ \max_j\bigl(1+\#\{v:b(v)<j<d(v)\}\bigr)\right).$$

Use $|S|$ alone for an empty program. A greedy allocation attains this bound by releasing the last-read operands before assigning the destination, then immediately releasing an unused result. A scan over interval endpoints computes the width in linear time. This certificate assumes fixed recipes and order and interchangeable registers.

Inequivalence of physical and value-only costs appears on scored_0470. Reusing 63,814 removes a second definition, shortening the public value order from 240 to 239. Write 94 alone requires 48 surviving old values plus the new destination. The exact width is **49**, while the machine has **48**. Testing every delivered row found this was the only shorter first-definition order and yielded zero legal savings. A separate state enumeration checked **720** small capacity decisions. A different order or changed arithmetic definitions reopen the question for this puzzle. [Width calculator and allocator](santa-2026/certificates/first_write_width.py) · [Measured peak writes](santa-2026/certificates/helper_frontier.json)

## Quantum · the exact best gauge for each fixed mask

Let $q=4096$, $n=4024$. Write addition of 12-bit words as $\oplus$. The normalized mask fixes $r_i$ and the decoder fixes the binary linear maps $A_i$. On choosing words $\mu,\lambda$, the number of skipped root-scan sites is

$$
M(\mu,\lambda)=[\mu=0]+[\lambda=0]+
\#\{i:r_i\oplus A_i\mu=\lambda\}.
$$

For fixed $\mu$ each ordinary site votes for its single possible $\lambda$. Count the $n$ votes in a histogram, add the $\lambda=0$ bonus to its zero bin and add the $\mu=0$ bonus to the entire row when appropriate. The largest cell of the $q$ histograms is the exact maximum over all $q^2$ gauges, and its indices give a realizing pair. Every possible gauge occurs once as a cell. With precomputed matrix images this takes $O(q(n+q))$ additions or comparisons per mask, compared with $O(nq^2)$ separate incidence tests. The implementation uses $O(nq)$ shared image storage and a fixed block of histograms. This calculation runs offline. [Exact optimizer](google-verifiable-quantum-circuit-compilation/dqi_research/gauge_optimum.py) · [Finite upper-bound characterization in Lean](google-verifiable-quantum-circuit-compilation/dqi_research/GaugeProfile.lean)

For the in-circuit computation, require site $k$ to vanish. It forces $\lambda=r_k\oplus A_k\mu$. Each other site gives the unique vote $(A_i+A_k)^{-1}(r_i\oplus r_k)$ whenever the difference is invertible. The input builder checks every required inverse. The highest vote multiplicity plus the fixed site is the exact optimum under that anchor, including the two bonus sites. The circuit retains the maximum of three such optima, at indices 11, 149 and 697, and the **full measured merit of the native incumbent**. The earlier seven-anchor circuit picked either the incumbent or the index-11 candidate. Both are in the new comparison. The chosen merit therefore weakly dominates the earlier choice for every normalized mask, even if the earlier four-bit comparison wrapped. This is an order statement about the classical selector. Complete circuit acceptance still requires the organizer's phase, value and restoration tests. [Native construction](google-verifiable-quantum-circuit-compilation/dqi_research/extend_selector.cpp) · [Decoder contract and prior measurements](google-verifiable-quantum-circuit-compilation/dqi_research/README.md)

For 64 reproducible trajectories through the digest-pinned parent, the six-anchor incumbent skipped 523 sites in total. Adding the index-11 option gives 526, and the full comparison gives **534**. The unconstrained optima total **638**. On trajectory 12 (zero-based), the incumbent and full comparison each score 8. The gauge $(\mu,\lambda)=(519,3423)$ attains 11 and every gauge scoring above 8 avoids all three inspected anchors. On trajectory 15 the full comparison improves 7 to 9, and the global optimum is 11. Six of the 64 full comparisons attain their global optimum. These are measurements on these 64 inputs. The maximizing calculation applies to every residual vector. The generic anchor-complement theorem gives a different exact certificate: if all gauges meeting an inspected site score at most $b$, every better gauge hits only the complement. When the complement has at most $b$ sites and an incumbent attains $b$, it is globally optimal. [Capture at the native cuts](google-verifiable-quantum-circuit-compilation/dqi_research/capture_profile.cpp) · [All 64 maxima and attaining gauges](google-verifiable-quantum-circuit-compilation/dqi_research/full_merit_profiles.json)

**How much can changing this selector buy?** Each additional skipped site saves ten CCX and one CCZ. Under the organizer's ideal independent uniform mask law, the published affine map gives each of the $n$ ordinary residuals a private full-rank input word. For a fixed gauge they are thus independent uniform words after conditioning on the shared inputs. If the mean saving from scan skips on 102,400 paired shots reaches 41,000 gates, some shot must have at least $\lceil41000/11\rceil=3728$ skipped sites. Even granting both bonuses, at least 3,726 ordinary sites must agree with a single gauge. A union bound over shots, gauges and subsets gives

$$
\Pr(\text{such a saving})\le
102400\cdot4096^2\binom{4024}{3726}\,4096^{-3726}
\le 2^{-43144}.
$$

This bound admits an arbitrary adaptive selector on each mask and requires no independence between the shots for the final union bound. It prices only the eleven-gate scan sites on paired inputs. A change to the quantum decoder, arithmetic circuit, qubit count or chemistry factorization changes the quantities in this calculation. [Exact integer certificate](google-verifiable-quantum-circuit-compilation/dqi_research/tail_certificate.py) · [Private-block rank proof](google-verifiable-quantum-circuit-compilation/dqi_research/bound_gauge.py)

### Which optimal values can a legal mask force?

**The exact spectrum is every integer from 2 through 4,026.** In particular, two skipped sites are guaranteed on every mask and three are impossible to guarantee. A construction takes a requested optimum and produces the 4,095 native measurement words realizing it. It uses the optimizer only to cross-check the result.

To recover the field from the actual binary matrices, put $T_i=A_i A_0^{-1}$ and $B=T_1$. Iterating $B$ from the word 1 visits all 4,095 nonzero binary vectors before returning. Thus $B$ has no proper nonzero invariant binary subspace. The cyclic module it generates is simple, so $K=\mathbb F_2[B]$ is a field of order 4,096, and the 12-bit output space is one-dimensional over $K$. All $T_i$ commute with $B$ on all twelve basis vectors. Each therefore acts by a scalar $a_i$ in the same field. Their values on the field unit are distinct and nonzero. These are finite tests on the actual maps. [Field reconstruction and mask generator](google-verifiable-quantum-circuit-compilation/dqi_research/gauge_spectrum.py)

With $x=A_0\mu$ and $y=\lambda$, the ordinary sites ask whether $r_i=a_i x+y$. Add slope zero with received value zero for the $y=0$ bonus, and an infinity coordinate with received value zero for the $x=0$ bonus. A gauge thus gives the evaluation of one affine polynomial at 4,025 finite points and of its leading coefficient at infinity. Two distinct gauges agree at most once. They can agree once, and any two specified observations at distinct coordinates determine a unique gauge. The code consequently has size $4096^2$ and minimum Hamming distance 4,025. The number of skipped sites is the codeword's agreement with the received word.

Choose $u=A_0(1)\ne0$ in the recovered coordinates and prescribe $r_i=u a_i^2$. An affine polynomial with $x\ne0$ agrees at at most two finite points by the quadratic root bound and misses infinity. With $x=0$, squaring in this field is a permutation, so there is at most one finite agreement, plus infinity. The zero gauge agrees at zero and infinity. This gives optimum exactly **2**. Every received word admits a gauge through any two coordinates, so the full code's covering radius is exactly **4,024**. Each ordinary residual can be prescribed independently by inverting its private input block while setting the shared input words to zero. Thus the word realizing this radius occurs on the native interface.

For a requested $h\ge3$, replace exactly $h-2$ ordinary entries of that quadratic word by zero. The zero gauge now has $h$ agreements. Any other gauge collects at most two agreements with the quadratic word and at most one with the zero codeword, hence at most three in the splice. This proves optimality for every $h$ and uniqueness for $h\ge4$. The proof also gives an inexpensive certificate on this constructed family. The native prefix and all $4096^2$ gauges were checked independently for $h=2$ and $h=2014$. Both returned the prescribed value. For example, the second mask admits a unique best gauge skipping 2,014 sites. Its existence is consistent with the small tail probability under uniform sampling. [Native witness receipts](google-verifiable-quantum-circuit-compilation/dqi_research/gauge_spectrum.json) · [Quadratic and splice lemmas](google-verifiable-quantum-circuit-compilation/dqi_research/GaugeProfile.lean)

Affine evaluation codes, their covering radii and deep holes have a classical literature. A deep hole is a received word at the covering radius. The result here identifies the code in the competition's binary operations, constructs a physical input with any prescribed optimum, and tests the translation at the actual circuit cut. [Dür, covering radii of Reed–Solomon codes](https://www.sciencedirect.com/science/article/pii/0012365X94902569) · [Zhang, Wan and Kaipa, deep holes of projective Reed–Solomon codes](https://www.math.uci.edu/~dwan/deepproj.pdf)

The splice also gives a counterexample to relying exclusively on fixed ordinary anchors. Preserve the quadratic entries at $k$ inspected sites and zero every other ordinary entry. If $n-k+2\ge4$, the zero gauge is the unique optimum of merit $n-k+2$, while any gauge hitting an inspected site has merit at most three. On the actual three anchors the exhaustive scores are **3, 3, 3**, against a global optimum of **4,023**. The corrected physical circuit retained the native alternative and selected $(0,0)$, attaining all 4,023 on that same legal mask. The native cut was replayed after constructing the input. This gives a concrete reason to keep the incumbent in the four-way comparison. [Physical choice and independent profile](google-verifiable-quantum-circuit-compilation/dqi_research/gauge_spectrum.json)

### Decode from pairs when the interface is small

Order the finite sites, keeping infinity last. At site $i$, a later finite site $j$ votes for $x=(r_i+r_j)/(a_i+a_j)$. Infinity votes for $x=0$. Once $i,x$ are fixed, $y=r_i+a_i x$ is forced. One plus the largest multiplicity at $i$ counts a realized agreement on the suffix. Every optimum contains at least two sites. At its earliest matching site this suffix count equals its entire score. Maximizing the suffix counts therefore returns an exact optimizer. The denominator condition matters. If equal slopes can occur, one pair might give no gauge or several gauges. [Decoder and matched timing kernels](google-verifiable-quantum-circuit-compilation/dqi_research/pair_profile.cpp)

For $N$ sites including infinity, this takes at most $\binom N2$ pair votes and $O(N^2+q)$ time and $O(q+N)$ auxiliary words after field tables are available. A timestamp clears only counters touched at the current site. A sparse histogram over all $q$ choices of $x$ takes $O(qN)$ time after preparing their products. Both algorithms return witnesses. The following are median kernel times in seconds for the same 64 masks in three single-core C++ runs. Shared chart preparation and file I/O precede timing.

| Ordinary sites | Dense histogram | Sparse histogram | Pair votes |
|---:|---:|---:|---:|
| 64 | 0.656 | 0.01757 | 0.000961 |
| 4,024 | 1.174 | 3.679 | 3.622 |

The shortened interface gains a factor of 18.3 against the sparse histogram. At full competition width the dense histogram wins by a factor of 3.1 over pair voting. Both experiments include the bonus coordinates at zero and infinity. These are offline decoding times. Physical circuit prices come from the organizer. [Timing and native-coordinate checks](google-verifiable-quantum-circuit-compilation/dqi_research/gauge_spectrum.json)

## How far the verified quantum changes move the portfolio

| Full-budget ordinary replay | Previous v6 | Full-merit archive |
|---|---:|---:|
| Inverse square root cost | 60,127.75587 | 60,127.75587 |
| DQI cost | 305,022,355,018.39 | 305,017,004,616.39 |
| Chemistry cost | 244,313,545.69 | 244,296,642.64 |
| Portfolio score, higher is better | 33.6226806492 | 33.6236526887 |

The organizer notebook ran its sample and both archives on the same local salt. The chemistry weights are Goodpjw2008's published parameters. The new circuit changes DQI. On a separate common seed, comparing the seven-anchor and full-merit circuits over the same 102,400 shots gives **316,111.394287** versus **316,110.286553** mean charged gates. Both passed with zero value and phase errors. The reductions of 103,120 CCX and 10,312 CCZ are exactly the price of 10,312 additional skipped sites. Hash-derived ordinary scoring measures the file each entrant would package. The common seed measures how its gates change on identical inputs. [Full organizer and paired runs](google-verifiable-quantum-circuit-compilation/leaderboard_run/evidence/full_merit_replay.json) · [Public chemistry source](https://www.kaggle.com/code/goodpjw2008/qcc-past-the-one-norm-kink-lb-33-62343)

At the observed leader score of **35.26648**, the local component-cost product must fall to at most **0.86665916** of the new measured product to tie on this same reference. This follows by cubing the ratio of geometric means. Holding the inverse and chemistry fixed gives a DQI cap of **264,345,780,254.51**. At 900 qubits the host charges $900^2 R T$ for mean gate count $T$. The zero-error confidence multiplier $R=1.19126046\ldots$ is already the smallest available at the full shot budget. Thus $T$ must fall to at most **273,955.89**, over **42,154** below the new matched-seed measurement. Component substitutions that change the width or either other price have their own thresholds. [Official metric](https://www.kaggle.com/code/metric/google-quantum-ai-metric) · [Dated public leaderboard](https://www.kaggle.com/competitions/google-verifiable-quantum-circuit-compilation/leaderboard)

There is also a deterministic cost test for the next compiler change. In the actual candidate the forward amplitude conversion contains **40,361** charged gates, including zero CSWAPs. Its adjacent root scan contains **44,286**. These stretches are byte-identical to the corresponding parent intervals. On matched inputs, an edit confined to the converter that preserves all outside charges and width saves at most 40,361 gates per shot, even if its replacement has zero cost. It consequently falls at least **1,793** mean gates short of the required improvement. A competitive construction on this route must change charges beyond that converter, reduce width, or also reduce another component's price. The joint converter and scan expose **84,647** static gates. A realizing replacement still has to restore the registers and implement the phase on the specified interface. [Interval checker](google-verifiable-quantum-circuit-compilation/leaderboard_run/price_intervals.py) · [Algebra at the two native cuts](google-verifiable-quantum-circuit-compilation/dqi_research/NATIVE_NUMERATOR.md)

## Reproduction and priority

The Santa recurrence uses ordinary reachability and monotone closure. Its two-helper intersection uses the four permitted arithmetic operations and the historical target observation. Classical addition-sequence complexity results concern their specified instruction language. The quantum histogram is a finite parameter-space voting calculation, closely related to Hough accumulation. The project-specific claims here are the bounded programs, cost comparisons and exclusions on the identified competition inputs. [Downey, Leong and Sethi](https://epubs.siam.org/doi/abs/10.1137/0210047) · [Cousot and Cousot](https://www.di.ens.fr/~cousot/COUSOTpapers/POPL77.shtml) · [Duda and Hart](https://ntrs.nasa.gov/citations/19720033498)

Run the independent proof audit from the repository root with `python competitions/check_search_proofs.py`. It elaborates the two event files and replays 38 declarations over pinned Mathlib, including the lower bound from simultaneous live values at a write. The combinatorial arguments and Lean lemmas justify the mathematical reductions. The search counts, native-map bindings and scores are separate reproducible calculations. [Reproduction commands and native receipts](COMPETITION_REPLAY.md)
