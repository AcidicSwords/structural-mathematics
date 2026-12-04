# How many rows must use two new integers?

For the certified 125,222-instruction portfolio, let $D_i$ contain the starting values and every integer written on puzzle $i$. **A score at most 122,629 requires at least 13 puzzles on which two or more distinct written integers lie outside $D_i$.** The result allows arbitrary legal recipes, fresh integers up to the organizer's limit, recomputation and all register schedules. The stronger per-row bounds come from two facts about the *first* write of a target. Reversible recipes on an individual helper cannot create a cycle of first hits. Three pairwise helper computations on distinct targets must solve one integer fixed-point equation. [Certificate and exact row bounds](certificates/triangle_certificate.json) · [Earlier one-new-value calculation](ONE_NEW_RADIUS.md)

## Charging first hits to helpers

Grant a set $P$ of positive values and allow every attained value to persist. Let $T$ be the targets and $K=P\cup T$. A target is **forced** if it is outside $P$, differs from 1 and cannot be made in one operation from $K$ with both operands different from the target itself. Write $F$ for this set. Every first hit on a forced target needs a helper outside $K$. The case $1$ is free in this relaxation because any positive input yields $1$ by self-division.

For each possible helper $a$, construct a graph on $F$ and a distinguished root. An allowed first write of $t$ using $a$ and $u\in F\setminus\{t\}$ contributes the undirected edge $ut$. An allowed write using $a$ with a member of $K\setminus F$, or using $a$ twice, contributes the root edge to $t$. Denote the graphic rank of this graph by $r(a)$. Only finitely many values of $a$ have incident edges, as the four integer operations have finitely many inverse partners for each of these targets.

**First-hit lemma.** The forced targets first written by these recipes on $a$ number at most $r(a)$. Orient each chosen edge towards its first-hit target. Every target has at most one incoming edge, the root has none, and time increases along each oriented edge. An undirected cycle would give each of its vertices exactly one incoming edge around the cycle, hence a directed cycle. The selected edges form a forest. For example, with targets 21 and 24, helper 3 permits $24=21+3$ and $21=24-3$. These two recipes contribute one to the rank. [First-hit graph and union–find calculation](certificates/triangle_packing.py)

For distinct helpers $a,b$, let $b_{ab}=\max(0,|\mathrm{outputs}(a,b)\cap F|-1)$. The repository's pair-equation solver enumerates every pair with positive bonus by solving the six possible pairs of arithmetic operations. For a choice of $h$ helpers, assign each forced first hit to its actual recipe. For every helper pair receiving at least one assignment, retain one representative target. This produces a simple graph on the $h$ helpers, with $e$ edges and distinct target labels. The unrepresented pair assignments are bounded by the sum of the selected pair bonuses. Thus

$$
|F|\le e+\sum_{a\ \mathrm{selected}}r(a)
        +\sum_{\{a,b\}\ \mathrm{selected}}b_{ab}.
$$

For each $a$, form $w_h(a)=2r(a)$ plus its $h-1$ largest incident bonuses, padding with zero. Twice the two terms after $e$ is at most the sum of the $h$ largest $w_h(a)$. The capacity inequality is a necessary condition even when these large weights occur on incompatible helpers. [Pair-equation enumeration](certificates/santa_packing.py)

## Bounding how many helper pairs can be used

Suppose a representative edge has value $t$ and one helper value is $x$. The other value must be one of $t-x,x-t,x+t,t/x,x/t,tx$, subject to integrality, the value limit and positive operands. Each is a fractional linear map of $x$. Going around a triangle with distinct edge labels gives a composite $(A x+B)/(C x+D)$. The starting helper satisfies

$$ Cx^2+(D-A)x-B=0. $$

Lean proves that each arithmetic label admits one of these maps, that the cross-multiplied relations compose, and that a three-edge cycle satisfies the displayed polynomial. [Exact Lean statements](certificates/ArithmeticTriangle.lean)

Enumerate every triple of labels and all six maps on each edge. Check integral roots, nonzero denominators and all three original arithmetic operations. This enumerates all feasible triples of distinct helper values. When a composite is the identity, the checker falls back to the unrestricted edge count $\binom h2$ for that row. For a larger granted pool, the new forced set shrinks and helper values in that pool can be discarded from the table.

For each remaining integer $a$, let $\tau(a)$ count the distinct feasible helper triples containing it. The selected graph's triangle count $\Delta$ is at most one third of the sum of the $h$ largest $\min(\tau(a),\binom{h-1}{2})$. For each occupied edge $uv$ in a simple graph, the endpoints have at least $d_u+d_v-h$ common neighbors. Summing over edges and applying Cauchy–Schwarz gives

$$ 3h\Delta\ \ge\ h\sum_v d_v^2-h^2 e\ \ge\ 4e^2-h^2e. $$

Use the largest integer $e\le\binom h2$ compatible with the computed triangle bound in the first-hit inequality. Failure excludes that helper budget. A surviving budget remains eligible for exact arithmetic and register checks. This is the classical degree–triangle counting argument applied to the finite table of witnesses allowed by the particular target values. [Goodman on triangle counts](https://doi.org/10.1080/00029890.1959.11989408)

## From one puzzle to the leaderboard

Start with the previous unconditional row bounds. Before the first auxiliary, all currently derivable targets can be written up front in the persistent relaxation. Every remaining program therefore chooses its first auxiliary from the explicitly enumerable outputs of this saturated set. Take the minimum lower bound over **all** such first choices. Within a branch, grant the pooled possible values after up to three more auxiliary writes. If a forced target still remains, the exposed writes were necessary and the rank and triangle charge lower-bounds additional distinct helpers. Each distinct noninitial target costs one write. The chosen work cap weakens the bound by omitting expensive pool expansions. [Predecessor prefix proof and checker](certificates/prefix_packing.py)

Write $L_i$ for the unrestricted row floor and $R_i$ for the previously certified minimum with at most one outside integer and unlimited storage. If at most $k$ puzzles may use at least two outside integers, a lower bound for the score is $\sum_i R_i$ less the $k$ largest differences $R_i-L_i$. The checker selects the sixteen originally largest differences for the triangle and first-choice analysis and performs the cheaper first-choice packing on every other row. It compares every row floor to the actual physical witness length and binds both input receipts and CSVs by SHA-256. The physical machine can only increase all necessary costs. [Complete calculation](certificates/triangle_certificate.py) · [Organizer-scored attaining portfolio](certificates/public_update_replay.json)

The unrestricted lower bound across the whole corpus rises from **35,225 to 35,312**. Forty-seven rows improve. The one-new-value lower sum is **125,219**. At $k=11,12,13$, the resulting floors are **122,847**, **122,634** and **122,422**. The twelve-row bound exceeds the reference score by five instructions. The thirteen-row calculation leaves attainability open. On small instances the independent checker enumerated 135 concrete labeled triangles across 26 finite triangle tables and checked 5,722 granted helper sets, including 3,224 reaching all targets.

~~~sh
python competitions/santa-2026/certificates/triangle_certificate.py "$PUZZLES" \
  "$RUN/pinned-rebuild.csv" "$RUN/fresh-triangle-certificate.json" --workers 3
~~~

## Exact decisions for the last three helpers

Write \(S\) for the starts, \(T\) for the targets and \(K\) for the starts together with the paid helpers already written. Close the currently available values under writes of requested targets. Each newly reached target costs one instruction in every completion and can serve as an operand for the remainder. The search branches only on new, distinct non-target integers. Any program of length \(b\) supplies at most \(b-|T\setminus S|\) such integers, even with overwrites or repeated writes. A negative persistent-storage decision therefore bounds every physical program.

For a forced target set \(F\) at this prefix, let \(A(x)\) be the labels that \(x\) can produce with one other member of \(K\cup T\), or with itself. Omit the target being produced from its own possible operands. Granting a new helper \(x\) changes the forced set to \(F\setminus A(x)\). Each newly available recipe has \(x\) as an operand, which proves both inclusions in this update. Lean proves this for an arbitrary ternary operation relation and a separate operand domain for each target. [Forced-set identity](certificates/HelperExchange.lean)

Write \(r_0(y)\) for the rank of the singleton graph of \(y\) on the original target vertices and the root. A non-target prefix operand \(x\) adds at most one root edge to each target \(t\) obtainable from \(x,y\). Thus the current first-hit capacity of \(y\) is at most
\[
R_K(y)=\min\bigl(|A(y)|,\; r_0(y)+|\{t:\text{ some added prefix operand and }y\text{ produce }t\}|\bigr).
\]
The initial graph uses every target vertex. The actual first-hit edges form a forest even when some of those vertices are already available. Two remaining helpers can account for at most the sum of their capacities plus the number of distinct labels produced by their pair. Every pair producing two or more different target labels belongs to the finite pair table above.

**Three-helper criterion.** Fix three distinct remaining helper values \(x,y,z\). If they first produce at least three distinct forced labels on pairs of different helpers, then one of the following holds.

1. A pair produces at least three target labels.
2. A pair produces two distinct target labels, and one of its endpoints produces another label with the third helper.
3. The three pairs form a triangle with three distinct labels.

To prove exhaustiveness, assign each of three such first hits to its actual pair. Their multiplicities partition three as \(3\), \(2+1\), or \(1+1+1\). In the second case the pair table fixes two values. Solving the remaining equation for the third value gives at most six integer candidates per endpoint and target. In the last case the fractional-linear cycle test already described enumerates the triples. The checker disables this three-helper filter whenever case 1 permits a free third value or a triangle composition is the identity. The subsequent arithmetic search stays exact in both cases.

Otherwise let \(R_1,R_2\) be the two largest current rank bounds. A feasible proposed next helper \(x\) obeys \(R_K(x)+R_1+R_2+2\ge |F|\), or belongs to a catalogued triple whose singleton and pair labels cover \(F\) and whose rank sum plus pair-label count reaches \(|F|\). The inequality allows the top ranks to include \(x\), which preserves the upper bound. The remaining two-helper search chooses a forced label outside \(A(x)\) when one exists. Its second helper must be a singleton partner for that label or must produce it together with \(x\). When all forced labels lie in \(A(x)\), the first still-missing target reached after the second helper supplies the analogous finite candidate list. Each candidate must actually be generatable in time. Forward target closure finally decides feasibility.

The search orders available helpers by a fixed total order and assigns a helper set to the branch choosing its earliest currently available member. A skipped earlier member remains excluded below that branch. Taking any successful helper set and greedily following that order proves coverage. An unresolved branch stays unresolved in the aggregate. [Catalog construction and independent finite-state tests](certificates/helper_placements.py) · [C++20 search](certificates/helper_placements.cpp)

**Official puzzle scored_0149 has unrestricted optimum 16.** The starts are 3, 12, 17 and the six targets are 1389, 1572, 1864, 3071, 4671 and 1687392 under limit 3909036. All 16 possible first-helper branches exclude nine auxiliary values or fewer. Ten auxiliaries and six first hits require at least 16 writes. The 16-instruction public program replays in 48 registers. Its value derivation, in execution order, is
\[
\begin{gathered}
14=17-3,\quad 168=12\cdot14,\quad15=3+12,\quad336=168+168,\\
351=15+336,\quad519=168+351,\quad1557=3\cdot519,\\
1389=1557-168,\quad1572=15+1557,\quad1543=1557-14,\quad1528=1543-15,\\
1864=336+1528,\quad3071=1528+1543,\quad4671=3\cdot1557,\\
5022=351+4671,\qquad1687392=336\cdot5022.
\end{gathered}
\]
The six-target instance has 148 finite three-helper placements. The nine-helper replay visits 1,572,775,049 canonical prefixes. On the seven-helper decision, applying the three-helper placement criterion reduced the visited prefixes from 3,739,243 to 873,843; both searches excluded a solution. The independent state-graph test covers 51,712 decisions at limits 7, 9 and 11, with 49,456 feasible. Replacing the preceding row floor of 13 by 16 raises the unrestricted portfolio floor from 35,312 to **35,315** and gives **18** rows whose physical programs attain the unrestricted bound. The credited 125,221 program portfolio supplies the upper witnesses. [Public materialization and attribution](README.md) · [Nine-helper branch receipt](certificates/helper_placements_0149.json)

From this competition directory, use the hash-matched official puzzle CSV and the public 125,221 CSV. The compiler accepts standard C++20. The final command performs the branch decisions again and compares all counts and input digests.

```sh
c++ -O3 -std=c++20 certificates/helper_placements.cpp -o helper_placements
python certificates/helper_placements.py ./helper_placements --tiny
python certificates/helper_placements.py ./helper_placements --puzzles puzzles.csv --portfolio submission.csv --workers 4 --output fresh-0149.json --expect certificates/helper_placements_0149.json
```
