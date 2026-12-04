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
