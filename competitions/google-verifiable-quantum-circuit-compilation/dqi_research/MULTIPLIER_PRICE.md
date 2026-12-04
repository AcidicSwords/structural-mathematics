# What a shorter field multiplier can save in DQI

On the 102,400 paired paths through the 900-qubit decoder, even replacing **every independent 42-product field multiply by a binary bilinear algorithm of rank 34** cannot reach the December 4 portfolio target with the other two components fixed. The optimistic upper score is **34.96926**. The argument identifies a cost that a different representation has to change: either a non-multiplier stage, the number of field multiplications, their input/output interfaces, or the width. The score bound holds on the recorded paths and fixed price parameters. [Native price certificate](multiplier_price.json) · [Original component counts](../leaderboard_run/evidence/full_merit_replay.json) · [Corrected whole-portfolio receipt](../leaderboard_run/evidence/projective_portfolio.json)

## A coding lower bound prices a physical edit

Write a binary bilinear formula for all $x,y$ in the twelve-dimensional field as $xy=\sum_{j=1}^r w_j L_j(x)R_j(y)$. For each $x\ne0$, multiplication by $x$ has rank 12. Each active scalar summand raises rank by at most one. The vector $(L_j(x))_j$ therefore has weight at least 12. The image of $L$ is a binary linear code of dimension 12, length $r$ and minimum distance at least 12. The published exclusion of a binary $[33,12,12]$ code (maximum possible distance 11) gives **$r\ge34$** by zero extension. This reasoning applies even when $L$ and $R$ differ. The numerical code nonexistence result is an imported coding-theory theorem. [Grassl's table and Jaffe attribution](https://www.codetables.de/BKLC/BKLC.php?q=2&n=33&k=12)

The checker scans the source-bound full KMX. It counts 6,716 CCZ instructions, of which 4,026 lie in the root-search interval. Each of those 4,026 gates shares one entered classical guard with ten CCX gates. The parser checks every guard scope and checks that the charged gates have no further individual condition. A circuit instruction can execute at most once per shot. If $Z$ is the observed mean count of all CCZ gates, the unchanged scan must therefore cost at least $B=11(Z-2690)$. The original paired counts give **$B=43{,}031.158457$**. The complete measured mean is $G=316{,}110.286553$. Retaining $B$ and granting the entire rest the best fraction allowed by the coding bound gives

$$G'\ \ge\ B+\tfrac{34}{42}(G-B)=264{,}095.214535.$$

Here the editable programs are disjoint full-input 42-product multiplies, invoked on the same branches. Merging products across calls or exploiting correlations between their inputs changes that premise. Substituting the bound at 900 qubits and the recorded zero-error confidence penalty into the organizer price gives a DQI cost of at least 254,831,012,296.92. Combining this with the new inverse and chemistry prices gives the stated paired-draw ceiling. [Replay program](multiplier_price.py) · [Organizer metric](https://www.kaggle.com/code/metric/google-quantum-ai-metric)

## A constructive search for short cyclic formulas

Let $F=\mathbb F_{2^m}$, let $g$ have odd order $h$, and fix a unit action on the first operand and exponent $r$ on the second. One orbit of paid products contributes

$$
c\sum_{j=0}^{h-1}g^{-(1+r)j}\operatorname{Tr}(ug^j x)\operatorname{Tr}(vg^{rj}y).
$$

Any nonzero scalar pair $u,v$ represents two binary linear forms, and $c$ is a freely applied output field vector. Expanding both traces kills every pair of Frobenius indices $(a,b)$ except those with $(2^a-1)+r(2^b-1)=0\bmod h$. The coefficient at $(0,0)$ must be one. Every other surviving coefficient must vanish; uniqueness follows from the individual degrees being below $|F|$. Divide each column by $uv$. Its desired coordinate is one, and its interfering coordinates are $u^{2^a-1}v^{2^b-1}$.

Up to independent nonzero rescaling of the input coordinates and a compensating output scaling, the first orbit of any solution has $u=v=1$. Its column consists entirely of ones. Subtract one interfering coordinate from every other one to project away this anchor column. Keep the difference between the desired coordinate and the same pivot as a separate scalar. Two more columns can complete the formula exactly when their projections are proportional and their separately normalized desired coordinates differ. A zero projection with a nonzero desired difference gives a solution using only two orbits. A zero projection with zero difference can be discarded. Sorting complete normalized vectors decides all cases and reconstructs the actual weights on success. If there are $M=(|F|-1)^2/h$ orbit representatives and $s$ interference coordinates, comparison sorting takes $O(sM\log M)$ field-word operations and $O(sM)$ storage. It replaces a search over all pairs of additional orbits.

For $m=12,h=13$, the verifier checks **all 1,289,925 orbit representatives** for each $r=1,\ldots,12$. No three-orbit formula exists in any of these classes. Thus a 39-product construction with these scalar orbits is excluded, including different linear forms for the two operands. Across smaller fields the very same test synthesizes 3-, 7- and 9-product multipliers over orders 4, 8 and 16 respectively. An independent trace evaluator verifies their products on all 16, 64 and 256 input pairs. Linearized-polynomial characterizations of symmetric tensor decompositions precede this test. The anchored projective decision here handles the specified asymmetrical orbit families. [Algorithm](orbit_multiplier.py) · [All actions and reconstructed small multipliers](orbit_multiplier.json) · [Prior linearized-polynomial treatment](https://arxiv.org/abs/2605.12295)

There is also an inexpensive obstruction before enumerating columns. If $g$ belongs to a subfield $K=\mathbb F_{2^s}\subset F$, the interfering equations whose two indices are divisible by $s$ necessarily survive. They require the *same list of orbits* to realize a $K$-bilinear formula for $F/K$ using relative traces. For $d=[F:K]$ this needs at least $2d-1$ orbits: intersect the kernels of $d-1$ first-operand forms, pick a nonzero vector in the intersection and use the rank $d$ of multiplication by that vector on the second operand. Fewer than $d-1$ first forms cannot separate the first operand at all. For example, a subgroup of order 7 is in $\mathbb F_8$ and needs at least seven orbits for degree 12, already 49 binary products. One can change the subgroup, use genuinely different gate symmetries, or jointly implement several restricted field calls.

From this directory, with the candidate's canonical KMX and fresh output filenames:

~~~sh
python orbit_multiplier.py fresh-orbits.json
python multiplier_price.py "$CANDIDATE_KMX" ../leaderboard_run/evidence/full_merit_replay.json ../leaderboard_run/evidence/projective_portfolio.json fresh-price.json
~~~
