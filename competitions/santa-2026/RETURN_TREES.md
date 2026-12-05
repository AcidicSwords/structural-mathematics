# Rooted arithmetic receiver trees

## Exact propagation and merge decomposition

Fix a nonempty attained base B of positive integers in [1,L]. Count only
new writes, not the already-paid base. A propagation gate has at most one
distinct operand outside B; a merge gate has two distinct operands outside
B. Persistent storage is assumed for the internal optimization. The actual
48-register schedule remains an independent realization condition.

Make a directed unit-edge graph: a symbolic root has an arc to every value
produced by a pair in B; a nonbase x has an arc to every new value produced
from x and a member of B, or from x twice. Attach the actual recipe to each
arc. The self-division x/x=1 can be omitted: a nonempty base can produce 1
directly with one write. Exits E are required nonbase labels.

A propagation-only trace can discard repeated writes and unused values.
Every retained nonbase vertex has one defining incoming arc, and actual
chronology excludes a directed cycle. The resulting rooted tree contains E
and has exactly one edge per write. Conversely every rooted tree gives a
legal persistent arithmetic trace. Thus the minimum directed Steiner tree
on this graph is the exact propagation optimum. This graph reduction does
not equate general arithmetic circuits with trees.

## Acquire the graph from first entry and re-entry

For fixed required output t and fixed a in B, possible moving predecessors
are t-a, t+a, a-t, ta, t/a and a/t, with positivity, exact divisibility
and the bound checked. Also include t/2 when integral and sqrt(t) when
an integer. Each retained arc is a genuine legal arithmetic instruction,
not a free square-root operation.

Given a budget h for non-exit helpers, first acquire all entries from
pairs in B, and all possible one-write propagation successors of exits.
The latter are conditional discovery anchors, not free values. In any
minimal rooted tree each helper lies on a path to an exit. Cut that path
at intermediate exits: each resulting segment has at most h helper
vertices between an entry and its next exit. Reverse acquisition from
the next exit to depth h, intersected with the entry set, retains every
helper on every such segment. Induction on remaining depth proves
the memoized join is exact. It can retain extra cyclic walks, which
cannot lead to a false witness because the induced graph contains only
actual arcs and the resulting tree is rooted. Every feasible tree with
at most h helpers survives. There is no dependence on the cardinality
of [1,L] except the bit cost of exact arithmetic. The worst-case number
of inverse states still grows exponentially in h; caps report UNKNOWN.

For n acquired vertices, m arcs and k exits, let F(v,U) be the minimum
rooted tree cost for exit subset U. For singleton U use shortest-path
distance; for larger U first minimize F(v,A)+F(v,U\A) over nontrivial
partitions, then take the reverse multi-source shortest-path closure.
An optimal tree either has a common initial path or branches into smaller
nonempty exit sets (an exit at its root contributes a zero-edge singleton).
Conversely, unions of the two trees and a common path give a feasible
rooted graph, from which an arborescence can be extracted with no larger
cost. This proves both inequalities and exact reconstruction. The
standard subset-Steiner DP costs O(3^k n + 2^k (m+n) log(n+1)) time
and O(2^k n + m) storage after acquisition. The state cap is explicit.

## Genuine interaction is a smaller composition problem

Fix one actual merge a op b = c, with a,b distinct and outside B.
For a split of the demanded exits into U and E\U, the candidate price is

    F(root, U union {a,b}) + 1 + F(c, E\U).

Take the minimum over splits and actual merge recipes, including the
zero-merge alternative. Remove the merge edge from any optimal once-only
trace with one merge. The remaining single-parent graph consists of
rooted trees at root and c. Operands a,b lie in the first tree by
chronology. Its actual split supplies a term no greater than its cost.
Conversely execute the first tree, the merge, and the second tree. Skip
already produced values in persistent storage. This attains all exits at
cost no greater than the candidate price. Hence the minimum is exact for
at most one merge on the supplied finite dictionary. The code tests this
separately; it is not an unrestricted acquisition of merge recipes.

The same proof generalizes to an ordered list of m actual merges: deleting
their defining edges gives unary components rooted at root and at the
m outputs. Assign every exit and every merge operand to a component,
with an operand assigned only to a root available before its merge.
Minimize m plus the sum of component Steiner prices over the assignments,
then over allowed merge lists. Concatenate root component and merge
components in chronological order, skipping already attained writes.
The two inequalities follow from decomposition and reconstruction.
The theorem separates exact shared propagation from the acquisition of
binary interaction cores. The general multi-merge algorithm and efficient
unrestricted merge acquisition are not implemented by this checkpoint.

## Source-bound exchange and measured evidence

For old helper omission U, close all retained numerical values from the
actual starts under every legal recipe. This is the attained base R, not
a grant of blocked downstream operands. Require every still-blocked
retained value as an exit. With |U|-1 available helpers the return-tree
solver searches for a strict saving in the restricted propagation model.
Keep all successful graphs, pass them to the existing physical allocator,
and replace a parent only after shorter physical replay. Requiring every
retained value and selecting a bounded omission family are explicit
restrictions. Failure is not global exclusion.

Tests: 1076 independent bounded propagation optimum comparisons and
105 independent at-most-one-merge optimum comparisons. In the public
scored_0649 boundary from Hansen0223/Santa_2026
(collaboration/exact-boundary/case.json, Git blob
a4ac6c24105545f4c0a8de6d57b2c7b6f863ecd2), the 29-write parent uses
four helpers 7,23,64,361. The automatic exchange over 14 candidate
omissions completed 9 eligible solves and finds a 28-write boundary
with helpers 64,442,471. No prior improved helper values were supplied.
The retained base contains 25 values including both starts, with exits
378,7065,8303. Acquire 469 vertices and 5647 directed arcs from 10678
joined reverse states; 3290 subset DP states give exact five-write
propagation optimum:

    442 = 884 / 2
    378 = 442 - 64
    471 = 442 + 29
    7065 = 471 * 15
    8303 = 7065 + 1238

The published case already had another 28-write boundary. An independent
local replay replaced the 29 boundary writes in its 119-write before
program, retained the other 90 numerical operations in order, and
allocated all 118 writes with a 37-live-register peak. The compact JSON
program SHA-256 was bf83d0beb9758f788981ba3c65c6327a46162220ef01d87936ae688d0fbd5567.
All old outputs except the three removed helpers were preserved.
This binds the stated public boundary, not a fresh official whole-corpus
score. Preserve the upstream attribution and Apache-2.0 source accounting
in that public case; no external parent CSV is redistributed here.

On the documented scored_0711 21-write row, all 88 eligible contiguous
cuts in the tested region-size/exit/helper budget completed, yielding no
improvement. A 30-second connected-cut search completed 12235 distinct
base/receiver/budget queries without improvement; it was not exhaustive.
Neither result proves optimality.

Use python tools/project.py run check-santa-return-tree, or add
--return-cuts 64 --return-helpers 3 --return-seconds 20 to the existing
coordinate_optimizer.py command. Source and exact reference tests are
the authority; this is a written proof, not a newly kernel-reviewed Lean
theorem. A full competition score still requires the official puzzle CSV
and a current legitimate public/team parent, followed by fresh metric replay.
