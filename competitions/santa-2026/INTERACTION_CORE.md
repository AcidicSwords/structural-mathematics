# Last-interaction acquisition and algebraic forks (IC.01–04)

Continue [rooted receiver trees](RETURN_TREES.md), [deformation acquisition](../../math/DEFORMATION_ACQUISITION.md), [relative first-entry closure](../../math/COMPOSITIONAL_RESIDUALS.md) and [integer attainment](../../math/INTEGER_ATTAINMENT.md).

## IC.01. Exact last-interaction factorization

Fix a nonempty attained base B. A unary operation uses an operand in B or two identical operands; every other operation is an interaction, relative to the same fixed B. Write C_m(E) for the minimum persistent write count with at most m interactions, and F(c,U) for unary propagation from B and c to U, with the unary test still relative to B.

For m>0 the exact minimum is the minimum of C_0(E) and, over legal interactions a op b=c and nonempty U subset E,

    C_(m-1)((E minus U) union {a,b}) + 1 + F(c,U).

Proof: in a shortest persistent trace remove repeated or unused writes, choose its last interaction, and partition the remaining unary steps between two carriers (one rooted in the prefix, the other in B union {c}). A unary gate enabled by their union is enabled in one individually, since either one operand belongs to their common base or both operands coincide. Partitioning preserves the union and total count. Move independent steps to the prefix. U consists of targets not attained by this prefix; it cannot be empty in a shortest trace. The prefix obtains both interaction operands. Conversely concatenate the realizing prefix, interaction and realizing suffix, skipping duplicate writes if appropriate. This proves the equality. Any independent base-only unary components can be assigned to the prefix. Consequently the rooted tree interpretation of F suffices in the minimum.

The new InteractionCore.lean contains candidate proofs of the unary partition, last-interaction factorization, shortest nonempty receiver, composition and the exact budget equivalence attain_succ_iff. Its actual status is determined by the pinned CI log; it is not a formal verification of the Python search or allocator. No admitted theorem or new custom axiom is introduced.

## IC.02. Implicit first/last entry join

Let k be the budget and h=k-|E|, counting distinct nonbase targets. A shortest trace uses at most h non-exit helpers. Its last interaction output c lies on a unary path to a target. Acquire reverse helper distance d(c), including c when it is a helper. Every possible core satisfies

    d(c) + [a not in E] + [b not in E] <= h.

When both operands are helpers, the earlier operand lies in the forward radius h-d(c)-1. Grant targets only for these optimistic acquisition layers, never free execution. For any fixed c and a, invert the four operations in both orders: b lies among c-a, a-c, a+c, ac, c/a, a/c, subject to positivity, exact integrality and bounds. Test the missing last layer by inverse incidence instead of materializing all forward outputs. For zero prior merges the forward unary distance is exact in the relaxed model; with earlier merges pooled forward layers are necessary relaxations. Both-exit operands give c directly from their finite pair set. Normalizing self-division x/x=1 to an available base self-division loses no optimum.

Each candidate root is charged its distinct helper roles (two operands and output when non-exits). Multi-source unary expansion within h, followed by reverse exit reachability, retains every useful suffix vertex in any shortest witness. On the retained graph compute one directed subset-Steiner table for all roots c and subsets U. The prefix is queried only when its mandatory write count plus one merge and exact suffix price fits k. Recursively solve its actual receiver with one fewer interaction, memoizing receiver/budget/count. With zero helpers, saturate unary target hits and branch on the produced target, not all recipes: same attained set and count gives the same future. This quotient is valid because the base is fixed and storage persistent. The standard directed Steiner subset method on an explicit graph is not itself new (Feldmann and Marx, DOI 10.1145/3580376).

Every shortest trace survives its actual last-core acquisition and suffix graph; the exact suffix price can only reduce the residual budget requirement, so induction on interaction count proves completeness when all subproblems finish. Every YES is an independently replayed rooted trace. Caps yield UNKNOWN, not NO. Acquisition never enumerates [1,L], but forward layers, inverse cones and subset/core alternatives may grow rapidly. No general polynomial-time bound is claimed. Physical allocation is separately necessary.

## IC.03. Common-ancestor contraction

For two unary paths from x to a,b, write a=N(x)/D(x), b=P(x)/Q(x). Without squaring these are fractional linear, regardless of path length. The four merge equations at c become, respectively,

    NQ + PD - cDQ = 0
    NQ - PD - cDQ = 0
    NP - cDQ = 0
    NQ - cPD = 0.

Without squaring the degree is at most two. With squares use the actual rational polynomial composition. Multiple equations in the same ancestor restrict to their common roots (or gcd); an identity supplies no numeric root bound. Integral root isolation recursively partitions signs of Delta p(x)=p(x+1)-p(x), which has lower degree. Constant sign of Delta p gives a monotone integer interval for p; two binary searches locate its sign transitions. This avoids factoring the constant and enumerating the integer interval. All candidate coordinates must replay all original intermediate divisions, bounds and recipes.

For at most three prefix helpers, zero prior merges, two non-entry operands necessarily form a fork from the third (first-entry) helper or a serial chain from it. Solve the fork equation in the common first helper, or the serial equation in the earlier operand and check its two-helper reachability. If one operand is a first entry, derive the other by inverse arithmetic and test entry/one-edge/one-intervening-helper acquisition. For h=3,m=1 this covers every last core without building the second forward layer. Identity equations retain the explicitly budgeted entry fallback. Rooted synthesis still rejects circular or unattained candidates.

## IC.04. Executed tests and workflow

Local checks on the exact Python blobs: 1796 budget decisions against independent forward-state search (47 interaction witnesses); 10000 exact integer-root comparisons plus a cubic with three roots in a 10^18-scale interval; 6508 relaxed three-helper incidences, 70 algebraically acquired non-entry candidates. Constructed target 143 from 2,3: 9=3*3, 11=9+2, 13=11+2, 143=11*13, four-write optimum with one interaction. Another test needs two interactions. Retained actual scored_0676 (starts 11, targets 3,4,6,7, limit 14) and scored_0883 (starts 10, targets 6,9,11,13, limit 13) attain unrestricted lengths 6 and 7 respectively, with minimum interaction count exactly one at those lengths; all shorter lengths and equal-length unary traces excluded. Actual values independently replayed on 48 registers. The integrated return-cut route replaces the seven-write unary scored_0676 construction by the known six-write price. Prior return-tree tests including scored_0649 pass. No new competitive improvement.

Two bounded connected-cut scans on the public scored_0711 21-write witness (Hansen0223/Santa_2026, collaboration/puzzle-0711): 170 completed/76 capped (32 seconds, up to two merges); 80 completed/39 capped (25 seconds, algebraic one-merge route). No improvement. These are not exhaustive certificates. The complete official puzzle CSV and current leaderboard portfolio were unavailable here, so no full organizer score was recomputed.

Run python tools/project.py run check-santa-interaction-core and python tools/project.py run lean-santa-interaction-core (after pinned Lean setup). Use --return-cuts 64 --return-helpers 3 --return-merges 1 --return-seconds 20 in the existing optimizer. Larger merge caps use the recursive general solver. Default remains the original propagation route. Only shorter physically replayed programs replace a parent.
