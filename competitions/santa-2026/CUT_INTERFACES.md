# Scheduling arithmetic through selected writes

Fix a finite acyclic graph of arithmetic recipes. Its initially distinct inputs occupy separate registers. Each remaining vertex produces a fresh value exactly once from its predecessors. Sources are read before the destination is written, registers are interchangeable, and the scorer credits a target immediately. A *protected write* is an operation at which register occupancy is being measured. All operations must execute in dependency order. Full register feasibility measures every write and the initial input count.

**Exact result.** Given a feasible order of $k$ protected writes, $k$ minimum cuts construct one execution attaining every protected write's conditional minimum occupancy simultaneously. Given only the set of $k$ writes, a subset dynamic program minimizes their peak occupancy using at most $k2^{k-1}$ cuts for $k>0$, plus $k$ cuts to reconstruct the schedule. Each network has linear size in the number of vertices and operand incidences. The unmonitored writes can have higher occupancy. [Implementation](certificates/cut_interfaces.py) · [Lean submodularity and uncrossing lemmas](certificates/CutInterfaces.lean)

## The boundary at one write

Include all inputs in every completed prefix. A prefix is a downward-closed set $I$ in the recipe graph. Write $C(u)$ for the immediate consumers of $u$. Define

$$ f(I)=\#\{u\in I:C(u)\setminus I\ne\varnothing\}. $$

If $p$ has just been written, none of its consumers has executed. The number of registers required at that write is $1+f(I)-[C(p)\ne\varnothing]$. One register holds the new destination. Every other counted value has a consumer strictly after the write. A value whose last read is at $p$ can donate the destination register.

For a set $S$ of earlier protected writes and a set $T$ of later ones, minimize this expression over ideals containing the inputs and $S\cup\{p\}$, disjoint from $T\cup C(p)$. Every feasible ideal can be scheduled up through $p$. Topologically order the ideal with $p$ last, then order its complement.

A source-side producer denotes an executed operation. For every operand edge $u\to v$, put an infinite-capacity arc from $v$ to $u$ to enforce predecessor closure. Add an auxiliary vertex $a_u$, a unit arc $u\to a_u$, and infinite arcs $a_u\to v$ for all $v\in C(u)$. The minimum extension of the cut charges one exactly when $u$ is inside and at least one consumer lies outside. Source and sink arcs pin the mandatory and excluded vertices. An integer greater than the number of inputs and writes suffices for infinity. The source-reachable residual vertices give the inclusion-smallest minimum cut.

## Why separate minima compose into one execution

The boundary function $f$ is submodular. The summand at $u$ is the modular membership indicator of $u$ minus the supermodular indicator that $\{u\}\cup C(u)$ lies wholly in the ideal. Sum over the vertices. This reasoning also applies to a nonnegative weight per vertex.

At successive protected writes the compulsory prefix grows. The excluded suffix shrinks after closing exclusions under descendants. If $A$ is feasible at the earlier write and $B$ at the later one, $A\cap B$ is earlier-feasible and $A\cup B$ is later-feasible. For instance, the later pivot lies outside the earlier ideal, so none of its descendants could already lie there. If $A,B$ minimize their respective problems, submodularity and optimality force the intersection and union to minimize theirs as well. Taking $A$ inclusion-smallest gives $A\subseteq B$. The correction for the pivot's destination is constant inside each minimization.

Use these nested ideals in sequence. Topologically order their successive differences with the newly protected write last in each difference. The next protected write was excluded from the preceding ideal. Each protected write then occurs at its own minimizing boundary. This applies the classical monotone minimum-cut principle to read-before-write register costs. [Topkis, *Minimizing a Submodular Function on a Lattice*](https://doi.org/10.1287/opre.26.2.305) · [Queyranne, *From Minimum Cuts to Submodular Systems*](https://www.euro-online.org/media_site/reports/EGM2016_MQ.pdf)

For a protected set $K$, let $c(S,p)$ be the single-write minimum with $S$ earlier and $K\setminus(S\cup\{p\})$ later. An infeasible cut costs infinity. Set $D(\varnothing)=0$ and compute

$$ D(U)=\min_{p\in U}\max\{D(U\setminus\{p\}),\,c(U\setminus\{p\},p)\}. $$

For each full permutation its conditional costs are attained together by nesting. Every execution induces one such permutation and pays at least those costs. This proves the recurrence for the protected peak. Taking $K$ to be all writes and including the initial input count gives the exact unrestricted width of this once-only graph. The algorithm is exponential in the number of protected writes.

**A two-write counterexample.** Start with 2 and 3 and require their sum and product. Each write, individually, can go last and then needs just one destination register. Whichever goes first must preserve both inputs and needs three registers. The exact per-write minimum depends on which other writes have to precede or follow it.

## The physical test on scored_0470

The published 240-step program has a first-definition graph with 239 writes. Its source order reaches 49 registers at 13 writes. Optimizing each of its 239 writes separately gives a maximum of 32 across the individual minima. Protect the 13 offending writes together. Retaining their original relative order, their simultaneous minima are $21,25,26,40,43,45,46,19,18,14,10,10,4$. Allowing all relative orders gives a protected peak of **33** after **2,868** flow calls in the subset search. The realizing full schedule in the receipt reaches **60** registers on unprotected writes. Santa permits **48**. [Source-bound schedule](certificates/cut_interfaces.json)

**The exact global minimum for this recipe graph is 49 registers.** Start with a protected set, realize its admissible order, and add unprotected writes whose realized occupancy exceeds 48. The resulting 25-write obstruction appears in the command below. For this set, a transition from $S$ to $S\cup\{p\}$ is permitted exactly when $p$ follows its required predecessors and $c(S,p)\le48$. After exhausting the transitions from 12,580 subset states and solving 93,350 cuts, the full set was unreachable. Every legal full schedule would induce such a path. The original once-only order attains 49, proving optimality over **all** dependency-respecting schedules of these 239 fixed recipes. A shorter competition program must change the arithmetic or reuse strategy. [Exhaustion receipt](certificates/cut_interfaces.json) · [Attaining allocator](certificates/first_write_width.py)

The executable independently enumerates every topological order of its tiny test graphs. It compares exact costs for 118 feasible prescribed orders and 28 freely ordered subsets. It also checks the two-write counterexample and rejects an order placing a descendant before its parent. To replay the scored example, use the official puzzle CSV and the certified portfolio with SHA-256 `3009b56f10ccc111db99b2d988aae162f32998a150b9d3872b0ea5afb4218b85`. With OR-Tools 9.15.6755 installed, run the following from the repository root using a fresh output path. [Input assembly](../COMPETITION_REPLAY.md)

```sh
python competitions/santa-2026/certificates/cut_interfaces.py "$PUZZLES" "$CERTIFIED_CSV" "$RUN/fresh-cut-interfaces.json" \
  --audit-flows --obstruction 19 34 51 55 58 59 62 71 82 94 96 100 112 \
  142 151 159 168 171 172 175 178 183 184 190 205
```

## A shortest program across all recipes on the observed dictionary

On scored_0470 let $V$ consist of the four starting integers and the 239 distinct output values of the incumbent. **Any 48-register program confined to $V$ needs at least 240 instructions.** The incumbent attains 240. Therefore every competitive shortening of this row must introduce a new integer. The argument allows every legal arithmetic recipe, any schedule and any recomputations within $V$.

For $a\in V$ outside the inputs, remove $a$ and saturate the remaining dictionary from the starts using all legal addition, subtraction, multiplication and exact division results. The closure misses an actual target for each of the 239 deletions. Induction on instruction count shows that every program omitting $a$ stays in this closure. Thus a program of length at most 239 would have to write every noninitial value *exactly once*.

Let $L_a$ be the same closure with $a$ deleted. Each $z\in V\setminus(L_a\cup\{a\})$ must follow the first write of $a$. A recipe that first produces $a$ must use two operands from $L_a$. Enumerate all legal such recipes, allowing either operand order and repeated operands. Intersect their operand sets. Each vertex in that intersection has to survive until $a$ reads it. The intersection may be empty. These two tests give **5,684 necessary precedence relations among noninitial values** and **448 forced physical operand incidences**, including inputs. A scheduling edge imposes order. Only a forced operand edge charges live storage.

Use the same cut construction on this relaxation. Add predecessor-closure arcs for all necessary precedence edges, and use only the forced reads to compute $f(I)$. At a protected write exclude all its necessary successors from the ideal. Every once-only program on $V$ gives a schedule of this relaxed system with at most its original register cost. A 31-write protected set rules out capacity 48, exhausting **54,253** subset states and **453,999** flow calls. The checker enumerates the arithmetic by two independent methods, verifies closure under all legal outcomes, verifies the transitive reduction, and checks an integral feasible flow and a separating cut of the same value on each call. It replays the attaining 240-instruction program on the organizer's arithmetic. [All-recipes checker](certificates/dictionary_width.py) · [Value list, deletion witnesses and decision](certificates/dictionary_width.json)

```sh
python competitions/santa-2026/certificates/dictionary_width.py "$PUZZLES" "$CERTIFIED_CSV" \
  "$RUN/fresh-dictionary-width.json" --audit-flows --obstruction \
  19 34 51 55 58 59 62 71 75 82 85 94 96 100 112 117 118 132 139 142 151 \
  159 168 171 172 175 178 183 184 190 205
```

## Which rows can improve without introducing a new integer?

For each of the 1,000 puzzles, fix its dictionary to the starts and every integer actually produced by the updated 125,222-instruction CSV. Give each noninitial value $a$ one bit column representing its deletion. For input vertices set every column. For each arithmetic relation $v=x\mathbin{\rm op} y$, add the intersection of the columns of $x$ and $y$ to those of $v$, clearing the column that deletes $v$ itself. Iterate to stability. Projecting onto the $a$ column gives exactly ordinary forward closure with $a$ removed, by induction on the number of updates and the fixed-point closure test. A value is indispensable when its column omits at least one target.

**The exact optimum in the product of these 1,000 fixed dictionaries is 125,222 instructions.** The official scorer validates the attaining CSV. The lower bound allows every legal arithmetic recipe, every register schedule and any number of recomputations using values in the respective dictionaries.

The bit-column calculation ran on all **125,221 deletion columns**. On 998 rows the number of indispensable noninitial values already equals the incumbent's instruction count. Scored_0470 contributes its proved length 240 after checking that its puzzle and entire sorted value dictionary agree with the earlier certificate. [Whole-corpus checker](certificates/portfolio_dictionary.py) · [Aggregate certificate](certificates/portfolio_dictionary.json)

On scored_0051 the 261-step incumbent produces 261 distinct noninitial values. Full-dictionary closure makes 260 of them indispensable. The only individually dispensable integer is **1,020**. Any solution of length at most 260 must therefore omit 1,020 and write each of the remaining 260 values exactly once. Rebuild the necessary precedences and compulsory operands after removing 1,020. A 35-write obstruction in the resulting optimistic schedule exhausts **67,307** subset states and **575,483** integral flow decisions at capacity 48. This rules out 260 steps and proves the row optimum of 261. The positions below refer to the reduced topological order recorded in the certificate. [Deletion witnesses, reduced order and decision](certificates/dictionary_width_0051.json)

A leaderboard score of **122,629** requires new integers on at least **12 different puzzles**. Let $L_i$ be the proved dictionary floor on row $i$, and $t_i$ its number of distinct noninitial target values. If at most $k$ rows may use new integers, the total is bounded below by $\sum_i L_i$ minus the sum of the $k$ largest $L_i-t_i$. This grants each changed row its full theoretical reduction to one instruction per target. For $k=11$ the bound is **122,704**. The $k=12$ bound is 122,479 and does not assert attainability. [Leaderboard](https://www.kaggle.com/competitions/santa-2026/leaderboard)

```sh
python competitions/santa-2026/certificates/dictionary_width.py "$PUZZLES" "$RUN/pinned-rebuild.csv" \
  "$RUN/fresh-0051-width.json" --id scored_0051 --omit 1020 --audit-flows --obstruction \
  116 117 125 140 141 143 121 174 175 180 176 186 118 110 111 122 123 159 \
  168 185 191 169 187 182 148 149 151 124 131 144 126 127 128 119 120
python competitions/santa-2026/certificates/portfolio_dictionary.py "$PUZZLES" "$RUN/pinned-rebuild.csv" \
  "$RUN/fresh-portfolio-floor.json" --workers 4 --leader-score 122629 \
  --row-bound "$RUN/fresh-dictionary-width.json" --row-bound "$RUN/fresh-0051-width.json"
```

## Searching outside the dictionary with two new arithmetic values

Let $n$ positive integers be available, with $n\ge1$, and require hits on $t$ distinct positive integers. Every value must lie in $[1,U]$. All written values can be retained. The four permitted operations are addition, positive subtraction, multiplication and exact integer division. An *auxiliary* is a produced value outside both the input set and all targets. **For fixed $t$, existence of a plan using at most two distinct auxiliaries is decidable constructively in $O(n^2)$ arithmetic operations and dictionary accesses.** Count arithmetic on $O(\log U)$-bit words at unit cost and use constant expected-time hash lookups for the corresponding expected runtime. Bounded physical registers require a separate allocation. [Executable witness and independent checker](certificates/two_helper_join.py)

Close the input set under target-producing operations, obtaining $B$. Monotonicity of the persistent model permits these hits to be moved to the front. Form the table $X$ of all non-target values attainable in one step from $B$. Write $A$ for the auxiliary values that can produce some target with an operand in $B$ or another target, or by self-use. For a fixed target and partner, the four operations have at most six oriented positive-integer inverses. The positive diagonal cases are doubling, squaring and self-division to 1. Since $B$ is nonempty, 1, when requested, is already hit in the initial closure. Thus $|X|=O((n+t)^2)$ and $|A|=O(t(n+t))$.

Discard unused helpers and choose the first auxiliary $x$ and second auxiliary $y$ in chronological order. Then $x\in X$. Close the targets after each helper. Three cases cover every useful program.

1. If $x\in A$, the first goal newly enabled after $y$ must use $y$ with an input, an earlier goal, itself or $x$. Hence $y\in A$ or it is an inverse partner of $x$ for a target. Test these choices, including all goals reached between the two helpers.
2. If $x\notin A$ and a goal reads $x$, the other operand must be $y$. Enumerating inverse partners of $x$ for each target includes that $y$. No goal can be newly enabled by $x$ alone.
3. If $x\notin A$ and no goal reads $x$, its only useful read makes $y$. All goals after the initial closure are then reachable from $B$ and $y$ alone. The first such goal shows $y\in A$. For each candidate $y$ that unlocks every goal, check a direct recipe, then solve its final equation against each member of $B$ or the diagonal. A candidate first helper must belong to $X$.

Each accepted plan is replayed from the inputs. Cases 1 and 2 inspect at most $|A|^2+6t|X|$ candidate pairs in total, apart from linear terms. Case 3 uses $O(|A|(|B|+1))$ further inverse lookups. After precomputing one-step recipes from $B$, all lookups with extra operands and all target-closure work per candidate cost a function of $t$ alone. This proves the bound and gives quadratic space for fixed target count. Balanced search trees instead supply a deterministic $O(n^2 \log(n+1))$ comparison bound for fixed $t$. The complementary exhaustive result excludes every program in the stated numerical model. For example, from 2 and 3, producing 5 and 6 lets their sum and product hit 11 and 30 in four writes. From 4 and 11, the chain $44,484$ unlocks 488 and 495. These examples exercise the joint-read and internal-chain cases.

For a fixed helper budget $h\ge2$, first close the targets and enumerate the chronologically first helper, with at most $O((n+t+h)^2)$ choices. Repeat $h-2$ times, accepting shorter prefixes that already suffice, and finish with the two-helper decision. At fixed $t,h$ this gives $O(n^{2h-2})$ arithmetic and dictionary operations. Each successful suffix is replayed after its actual prefix. At $h=3$ this is a quartic construction for finding replacements that the two-helper decision excludes.

The reference verifier's complete small-state graph supplies **7,642** exact decisions and checks all returned plans. On its fixed ten-input infeasible example, the repository's direct two-helper enumerator examines **1,038,649** forward operand pairs. The inverse algorithm examines **110** forward operand pairs and issues **603** inverse-equation queries. These counts measure the two kinds of work separately. The general use of inverse semantic functions in synthesis predates this calculation; the bound relies on the finite inverse equations and the two-auxiliary restriction. [Polozov and Gulwani, *FlashMeta*](https://www.microsoft.com/en-us/research/publication/flashmeta-framework-inductive-program-synthesis/)

On official row scored_0676 the single input is 11, the bound is 14 and the targets are 3, 4, 6 and 7. The returned six writes yield $1=11/11$, $2=1+1$, $4=2+2$, $6=2+4$, $7=11-4$ and $3=6/2$. The organizer's example uses sixteen writes here. The independently certified row optimum is six. On scored_0883 a two-helper search from 10 excludes every six-write solution for targets 6, 9, 11 and 13 under limit 13. Its seven-write witness attains the resulting lower bound. [Established row certificates](certificates/exact_santa.json)

~~~sh
python competitions/santa-2026/certificates/two_helper_join.py --self-test
python competitions/santa-2026/certificates/two_helper_join.py --inputs 2 3 --targets 11 30 --limit 100
~~~

## Reproducing the updated Santa score

Two published rows reduce the previous 125,224-instruction portfolio to **125,222**. The 189-instruction program for scored_0751 comes from alexchilton (CC0), credited in ishankarnick's version 800. The 104-instruction program for scored_0451 comes from goodpjw2008's version 616. The register theorem concerns scored_0470. [Frontier version 800](https://www.kaggle.com/datasets/ishankarnick/santa-2026-frontier-programs/versions/800) · [DAG-LNS version 616](https://www.kaggle.com/datasets/goodpjw2008/santa-2026-dag-lns-programs/versions/616)

With the certified portfolio from the preceding section, use the following commands. The assembler checks all three input digests and the final CSV digest. The fresh official scorer ran all 1,000 rows of both inputs and rejected an emptied copy of scored_0892. Retain the previous credit bundle, the current frontier's `sources.csv` and `CREDITS.md` and the two source attributions when redistributing the CSV. [Materializer](certificates/materialize_public_update.py) · [Actual scorer output](certificates/public_update_replay.json)

```sh
kaggle datasets download -d ishankarnick/santa-2026-frontier-programs/800 --unzip -p "$RUN/frontier800"
kaggle datasets download -d goodpjw2008/santa-2026-dag-lns-programs/616 --unzip -p "$RUN/dag616"
python competitions/santa-2026/certificates/materialize_public_update.py "$CERTIFIED_CSV" \
  "$RUN/frontier800/submission.csv" "$RUN/dag616/our_programs.csv" "$RUN/pinned-rebuild.csv"
python competitions/santa-2026/certificates/replay_portfolios.py "$SANTA_METRIC" "$PUZZLES" \
  "$RUN/fresh-public-replay.json" "$CERTIFIED_CSV" "$RUN/pinned-rebuild.csv"
```
