# Santa 2026 — The Elf Calculator

The current local portfolio uses 125,224 instructions. Seventeen scored puzzles have matching lower and upper bounds, including the 16-step optimum on scored_0892. [Proof and construction](../CONDITIONAL_OPTIMA.md) · [Organizer replay](certificates/certified_portfolio_replay.json)

Minimize the total number of arithmetic instructions across 1,000 puzzles. Each puzzle has its own starting values, target set and value limit. Kaggle replays every program. A single invalid program rejects the submission. All 1,000 puzzles count on the same leaderboard. [Competition](https://www.kaggle.com/competitions/santa-2026) · [Evaluation](https://www.kaggle.com/competitions/santa-2026/overview/evaluation)

Entry and team merger close on **January 21, 2027 at 23:59 UTC**. Final submissions close on **January 28, 2027 at 23:59 UTC**. Keep the organizer's puzzles and sample in this workspace's ignored `data/` directory. [Local setup](../README.md) · [Timeline](https://www.kaggle.com/competitions/santa-2026/overview/timeline) · [Competition rules](https://www.kaggle.com/competitions/santa-2026/rules)


## Joint coordinate acquisition — competitive search

Use the current official leaderboard leader as the competitive upper bound. A local retained portfolio is only a search seed and is not the leaderboard standard. The latest leader score was not accessible during the December 5 experiment.

The [coordinate optimizer](certificates/coordinate_optimizer.py) reverses the actual receiver demands of a candidate program to discover common one- and two-write helpers. It can retain neutral coordinate changes and replace multiple arithmetic cones together. The [support solver](certificates/support_bdd.py) computes the least rooted reachability fixed point of the selected grammar: for each optional value v, F(v) = X(v) AND OR over recipes (F(a) AND F(b)); starts are true. Minimizing the union of selected values across all targets charges shared helpers only once. Residual BDD functions on disjoint variable sets are minimized independently. This is an exact support optimum **only within the supplied grammar**, when the solver completes. Rootless cycles are not derivations. Caps and heuristic discovery/scheduling do not establish global infeasibility. Numerical support is not physical instruction count until register allocation and replay succeed.

Run against the freshest legitimate public frontier or team portfolio, not just the historical local candidate:

```sh
S=competitions/santa-2026/certificates
python "$S/test_support_acquisition.py"
python "$S/coordinate_optimizer.py" "$PUZZLES" "$PUBLIC_FRONTIER" "$RUN/candidate.csv" --workers 8 --passes 3 --group-cap 512 --node-cap 400000
```

Use an existing run directory and fresh output filenames. The optimizer retains the parent program unless a shorter physical replay passes; its JSON receipt binds the inputs and output by SHA-256. Independently replay the resulting CSV with the organizer metric before submitting. No leaderboard submission is performed by this tool.

Local checks: 650 inverse-operation comparisons and 280 exhaustive small-grammar comparisons; a constructed eight-target family acquired an unsupplied two-write common multiplier and fell from 16 to 10 legal instructions. On the retained large numerical fixture for scored_0470, the bounded acquisition scan did not find a shorter support. The actual incumbent CSV and complete current competition data were unavailable for this experiment. No official score improvement or universal optimum is claimed.

## Replay one puzzle

Number the 48 registers from 0 to 47. Load `starting_values` in order starting at register 0. The remaining registers start undefined. A target counts as soon as it appears, including at initialization. Overwriting its register preserves that credit. Targets may appear in any order. [Puzzle specification](https://www.kaggle.com/competitions/santa-2026/data)

An instruction `[op,i,j,d]` reads both defined source registers before writing to `d`. All three indices are integers in range and may coincide. The operators are `+`, `-`, `*` and `/`. Results must be positive integers at most `value_limit`. Subtraction requires the first operand to exceed the second. Division requires exact divisibility. Every instruction costs one, including any executed after all targets have appeared. [Official replay and scorer](https://www.kaggle.com/code/metric/santa-2026-metric?scriptVersionId=370791448)

## First proof obligation

Formalize a state as the register contents together with the **set of targets already seen**. For a well-formed puzzle and a parsed instruction list, prove that replay succeeds exactly when the list executes legally and covers all targets, and that its cost then equals its length. Each instruction writes one value, so a successful continuation needs at least as many instructions as there are distinct targets still unseen. The practice file gives this bound at initialization. The project's finite-plan proofs illustrate how to pair a feasible path with a lower bound. [Practice data description](https://www.kaggle.com/competitions/santa-2026/data) · [Checked plan certificates](../../docs/RESEARCH_PLANNING.md)

For a local example, start with `[2]`, target `{2,4,8}` and set the limit to 8. This program overwrites the same register twice.

```json
[["+",0,0,0],["+",0,0,0]]
```

The writes are 4 and 8. Two targets were initially unseen, so two steps are optimal. The host's public scorer was exercised offline on these cases with the same initial puzzle.

| Change to the example | Offline result |
| --- | --- |
| Use the displayed program | 2 instructions |
| Append `["/",0,0,0]` | 3 instructions, including the trailing write of 1 |
| Remove the final instruction | Rejected because 8 is missing |
| Append another `["+",0,0,0]` | Rejected because 16 exceeds the limit |

## Reproduce the baseline

The organizer's sample replayed locally on 2 December 2026 with **1,490,379 instructions across all 1,000 puzzles**. The metric's self-test also passed. The 200 unscored practice puzzles are the first comparison set for an independent interpreter. [Official metric](https://www.kaggle.com/code/metric/santa-2026-metric) · [Competition files](https://www.kaggle.com/competitions/santa-2026/data)

From this event folder with the competition environment active, pull the host notebook, export its code cell and run the same replay:

```sh
kaggle kernels pull metric/santa-2026-metric -p runs/reference-metric
python -c "from pathlib import Path; import json; p=Path('runs/reference-metric/santa-2026-metric.ipynb'); cells=json.loads(p.read_text(encoding='utf-8'))['cells']; p.with_name('metric.py').write_text('\n\n'.join(''.join(c['source']) for c in cells if c['cell_type']=='code'), encoding='utf-8')"
python runs/reference-metric/metric.py --solution data/puzzles.csv --submission data/sample_submission.csv
```

| Baseline input | SHA-256 |
| --- | --- |
| `puzzles.csv` | `b0c70d849eca078a0e1cf9a4f7b47fd40b7435663f6f84de6725f84724500428` |
| `sample_submission.csv` | `5b9d3ba58b58c6b3c158ba2e7cc98ae66994a0f21168c95e65297214e274ab5d` |
| Scorer code, UTF-8 with LF line endings | `05ada72c559386bdd4bf71cbc13c15a5546d53d12863294bd63276ec104eea97` |

The first optimization to prove is replacing a legal block with a shorter legal block. At the boundary, preserve the values and definedness of all registers the suffix reads before its first write to them, and retain every target already covered. These conditions suffice for the suffix to repeat its writes and complete the puzzle. Check the replacement's serialized byte limit separately.

The scored artifact is a UTF-8 CSV with exactly `id,program` in that order. Include each ID from `scored_0001` through `scored_1000` once. Serialize each instruction list as a JSON array and let a CSV writer quote the cell. Kaggle permits at most 4,096 instructions and 131,072 UTF-8 bytes per program cell. A shorter verified team program and its official Kaggle score are open milestones. [Submission format](https://www.kaggle.com/competitions/santa-2026/overview/evaluation)

## Exact affine grammar fibers

Use `python coordinate_optimizer.py ... --affine-charts 8` to enable the
source-derived affine route in the existing optimizer (the default remains
off for inexpensive runs). This does not create a second portfolio solver.

An integer chart assigns a_i+b_i*s to every value label, fixing all starts
and targets. Intersect the positivity and value-limit inequalities. A sum,
product or equality is an identity or has at most two exceptional integer
roots. Subtraction and exact division are reverse orientations of the sum
and product relations. Thus each exceptional integer and a representative
of the complement suffice for the entire *restricted* register instruction
grammar: coordinate collisions, legal instructions, starts, and target
labels agree, so any actual register trace confined to that dictionary
transports with unchanged length. This is not an unrestricted optimum.

First-entry slicing is stronger than constructing the full arrangement.
Let C be the constant values in the chart and R their least reachable
closure. Any trace either writes only C, or its first value v outside C
is a legal operation on two elements of R. Since v=a_i+b_i*s for a moving
label, its parameter is forced by an integer linear equation. The constant
dictionary plus these finitely many forced points therefore covers every
possible instruction cost in the chart, even for bounded registers and
recomputation. It does not imply that every forced point is feasible.

Acquire only the grammar relations on those points. Use one bit per point:
the validity mask of a relation intersects the attained masks of its
operands and unions into the attained mask of its result. Reverse the
sum/product relations and propagate coordinate coincidences, starting only
from the real input registers. Each bit is an independent least fixed point.
This gives exact persistent reachability; bounded physical lowering remains
separate. The optimizer uses actual target derivative columns to propose
two-port directions, rejects moving-by-moving multiplication and moving
denominators, and verifies every surviving affine coefficient. It ranks
reached dictionaries, tries exact support acquisition on selected candidates,
then uses existing register allocation and independent replay. A failed or
capped search is not a proof of physical impossibility.

Run `python competitions/santa-2026/certificates/test_affine_fibers.py --retained-row`.
Local reference results: 845 literal grammar comparisons, automatic
deformation of a constructed 10-write program to 5 legal writes, and a
199999999999999999-point parameter interval represented by 36 grammar
classes. On scored_0470, reconstructing a numerical graph from the
retained dictionary receipt (not the original physical trace) gives
43 two-port charts. The first eight yield 40297 first-entry points in total;
only the original numerical dictionary survives each closure. No shorter
actual competition program was found. This is a chart-expressivity test,
not an update to the leaderboard or a lower bound on unrestricted programs.

## Multiport cost-conditioned acquisition

The [deformation acquisition theorems](../../math/DEFORMATION_ACQUISITION.md) replace individual lines by integer lattice strata, derive collision and deletion-crossing conditions from actual arithmetic, and join separate lines at a common attainable helper. Enable `--multiport-charts 1 --slice-states 100 --entry-cap 100000` in the existing optimizer. All accepted changes still require physical register replay. The constructed joint fixture saves one of six writes despite 289 individually exhausted line dictionaries; the retained scored_0470 paired scan checks 77,131 collision candidates and finds no saving. The multiport scan is capped. No new competition score is claimed.


## Implicit arithmetic boundaries: acquire the universe from the cost condition

For a finite region R containing the actual starts and missing at least one
target, its boundary consists of all legal one-write results of pairs in R
outside R. If R is target-closed (no missing target is a one-write result),
the boundary consists solely of auxiliary integers. Every successful trace,
including bounded-register traces with recomputation, must write an auxiliary
in this boundary: take its first write outside R. Conversely if a chosen
auxiliary set hits every such boundary, its least rooted closure, allowing
the target values as outputs, cannot omit a target. Otherwise that closure
would be a separating target-closed region with an unhit boundary.

Consequently the minimum persistent auxiliary count is exactly the minimum
transversal of the target-closed separating boundaries. Add the number of
distinct noninitial targets to obtain the persistent write optimum. If a
physical trace attains this lower bound it is globally optimal on the machine.
When the whole witness fits 48 registers, retain every distinct value and
write in the order acquired. Otherwise scheduling and recomputation are
separate obligations.

The implicit solver never enumerates the full legal integer interval. Solve
the master over only acquired finite cuts. Its value is a global lower bound,
since any full feasible auxiliary set projects to a hitting set on the
acquired cut union. Replay a minimum transversal by exact target closure.
Either it attains the lower bound, or the actual failed closure gives a new
unhit boundary, introducing values if necessary. The finite uncapped
procedure terminates, but no efficient general complexity bound follows.
The exact master uses residual bitsets and coverage-column dominance. Two
values with identical current cut columns are equivalent only for the current
master; the next arithmetic boundary can separate them. No such quotient
permanently discards a legal integer. Each cut receipt contains its region,
so independent checking needs only finite arithmetic, not all integers.

If every old helper is indispensable in an incumbent numerical support H,
delete helper h and take its failed closure R_h. Its boundary intersects H
exactly at h. Every alternative support must hit that boundary. A strictly
smaller support omits more old helpers than the number of novel helpers, so
one novel helper must hit at least two of these private boundaries. This is a
necessary condition, not a sufficient repair. It is weak on the tested large
row: all 67,537 novel frontier values on scored_0470 hit multiple cuts, and
209 old helper cuts are private. A stronger next boundary must also require
a return from novel values to a missing old value. In any successful trace
omitting h, the first subsequent write in D minus R_h (D the incumbent
dictionary, and h itself excluded) uses at least one novel operand, and its
operands belong to R_h or the novel support. This gives a finite inverse
partner condition for a one-novel-operand return, and a pair equation for two
novel operands. The forward/private-cut test alone does not implement that
stronger acquisition.

Local tests of the implicit boundary solver: 180 independent exhaustive
small-domain decisions and exact cut/witness checks; actual scored_0676 (11;
targets 3,4,6,7; limit 14) optimum 6 from two acquired cuts, and scored_0883
(10; targets 6,9,11,13; limit 13) optimum 7 from five cuts. These are new
certificates of previously known optima, not new score gains. On scored_0711
(11,14; targets 1247,4131,10338,86536,158760,295704; limit 838842), use the
published 21-write witness as preference only:
https://github.com/Hansen0223/Santa_2026/tree/main/collaboration/puzzle-0711 .
The 300-iteration experiment returns UNKNOWN, lower bound 9 total writes,
and no shorter program. The 595-value fixed-pool recipe-variable experiment
is not a score measurement either. No complete current host dataset was
available. The companion Lean statement expresses abstract target-closed
reachability, not a kernel proof of the Python implementation or its costs.

Run `python tools/project.py run check-santa-implicit-boundaries`.
The existing portfolio optimizer accepts `--implicit-iterations 300
--implicit-seconds 20` (off by default), preserves the independent cut
receipt, and publishes a replacement only after the same physical allocation
and replay checks. A capped solver gives no optimality assertion.

## Rooted return trees

The [rooted arithmetic receiver construction](RETURN_TREES.md) acquires an exact multi-output propagation graph from first entries and inverse exits. A subset-Steiner solver shares intermediate writes, with explicit separation of true two-nonbase-operand merge gates. Use `--return-cuts 64 --return-helpers 3 --return-seconds 20` in the existing optimizer. The reconstructed scored_0649 boundary gives 29 → 28 writes through independently acquired 442 and 471; the full 119 → 118 local replay ties the older public result. No new leaderboard score is claimed.

## Last-interaction core acquisition

[Interaction core theory and proof scope](INTERACTION_CORE.md). The implicit bounded decision no longer needs a supplied numerical dictionary: peel the last interaction, derive one operand from the other and the output, and compute the joint suffix price for every acquired root. The three-helper, one-interaction route solves common-ancestor polynomial equations instead of expanding the second forward layer. Add `--return-merges 1` to the existing return-cut optimizer. Both prior scored optima (0676 and 0883) now have independently reproduced minimum interaction count one. No new official leaderboard gain is claimed.

## Coupled interaction quotient

[Joint core acquisition and two-root elimination](COUPLED_CORE.md) uses a canonical fractional-linear component chart, shared cycle root constraints, integer lattice/divisor domains and actual first-entry closure. The new unrestricted helper-budget route is `--return-joint` (omit `--return-merges`). It proves the entire published 25-value scored_0649 boundary optimum 28 independently, recovering the known witness; no new whole-portfolio score is claimed.


### Automatic internal incidence acquisition

The [JC.05–07 extension](COUPLED_CORE.md#jc05-causal-acquisition-of-internal-incidence-pencils) generates internal first-entry pencils and disjunctive cut constraints from actual starts, target obligations and the paid helper budget. It is integrated into `--return-joint`; large fixed dictionaries use transposed inverse obligations and differential closure. The source-only seven-write test acquires its own quadratic binary entry. The actual scored_0649 boundary exclusion is independently reproduced with 1,588 residual replays rather than 20,625 complete replays; local timing improved approximately 16x. This is a search improvement, not a new leaderboard result. Run `python tools/project.py run check-santa-incidence-acquisition`.


### Many-component causal families

[JC.08–10](COUPLED_CORE.md#jc08-simultaneous-causal-families-evaluate-the-closure-not-the-entry-order) eliminates entry chronology by lifting actual least rooted closure to sparse root-assignment supports. It then contracts the actual receiver factors through last-use existential elimination, retaining witness lifts and rejecting pair collisions. The eight-component arithmetic stress has 1,296 valid placements in 1,679,616 candidate worlds; the factored elimination retains only one other root at each bucket even when the complete receiver's middle-cut rank is 1,296. This is an acquired-chart compression result, not a competitive score. The known scored_0883 optimum is independently reproduced through the integrated many-root route. Run `python tools/project.py run check-santa-causal-families`.


### Receiver-directed factors and physical exchange

[JC.11–13](COUPLED_CORE.md#jc11-direct-receiver-factors-instead-of-conditional-closure) acquires only missing receiver crossing factors by inverse arithmetic, with exact factor contraction and lazy root-bank refinement. Fully acquired small banks use the direct cut route automatically. Optional `--receiver-exchange-seconds 20` tries one-value entry/return exchanges; all candidates must pass the existing physical allocation/replay gate and strictly reduce program length. The scored_0470 numerical exchange audit found 90 neutral dictionaries, but no new legal 239-write physical program. The constructed eight-component acquisition test saves work, not competition instructions. Run `python tools/project.py run check-santa-receiver-cuts` and `python tools/project.py run check-santa-neutral-exchange`.
