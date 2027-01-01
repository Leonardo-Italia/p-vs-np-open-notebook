# Recovering the cubic core from the compiled weights

The outer graph gadgets of the explicit compiler in [Note 13](13-guarded-parity.md#transfer-to-all-promises-at-once) are recognizable without their placement list. From the final integers alone, one can recover the cubic positive exact-one instance immediately before that compilation, with a bijection of witnesses. This is a polynomial-time **inverse on the image of this compiler**, not a decision procedure for the NP-complete class. In particular it does not yet recover the signed CNF or the underlying mod-three Tseitin constraint graph.

## An induced-pattern test

Read the two set-bit positions of each weight and build the selector graph. The numerical order is already specified by those positions. For a fixed template of width k test an interval of k consecutive columns for equality of its **induced selector edge set** with the template, ignoring the numerical edges and the two or four outgoing selector arcs.

Use the 16- and 22-column patterns of [Note 12](12-subcubic-alternating.md#planar-hardness-with-a-shared-matching), the crossover X and phase-zero end pin F of [Note 11](11-planar-bipartite-alternating.md#a-bipartite-crossover), and the Note 10 pin P and two-path swap S of [Note 10](10-bipartite-alternating.md#two-small-blocks). Reversing any path leaves its undirected template unchanged.

The accompanying checker exhausts these four groups: {16,22}, {X,F}, {X,P,S}, {P,S}. In each group two distinct occurrences cannot overlap. Put their left endpoints at 0 and s for each possible offset with overlapping intervals, in both template orders, skipping only the same template at the same start. The combined required edges either give degree greater than two or include an edge forbidden by one of the induced tests. There are 301 checks, each on at most the combined widths of the two templates. This is an edge-set test, not a heuristic based on finding a familiar non-induced path. The overlap check is verified in Lean ([Lean coverage](#lean-coverage)).

## Why erasing the outer blocks is unambiguous

1. **Undo the shared matching.** The intervals between the first and last singleton are tiled by the 16/22 patterns, and the next tile is unique. Contract each into one numerical column and one selector vertex. Interpret it in the outgoing direction on its bottom-to-top selector arc. The two port-complement conventions agree across every adjacent original wire by the original alternating phase. The four-row tables recover exactly the old arithmetic and give unique lifts. This strips the matching-overlap gadgets, not the numerical path.
2. **Undo the crossings.** The final 12 columns are the phase-zero F; remove them and connect its two selector ports. It imposes zero carry on its left, which is the ordinary final carry of the smaller instance. Remove every interval matching X and reconnect its two selector ports. Its carries are equal across the interval, unaffected by the selector transmission. In the exact compiler output a spurious X cannot meet a true X or F, by the overlap check. If it meets neither, its 18 numerical positions are all surviving old columns. When the true X and F are removed, the only potential change to the induced selector path on those 18 positions is an added edge between its two ends, since its interior degrees are already two. Adding that edge would make those 18 columns a separate cycle. The Note 10 cycle has more than 18 columns and stays one cycle, so no such edge appears. The putative X would then occur in the Note 10 graph. There every interval of 18 columns meets a P or S, since the non-gadget runs are only the consecutive matched core pairs of length two. This contradicts the {X,P,S} overlap check. Thus the raw scan finds exactly the true Xs, regardless of crossings per edge. No crossing coordinates or embedding are needed.
3. **Undo the cubic wiring.** In the resulting numerical line find all P and S patterns. True patterns appear induced and any other occurrence would either overlap one, forbidden by the check, or lie wholly within a run of at most two non-gadget columns. In numerical order the result has core pairs separated by P, then zero or more S and a final P. All these blocks force numerical boundary carry zero. On the selector side join the terminal wires of each P, and connect the starts to the *other* ends in each S according to the fixed ordered paths of Note 10. Identify the resulting wire components and retain each even–odd core-pair carry as a separate edge. These are precisely the residual incidences and perfect matching of the cubic source, by reversing the original pin and swap construction. No free component lacking core endpoints is introduced on the compiler image. At each even column the three bits are equal; at each odd column exactly one of its three bits is one. Eliminating the equal bits at even columns yields the cubic positive exact-one instance, with its variables and clauses relabeled by numerical order.

The template tests take a constant number of adjacency operations per column. The remaining graph work can be done by scans, cycle traversal and connected components on graphs of linear size in the column count, after decoding the integers. The decoding claim assumes the explicitly specified compiler, including the final cap and the fixed templates. It is not a recognition or complexity claim for an arbitrary graph with the same layout promises. For a checked reduction outside that image, one must also validate the numerical phases, port connections and boundary profile before concluding equisatisfiability, or return unknown.

The checker repeats the induced-pattern conflict test and performs 180 structural round trips of the two outer layers on randomized selector orders and block placements (1,051,966 columns in total, largest 10,566). It does not assert planarity of those test placements or re-prove the arithmetic tables. Their compatible boundary signatures are established in the cited notes. This result identifies the next actual obstacle for the proof-hard family: after the physical gadgets have been removed, can the exact-one verifier and Boolean clause expansion also be inverted or bypassed by a verifiable nonlocal statistic? Solving arbitrary recovered cubic instances remains NP-hard.

## Optional numerical pins on matched core carries

A small extension recovers **prescribed values of cubic variables**
from the weights, even when the ordinary unpinned decoder returns
unknown. Use the same compiler, but before planarization insert
any number of the Note 11 straight pins at the gap between a
matched variable column and its own clause column. Use the
ordinary 16/22-column shared-matching step afterwards. These
are Note 11 carry pins, not additional Note 10 wiring blocks.

After undoing the shared-matching tiles, remove the transparent
crossings and the final cap as before. In the numerical line that
remains, recognize each internal straight-pin template (both
carry settings); contract its selector path and keep its forced
numerical carry at the corresponding gap. These deletions preserve
relative numerical parity, since every deleted block has even
width. At phase one, complement both the selection and carry
bits in the local equation to exchange the two required carry
settings while preserving selector equality. Several pins at
one gap must impose all their values, so opposing values remain
opposing units, rather than one silently overwriting the other.

The local distinct-overlap test extends to the five patterns
consisting of the Note 10 pin and swap, the crossing, and the two
straight pins. The same no-spurious-crossing argument applies:
before planarization, an interval of eighteen surviving columns
cannot avoid all wiring blocks and optional pins. After deleting
the crossings, the same test identifies the optional pins without
an insertion manifest; the original Note 10 wiring remains.
At a matched core gap the carry is exactly the variable bit:
at the even column, with incoming carry zero and target zero,
the two selector bits and the matching carry coincide. Thus
contraction gives a bijection with cubic exact-one satisfying
assignments **subject to the returned unit pins**. The cubic
instance alone would not have the same witnesses. A pin at any
other kind of gap is deliberately rejected by this decoder.

[Implementation](parity/mod3_pinned_weights.py) and
[checks](parity/mod3_pinned_checks.py) use exact boundary counts
at both phases, all 630 pattern-overlap cases, and seven physical
fixtures up to 12,450 columns with verified planar shared-matching
layouts. The pinned interface reads both integers and sparse bit
positions and the edge order is scrambled by reversed traversal
and a rotation. In a three-variable control the decoded unpinned
core has three assignments; forcing true retains one and forcing
false retains two. Two variables forced true, or opposite values
on one variable, retain none. A pin inside a wiring block is
rejected. The finite counts are from direct enumeration of the
decoded core with the supplied units; the arithmetic tables and
composition, rather than enumeration of all physical subsets,
give the witness correspondence. This extension is separate from
the unpinned Note 18 proof search and does not decide the general
class.

### Pins inside the old wiring blocks are still unary

Allow the same optional straight pins also at interior gaps
of the canonical Note 10 wiring blocks, before the crossings
and shared matching are applied. The inverse now returns units
or an immediate contradiction for all these pins, without
introducing a new interaction between source variables.

Here are the exact carry traces that explain this. Number the
gaps of a twelve-column block from 0 to 12 in numerical order.
For the Note 10 pin, let a be its through-wire bit. Gaps 3, 5,
and 11 have carries a, 1−a, and 1, respectively; the rest
have carry zero. For the Note 10 swap, let a and b be the
bits at the starts of its two listed selector paths. Gap 3
has carry a; gap 5 has carry 1−a; gaps 7, 8, 10, and 11
have carry b; gap 9 has carry one. Every other gap is zero.
In particular, although the swap routes two wires, no carry
in its canonical arithmetic realization depends on both bits.
These traces use the phase-zero Note 10 blocks; the separately
inserted straight pins are interpreted in their actual phase
as above.

To label the traces, follow each residual incidence from a
core clause to its core variable through the recovered pin
and swap port pairing. Record the reached variable at every
traversed terminal, including terminals on both sides of a
swap. The same check as the ordinary inverse makes each
terminal belong to just one such incidence. At a requested
gap pinning a constant is either redundant or inconsistent;
pinning a literal fixes that labeled variable. Intersect
multiple masks on the same variable. These tests are in
addition to the matched-pair and inter-block boundary checks.
The bijection follows from the same unique block lifts: the
new constraints keep exactly the lifts whose carry traces
match the optional pins.

[The decoder](parity/mod3_restricted_weights.py) builds the
traces by replaying the unique internal word for each accepted
boundary row. [The check](parity/mod3_restricted_checks.py)
asserts the entire exact traces and compares the constrained
cubic count to an independent search using only numerical
full-adder relations on the old column graph and supplied
carry positions. Eighteen physical shared-matching fixtures,
up to 23,718 columns, agree with that search after blind
decoding, including two-variable and conflicting pin requests.
The numerical oracle runs before planarization; it is not
enumeration of all final physical subsets. No claim is made
about arbitrary interior pins in newly inserted crossover or
shared-matching tiles, or about solving the remaining cubic
problem.


## A partial decision procedure for the decoded pinned core

The pinned inverse also gives a direct, incomplete decision
procedure. Initialize the Boolean variables with the decoded
masks and keep a queue of all exact-one triples. A triple with
one known true entry forces the other entries false. A triple
with no true entry and one unassigned entry forces that entry
true. Two true entries, or three false ones, give a conflict.
Enqueue only incident triples after a new assignment. There
are only linearly many such visits in the decoded incidence
list, since each variable is assigned at most once and each
visit inspects three entries. This bound is for propagation,
not the cost of the numerical inverse.

A contradiction comes with the triples used to force values and
the final conflicting triple, or a zero mask. A separate checker
enumerates the compatible one-hot words at each inference.
Satisfiability is reported only with a full assignment checked
against every triple and mask. Any undecided case, including an
unrecognized physical encoding, returns UNKNOWN. No separate
assumptions on the cubic input or use of the signed quotient in
Note 18 are required.

The [fixture](parity/mod3_pin_decide_checks.py) has six cubic
variables and two solutions without pins. Pinning only the
second carry to zero makes it unsatisfiable, but the procedure
returns UNKNOWN. Adding a pin of the first carry to one
exposes the same contradiction in four forced assignments.
Changing the second pin to one makes the pair satisfiable.
Both carries are inside old wiring blocks, not the matched-core
carry. For each of seven physical instances, up to 28,698
columns, the status was checked against independent numerical
full-adder search before planarization. Sparse columns in
reversed order and streamed dense integer weights agree.
A further 146 generated cubic controls and mutations of the
contradiction trace exercise [the checker](parity/mod3_pin_decide.py).
This is a way to use information recovered by the inverse, not
a decision procedure for arbitrary cubic cores or general SUBSET SUM.

### Matching after coalescing residual rows

There is a useful obstruction to applying the classical size-two exact
cover reduction directly. In the cubic compiler every unassigned variable
still has all three incidences after exhaustive one-hot unit propagation:
a row with a fixed one cannot contain any unassigned variable, and fixed
zeroes do not remove incidences of other variables. Thus deleting satisfied
rows alone never creates a nonempty two-incidence residual.

Instead, identify **identical simplified rows** first. This preserves
solutions but can lower degrees. If each remaining variable now appears in
at most two distinct rows, put a vertex at each row and an edge between
the two rows of every twice-occurring variable. A once-occurring variable
allows its row to remain unmatched. Parallel edges can be represented by
one edge and one representative variable. Take two copies of the simple
graph and join the copies of each optionally unmatched vertex. A perfect
matching of this doubled graph projects onto valid choices in either
copy: crossing edges are precisely singleton choices. Conversely, mirror
any valid matching of the mandatory vertices and use the copy edges at
its unmatched vertices. This is a polynomial decision step by classical
[general-graph matching](https://twiki.di.uniroma1.it/pub/Calcolabilita/WebHome/J.Edmonds.pdf),
not a new matching algorithm.

In the regular cubic source there is a further restriction: if a row
of the simplified system occurs with multiplicity m, a variable appearing
in that row alone requires m=3; two different incident rows must have
multiplicities summing to three, hence one and two. Thus the original
two-incidence edges after deduplication are bipartite, and any multiplicity
three row has only singleton choices. The implementation uses the more
general doubled graph and does not rely on the multiplicity argument.

A satisfying assignment is checked against every original row and pin.
For an impossible matching instance, a set S with more than |S| odd
components in the doubled graph minus S certifies failure: each odd
component would need a separate partner in S. The implementation finds
such a set using the Gallai–Edmonds exposed-vertex partition and checks
the odd components without rerunning the matching solver. Larger-degree
residuals are left UNKNOWN, including the earlier one-pin negative fixture.

This decision step strictly extends propagation on the physical image.
The positive control leaves the four distinct row constraints of
K(2,2), with two perfect matchings. The negative leaves K(2,3) with the
two left rows occurring once and the three right rows occurring twice;
each free variable has three original incidences. Both controls have
two variables pinned to zero on matched core carries before planarization.
Propagation alone returns UNKNOWN on both. The matching test decides both
from the final sparse or integer weights, with 32,862 and 50,782
columns respectively, and independent pre-planar full-adder search
confirms the counts 2 and 0. No result here concerns the unrestricted
compiled image or P versus NP.

Code: [matching](parity/mod3_pin_matching.py),
[checks](parity/mod3_pin_matching_checks.py), with NetworkX.

### One blind split before the matching test

The earlier one-pin negative instance can be decided without a second
physical pin. After decoding, try both values of a single free variable
as complementary assumptions. A witness from either branch suffices
for SAT; two independently replayable refutations of the two assignments
suffice for UNSAT. If no variable yields a witness or two refutations,
retain UNKNOWN. This tries at most twice as many calls of the polynomial
propagation-and-matching subsolver as there are free variables, plus an
initial call. The fixed budget here is one split, not unconstrained
branching and not an upper bound on the number of splits that general
instances need. This is the size-one case of the classical
[strong-backdoor idea](https://ijcai.org/proceedings/2003/167).

A useful selection heuristic is to try a variable v early if two distinct
residual rows are R and R union {v}. Fixing v to zero coalesces them;
fixing it to one forces all variables in R to zero through the larger
row, contradicting the smaller row. The implementation uses this to
order candidates, but checks both branches by the same certificate code.
It neither treats an unknown branch as false nor uses the original
generator's variable names to select a split.

Three controls decoded from actual weights were UNKNOWN without the
split. The old internal pin at gap 61 now gives two propagation
refutations (26,202 columns). Retaining only one of the two physical
pins in the K(2,2) fixture gives a satisfying assignment (29,742
columns; independently two solutions). Likewise the one-pin K(2,3)
fixture yields a matching obstruction in one branch and a propagation
refutation in the other (47,662 columns; independently zero solutions).
That last example shows a split whose leaves use different certificate
types, not a separation from every possible propagation-only split.
Dense integers and reversed sparse pairs agree on decisions, though
they need not return identical certificates. The certificate verifier
checks the matching obstruction and propagation trace under the
respective complementary assumption.

Code: [one split](parity/mod3_pin_split.py),
[checks](parity/mod3_pin_split_checks.py).

### A connected separation from all single propagation splits

There is a family where the matching rule refutes the decoded instance,
while no choice of one variable followed by one-hot propagation can
refute both branches. The construction below specifies the post-pin
incidences; all input rows before pin substitution are cubic and every
input variable occurs three times.

Start with a block of four left vertices, five right vertices (numbered
0 through 4), and twelve edges. The right endpoints, in the order of
the three incidences of each successive left vertex, are
(1,4,0; 2,4,3; 3,0,1; 3,4,2). Repeat the block k times and redirect
each first edge to right vertex 1 of the previous block, cyclically.
The graph is connected: removing the first edge does not disconnect one
block (the alternate path is L0–R4–L1–R3–L2–R1), and the redirected
edges link the blocks. Impose one exact-one row on each left vertex and
two identical constraints on each right vertex. At a right vertex of
degree two, use a separate zero-pinned variable in each copy to fill
out its triple. Within a block share those two padding variables across
its three degree-two rows. There are 14k variables and 14k triples,
all still cubic. After pins and row coalescing, a matching would have to
cover all 4k left and 5k right vertices, which is impossible.

For the propagation separation, the checker verifies finitely many
one-block templates. A template is a partial assignment with a surviving
one-hot completion in every row and with both local values still possible
for every unassigned variable in each of its incident rows. Thus propagating
inside the template cannot create a conflict. For each of the twelve
possible split edges in a block, at least one branch extends to a template.
There are also templates with the first edge set to either zero or one,
and the all-free edge template with only the padding zeroes. Put the
split template in its block and repeat the appropriate boundary template
in every other block, matching the first edge's state (zero, one, or
unassigned). Redirection exchanges equally constrained first-edge
positions, so local row stability is unchanged; rotations cover a split
in any block. This proves the claimed all-single-split failure for every
k, without extrapolating from a finite-size search over the family.

If k is divisible by three, the bare row equations with the pins are
also consistent over F3. Orient edges from left to right and negate
right equations. Demand is +1 on the left and -1 on the right, with
total -k = 0 in F3. Route the demands along any spanning tree by leaf
elimination; the root equation follows from total balance. Duplicate
rows and zero padding do not change this. This only rules out a
contradiction by linear combinations of those equations, not stronger
affine derivations with additional consequences.

The checker builds the k=1 and k=3 instances with pins before
planarization, decodes the final weights (61,846 and 280,086 columns),
replays the matching obstruction and checks every single split against
the decoded rows. For k=1 it also independently checks the numerical
pre-planar full-adders and the dense integer input. This separates these
specific procedures on the compiler image, not all propagation-based
search or all algorithms. [Reproduction](parity/mod3_pin_matching_separation.py).

## A connected separation from iterated failed-literal propagation

The preceding construction lets at least one branch of each split survive. The
following slight enlargement lets **both** branches survive for every initially
free variable, so even repeated failed-literal propagation cannot make a first
deduction. The matching test still refutes the family without any split.

Use six left and seven right vertices per block, with right endpoints in
left-vertex order
`(4,2,6; 0,6,5; 2,5,3; 6,3,1; 1,5,4; 3,0,4)`.
Duplicate each right row and use one zero pin per copy at its three degree-two
vertices. There are 18 free variables, two pins, and 20 cubic rows per block.
In the cyclic lift redirect the first edge of each block to right vertex 4 of
the preceding block. Removing that edge from one block leaves it connected,
so the lift is connected. A perfect matching would select both 6k and 7k
edges, which is impossible. When 3 divides k the unaugmented row equations
with pins are compatible over F3, by the same tree elimination as above.

For each of 36 pairs (edge, value), the finite checker computes a stable
one-block partial assignment and checks stability directly by enumerating the
three one-hot words per row. Take the template for the requested literal in
its block. In all other blocks take the seam-edge template for its seam value,
or the pins-only template if that value is unknown. Every block then sees
the same seam status (0, 1, or unknown) as before the lift. Local stability
therefore holds throughout the lifted graph, with the requested literal set.
The pins-only state itself is stable. Thus no failed literal exists at the
start, so iterating that deduction rule does not help. This concerns unit
propagation plus one temporary decision at a time; it does not rule out
nested probing or more general proof systems.

The checker tests all 36 template orbits through 30 blocks, exhausts the
one-block Boolean assignments, and checks physical one- and three-block
instances at 118,702 and 468,654 columns from the final weights. In each
physical case it replays the matching obstruction and checks both polarities
of every decoded free variable.

### Two adaptive decisions still need not suffice

There is another connected cyclic family in which matching refutes the pinned
instance but no decision tree with at most **two adaptive decisions on any
root-to-leaf path**, using exact-one unit propagation at each node, refutes it.
This is a fixed-depth separation and not a lower bound against arbitrary
branching, stronger inference or general SAT algorithms.

Keep the six-left, seven-right block construction above but change the right
endpoints to `(6,1,4; 1,3,5; 6,5,2; 4,3,0; 3,4,0; 2,5,6)`,
with the first edge redirected to right vertex 6 of the preceding block.
Deleting the redirected edge from the block leaves it connected. Thus the
lift is connected, retains the matching obstruction 6k versus 7k, and again
has consistent original equations over F3 when 3 divides k.

For every first edge a, the branch a=0 has the following property: for every
second edge j, at least one choice of j's value extends to a propagation-stable
partial assignment. The companion checker verifies this on all 324 pairs in
one block and all 324 ordered pairs with the first edge in block 0 and the
second in block 1 of a two-block ring. It verifies the witnesses by testing
all one-hot possibilities in each row, independently of the routine that
finds them. Both seam values, and the unknown seam status, have stable
one-block templates.

To pass to an arbitrary ring, retain the one or two blocks bearing the
decisions. Use the corresponding finite witness on those blocks. The link
from the outgoing seam of each marked block to the preceding marked block
has a definite status (0, 1, or unknown) in the witness. Insert any intervening
unmarked blocks using the one-block template with that same status on both
of its seam ends. This does not change the local facts at any marked row and
all inserted rows are stable. Thus no second choice can refute both its
children in the a=0 branch, even if the second variable is chosen based on
the results of earlier propagation. This argument also covers an already
fixed second edge by taking its fixed value.

The physical checks decode final weights at 157,522 and 432,782 columns,
replay matching barriers, and test every first split and every eligible second
split directly on the decoded system. [Checker](parity/mod3_pin_two_split_separation.py).

### Count the triples that must be selected, not the available triples

After propagation and coalescing, classify residual rows by multiplicities 1,
2, and 3. Every free variable still has three incidences in the original rows.
Hence a variable with one residual incidence lies alone in its
multiplicity-three row component (there may be several such variables in that
row); a variable with two incidences joins multiplicities 1 and 2; and a
variable with three incidences touches only multiplicity-one rows. Decompose
the resulting incidence graph into connected components. Resolve each
multiplicity-three row by picking any one incident variable.

In any other component let (L) and (R) denote the row sets of multiplicity
1 and 2. Exactly (|R|) pair variables must be selected to cover all rows in
(R); those cover (|R|) rows in (L) as well. Every selected triple covers
three rows of (L), so their required count is
`q = (|L| - |R|)/3`. If this is nonintegral, negative, or exceeds the available
triple count, that component is impossible. Otherwise enumerate just the
size-q sets of pairwise disjoint triples in that component. Delete their covered
rows and their incident pair edges, and check if the remaining bipartite graph
has a perfect matching. A successful choice gives an exact cover. Conversely,
every cover determines one of the enumerated choices and a perfect matching
of the remaining rows. The enumeration is a proof of failure when each
eligible choice has a Hall witness; an output verifier regenerates the
choices and checks the Hall inequalities without computing matchings.

This gives polynomial time for each fixed maximum q, with a sum of
`binomial(number of triples, q)` matching bounds per component, not a product
over components. In particular q=0 uses one ordinary bipartite matching
even if many triple variables are present; q=1 uses at most one matching
per available triple. The exponent in this bound depends on q: it does not
prove fixed-parameter tractability, nor does the decoder or solver handle
all instances of the underlying decision problem.

The [solver](parity/mod3_pin_deficit.py) and [checks](parity/mod3_pin_deficit_checks.py)
verify 80 q=1 and 450 additional cubic fixtures by exhaustive Boolean search.
Two q=1 cases that the no-triple matching solver leaves undecided were checked
from their final weights, including reversed sparse and integer encodings:
SAT at 64,674 columns, UNSAT at 70,794 columns. The checker rejects omitted
or invalid Hall witnesses.

### Connected examples with deficit one and arbitrarily many candidates

The preceding bound is not restricted to components with a bounded candidate
list. Here are both SAT and UNSAT connected families with deficit one and
(4+k) candidate triples for (k) added blocks. The construction is at the
cubic-core level; the tests below also check two compiler images.

Start with a six-left, three-right base with four triple variables and a
marked pair edge. Use a SAT base whose solution leaves that edge unselected,
or an UNSAT base; both tables are in the checker. A neutral block has six
left and six right rows, with one triple on the three outer left rows.
Three inner right rows have only three possible left neighbors, namely
the inner left rows. Its marked pair goes from an inner left row to an
outer right row. Remove the marked pairs and cyclically redirect their
right endpoints around the base and the neutral blocks. This preserves
all incidence counts. Each neutral block remains connected after removing
its marked pair (each inner and outer cycle is connected, and two other
pairs cross between them), so the cyclic joins connect the entire
construction even if removing the base pair splits the base.

In any solution each block's three inner right rows must use up all three
inner left rows, forcing its outgoing pair to zero. Within that block,
let (t) be the number of selected triples and (i) the incoming pair
indicator. The internal selected pairs count as (6-3t) on the left,
and as (6-i) on the right, so (i=3t). Hence neither the incoming pair
nor the local triple can be selected. The base is therefore solved with
its marked pair unselected. Conversely, any such base solution extends
by taking an internal matching in each block. There are exactly four
extensions per added block (independent choices on the two cycles).
This gives a connected family with (q=1) even as the candidate set
grows; it says nothing about whether the same algorithm is fixed-parameter
tractable for arbitrary (q).

The [checker](parity/mod3_pin_deficit_connected.py) runs both families up to
64 added blocks, confirms connectivity **after** propagation and coalescing,
checks counts for up to two blocks by independent exact cover, and decodes
and decides the one-block SAT and UNSAT instances from 173,730 and 170,790
physical columns respectively. Reversed sparse and dense integer forms agree.

### Prune triple candidates with one right-saturating matching

First find a maximum matching of the pair graph. If it does not saturate
the right rows, deleting left rows via triples cannot help. Alternating
reachability from unmatched right rows then gives a right Hall deficiency:
some set has fewer neighbors than members. Otherwise start from every
unmatched left row and follow edges left-to-right and matching edges
right-to-left. Let U be the unreached left rows. Every row of U is matched.
Let S be their matched right partners. Then the neighborhood of S is
exactly U: a reached neighbor of a right row in S would also reach that
row's matched partner. Thus S is Hall-tight and every solution uses every
row of U for a pair. Discard any triple meeting U before enumerating.
This U is independent of the chosen matching. A reached left row is
either already unmatched or can be made unmatched by flipping a shortest
alternating path from an unmatched left row.

The verifier recomputes the neighborhood of the supplied right set and
checks tightness (or strict deficiency). A pruned Hall certificate must
still cover each disjoint choice among the remaining candidates. Legacy
certificates can still be replayed. The filter does not change the
worst-case parameterized bound: use the same sum of binomial bounds with
the surviving counts instead. This is a use of the standard alternating
path and Hall arguments for these compiled cores.

At 64 added blocks the filter removes 65 of 68 candidates in both
connected families above. It leaves three candidates at every tested
nonzero block count; the SAT case still has a witness and the UNSAT case
requires only three per-choice Hall witnesses. The [checker](parity/mod3_pin_hall_checks.py)
compares both solvers against exact enumeration on 530 small controls,
checks a connected right-deficiency fixture and rejects tampered
certificates. It also checks the same 173,730- and 170,790-column SAT and
UNSAT instances directly from their physical weights, in reversed sparse
and dense integer form.


### A randomized fixed-parameter algorithm in the number of selected triples

The exhaustive solver above is XP in the selected-triple count `q`. On the same decoded cubic-core scope, there is a one-sided randomized decision algorithm with time and space `2^{O`q`} poly(N, log(1/ε))` for error at most `ε`, where `q` is the maximum over residual components and `N` is the encoded input length. A returned YES has a deterministic certificate. The randomized decision version returns NO when it finds no witness, with the error bound below; it does not certify NO. The prototype returns UNKNOWN instead of presenting a failed trial as an exact NO. This applies a known representative-set technique ([Fomin, Lokshtanov, Panolan and Saurabh](https://arxiv.org/abs/1402.3909)) to the pair/triple residual, not a new general representative-set theorem.

For one feasible-count component write `d = |L| − |R| = 3q`. Make a matrix `A` with rows `R`, columns `L`, and an independent uniform field element in each allowed pair position (parallel pair choices need only one entry). If `A` lacks full row rank, this trial returns no witness. Otherwise let the rows of `B` be a basis of its right kernel. For `T ⊆ L` of size `d`, the columns `B_T` are independent exactly when `A[L∖T]` is nonsingular: the kernel projection to coordinates `T` is injective exactly when there is no nonzero vector supported in `L∖T` in the kernel of `A`. Both the projection's domain and codomain have dimension `d`. Nonsingularity implies a matching by the determinant expansion.

For each allowed triple take the exterior product of its three columns of `B`. Starting with the scalar 1, keep a basis selected from the products of `j` triple vectors in exterior degree `3j`, storing the actual triple IDs of each basis element. To form the next basis, extend each retained vector by each triple vector and discard linear dependencies. This preserves the span by linearity in the first factor of the extension; a repeated column, including an overlapping triple, gives zero automatically. Nonzero degree `d` yields `q` disjoint triples and a complement matching, recovered separately in the graph. The exterior spaces have dimensions `binom(d, 3j)`; explicit bitmask coordinates and ordinary elimination already give the claimed single-exponential bound. Propagation, the row-count test and the previous Hall preprocessing may precede this step.

On a YES component fix the triples of one actual solution. The determinant of its square pair complement is a nonzero polynomial: distinct perfect matchings yield distinct square-free monomials with coefficient (+1) or (-1). Its degree is `|R|`. The chance of zero at a uniform independent sample is at most `|R| / |F|` by the polynomial identity bound. Its survival also guarantees full row rank. Summing over the fixed YES component witnesses gives failure at most `Σ |R| / |F|` for the full input, regardless of how many other candidate choices exist. A sufficiently large binary extension field gives a polynomial bit cost (an irreducible polynomial can be found by uniform sampling and irreducibility testing in expected polynomial time; cap trials and allocate part of the error budget if a worst-case bound is required). On a NO input there is never a certificate. On the full decoded input, restore forced assignments and check all exact-one equations and guards. This is not a deterministic FPT claim; the exact Hall fallback remains useful.

The [prototype](parity/mod3_pin_matroid.js) uses a prime field and a resource cap `d ≤ 18`. Its [synthetic controls](parity/mod3_pin_matroid_checks.js) use seeded draws for reproducibility, not to justify the uniform sampling theorem: across 640 pair/triple cases, 378 witnesses replayed and 262 non-witnesses agreed with independent exhaustive exact cover, with `q=0,1,2,3` and two explicit field-of-two failures on genuine YES inputs. One such failure retains full row rank but loses the required minor. The [physical controls](parity/mod3_pin_matroid_physical.py) decode the established connected examples from reversed sparse weights: 173,730 columns produce a YES replayed against original core and guards; 170,790 columns return UNKNOWN in the prototype, with a separate exact Hall certificate. These are regression and interface controls, not timing or empirical error-rate claims. Run the synthetic check with Node, and the physical check with Python, Node and NetworkX as for the prior Hall controls.

### Deterministic specialization for pair columns of degree at most two

In the preceding matrix, suppose each left vertex has at most two distinct pair neighbors on the right, with parallel choices for a given left/right pair coalesced. Then random sampling can be removed: set a single nonzero entry to 1, and in a two-entry column set one entry to 1 and the other to a prime unique to that column. The resulting integer matrix simultaneously preserves every square full-row minor's matchability, even after arbitrary left deletions. The degree-two graph representation is related to the known bicircular setting ([Coullard, del Greco and Wagner](https://www.sciencedirect.com/science/article/pii/0166218X9190001D)); the argument below gives the specialization used here directly.

Take a square set of columns. A zero column prevents both a perfect matching and a nonzero determinant. Otherwise view a two-entry column as an edge on right vertices, and a one-entry column as a half-edge attached to its row. In each connected component of the ordinary edges, rows can match only columns of that component. A perfect matching requires equal numbers of rows and columns in every component. Conversely, when they are equal, a connected component on V vertices has either V−1 ordinary edges and one half-edge, or V ordinary edges and no half-edge. In the first case it is a tree and leaf elimination leaves one possible matching. In the second it is unicyclic (a pair of parallel ordinary edges is a two-cycle). Leaf elimination reduces its determinant, up to a nonzero factor, to two signed products from the two cyclic matchings. Each private prime is in exactly one of those two products. Unique factorization makes the two positive products different, so the determinant cannot cancel. An unbalanced component gives no global perfect matching and therefore determinant zero. This proves the claimed equivalence, including empty and isolated components.

Use the same kernel and exterior bases as above, now over the rationals. A failed trial is no longer possible within this scope: exact rank deficiency or an empty final span decides NO. The first O(N) primes have polynomial magnitude in N and can be found by a polynomial search. Kernel entries from elimination are ratios of minors of the original small-integer matrix. Products of at most 3q kernel columns have polynomial bit length before basis reduction; the reduced basis entries are ratios of minors of dimension at most 2^{3q}, whose bit length is 2^{O(q)} poly(N) by the determinant bound. This gives deterministic time and space 2^{O(q)} poly(N) on this degree-two-left subfamily of the decoded cores. This is a decision algorithm, not a claim that the prototype exports short independent NO certificates. If any left column has three distinct pair neighbors, the prototype returns UNKNOWN rather than using this guarantee.

The subfamily is not confined to Hall pruning down to a fixed number of triples. Connect k triangular prisms by consecutive rung swaps to obtain a connected cubic graph with 6k vertices and 9k edges. Use vertices as right rows, edges as left rows, and incidence as the pair graph; partition the 9k left rows into 3k disjoint triple variables. For every nonempty set S of right vertices, at least 3|S|/2 distinct ordinary edges meet S, so no right-side Hall-tight set exists. Thus Hall removes none of the 3k triples while q=k grows. Each original cubic row on the left has two pair variables and one triple variable; each right row has three pair variables and is included twice. Each variable then occurs precisely three times. This realizes the residual construction inside the cubic compiler's input scope, not merely as a freely chosen matrix.

The [exact solver](parity/mod3_pin_matroid_degree_two.py) and [checks](parity/mod3_pin_matroid_degree_two_checks.py) compared 9,604 square minors against an independent matching oracle and 360 decisions against exhaustive exact cover (198 SAT, 162 UNSAT). Connected controls for k=1,2,3 agreed with exact cover. Actual compiler/inverse-compiler runs from reversed sparse weights gave 105,786 and 256,998 columns for k=1,2. Hall kept all 3 and 6 triples respectively, and the recovered YES assignments replayed against the original rows and guards. These two physical controls are positive instances, not empirical worst-case timing evidence.

### Deterministic specialization parameterized by exceptional pair incidences

The degree-two restriction can be relaxed without fixing an arbitrary matching on compulsory left vertices. Coalesce parallel choices, keep any two pair edges per left column as its base support (or all if fewer), and mark the remaining b incidences. In the cubic residual, b is exactly the number of degree-three left columns. Use the preceding prime representation on base support and a distinct variable for each marked incidence. The resulting integer polynomial matrix is only a proof device; the prototype runs the exact kernel and exterior algorithm on ordinary rational matrices obtained by setting those b variables to values in the Boolean cube.

Fix a feasible triple deletion and a perfect matching of the remaining square matrix. Let E be the marked edges used by that matching. The coefficient of the square-free monomial for E in the determinant is, up to sign, the base minor after removing E's matched rows and columns: determinant terms using exactly E can use only base edges on the remaining rows and columns. The fixed matching restricts to a perfect matching there, so the coefficient is nonzero by the degree-two argument. The determinant is multilinear because each marked variable occupies only one entry. A nonzero multilinear polynomial cannot vanish on every Boolean point: write it as f₀ + x f₁ in one variable; if both slices vanish on their cubes, induction gives f₀ = f₁ = 0. So some trial finds the same triple deletion via its nonsingular minor. Conversely a nonsingular specialized minor always gives a matching in the original support. A rank-deficient trial is not decisive; exhaustion of all trials is. Coefficients and evaluations use exact rationals with the bit bounds above. Enumerate independently per residual component and reuse memory, giving deterministic time 2^{O(q+b)} poly(N), where q+b can be taken as the maximum component sum. This does not make the general case deterministic FPT in q alone.

Degree-three columns are indeed compulsory in the cubic core, since all their incidences already go to pairs. But being compulsory does not let us freeze their matching partners. For example take right rows 0,1,2, left pair neighborhoods {0,1,2}, {0}, {1}, {2}, ∅, ∅, and a single allowed triple deleting left indices 2,4,5 (indices start at 0). The first column is compulsory; locking it to row 0 kills the valid cover that matches it to row 1. This small residual control illustrates why the proof specializes matrix entries and still searches all feasible matchings.

The [solver](parity/mod3_pin_matroid_exceptions.py) and [checks](parity/mod3_pin_matroid_exceptions_checks.py) cover 512 complete patterns of three pair columns, 400 residual decisions against exhaustive exact cover (185 SAT, 215 UNSAT), the compulsory-column trap, and a case that really needs a nonzero marked entry. The actual decoder recovered a new positive core with one marked incidence from 144,006 physical columns, and the known negative core with three marked incidences from 170,790 physical columns. The positive assignment replayed against the original rows and guards, and the negative result exhausted eight trials and agreed with the independent exact Hall solver. There is no claim of a compact certificate for arbitrary NO cases or of polynomial time when either parameter is unbounded.

### Cactus pair supports: one signing, no degree-three penalty

A different deterministic subfamily allows many degree-three left columns. Suppose the coalesced bipartite pair support is a cactus, meaning no two simple cycles share an edge. Assign each existing edge a matrix entry of +1 except one edge per cycle of length 2s, assigned the sign (-1)^(s−1). The cycle choices do not conflict. This single signing works after any row and column deletions, not only after removal of triples: in every square submatrix the absolute determinant equals the number of perfect matchings of its simple support. The assertion counts coalesced pair matchings only, not assignments that differ in a choice of parallel variable. For related determinant/matching background see [Robertson, Seymour and Thomas](https://arxiv.org/abs/math/9911268).

To see why, two matchings differ by vertex-disjoint alternating cycles, all of which are actual cycles of the original cactus. A flip around a cycle of length 2s changes the determinant permutation sign by (-1)^(s−1), and it changes the product of entry signs by the same factor. The marked edge is present in exactly one of the two matchings on the cycle; no other edge on it is marked by a different cycle. Thus all terms have the same sign, regardless of which vertices were deleted. A square submatrix with no perfect matching has no nonzero determinant term. This is stronger than marking a support merely to work on one full graph; the kernel test needs all square complements.

Feed that signed matrix directly to the existing rational kernel/exterior solver. Cactus recognition is polynomial (each biconnected edge block is a single edge or one simple cycle). The result is deterministic 2^{O(q)} poly(N) on this scope, even if the degree-three incidence parameter b grows. The degree-two and cactus cases are different: a left-degree-two support may have overlapping cycles, and a cactus can have high-degree left vertices. The [solver](parity/mod3_pin_matroid_cactus.py) returns UNKNOWN outside its support or resource cap. It does not assert such a signing for general bipartite pair graphs.

The [checks](parity/mod3_pin_matroid_cactus_checks.py) classified all 4,096 simple 4-by-3 supports, tested all 12,488 square maximal minors of the 3,122 accepted cacti against a separate matching oracle, and checked determinant sign consistency by direct permutation enumeration (960 minors with multiple matchings). The exact-cover oracle agreed on 3,122 residual instances, including 538 SAT and 2,584 UNSAT. A tree construction gives connected cubic cores with b=3k−1 marked incidences and q=2k after coalescing: use a chain of b branching left nodes joining consecutive right spine nodes and one fresh right branch each, fill the right degree to three with left leaves, and complete the remaining left incidence slots by triples. Plant a matching by using each branch and then one private leaf for each spine node. The k=1 instance decoded from 98,034 physical columns with two degree-three left nodes; its YES witness replayed on the core and guards. The k=2 synthetic core is a parameter-growth check, not a second compiled benchmark.

## Planar pair supports admit one deterministic matrix

The relevant planarity is that of the **recovered, coalesced bipartite pair support**, not the geometry of the weights or of the compiler output. Triple incidences are not edges of this graph. For this class the solver is deterministic in 2^{O(q)} poly(N) bit operations, by supplying the kernel/exterior algorithm above with a single matrix valid for all square minors at once. No embedding or compiler trace is needed as input.

Use the nonzero-circulation method of [Datta, Kulkarni and Roy](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2008.1346). Here is a dual-tree construction for the polynomial-time setting. Embed each connected component on the sphere and designate one root face. Orient edges from left to right, and sum their signed weights around each face using a consistent orientation. In the dual choose a spanning tree after ignoring self-loops. Each tree edge receives a weight whose contribution to the child face is its subtree size, and to the parent face is its negative. Give other edges weight zero. Each non-root face then has signed sum 1. This includes embeddings with bridges: their two occurrences in a facial walk cancel. For any simple cycle, sum the faces on the side not containing the root face. Internal contributions cancel, and the absolute circulation of the cycle equals the positive number of faces on that side. The weights have absolute value at most the number of faces. Shifting every weight by a common constant makes them nonnegative without changing any cycle circulation, since each cycle alternates left-to-right and right-to-left.

In any square minor with a perfect matching, a minimum-weight perfect matching is unique. If two tied for minimum, their symmetric difference would be a union of vertex-disjoint alternating cycles. On any such cycle the two halves have different total weight, by nonzero circulation; flipping just that cycle improves one of the purported minima. This applies to every minor of the fixed matrix, whether or not its own embedding is used to calculate weights. Put 2^{w(e)} on each supported entry and zero elsewhere. In the determinant expansion exactly one nonzero term has the lowest exponent of two. After dividing by that power, the sum is odd, so it cannot vanish even when other terms have opposite signs. Without a matching every term is zero. Entries have polynomial bit length because the numeric exponents, not just their encodings, are polynomially bounded. Exact rational kernel and exterior computations therefore have the same polynomial bit factors as above. Coalescing parallel pair choices only tests existence; a concrete variable is recovered afterwards as in the other solvers.

The [implementation](parity/mod3_pin_matroid_planar.py) checks planarity, builds the dual weights and returns UNKNOWN outside its support or triple budget. The [checks](parity/mod3_pin_matroid_planar_checks.py) cover all 4,096 simple 4-by-3 supports plus the cubic cube, checking 138,347 square minors against an independent permutation oracle (7,325 with multiple matchings) and 4,067 exact-cover decisions (833 SAT, 3,234 UNSAT). The cube has degree three on both sides and is not a cactus. It was also decoded from 61,410 physical columns, decided SAT at q=0, and its witness replayed against the core and guards. This physical control does not measure runtime for large q. Neither nonplanar recovered supports nor arbitrary compiled instances are claimed to have this representation. The same proof transfers to any support class with an efficiently constructible, **polynomially numerically bounded**, nonzero-circulation assignment; isolation of just the full graph would not suffice.

### Nonplanarity can survive even exact edge pruning

In the cubic residual, before coalescing, each right row has three pair incidences and each left row has at most three. Every pair edge (including each parallel copy) belongs to some matching that saturates the right side. Indeed, for any set S of right vertices, counting its 3|S| edges gives |N(S)| ≥ |S|. Equality forces all three slots of every left vertex in N(S) to be occupied by edges to S, so no right vertex outside S can be adjacent to N(S). For a prescribed edge l–r, remove r and l. If some set S of the remaining right vertices then violated Hall, it must previously have been tight with l in N(S). But l was adjacent to r outside S, a contradiction. Restore l–r to the resulting matching. Thus pruning by membership in a right-saturating pair matching cannot remove any edge in this residual. This does not imply membership in a full solution once triples are present.

There is also a connected family in which **every pair edge belongs to a full solution** and the pair support needs at least q edge deletions to become planar. Start one block with K3,3, replace each of its three diagonal edges by a length-three path, and attach a left leaf to each new right vertex. There are nine left and six right vertices; every right degree is three. For k blocks, each block supplies two distinct triple variables on its three leaves, and the detour-left vertices form k triples: two from block i and the third from block i+1 cyclically. The entire residual is connected, q=k, and the k disjoint pair blocks each contain a K3,3 subdivision. Duplicating the right rows yields a cubic exact-one core: each pair variable occurs once on the left and twice on the right, and each triple variable occurs three times on the left.

To see edge liveness, first select one leaf triple per block. Pair matchings of the K3,3 subdivisions correspond to matchings of K3,3: use the two outside path edges when a diagonal is used, and the central path edge otherwise. Each original edge is used by some matching and each diagonal is omitted by some matching, so all subdivision edges are covered over this regime. Now select all k detour triples instead: each leaf matches its private detour-right vertex, and the remaining old vertices can be matched by an off-diagonal derangement. This covers the remaining leaf edges. Thus even an oracle retaining only edges used in full solutions cannot planarize the pair graph. The blocks and the two regimes are simple; this is a limit of the structural shortcut, not a hardness or time lower bound.

The [reproduction](parity/mod3_pin_cubic_pair_planarity_checks.py) enumerates 120 right-saturating matchings and eight distinct solution pair patterns for k=1; all 18 pair edges are live. It decodes the same control from 88,098 physical columns and replays a SAT witness on the rows and guards. For k=2,3,7, the connected residuals and the two regimes were checked on the core, not compiled physically.

**The deficit need not grow with the obstruction.** Here is a connected cubic family with q=1 and at least k+1 edge deletions needed for planarity, even after retaining only pair edges that occur in solutions. Start from the preceding k=1 block. A balanced padding module is K3,3 with one edge replaced by a five-edge path. Double the second and fourth path edges in the incidence multigraph, giving each new vertex degree three. Reserve one copy of each double edge as a port. Use the base's first leaf edge and then the ports to chain k modules: on disjoint left–right edges (l,r),(l',r'), replace them by (l,r'),(l',r). This preserves all cubic counts and adds the same number of left and right vertices, leaving q=1. Each module keeps one copy of each path edge, and the base switch only removes a leaf edge. The resulting pair support is connected and has k+1 vertex-disjoint K3,3 subdivisions, so each needs a separate deletion.

Every internal module edge (including a surviving parallel copy) can occur when the two connecting edges at each join are unused: lift a suitable perfect matching of K3,3, which can either use or avoid the subdivided edge. For the base in that regime choose its leaf triple. Any base witness using the removed leaf edge can instead be joined to a module matching using its input port edge and then switched across the first join. This also realizes both first-join edges. For any later join, start with the leaf-triple choice in the base and independently choose matchings containing the selected port edges in the two incident modules. Swap those two edges to realize both connecting edges; keep all other joins unused. These witnesses cover every retained pair incidence. This is a separation between q and distance to planarity on the raw supported graph, not a time bound: these modules are connected by two-edge joins, which might be eliminated via constant-size boundary states.

The [check](parity/mod3_pin_fixed_deficit_nonplanar_checks.py) verifies the edge-liveness property by forcing each edge in each possible triple complement, verifies disjoint nonplanar subgraphs for k=0,1,2,6, and replays witnesses. The k=1 control decodes from 136,086 physical columns; the reproduction verifies its exact size, connected support, and a cut separating two nonplanar subgraphs. Larger k are core controls only.

### Two-port matching replacement removes the fixed-deficit padding

Let S be a balanced set of left and right vertices of the coalesced pair support, with no vertex in any candidate triple. Suppose its only boundary edges are (inside-left, outside-right) and (outside-left, inside-right). Any solution uses neither or both: after deleting any selected triple vertices, all of S must still be matched and internal pairs consume one vertex from each side. Check the two states by matching inside S, once without deletions and once after deleting the two inside endpoints. If both succeed, replace S and the boundary edges by one optional edge between the outside endpoints. Reversing the replacement uses the matched state carried by that edge and its stored internal matching. If a direct outside edge already exists, retain it and expand always with the internal zero-boundary matching: either origin of that outside edge has the same exterior effect. This preserves **existence for each fixed choice of triples** and allows witness lifting, but does not preserve the number of solutions. The construction uses familiar matching-cut ideas (see [Lu, Kothari, Feng and Zhang, 2020](https://arxiv.org/abs/1902.09260)); the point here is compatibility with an arbitrary choice of exterior triples.

The [prototype](parity/mod3_pin_pair_two_ports.py) repeatedly tries two-edge cuts of the simple support. It verifies both states explicitly and leaves one-state or infeasible cuts unchanged. It removes equally many vertices on each side, so q and all triple choices are unchanged, and the preprocessing is polynomial. It restores edge identities in reverse contraction order and then chooses concrete original pair variables. The [checks](parity/mod3_pin_pair_two_ports_checks.py) compare 500 controls against uncontracted matching (248 contractions), include an asymmetric one-state counterexample, and replay every singleton triple choice on the padding chains. It takes the 25-, 35-, and 75-vertex supports back to the original 15 vertices, in one replacement each. For the 136,086-column compiled control it likewise takes 25 recovered vertices to 15 and replays every lifted witness against the original rows and guards. This removes the padding obstruction completely; it neither makes the remaining base planar nor proves a bounded kernel on general instances.

### Four-port pair blocks: when shortcuts need a capacity bottleneck

In the same recovered cubic core, let a **balanced, triple-free** interior have four crossing pair variables, each with a distinct interior endpoint: two on the left and two on the right. For a prescribed subset of crossing edges the test is a perfect matching of the interior after deleting the endpoints used by that subset. Only six subsets can pass: none, the four mixed pairs, or all four. The empty subset always passes here. Each interior right vertex has degree three counting pair-variable multiplicity, except for two missing incidences in total. For every set of right vertices `T`, its remaining edges number at least `3|T|−2`, and each left neighbor can receive at most three. Hence `|N(T)| ≥ |T|` by integrality; balance gives a perfect matching. The classification below in fact only needs this empty-state matching, not cubicity.

Make a 2-by-2 graph of the feasible mixed pairs. If the feasibility of the all-four state agrees with whether this graph has a perfect matching, replace the interior by direct optional edges joining the *outside* endpoints of its feasible mixed pairs. If the two disagree, the only possible signature is **all four mixed pairs feasible, but not all four crossing edges simultaneously**. For this signature keep one new left and one new right vertex joined by an edge. Attach each outside endpoint to the new vertex of the opposite color, retaining the crossing-edge labels. Taking the internal edge represents the empty state; omitting it requires one port of each color; it is impossible to take two ports of the same color. In particular every block in scope can be replaced using at most two new vertices.

To see the classification, fix a perfect matching `M` of the interior. A feasible deletion of one left and one right endpoint is equivalent to an alternating path between them with the first and last edges from `M`. One direction follows by taking the differing path in the symmetric difference; the other is obtained by flipping the path and deleting the unmatched endpoints. Contracting the matched edges makes these paths directed: traverse each matched edge left to right and each nonmatching edge right to left. Use the same convention for paths consisting of just one matched edge. A feasible deletion of all four gives two vertex-disjoint such paths (and hence a perfect matching of mixed pairs), by the same symmetric-difference argument. Conversely, if two complementary mixed pairs are feasible, take a path for each. If they are disjoint, flip both; if they intersect in the contracted graph, switch their tails at a shared vertex. Removing cycles yields paths for the other two mixed pairs. Thus a failure of the all-four state when the mixed-pair graph has a perfect matching requires all four mixed pairs to be feasible.

A simple cubic example is obtained from the five left neighborhoods
`{r2,r4}, {r2,r4}, {r0,r1,r3}, {r0,r1,r3}, {r2,r3,r4}`,
in zero-based order. Use the first two vertices of each color as the four ports, giving each one external edge. After deleting all four ports, the two middle left vertices both need r3. With one port of each color deleted, match one middle left vertex to the surviving right port, the other to r3, the surviving left port to r2, and the last left vertex to r4. For the empty state, match the first two left vertices to r2 and r4, the middle two to r0 and r1, and the last to r3. With distinct outside endpoints no collection of direct edges realizes this signature: all four mixed pairs force all four shortcuts, admitting a spurious two-shortcut matching.

The reduction preserves exact-cover **existence** and permits lifting a witness by storing one interior matching for each of the six states. Edges remain labeled as alternative variable choices, so outside-vertex collisions still enforce the original at-most-one rule. It does not preserve counts, promise planarity of the replacement in a prescribed embedding, or improve a general SAT bound. Boundary matching signatures themselves are classical; see [Cai and Gorenstein, *Matchgates Revisited*](https://theoryofcomputing.org/articles/v010a007/). This is only the Boolean feasibility reduction for the specified pair-only cuts. The [Node reproduction](parity/four_port_pair_replacement.cjs) enumerates all simple bipartite interiors with two to four vertices per color, checks the six states by subset DP and independent augmenting paths, and compares the proposed replacement for all 38,077 interiors with an empty-state perfect matching (17 signatures). It also checks the five-by-five cubic-port counterexample. No new compiled numerical instance or Lean formalization is claimed.

### Constant-size planar pair components do not remove NP-hardness

**Decision remains NP-complete** on the unpinned compiler image where every recovered pair component is a copy of K₃,₂, every left row belongs to exactly one candidate triple, and each triple touches three distinct pair components. In particular the triple supports are mutually disjoint at the row level, the Hall-tight pruning above removes none, and the pair components have constant size. This does not resolve P vs NP: the total selected-triple deficit is unbounded, and the constraint tying the components together is still hard.

Reduce from RXC3, exact cover by distinct three-element sets with each element occurring in exactly three sets ([Gonzalez, 1985, Appendix A, Theorem A.1](https://www.cs.columbia.edu/~verma/classes/uml/ref/clustering_minimize_intercluster_distance_gonzalez.pdf#page=13)). Let N be the number of elements. Each element becomes a K₃,₂: three left ports for its three occurrences and two right rows. For each of its six edges create one variable incident to its left row and **two copies** of its right row. For each input set add one triple variable, incident to the three occurrence ports for that set. Every left row has two pair variables and one triple variable; each original right-row copy has three pair variables. There are 7N rows and 7N variables, each of degree three. The two copies of a right row are distinct clause vertices, so the incidence graph is simple even before coalescing. No pins are required. The cubic wiring of [Note 10](10-bipartite-alternating.md), followed by the planarization and shared-matching steps of [Notes 11–12](12-subcubic-alternating.md#planar-hardness-with-a-shared-matching), preserves solutions on this input: a cubic bipartite incidence graph can be factored into three perfect matchings in polynomial time, and the remaining compiler does not depend on the source of the cubic clauses. This places the construction inside the recoverable numerical image, not just in an auxiliary problem. Membership in NP follows from the numerical witness verifier; the restriction is a promise on the numerical input. At the explicit recovered-core level the restriction is directly checkable.

Each component needs exactly two pair variables, so precisely one of its three ports must be covered by a triple. Thus the chosen triples project to a cover of the input elements. Conversely, for any exact cover, the other two ports in each component can be matched to the two right rows in either order. The reduction has exactly 2^N lifts per RXC3 cover, before applying the parsimonious numerical compiler. Every left port can individually be left uncovered by the pair matching, hence the Hall-tight pruning keeps all triples. The global requirement is choosing one occurrence in every component at once, not compatibility of the triple supports at the individual-row level.

The [reproduction](parity/mod3_pair_component_hardness.py) checks all 330 six-element RXC3 systems, including 300 SAT and 30 UNSAT. An independent exact count on original cubic rows verifies the 64-to-one lift factor. One SAT and one UNSAT example are compiled all the way to 161,046 and 165,114 numerical columns respectively, then decoded from reversed sparse weights with identical recovered clauses and an empty pin list. The bounded-deficit solver independently decides both decoded controls with replayable certificates. No new asymptotic lower bound or formalization is claimed.

#### A planar quotient remains hard, but gives separator branching

Contract each recovered K₃,₂ pair component to an exact-one clause on its three incident triple choices. The resulting bipartite graph has one vertex per component and one per triple, with an edge for an incident triple port. **Even planarity of this quotient preserves NP-hardness.** Start the same construction from Cubic Planar Monotone 1-in-3 SAT, proved NP-complete by [Moore and Robson, §3.1](https://arxiv.org/abs/math/0003039). The quotient recovers their original planar clause-variable incidence graph exactly: any variable is a triple, and its three clause incidences are the three ports it uses. This preserves the SAT/UNSAT answer through the unpinned numerical compiler. It is an application of known planar hardness, not a new hardness proof for planar monotone 1-in-3 SAT.

The extra promise does give a deterministic **2^{O(√m)} poly(N) time, polynomial-space** decision and exact counting bound, where m is the number of quotient triple choices and N is the input bit length. In the planar incidence drawing replace each degree-three clause star by a triangle on its variables: use the clause disk and two parallel tracks along each old arc, preserving the local order at the variable. Suppress duplicate edges. Thus the variable graph, whose edges record co-occurrence in a clause, is planar. For any residual variable graph on r vertices, a [Lipton–Tarjan separator](https://epubs.siam.org/doi/10.1137/0136016) of O(√r) variables leaves components of size at most 2r/3. Branch on separator variables and subtract their chosen ones from the clause targets, rejecting any target outside the residual arity. Residual clause variables are still pairwise adjacent, so every nonempty residual clause belongs to exactly one remaining component. Solve components independently (multiplication for counts), and sum over separator assignments. The exponent on a recursion path is bounded by the geometric series O(√m + √(2m/3) + …). At each level there are at most m variable-containing components per fixed assignment; even bounding that factor by m at every level adds only O(log² m) to the exponent, which is O(√m). Depth-first traversal stores just a polynomial number of bits, including the counts, and each quotient assignment lifts to 2^m core assignments (the cubic quotient has m clauses as well). No matching tables are required on this family. This bound is subexponential in quotient size, not polynomial, and is not stated for arbitrary compiled cores.

Quotient planarity need not imply planarity of the expanded incidence graph before the numerical compiler. If deleting one quotient clause leaves its component connected, the outside vertices connect all three left ports of the corresponding block. Contract that connected exterior to a single vertex. Together with the two right vertices it forms the opposite side of a K₃,₃ minor on the three left ports. This test is about the expanded incidence graph including triples, not the pair-only support or final planar column graph.

The [small checker](parity/mod3_planar_pair_quotient.py) branches on brute-force minimum balanced cuts, not an implementation of the asymptotic separator finder. It compares with independent Boolean enumeration: 60 planar labeled six-by-six quotients from the preceding test universe, five even circular ladders, a joined-cube SAT control, and a connected twelve-by-twelve UNSAT control (so the universal cubic divisibility test passes). Two numerical examples with 174,150 and 378,330 columns recover planar quotients with respectively three and zero solutions, with no pins.

#### Sparse affine coordinates give a different polynomial island

On the exact-one quotient, write the clause equations over F₃. An assignment of Boolean variables satisfies such an equation exactly when its clause has integer sum one: the only possibilities are 0, 1, 2 and 3. Consequently, Gaussian elimination can be followed by **exact** Boolean filtering, not mere rejection of inconsistent linear systems. A particular useful case is when a computed affine parametrization has at most two free coordinates in each dependent coordinate. Choose the parameters to be original free variables, with domain {0,1}. For each dependent coordinate forbid exactly the assignments to its support for which the affine value is 2. A forbidden assignment on no variables is a contradiction, on one variable a unit clause, and on two variables a 2-CNF clause. Solve the resulting 2-SAT instance by the [implication-graph method](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf). A witness is lifted by evaluating the forms and then choosing the local pair matches. Both directions follow from the exact representation of all F₃ solutions and the Boolean filter. This is a decision result; it makes no exact-counting claim.

More generally, if a set of h original free coordinates can be fixed so that at most two unfixed coordinates remain in every form, enumerate its 2^h Boolean assignments and apply the same check. The resulting bound is 2^h poly(N) for the exhibited set; the checker obtains a greedily chosen set by repeatedly deleting a most frequent coordinate from the supports still larger than two. The parameter is not the whole nullity and may depend on the ordering of elimination. No polynomial algorithm for finding its minimum over bases or sets is asserted. Support three does not generally admit the same exact 2-CNF encoding, even allowing projected auxiliary variables: the Boolean filter for the affine form a+b+c permits 111, 100 and 010 but forbids their coordinatewise majority 110. Every 2-CNF relation is majority-closed, and projection preserves that property (take the majority of lifted witnesses). This last example limits the local encoding, not general algorithms for the quotient.

There are connected unpinned cubic quotients with arbitrarily large nullity and h=0. For k groups use variables aᵢ,bᵢ,cᵢ and two copies of the clause (aᵢ,bᵢ,cᵢ) plus one clause (aᵢ,bᵢ,cᵢ₊₁), with cyclic indexing. The duplicated clauses are distinct vertices, and every variable has three occurrences in distinct clauses. Subtracting the twisted equation from a local one makes every cᵢ equal to a single c. Free variables are the k values aᵢ and c; bᵢ=1−aᵢ−c uses only two of them. There are 2^k+1 Boolean witnesses: c=0 permits either value of each aᵢ, and c=1 forces all aᵢ=0. Ordering b variables before c and a yields these supports by ordinary elimination. Ordering all c variables first instead yields forms bᵢ= aₖ+bₖ−aᵢ for i<k, using three coordinates, but fixing the single free bₖ again leaves at most two per form. Thus both the nullity and elimination order have observable effects even on the same core.

The [reproduction](parity/mod3_affine_boolean_quotient.py) compares independent Boolean enumeration on all 330 six-element regular controls and 360 additional sampled cubic systems. On the first set, 30 NO controls have consistent linear equations but are rejected by the Boolean filter without branching. On the additional set, 359 need no branch and one needs the single-coordinate branch under the chosen order. The connected ring is checked through nullity 65 under both orders. Two physical controls decode from the final sparse weights without pins (SAT at 174,162 columns, NO from the Boolean filter at 165,114). This combines elementary elimination and 2-SAT specifically on the recovered quotient; the algebraic hypothesis is not proved for the general hard subclass.

## Lean coverage

[TemplateOverlap](../lean/OpenNotebook/TemplateOverlap.lean) verifies
the overlap check of [An induced-pattern test](#an-induced-pattern-test)
in Lean 4, without `sorry` or new axioms. A template is a list of local
selector paths. It occurs at \(a\) in a selector graph when the edges
induced on its columns are exactly its translated path edges. The
templates are the 16- and 22-column blocks of Note 12, the crossover
\(X\) and the phase-zero end pin \(F\) of Note 11, and the pin \(P\) and
the swap \(S\) of Note 10. `case_count` confirms the 301 cases: ordered
pairs of templates of one group, starts \(0\) and \(s\) with overlapping
intervals, omitting the same template at the same start.
`all_conflict` checks by kernel evaluation that in every case the
combined edges give a column three distinct neighbors or contain an
edge that one induced test forbids. `conflict_sound` turns such a
conflict into a contradiction, and `no_overlap` concludes: in a
selector graph in which every column has at most two distinct
neighbors, two occurrences of templates of one group with overlapping
intervals are the same template at the same start. The same holds
for the five patterns of the pinned decoder in
[Optional numerical pins on matched core carries](#optional-numerical-pins-on-matched-core-carries):
the pin and swap of Note 10, the crossing and the two straight pins of
Note 11, a fifth group in `no_overlap`. `pinned_case_count` confirms
the 630 cases of that checker, whose offsets \(k\) of the second pattern
run over \(1-m\le k<n\); `no_overlap` covers them in either order.

Not formalized: the decoding procedure, the round trips, the other
parts of the pinned extensions and the later sections.
