# Subset Sum on a single cycle with an alternating target

**Proof draft with a verified cycle construction and formal column semantics.** The [executable checker](../verify.py) exhausts the local tables and compares exact counts on finite instances. See [Lean coverage](#lean-coverage) for the scope of the formal proofs. Independent proof review has not yet been recorded.

## Result

Label the bit positions from $0$ to $N-1$. An edge $\{i,j\}$ denotes the weight $2^i+2^j$. For even $N$, fix the target

```math
T_N=(1010\ldots10)_2=\frac{2(2^N-1)}3.
```

There is a parsimonious reduction from positive exact-one 3-SAT to Subset Sum with this target and a simple cycle as the edge graph. Each position occurs in exactly two weights, and the weights are distinct and smaller than $T_N$. The decision problem is NP-complete, and counting solutions is #P-complete. In the input to the reduction, a clause is satisfied when exactly one of its three occurrences is true. Repeated occurrences are allowed, and the variables are those appearing in the formula.

The source results are [Schaefer, *The Complexity of Satisfiability Problems*](https://doi.org/10.1145/800133.804350) for decision and [Hunt, Marathe, Radhakrishnan and Stearns, *The Complexity of Planar Counting Problems*, Corollary 3.11](https://arxiv.org/abs/cs/9809017) for counting. The construction below does not require planarity.

## The carry equation

Let $s_i$ be the number of selected incident edges at position $i$, and let $c_i$ be its incoming carry. With at most two occurrences per position, all carries are binary. The column equation is

```math
s_i+c_i=t_i+2c_{i+1}, \qquad c_0=c_N=0.
```

A column with no incident edges and target bit zero forces both carries to zero. Append such a separator to each of the following blocks. Each named wire is an edge whose two endpoints are columns. All bit patterns below are specified from least to most significant unless explicitly displayed as binary integers.

The [Lean proof](../lean/OpenNotebook/CarryProof.lean) checks the characterization by a unique binary carry chain for every finite list of columns with $s_i\le 2$. For a segment of length $k$, the weighted balance includes the incoming carry on the selected side and $2^k$ times the outgoing carry on the target side. The [composition proof](../lean/OpenNotebook/CarryComposition.lean) splits a chain at any column boundary and joins chains with a matching boundary carry. See the [build instructions](../README.md#formal-verification-in-lean).

## The initial path forest

**Variable with $k$ occurrences.** Use $k$ zero columns followed by two one columns. The first zero column has the first occurrence and an internal wire $q$. Its incoming carry is zero, so the occurrence, $q$, and its outgoing carry share a value $v$. Each of the other zero columns has one occurrence wire $x$. The equation $x+c=2d$ forces $x=c=d=v$. The first one column has a wire $z$ and forces $z=1-v$ and an outgoing carry of zero. The second one column connects the other ends of $q,z$ and checks $q+z=1$. Each value of the variable determines the internal choices uniquely.

**Clause.** Use target bits $0,1$. Attach occurrence $x_1$ and an auxiliary wire $u$ to the first column, so the outgoing carry and $u$ equal $x_1$. Attach $x_2,x_3$ to the second column. Its outgoing carry is zero because of the separator, so this column checks $x_1+x_2+x_3=1$.

**Free end for $u$.** Use a three-column block with local target $6$. Connect $u$ to the least significant column and add the two internal edges of weights $5$ and $6$. For $u=0$, select the weight $6$. For $u=1$, select the weight $5$. Both extensions are unique. The [Lean gadget lemmas](../lean/OpenNotebook/LocalGadgets.lean) verify the variable relay for arbitrary finite occurrence lists, the clause relation, and the free-end equation with its unique extension.

An occurrence wire links the corresponding variable column and clause column. The resulting edge graph is a forest of paths. A variable occurrence has either a single endpoint on its variable side or, for its first occurrence, a three-vertex arm ending at the first one column. Each clause column connects two such arms, or one arm and the path through the free-end block. The separators are isolated vertices. Each satisfying assignment extends uniquely, and any valid subset gives a satisfying assignment.

## Alternating target and cycle completion

A block of length $k$ with local target $U$ needs a local weight sum $U+2^k d-c$ for incoming and outgoing carries $c,d$. A path such as $(0,4,3,1,2)$ gives the relative bit positions in graph order. Its internal edges contribute $2^i+2^j$ on adjacent path positions. In a connector, the two terminal edges also meet columns below the block and contribute one bit each within the block.

| Block | Path order | Local target | Unique choice for $c=d=0$ | Unique choice for $c=d=1$ |
|---|---|---:|---|---|
| Identity starting with zero | $(0,4,3,1,2)$ | 10 | $10$ | $17+24$ |
| Identity starting with one | $(0,1,3,4,5,6,2)$ | 85 | $3+10+24+48$ | $48+96+68$ |
| Six-column connector | $(0,3,2,5,1,4)$ | 21 | $9+12$ | impossible |
| Seven-column closing connector | $(0,2,3,1,5,4,6)$ | 85 | $5+80$ | impossible |

The mixed carry cases are impossible for all four blocks. The available contributions for the four rows are respectively $(17,24,10,6)$, $(3,10,24,48,96,68)$, $(1,9,12,36,34,18,16)$ and $(1,5,12,10,34,48,80,64)$. The first and last contributions in a connector belong to its terminal edges. Each table entry can be verified as the coefficient of $X^{U+2^kd-c}$ in $\prod_w(1+X^w)$. The [Lean positional semantics](../lean/OpenNotebook/BlockLayout.lean) connects the complete enumeration of selections to the equations of the columns. For [both concrete connectors](../lean/OpenNotebook/AlternatingBlocks.lean), every valid selection excludes both terminal edges and has zero carry at each boundary.

Between two consecutive original columns with equal target bit, insert the odd-length identity beginning with the opposite bit. Its endpoints have the same target bit, so the expanded sequence alternates. Lean proves that [either identity is insertable between arbitrary fixed segments with a unique selection](../lean/OpenNotebook/AlternatingBlocks.lean). Each identity adds a new path component to the edge graph.

Order and orient the path components, treating isolated vertices as paths with both endpoints at the same vertex. Join adjacent paths using six-column connectors above the expanded sequence, then join the last path to the first using the seven-column connector. Each six-column block starts with one and ends with zero, and the last block starts and ends with one. The original sequence starts and ends with zero, so the final target is $T_N$ with even $N$. The graph is a simple cycle and the connectors add no independent choices. Their terminal edges stay unselected in every solution.

The two highest positions are nonadjacent in the closing connector. Thus every weight is at most $2^{N-1}+2^{N-3}\lt T_N$ for even $N\ge6$. The construction has a linear number of positions and edges in the size of the formula, so the explicit binary encoding is polynomial. The bijections above prove parsimony. Membership in NP and #P follows by checking the sum of a proposed subset or counting the accepting branches of that verifier.

## Lean coverage

The [shared-wire model](../lean/OpenNotebook/ExactOneWires.lean) chooses a first occurrence for each used variable, treats repeated occurrences as distinct ports, and identifies the satisfying assignments with the valid wire selections. The [column construction](../lean/OpenNotebook/ExactOneColumns.lean) verifies that the concatenated variable, clause, and free-end blocks linked by these wires obey precisely the corresponding carry equations. It proves that each satisfying assignment has a unique selection of the original wires and of all added edges in the column model. This uses [simultaneous target alignment](../lean/OpenNotebook/TargetAlignment.lean) and the [full connector suffix](../lean/OpenNotebook/ConnectorSequence.lean).

Given a partition of the low positions presented in path order, the [cycle construction](../lean/OpenNotebook/CycleCompletion.lean) produces an order containing every position exactly once and proves that each position belongs to two edges. The [weight theorems](../lean/OpenNotebook/CycleWeights.lean) prove distinct weights, exclude the highest pair, and establish the strict bound for odd low width. The [numeric semantics](../lean/OpenNotebook/CycleLayout.lean) proves that the weighted subset equation on the emitted edge list is equivalent to the carry equations of its selected columns. The [target arithmetic](../lean/OpenNotebook/AlternatingTarget.lean) gives the closed form for $T_N$.

The [forest construction](../lean/OpenNotebook/ExactOneForest.lean) builds the original paths explicitly and proves that they partition the named vertices in the column layout. The [wire theorem](../lean/OpenNotebook/ExactOneEdges.lean) identifies their adjacencies with the source wires. [Aligned placement](../lean/OpenNotebook/AlignedPlacement.lean) allocates concrete positions to all original vertices and each inserted identity. The [compiler](../lean/OpenNotebook/ExactOneCycle.lean) combines these constructions and emits an even-width alternating target and a simple cycle with distinct weights below the target, for every nonempty formula on its occurring variables. It proves an upper bound of $308m+7$ positions for $m$ clauses and at most $(308m+8)(308m+7)$ bits for the explicit binary payload. Every original wire and inserted identity edge [appears at its assigned endpoints](../lean/OpenNotebook/CyclePathEmbedding.lean).

The [connector projection](../lean/OpenNotebook/ConnectorProjection.lean) isolates each connector in a weighted solution, including the wraparound edge at the close. It proves that every numerical solution gives the canonical row for each connector. [CyclePathEmbedding](../lean/OpenNotebook/CyclePathEmbedding.lean) shows that filtering the emitted list to edges with both endpoints low yields exactly the ordered internal forest. A selected crossing pair would project to a singleton in its high endpoint’s connector window, which the forced row excludes. Consequently `exactOneCycle_read_weights` recovers Boolean wire fields and one physical sublist per identity path from any numerical solution. At every low position its multiplicity is exactly the sum of the selected wire-endpoint and identity-endpoint multiplicities. Distinct numerical weights let the readback forget traversal direction, including on a reversed clause arm. In the assembly direction `exactOneCycle_write_low` embeds any such internal selection in the physical cycle. It proves admissibility of that sublist.

[CoreIncidence](../lean/OpenNotebook/CoreIncidence.lean) proves `coreSelectedColumns_incidence` for every named vertex and arbitrary Boolean selection. Its local list of incident wire names has no duplicates. Membership is equivalent to being an endpoint. The physical positions distinguish named vertices, and the oriented wire traversal has distinct weight keys. Counting selected names therefore yields the physical endpoint count, including at a separator and at a repeated occurrence.

[CanonicalCompletion](../lean/OpenNotebook/CanonicalCompletion.lean) proves `compileExactOne_reaches_target`. Each satisfying assignment of a nonempty formula on its occurring variables yields a selected sublist of the compiler’s weights summing to its target. The proof transports the original carry chain through each inserted identity, shifts its selected edges by the true offset, and interleaves each canonical connector row in graph order. The stronger intermediate theorem `exactOneCycle_encode_core` records the exact physical low projection. By `exactOneCycle_low_core_unique`, every admissible decomposition of this projection returns the same core selection, hence the original assignment.

The [inverse alignment proof](../lean/OpenNotebook/InverseAlignment.lean) cuts the global carry at the first high connector. Its canonical row forces the outgoing carry of the low prefix to zero, also when the first high connector is the closing block. Each selected identity row lifts from a sublist of its local path. The weighted contribution at offset $b$ is $2^b$ times its local value. Combining this invariant with wire incidence and the low target equation yields a materialized alignment with zero boundary carries. Erasing the inserted blocks proves validity of the decoded core selection.

For fixed Boolean fields, uniqueness of materialized alignment fixes every local identity row, and placing the rows back at their offsets fixes the low projection. Each selected high edge has a pair projection into a canonical connector window. The two rebased endpoints determine both physical endpoints. Consequently the low projection determines the entire numerical solution in compiler order.

The audited theorem `compileExactOne_parsimonious` constructs mutually inverse maps between satisfying assignments and ordered sublists of the emitted weights summing to the emitted target. It applies to every nonempty Exact-One formula in which every declared variable occurs. Distinct emitted weights make the ordered sublist a canonical representation of its subset. The theorem records the assignment realized by each encoded solution and proves both round trips. The witness maps use classical choice. Compiler running time and complexity-class consequences remain outside this theorem.

### Cost of the two placement lookups

For each original path vertex, `placedCorePosition` searches the ordered vertex list with `idxOf` and then indexes the list of placed positions. Count one vertex equality test in the search and one visited list cell in the indexed read. If there are $V$ original vertices and the designated ports belong to their variables, each lookup contributes exactly $V(V+1)/2$ units in one traversal of all core paths. The paths query each vertex once, and the distinct vertex list puts exactly one query at each index from zero through $V-1$. Both scans for index $i$ visit $i+1$ cells. [Lean cost model](../lean/OpenNotebook/PlacementCost.lean)

The model encodes the number of variables in unary with a zero delimiter, followed by three fixed-width binary identifiers per clause. For bit length $B$ and the executable first-occurrence port choice, the combined charge is at most $(19B)(19B+1)$. The bound concerns the two list traversals. The previously proved binary payload bound concerns output size. Constructing lists and ports, the bit cost of equality and arithmetic, allocation, and emitting the instance are outside the charge. In particular the model assumes no measured sharing of the vertex and placement tables and establishes no bound on whole-compiler running time. The compiler computes first occurrences by search; classical choice in the bijection constructs proof witnesses.

### Direct clause reads in the occurrence filter

For a formula with $m$ clauses, a single call to `otherOccurrences` tests three occurrence slots per clause. The executable trace records the original predicate result and the cost of the direct `occurrenceVariable` call at each slot. Filtering the trace reproduces the compiler’s ordered result. A lookup of clause $i$ (zero-based) visits $i+1$ linked-list cells, including the one containing the answer. Thus a scan makes $3m$ direct lookups and visits $3m(m+1)/2$ clause cells, regardless of how many slots survive. Across one scan for each of the $n$ declared variables these totals are $3nm$ lookups and $3nm(m+1)/2$ cell visits. The identities include empty lists and repeated variable names. [Audited trace theorems](../lean/OpenNotebook/PlacementCost.lean)

The charge is one unit per clause-list cell in those direct reads. Each tested slot also calls for a variable-identifier equality decision; the trace does not assign a bit cost to that decision or to port comparisons. First-occurrence searches inside the supplied head-port function, occurrence-list construction, allocation and repeated construction of variable blocks are outside the totals.

### First-occurrence search

For one call to `firstOccurrence`, let $i$ be the zero-based clause index and $s$ the one-based slot returned by the executable search. The search tests $3i+s$ candidates. Each of the first $i$ clauses is read at all three slots, and the winning clause is read at its first $s$ slots, including the hit. Lean proves the resulting charge of $3i(i+1)/2+s(i+1)$ clause-list cells. The invariant branches on the same `List.find?` used by the compiler. If the optional search misses, all $m$ clauses are visited at all three slots, costing $3m(m+1)/2$ cells; the compiler requires a witness that the variable occurs. [Search-cost proof](../lean/OpenNotebook/PlacementCost.lean)

One unit is a visited cell of the formula list during a predicate call. Building and traversing the candidate list, bit costs of comparisons, allocation, and the number of times the compiler computes each head port are outside the charge. The next question is how often the executable construction requests each variable’s head port across its callers.

## Extensions in the research notebook

Under the Exponential Time Hypothesis (ETH), no uniform $`2^{o(N)}\mathop{\mathrm{poly}}\nolimits(N)`$ algorithm decides this class. The number of positions is linear in the size of the exact-one formula. To start from sparse 3-SAT, fix complementary pairs for each variable with the exact-one relation $R(x,\bar x,0)$, where a constant zero can be forced by a constant-size exact-one gadget. For a three-literal clause use three selectors with $R(p_1,p_2,p_3)$ and impose $R(p_j,\overline{\ell_j},z_j)$ for fresh slack bits. An extension exists precisely if a selector can point to a true literal. The number of added variables and clauses is linear. The [sparsification lemma of Impagliazzo, Paturi and Zane](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiZane_2001_jcss.pdf) gives the stated conditional bound.

The parity of the solution count is also $\oplus P$-complete. For this conclusion, a parsimonious source reduction is needed. The [fixed-weight verifier construction](04-fixed-weights-and-proofs.md#black-box-verifier) gives one directly from a Boolean circuit and, in the absence of free input pins, admits the same alternating completion after all constant pins are laid out in the low part.

## Reproduction

From the repository root, run `python verify.py` with Python 3.10 or newer. For this note the script checks all four local tables, the output graph and target conditions, and exact subset counts before and after the alternating completion against Boolean assignment counts. The cases include all one- and two-clause formulas on three symbols up to clause and occurrence order, plus 100 seeded formulas. These are finite checks of the construction.
