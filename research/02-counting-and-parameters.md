# Counting and parameterized complexity

**Partly verified in Lean; otherwise proof drafts and exact finite checks.** [The construction note](01-alternating-target.md) defines the model. The carry-counting identity, the run bound, the witness-capacity inequality and the penalty criteria are formally verified; see [Lean coverage](#lean-coverage). The parameterized classifications, the ETH bounds and all running-time statements are proof drafts. The [technical drafts](technical-drafts.md) give the full selector and comparator constructions. The supplied checker compares the carry-counting identity with exact integer subset search.

## Carries as the search variables

Write $r$ for the number of maximal constant runs in the target bits, and $\ell_i$ for their lengths. In a zero run the carry can only increase. In a one run it can only decrease. With the incoming carry fixed, a run has at most $1+\ell_i$ options. For a candidate carry vector the required graph degree at column $v$ is known:

```math
s_v=t_v+2c_{v+1}-c_v.
```

On a cycle, label vertices $v_0,\ldots,v_{m-1}$ in cyclic order. Starting with the selection bit $b$ of one edge, propagate $x_{-1}=b$ and $x_j=s_{v_j}-x_{j-1}$. Check that all values are binary and that $x_{m-1}=b$. At most two subsets realize one carry vector. A subset determines its own carries, so summing over feasible vectors counts each subset once.

The elementary algorithm costs $O(N\prod_i(1+\ell_i))$ arithmetic operations. This is polynomial for fixed $r$ and subexponential in $N$ if $r=o(N)$. One can reduce the factor per carry vector to $O(\log N)$. The allowed carry vectors are ideals of the prerequisite relation obtained by orienting the edges between adjacent carry bits. Propagate the forced endpoint zeros, order the remaining vertices topologically, and enumerate each ideal by adding its elements in that order. Maintain currently eligible vertices in an ordered data structure. Adding or removing a carry changes the eligibility of at most two adjacent vertices. Maintain the cyclic product in a balanced tree, using

```math
M_0=\begin{pmatrix}1&0\\0&0\end{pmatrix},\quad
M_1=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
M_2=\begin{pmatrix}0&0\\0&1\end{pmatrix}.
```

A carry change updates only the two adjacent columns. The trace of the product counts precisely the cyclic selection vectors. This gives $O(N+Q\log N)$ arithmetic operations for $Q$ arithmetically admissible carry vectors.

### Witness capacity of a few-run replacement

Suppose a transformation replaces the single-cycle output of [Note 01](01-alternating-target.md) by another single cycle, preserving the number of subsets. Allow arbitrary relabelling, auxiliary columns and cycle order. There is an unconditional tradeoff between its column count $N$ and its number of target runs $r$. The obstruction also applies to a direct count-preserving compiler from positive Exact-One.

Take any nonempty source formula $F$ on its occurring variables and choose one occurring $v$. Attach $m$ pairs of clauses $(v,a_i,b_i),(a_i,c_i,d_i)$, using four fresh variables per pair. With $v=1$, the first clause forces $a_i=b_i=0$ and there are two completions. With $v=0$, the two possible values of $a_i$ give respectively two and one completions. Conditional on $v$ the pairs use disjoint fresh variables. Thus if $F$ has $S_0,S_1$ assignments at the two values of $v$, the padded formula has exactly $3^m S_0+2^m S_1$ assignments. Padding preserves satisfiability and preserves connectedness of the variable–clause incidence graph whenever it was connected. In particular the high count on yes instances is compatible with retaining an arbitrary source decision instance.

For a satisfiable core, Note 01's bijection and the carry bound above give
$$
2^m\le 3^m S_0+2^m S_1\le 2\prod_{i=1}^r(1+\ell_i)\le 2(1+N/r)^r .
$$
The middle inequality uses the fixed zero incoming carry and at most two cyclic selection seeds. The last is arithmetic–geometric mean. Equivalently $N\ge r(2^{(m-1)/r}-1)$. Take a fixed satisfiable core or choose $m$ at least the number of literal occurrences of the core. Polynomially many output columns in $m$ then require $r=\Omega(m/\log(m+1))$. A linear column budget requires $r=\Omega(m)$, since $x\log(1+C/x)$ tends to zero with $x=r/m$ for fixed $C$. The alternating-target construction itself uses linearly many columns and runs in the occurrence count.

This obstructs carrying Note 01's bijection into the few-run regime. A transformation preserving only the yes/no answer may merge witnesses. The argument gives no lower bound on shuffle width, which can be small even with many runs.

## Contracting intervals in both orders

For a single cycle, an interval consecutive both in bit order and in cyclic order exposes at most two carry bits and two choice bits. Tabulate its counts for each assignment to those at most four bits. If an interval is partitioned into $b$ such child intervals, the child tables share at most $b-1$ internal carries and at most $b$ internal choice edges. Contracting the child tables therefore takes $`4^b\mathop{\mathrm{poly}}\nolimits(N)`$ time over the full decomposition when $b$ bounds every node's arity.

A decomposition minimizing the maximum arity can be found in polynomial time. A proper bit interval with $s$ vertices belongs to an interval of the cycle exactly when it induces $s-1$ cycle edges. Process intervals by length. For a proposed maximum arity, use a shortest path on cut positions to see whether feasible proper children tile the interval using at most that many children. The condition is monotone in the arity bound. For example, the cyclic order $m,m+1,m-1,m+2,\ldots,1,2m$ has a binary decomposition by successively extending its prefixes. All $2m$ cycle edges cross the bit cut between $m$ and $m+1$, so the example distinguishes interval decomposition from a plain left-to-right scan.

For a separate family, the technical drafts give a $2^{O(\sqrt N)}$ contraction after collapsing four-cycles, with a matching order of growth for the treewidth of the quotient graph. This is a statement about that family and that contraction.

[Note 06](06-run-cutwidth.md) gives an exact algorithm for an order of full runs, using the number of selection and carry wires crossing each cut of that order.

## Exact parameterized classifications

For one cycle and parameter $r$, the decision problem is W[1]-complete and exact counting is #W[1]-complete. The hardness construction encodes a choice as the position where a carry first becomes one in a zero run. A read column with one edge fixed at zero satisfies $x+c=2d$, so both the read value and the outgoing carry equal the incoming carry. A marker with one of its edges carrying the outgoing carry exposes a second bit equal to the carry increase. These primitives implement threshold reads of the selected index and tests against the endpoints of a selected allowed pair. This gives a parsimonious construction from Multicolour Clique with $O(k^2)$ runs for $k$ colors. The [technical drafts](technical-drafts.md#parameterized-hardness-in-the-number-of-runs) give the synchronization, inequality checks and completion.

For membership, let each run choose one of its two constant states or a legal switch location. Require carries at run boundaries to agree. Add one more choice for the cycle seed $b$. The recurrence above produces integer values, and hence

```math
F=\sum_j x_j(x_j-1)+(x_{m-1}-b)^2
```

is zero exactly for a valid subset. The propagated vector is the sum of a contribution from each run and one from $b$. Expanding $F$ gives tables of polynomially bounded integers, each depending on at most two choices. Express the sum of these tables using auxiliary variables for successive partial sums. Each auxiliary value records the indices of the table and its two partial sums, so it has a polynomial-sized domain and is uniquely determined by a valid set of choices. Binary consistency constraints enforce these records. The resulting binary CSP has $O(r^2)$ variables. Turning each variable into a color class and each compatible pair into an edge gives a parsimonious reduction to Multicolour Clique. [Jerrum and Meeks](https://eprints.gla.ac.uk/97129/1/97129.pdf) give the standard counting classification of the source problem.

The same quadratic expression gives a faster exact counting algorithm. Fix $b$, split the runs into three groups, and allocate the unary and intragroup costs to one outgoing pair of groups. Each cross-group cost is then attached to the corresponding edge of a weighted triangle. Unmatched carries disallow vertices or edges. A triangle represents a valid subset exactly when its three weights sum to zero. After shifting every edge weight by a constant $H$, encode it by the monomial $X^{w+H}$. The coefficient of $X^{3H}$ in the trace of the three matrix product counts the zero-weight triangles. Polynomial degrees and coefficient bit lengths are polynomial in $N$. [Strassen multiplication](https://deltadbu.github.io/UCAS_algorithm_course/Lectures/Lec5-Matrix-Multiplication-Strassen1969.pdf) on matrices of size at most $(N+2)^{\lceil r/3\rceil}$ yields $N^{(\log_2 7)r/3+O(1)}$ time.

## Several cycles and the ETH gap

For a disjoint union of cycles, let $F_{C,b}$ be the same penalty within cycle $C$ for seed $b$. Feasibility is equivalent to

```math
\sum_C F_{C,0}F_{C,1}=0.
```

This expression expands into polynomially bounded tables depending on at most four run choices. The auxiliary-sum construction now proves W[1] membership for decision and #W[1] membership for the count of realizable carry vectors. The hardness reduction already has that count equal to the subset count, since its closing block pins an edge. The unrestricted subset count weights each realizable carry vector by $2^g$, where $g$ is the number of even cycles all of whose required degrees are one. For example $N/4$ four-cycles and an all-one target produce one carry vector and $2^{N/4}$ subsets. The full count is #W[1]-complete when the number of cycles is included in the parameter, by choosing one seed per cycle and summing its penalties.

The single-cycle construction also accepts arbitrary binary CSPs, with six selection blocks per domain and eight per listed relation. Applying [Marx's ETH bound for Partitioned Subgraph Isomorphism](https://toc.cs.uchicago.edu/articles/v006a005/) excludes $f(r)N^{o(r/\log(r+2))}$ time. A separate construction with multiple cycles uses one short cycle per forbidden pair and $O(k)$ runs for $k$ color classes. This gives the stronger ETH bound excluding $f(r)N^{o(r)}$ for multiple cycles. The table for the short-cycle test and a structural obstruction to merging these tests by unary threshold reads are in the [technical drafts](technical-drafts.md#linear-exponent-bound-for-multiple-cycles). The logarithmic gap for a single cycle remains open here.

[Note 05](05-local-constraint-arity.md) extends the local obstruction to higher arity. One cycle can exclude a single ternary tuple with exact-value reads, while even multiple cycles cannot exclude a single tuple on four or more variables in the direct unary-degree model.

## Lean coverage

The Lean model is the single cycle of [Note 01](01-alternating-target.md#lean-coverage): a permutation `order` of the bit positions $0,\ldots,N-1$, in which edge $j$ joins `order[j]` and `order[j+1]` cyclically and has weight $2^u+2^v$ (`cyclicWeights`). A subset is a list of selection bits, one per edge. A carry vector lists the outgoing carries $c_{v+1}$; it is admissible when every required degree $t_v+2c_{v+1}-c_v$ lies in $\{0,1,2\}$, the incoming carry is zero and the final carry is zero.

- [Carries as the search variables](../lean/OpenNotebook/CarryCycles.lean). `cycleSum_eq_degrees` writes the weight of a subset as $\sum_v \deg(v)2^v$. `cycleSolution_iff` proves that a subset solves the instance exactly when some admissible carry vector requires its degree at every column, and `cycleSolution_carries_unique` proves that this vector is unique.
- [Carry counting](../lean/OpenNotebook/CarryCounting.lean). `count_degrees` proves that the subsets with prescribed degrees correspond to the valid seeds $b$ of the propagation $x_j=s_{v_j}-x_{j-1}$, counted by `cycleCount`. `solution_count` is the counting identity: the number of subsets is the sum of `cycleCount` over the admissible carry vectors. `solution_count_le` gives at most two subsets per carry vector. `zero_run_carryCount` and `one_run_carryCount` give the exact number of carry vectors through a run, which encodes the monotonicity of carries. `carryCount_le_prod` bounds the number of carry vectors by $\prod_i(1+\ell_i)$ for any decomposition of the target into constant blocks, with either incoming carry, and `solution_count_le_prod` bounds the number of subsets by $2\prod_i(1+\ell_i)$.
- The trace formula with $M_0,M_1,M_2$ is `trace_transferProduct` in [IsolatedGadgets](../lean/OpenNotebook/IsolatedGadgets.lean).
- Penalties. `cyclePenalty_eq_zero_iff` proves that $F$ vanishes exactly at a valid seed, using `pathPenalty_eq_zero_iff` of [Note 05](05-local-constraint-arity.md#lean-coverage). `cycles_penalty_eq_zero_iff` proves that $\sum_C F_{C,0}F_{C,1}=0$ holds exactly when every cycle admits a seed. `cycleCount_eq_two_iff` proves that both seeds succeed exactly when every required degree of the cycle is one and its length is even; these are the cycles counted by $g$.
- [Witness capacity](../lean/OpenNotebook/WitnessCapacity.lean). `amgm` proves $r^r\prod_i a_i\le(\sum_i a_i)^r$ for natural numbers. `witness_capacity` proves that an instance with $r$ constant blocks of total length $N$ and at least $2^m$ solutions satisfies $r^r2^m\le 2(r+N)^r$, the integer form of $2^m\le 2(1+N/r)^r$. `paddingCompletions_true` and `paddingCompletions_false` check the local counts two and three of one clause pair, and `padded_count_ge` gives $2^m\le 3^mS_0+2^mS_1$ for a satisfiable core.
- [Padding count](../lean/OpenNotebook/PaddingCount.lean). A formula is a list of index triples and an assignment a Boolean list. `padded_count` proves that the padded formula has exactly $3^mS_0+2^mS_1$ satisfying assignments, and `padded_satisfiable` that padding preserves satisfiability. `few_run_capacity` combines these with `witness_capacity`: a single-cycle instance with $r$ constant blocks of total length $N$ whose solution count equals that of a padded satisfiable core satisfies $r^r2^m\le2(r+N)^r$.
- [Interval example](../lean/OpenNotebook/IntervalExample.lean). For the cyclic order $m,m+1,m-1,m+2,\ldots,1,2m$, `zigzag_cut` proves that all $2m$ cycle edges cross the bit cut between $m$ and $m+1$, and `zigzag_prefix` that every prefix of the cyclic order is an interval of bit positions, which gives the binary decomposition by successive prefixes.
- [Cycle intervals](../lean/OpenNotebook/CycleIntervals.lean). `interval_iff` proves the recognition criterion of [Contracting intervals in both orders](#contracting-intervals-in-both-orders): a set of $s$ columns with $0<s<N$ occupies an interval of the cyclic order exactly when it induces $s-1$ cycle edges. The criterion holds for every set of columns, in particular for a proper bit interval. It rests on `size_eq`: the size of a set of cycle positions is the number of its internal edges plus the number of its ends, the positions whose successor lies outside. `arc_iff_ends` then proves that a proper nonempty set is an arc exactly when it has one end.

- [Padding connected](../lean/OpenNotebook/PaddingConnected.lean). The incidence graph of a formula has a node for each occurring variable and each clause position, and joins a variable to the clauses containing it. `padded_connected` proves the connectedness remark: if this graph is connected and $v$ occurs in $F$, the graph of the padded formula is connected. It needs neither the range hypothesis nor fresh variables, only that each padding clause shares a variable with an earlier clause. `exists_occurring` supplies an occurring $v$ for a nonempty $F$, and `padded_connected_satisfiable` pairs the remark with `padded_satisfiable`.
- [Capacity bounds](../lean/OpenNotebook/CapacityBounds.lean). Explicit integer forms of the two asymptotic consequences of $r^r2^m\le2(r+N)^r$, with $\log_2$ the integer part `Nat.log2` of the binary logarithm. `poly_budget` proves that $N\le C(m+1)^k$ gives $m\le r(\log_2C+1+k(\log_2(m+1)+1))+1$, so $r=\Omega(m/\log(m+1))$ for fixed $C$ and $k$. `linear_budget` proves that $N\le Cm$ gives $m\le 2^{\log_2C+6}r+1$, so $r=\Omega(m)$ for fixed $C$. Its proof uses that $(1+a/r)^r$ increases with $r$ (`ratio_mono`, from `amgm`) in place of the limit of $x\log(1+C/x)$. `padded_budgets` applies both bounds to the instances of `few_run_capacity`.

- [Capacity forms](../lean/OpenNotebook/CapacityForms.lean). The library has no real numbers, so the real form $N\ge r(2^{(m-1)/r}-1)$ is proved for every rational lower approximation of $2^{(m-1)/r}$. `rational_form` proves that $r^r2^m\le2(r+N)^r$ and $(a/c)^r\le2^{m-1}$, stated as $a^r\le2^{m-1}c^r$, give $r\,a/c\le r+N$. Since $2^{(m-1)/r}$ is the supremum of these fractions, this is the real form. `floor_form` gives $N\ge r(2^{q}-1)$ with $q=\lfloor(m-1)/r\rfloor$, and `padded_floor_form` applies it to the instances of `few_run_capacity`.

Not formalized: the passage from the rational approximations to the real number $2^{(m-1)/r}$, and the column budget of a reduction from a fixed core or with $m$ at least the number of literal occurrences; the Lean bounds take $N\le C(m+1)^k$ or $N\le Cm$ as a hypothesis. The Lean library has no model of running time or of parameterized reductions, so the operation counts $O(N\prod_i(1+\ell_i))$ and $O(N+Q\log N)$, the interval contraction, its table bound and its arity search (apart from the criterion for intervals of the cycle), the Strassen-based counting algorithm, the W[1] and #W[1] classifications and the ETH bounds remain proofs in prose. **Open here.** The logarithmic gap between the ETH bounds for a single cycle.
