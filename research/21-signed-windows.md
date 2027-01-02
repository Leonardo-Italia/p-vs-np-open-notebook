# Signed windows beyond unit-arc balances

This note extends [Note 20](20-packet-trellis.md). No construction data are supplied to the solver.

**Theorem.** After the exact weight reader and full-image eliminations of
[Note 19](19-residue-packets.md), suppose each remaining packet has two
distinct contributions in the quotient. There is a computable width
\(u\le k\) giving decision in \(2^u\operatorname{poly}(N)\) time and
space. For a connected family with \(2r\) binary choices and arbitrary
signs and charges below, \(k=r\) and \(u=4\). This includes SAT and UNSAT
pairs of unbounded size differing in one charge. Both pass the field
and normalized marginal tests. Every SAT member of these pairs has a
four-coordinate projection impossible for integer flows, even allowing
auxiliary arcs. The comparison concerns representations of the feasible
choices. It does not preclude a different reduction for decision.

## 1. An observable binary frontier

Use the canonical reader, local exactness test, quotient \(H\) and
reverse lifts of Notes 19–20. In each surviving set write the two
values as \(0,v_j\), saving a word for each. We must solve
\(\sum_j v_j t_j=h\bmod H\) over \(\mathbb F_3\) with \(t_j\) binary.
Select pivot columns greedily by increasing number of incident
pruned factor indices, counting copies and breaking ties by packet
index. Keep a column exactly when independent of those already kept.
Test the target in the resulting span. In basis coordinates every
pivot bit is prescribed by
\[
              t_p=b_p-\sum_{j\in F} A_{pj}t_j ,
\]
where \(F\) is the set of nonpivots. There are \(|F|=k\) such free
bits by the definition of defect. Each right side must avoid \(2\).

Form a graph on \(F\) by joining two bits if both occur with nonzero
coefficient in at least two pivot rows. If degrees are at most two,
walk each path or cycle contiguously, choosing an endpoint on a path.
The implementation takes a remaining vertex of least degree to start,
breaking all ties by index. Otherwise use increasing packet index.
This is a deterministic order heuristic. The bound uses its actual
width and requires no promise on optimality.

After a prefix keep only assignments on its bits still used in a
row meeting the suffix. Let \(u\) be their maximum number of bits.
Check constant rows initially. At each step try the next bit both
ways, check every row ending here, forget expired bits and merge
equal keys. Inductively the table is exactly the projection of the
prefix assignments passing the finished tests. All values required
by a newly finished test are present, and any extension of one
history extends every history with the same key. At the end use
backpointers, compute the pivots, then lift as in Note 20.
This proves the bound, including an empty remainder. Elimination,
order recovery and measuring \(u\) are polynomial. The implementation
allows \(2^u\le1+\sum_j |D_j|\) over all pruned domains by default.
Unrecognized structure or an exceeded budget gives UNKNOWN. The
proof applies at any budget. A negative decision is checked by replay.

## 2. Connected systems recovered from weights

For \(r\ge5\) take binary \(x_i,z_i\) with cyclic indices.
Each row uses a three-bit mask \(m_i\) and a charge \(b_i\in\mathbb F_3\).
Write \(L(x)=x\) at mask zero and \(1-x\) at mask one, taking the
mask in descending bit order. Require
\[
 L_{i0}(x_i)+L_{i1}(x_{i+1})+L_{i2}(x_{i+2})+z_i=b_i
                    \pmod 3 .                                      \tag{1}
\]

**Physical realization.** Use the filtered linear differences of
Note 20, Sections 5–6. In row \(i\) put \(s_j=(-1)^{m_{ij}}\) and
introduce one full trit \(a_i\). Use the first triple once and the
second twice, with distinct row indices,
\[
 s_0 x_i+s_1 x_{i+1}-a_i=0,\qquad
 a_i+s_2x_{i+2}+z_i=b_i-|m_i|_1 .
\]
The \(x,z\) names have second bit filtered to zero. The \(a\) names
are unfiltered bit differences. Each \(x\) occurs four times, each
\(z\) twice and each \(a\) three times. The incident index sets
are distinct within each type by the window positions. The two
orientations of each mixer double these counts. Thus the occurrence,
alias and private join conditions proved in Note 20 apply. This gives
one selector cycle, alternating target \(2(2^N-1)/3\), planar
bipartite subcubic union and common edges forming a matching,
with \(N=O(r^2)\). Only the final list of weights or their two
set-bit positions is needed.

Each triple has two free bits and one full trit. Every bit value
and every trit code projects locally. Any additive identity descends
to a function on the trit because codes for the same residue are interchangeable.
Its mixed second difference in the bits must vanish. Up to
complementing bits, this is \(f(t)-2f(t+1)+f(t+2)=0\), so the
function is affine. Varying the bits then fixes their coefficients
up to the common multiplier of the displayed row. Hence the local
test is exact and the auxiliary packets supply full lines.
Eliminating those lines and the filtered singletons leaves precisely
the column dependencies and affine conditions of (1), by substituting
the first triple into the second. In particular the columns of \(z_i\)
are a basis \(e_i\), and each \(x_i\) has nonzero entries on
\(e_{i-2},e_{i-1},e_i\) only. None are zero or parallel, so no bit
can vanish earlier and no pair fills its two-dimensional span.

Each \(x_i\) and its three basis columns form a minimal dependence.
These supports overlap around the cycle and cover all columns, so
every nontrivial partition splits a minimal dependence. This proves
connectedness even of the residual matroid. The decoded incidence
graph is connected as well. The field equations always have a solution
by choosing \(x\) arbitrarily and computing \(z,a\). They also have
normalized field marginals. Use the binary field values as masses at
one, and a point mass on a code for each auxiliary value. At every
table these marginals satisfy all affine equations of the local
state indicators by the identity argument above. They therefore
belong to the affine hull of the allowed rows in indicator coordinates.
The row coefficients in these affine combinations give the required
consistent field marginals.

The reader sees four incidences per \(z\) and eight per \(x\).
It therefore selects all \(z\) as pivots. Two free bits meet in two
pivot rows exactly when consecutive. The graph of Section 1 recovers
the cycle in either direction. At a cut only the first two and last
two processed bits can still be needed. After four insertions all
four are live, giving \(u=4\). This survives arbitrary permutations
of names, signed positions within each compiled triple, and triple
indices. Here \(1+\sum_j|D_j|=1+10r\), below \(3^r\) and above 16.

## 3. Paired controls and a four-bit projection

Write a row as \(bm\) with the mask given by its integer value.
For \(q\ge1,\ r=3q+4\), put
\[
 A=(00,00,12),\quad B=(00,22,11,01),\quad C=(10,22,11,01).
\]
The negative control is \(A^q B\), the positive control \(A^q C\).
Only one charge changes.

For a row use a Boolean transition on consecutive bit pairs in order
\(00,01,10,11\). Allow \(ab\to bc\) precisely when the charge minus
the masked weight of \(abc\) avoids \(2\) modulo three. This uniquely
determines \(z\). A cyclic solution is a diagonal one in the Boolean
product. For compactness denote products by their four row strings,
using the same letters as the blocks. Direct multiplication gives
\[
\begin{aligned}
 A^2=A&=(1000,0110,0010,0111),\\
 AB=B&=(0111,1010,1000,1110),\\
 DC=DAC&=(1111,0111,1111,0111),\qquad D=(00,12).
\end{aligned}
\]
Thus the negative product has zero diagonal. In fact deleting any
one constraint (1) makes it feasible. Replace that transition by
all \(ab\to bc\). Runs of intact \(A\)'s on either side reduce to
length zero or one. It suffices to check \(q=1,2,3\). For deletions
in row order, possible starting state indices (one witness each,
numbered from zero) are respectively
\(0000200,\ 0000000200,\ 0000000000200\).
These 30 checks concern entire windows, including both copies of
their second triple when interpreting the construction.

In the positive control the product after the first row is
\(DA^{q-1}C=DC\). Every allowed first transition has a return
path since the first matrix \((1000,0001,0100,0011)\) is contained
in the transpose of \(DC\). Consequently the projection on
\((x_0,x_1,x_2,z_0)\) is **exactly**
\[
                R=\{0000,0111,1011,1101,1110\}.
\]
Each of these five words extends to a global assignment.

As another SAT regime use \(00\) everywhere. All zeros, all \(x\)'s
one, or all \(x\)'s one except for one zero, with \(z\) computed
from (1), realize \(R\) at every window. Arbitrary zeros at any
subset of \(\{0,3,\ldots,3(\lfloor r/3\rfloor-1)\}\) among otherwise
unit \(x\)'s give at least \(2^{\lfloor r/3\rfloor}\) solutions.
Even the Boolean solution set cannot split as a Cartesian product.
Every partition splits some window, and mixing the zero word
with a crossing triple contradicts its projection \(R\).

## 4. Why integer flow balances cannot realize these choices

The direct model associates each observed bit with its own unit arc
in a finite directed graph and imposes fixed integer balances at all
vertices. Allow reversal, relabeling and bit complements. We prove
more, allowing extra hidden arcs with arbitrary finite integral
lower and upper bounds. Feasible choices must equal the projection
of all integral feasible flows onto the designated arcs, one arc per
observed bit. Complements can be absorbed by reversing arcs and
adjusting balances. Other observed coordinates may also be hidden.

Suppose the projection onto four arcs were \(R\). Fix a feasible
integral flow realizing zero on them. Use its residual graph, with
a forward step where an arc can increase by one and a backward
step where it can decrease by one. Make a digraph on the four
designated arcs. Put \(i\to j\) if the head of \(i\) can reach
the tail of \(j\) by hidden residual steps alone, allowing length zero.

* A loop or opposite pair gives a closed residual walk using one or
  two designated arcs. Split at repeated vertices into simple cycles
  and choose one containing a designated arc. Augmenting one unit
  around it is feasible and yields forbidden weight one or two.
  This argument permits overlapping hidden paths.
* For any three designated arcs, subtract the baseline from a
  feasible flow realizing just that triple. Orient every changed arc
  in its residual direction with multiplicity equal to the absolute
  change. Equal balances give equal in- and out-degrees everywhere.
  Following edges until a vertex repeats and removing the cycle
  decomposes the difference into directed simple cycles. Any cycle
  containing a designated arc must contain all three, since a smaller
  visible change would be feasible on its own. The intervening hidden
  segments give a directed triangle on that triple.

Every pair belongs to a triple, hence there must be exactly one
direction on every pair. At any vertex two of the three incident arcs
point both in or both out. The corresponding triple is not cyclic.
This contradiction excludes the stated projection model, including
direct balances, for each positive control. It does not exclude
encodings that read a bit from several arcs, networks with additional
side constraints, other algorithms using flows, or other polynomial
algorithms. In particular a local transition graph can still be used
for decision. No representation lower bound is claimed for the empty
relation on the negative side.

## Lean coverage

[SignedWindows](../lean/OpenNotebook/SignedWindows.lean) verifies Section 3 and the last step of Section 4. A row `bm` is stored as its charge and its mask, with the bits of the mask read in the descending order of (1). The row matrix allows \(ab\to bc\) exactly when some binary \(z\) solves (1) with those three bits. `prod_iff` proves that an entry of a product of row matrices is true exactly when a bit sequence from the first pair state to the second satisfies every row in between, and `prefix_iff` specializes it to cyclic solutions with prescribed \(x_0,x_1,x_2\).

`prod_AA`, `prod_AB` and `prod_DAC` check the products \(A^2=A\), \(AB=B\) and \(DAC=DC\), and `diag_B` the zero diagonal of \(B\). `negative_infeasible` proves that the negative control \(A^qB\) has no cyclic solution, for every \(q\). `positive_projection` proves that for every \(q\ge1\) the projection of the solutions of the positive control \(A^qC\) onto \((x_0,x_1,x_2,z_0)\) is exactly \(R=\{0000,0111,1011,1101,1110\}\), and `positive_feasible` that the positive control is feasible. For \(q=0\), the first row of \(C\) has charge one and mask zero, so it excludes \(0000\in R\). The theorem `projection_zero_repetitions` verifies this boundary case. `four_triples` checks all \(3^6=729\) digraphs on four vertices without loops or opposite pairs: at most two of the four triples are cyclic, which is the contradiction that ends Section 4.

[SignedWindowCounts](../lean/OpenNotebook/SignedWindowCounts.lean) verifies the weighted transfer of [Counting packet lifts](#counting-packet-lifts-instead-of-only-observable-choices). For any local weight on rows and three consecutive bits, `trace_cyclic` proves that the trace of the product of the weighted matrices is the sum, over all cyclic bit words, of the product of the local weights of the windows, for at least two rows. `wprod_pos` proves that a weighted entry is positive exactly when the Boolean entry is true, whenever the weight is positive exactly on allowed windows, so `negative_trace` gives the zero trace of \(A^qB\) for every \(q\). The packet weight is zero when the pivot would be \(2\), two when the signed terms \(s_0x+s_1y\) vanish modulo three, with \(s_j=(-1)^{m_{ij}}\) as in Section 2, and one otherwise. With it, `weighted_A` is the displayed matrix. `weighted_A_triangular` shows that it is lower triangular in the order \(00,10,01,11\) with diagonal \(8,2,1,1\), which gives the characteristic polynomial; the determinant itself is not formalized. `cayley_hamilton` proves \(A^4+37A^2+16I=12A^3+42A\) directly, and `posTrace_base` the four traces \(12,54,226,1246\). `positive_trace` proves \(\operatorname{tr}(A^qC)=2^{3q+1}+2^{q+5}-4q-22\) for every \(q\), including \(q=0\). `seven_windows` proves that at \(q=1\) exactly seven cyclic words satisfy every window and that they carry \(54\) packet assignments.

[SignedWindowDeletions](../lean/OpenNotebook/SignedWindowDeletions.lean) verifies the deletion claim of Section 3, in the formulation by cyclic words: window \(j\) of a word \(x\) with \(r\) bits holds when row \(j\) allows \(x_j,x_{j+1},x_{j+2}\), indices modulo \(r\). `solution_of_diag` turns a true diagonal entry at \(ab\) into a cyclic word starting with \(a\,b\) that satisfies every window, and `negative_words` restates the infeasibility of \(A^qB\) in this form. `deletion_feasible` proves that for every \(q\) and every row \(i\) of \(A^qB\), some cyclic word satisfies every window except window \(i\). As in the note, the products reduce to short runs: `prod_reps` proves that \(A^j\) is \(I\) or \(A\), and four finite tables cover a deletion in a block \(A\) or in \(B\). `deletion_table` checks the listed starting states \(0000200\), \(0000000200\) and \(0000000000200\) for the 30 deletions with \(q=1,2,3\). `return_paths` proves that the first matrix \((1000,0001,0100,0011)\) is contained in the transpose of \(DC\).

[SignedWindowZero](../lean/OpenNotebook/SignedWindowZero.lean) verifies the second SAT regime, with \(r\) rows \(00\). `sol_zeros`, `sol_ones` and `sol_oneZero` prove that all zeros, all ones and all ones except one zero are solutions. `zero_projection` proves that for \(r\ge3\) the projection onto \((x_i,x_{i+1},x_{i+2},z_i)\) is exactly \(R\) at every window \(i\), with \(z_i\) the binary pivot of (1). `zero_count` proves that there are at least \(2^{\lfloor r/3\rfloor}\) solutions for \(r\ge2\). Lean counts closed walks of the transfer matrix at the state \(11\), which has exactly two of length three; this is equivalent to the note's choice of zeros at multiples of three, which is not formalized as such. `not_product` proves that for \(r\ge3\) the solution set is not closed under combining two solutions across any partition of the positions into two nonempty parts. So it is not the Cartesian product of its projections: some window crosses the partition, and the all-zero and all-one words mix to a triple with exactly one one.

[FlowNetworks](../lean/OpenNotebook/FlowNetworks.lean) and [FlowProjection](../lean/OpenNotebook/FlowProjection.lean) verify the rest of Section 4. A network is a list of arcs with integral lower and upper bounds and an integral balance at every vertex. It *realizes* a relation on four bits through four of its arcs when a bit vector is in the relation exactly when some feasible integral flow takes its values on those arcs. `no_flow_realization` proves that for every network, every choice of four arcs and every complement pattern \(c\), the realized relation is not \(\{y: y\oplus c\in R\}\). The statement is slightly more general than the text: the designated arcs may have any integral bounds, and only the flows with values \(0\) and \(1\) on them are read. A relabeling of the bits is another choice of the four arcs, and \(R\) is symmetric. `flip_feasible` and `flip_realizes` prove that complements can be absorbed as the note says. Reversing an arc, giving it bounds \([1-h,1-\ell]\) and adjusting the balances of its endpoints turns the feasible flows into those of the original network with \(1-f\) on that arc. The Lean proof does not need this step, since it handles complements directly: the baseline realizes \(c\), and the step that flips bit \(i\) is forward when \(c_i=0\) and backward when \(c_i=1\).

The proof follows the note. `augment_feasible` proves that adding one unit along a closed walk of residual steps with distinct sources keeps the flow feasible. `short_walk` and `closed_through` shorten a closed walk, keeping a chosen step, so `no_short_cycle` and `no_pair` exclude loops and opposite pairs. For the triples, Lean replaces the decomposition of the difference into simple cycles by a cut argument. `conformal_reach_step` proves that if a circulation increases or decreases an arc, the end of that step reaches its start through arcs changed in the same direction. `triangle` then obtains the cyclic triangle on each triple, and `tournament` checks the final contradiction over all \(2^{12}\) orientations. `no_flow_control` combines the result with `positive_projection`. For every positive control \(A^qC\) with \(q\ge1\), no network associates each observed bit \(x_i\), \(z_i\) with its own unit arc, possibly complemented, so that the feasible integral flows project exactly onto the cyclic solutions.

[SignedWindowStructure](../lean/OpenNotebook/SignedWindowStructure.lean) verifies the finite and combinatorial claims of Section 2, with the rows of `SignedWindows`. `row_linear_form` writes (1) as \(s_0x_i+s_1x_{i+1}+s_2x_{i+2}+z_i=b_i-|m_i|_1\) with \(s_j=(-1)^{m_{ij}}\). `realization` proves that (1) holds exactly when some trit \(a_i\) solves the two compiled triples of the physical realization, and `field_solution` that every binary \(x\) extends to field values \(a,z\). With the first triple used once and the second twice, `occurrences` proves that each \(x\) occurs four times, each \(z\) twice and each \(a\) three times. `coef` is the coefficient of \(x_j\) in row \(k\) of (1); `row_sum` checks it against the row. `coef_ne_zero_iff` proves that the column of \(x_j\) is nonzero exactly at the rows \(j,j-1,j-2\), and `not_parallel_x`, `not_parallel_z` and `column_nonzero` that for \(r\ge5\) no column of an \(x\) is zero or parallel to another column. `circuit_dependent` and `circuit_minimal` prove that each \(x_j\) with the three basis columns \(z_k\) of its rows is a minimal dependence over \(\mathbb F_3\). `circuits_connected` proves that a two-coloring of the columns that is constant on every such circuit is constant, so every nontrivial partition splits a minimal dependence. With every \(z\) a pivot, `meet_twice` proves for \(r\ge5\) that two free bits occur together in two pivot rows exactly when they are consecutive on the cycle. `frontier_width` proves that in the order \(x_0,x_1,\ldots\) at most four processed bits are ever needed by a row meeting the suffix, and that after four insertions four are needed, so \(u=4\).

Not formalized: Section 1 (the binary frontier, its exactness and its width bound); in Section 2, the filtered linear differences of Note 20 and their occurrence, alias and private join conditions, the local exactness of the triples and the elimination of the auxiliary lines, the passage from split circuits to connectedness of the residual matroid and of the decoded incidence graph, the normalized field marginals, the reader's choice of pivots and order, the invariance under permutations, and the bound \(1+\sum_j|D_j|=1+10r\); that the packet weight counts the codes of the decoded packet tables; the packet counter and its bucket bounds; and the physical controls.

## 5. Reproduction

Run the checks from a clean checkout of the notebook with Python 3.10 or later and assertions enabled.
The physical runs used Python 3.12.14 with NetworkX 3.7. They can
take several minutes each. Run sequentially.

~~~sh
python3 research/parity/window_checks.py
python3 research/parity/window_checks.py --physical both
~~~

[The solver](parity/window_decide.py) also accepts a file beginning
with \(N\), then one hexadecimal integer with prefix 0x or a pair of
set-bit positions per line.

~~~sh
python3 research/parity/window_decide.py weights.txt
~~~

[The checks](parity/window_checks.py) include the Boolean products,
all 30 representative deletions, and all \(3^6=729\) possible
digraphs without loops or opposite pairs. At most two of the four
triples are cyclic. For the signs of the seven-window pair, all
\(3^7=2187\) charge choices on abstract four-bit tables agree with
direct enumeration of the free bits. Exactly two are infeasible.
Scrambled names, rows, positions and weights before drawing gave
\(u=4\) on both controls at \(r=7,10,16,28\). The last pair had
Note 20 widths 11 and 14 in that experiment. The tests also cover
48 random signed windows and 600 small binary table systems, nine
of which were outside the two-contribution condition.

**Final physical controls.** For \(r=7\) each input has 8,304
columns before drawing. The reader receives only the length and
pairs of set-bit positions in reversed, shifted order. Both have
\(k=7\), field consistency and normalized field marginals.
The original defect budget of 71 is smaller than \(3^7=2187\).
Note 20 measures width four and also returns UNKNOWN since
\(3^4=81>71\). The new bound is \(2^4=16\). With budgets removed,
all three algorithms agree.

| Control | Final weights | Note 19 full search | Note 20 peak | New peak | Decision |
|---|---:|---|---:|---:|---|
| \(AC\) | 31,575,030 | YES | 57 | 8 | YES |
| \(AB\) | 31,575,606 | EXHAUSTED | 57 | 7 | INFEASIBLE |

The direct table oracle tries all \(2^{14}\) observed bit vectors,
intersecting the allowed codes per auxiliary in the actual tables.
It uses no learned equations. There are seven feasible bit vectors
in the first case and zero in the second. Checking all 1,001
four-coordinate sets on the positive side finds three projections
equal to \(R\) up to bit complements, including packet indices
\((3,4,7,8)\) starting at zero. The lifted YES selects 11,459,059
weights and passes exact packed integer addition. The layout test
also checks the matching and recomputes two-page nesting directly
on the final cycle. These counts describe finite checks, not a
general witness-counting result. Sections 3 and 4 are
[verified in Lean](#lean-coverage); the physical controls are
not. No resolution of P versus NP is claimed.

### Counting packet lifts instead of only observable choices

The binary frontier decides existence. It does not by itself count assignments of the **decoded packet tables**, because the full trit eliminated at each window has two codes for zero and one for each other residue. A bit vector with its pivots fixed still has a nonuniform multiplicity. On the positive control with seven windows the seven observable Boolean vectors give **54** packet assignments, so no constant lift multiplier can work even at this size. Here a packet assignment includes a value for every packet of the tables returned by the reader. These are **not** counts of subsets of the final weights: the reader has already projected away internal cell choices and private wires.

For each window in (1), fix three incoming bits x,y,z (using z here for the third x-type bit, not for the pivot). If the unique binary pivot has field value 2, the weight of the local choice is zero. Otherwise the number of auxiliary codes is two if the first two signed terms sum to zero modulo three, and one otherwise. Multiply these weights around the cycle. This can be evaluated by multiplying four-by-four integer transfer matrices on consecutive bit-pair states in order 00,01,10,11, taking the trace for closure. A matrix entry from ab to bc is precisely that local weight; entries not of that form are zero. With A, B and C as in Section 3, the weighted block A is

    8  0  0  0
    0  1  2  0
    0  0  2  0
    0  1  3  1

Its characteristic polynomial is (t−8)(t−2)(t−1)². Direct multiplication gives tr(A^q C) = 12, 54, 226, 1246 for q=0,1,2,3; these four values and the Cayley–Hamilton recurrence give **2^(3q+1) + 2^(q+5) − 4q − 22** for all q≥1; the formula also holds at q=0. For the negative controls the Boolean transfer already excludes a closed path, so the weighted trace is zero. Both statements are [verified in Lean](#lean-coverage) for every q.

The [packet counter](parity/window_packet_count.py) recovers the order from the weights, but uses that order **only as a schedule**. It does not use existential lifts to count. Substitute each singleton directly into every table in which it appears; do not join all those tables just to remove a fixed value. Then use ordinary [sum-product bucket elimination](https://doi.org/10.1016/S0004-3702(99)00059-4) on the original decoded tables, first the nonfree binary pivots, then the auxiliary packets of size four, then the retained bits in the recovered cycle order. After fixing the singleton packets, a pivot interacts only with its own auxiliary and one retained bit, so its bucket has at most 16 assignments. An auxiliary interacts with the three neighboring retained bits, for at most 32 assignments. The remaining factors have three consecutive bits in scope. Successively eliminating bits in cycle order leaves at most the two next and two wraparound neighboring bits in a bucket with the current bit, again at most 32 assignments. Intermediate integers have polynomial bit length since the count is bounded by the product of domain sizes. The routine works with arbitrary decoded tables and returns no count when its chosen bucket exceeds a cap; the constant bound is specific to these recognized windows.

The [checks](parity/window_packet_count_checks.py) compare 700 small table systems against direct enumeration, and the recovered transfer formula through 76 windows (q=24). Before planar drawing the weight reader returns the same counts with a 32-assignment peak on the checked signed-window inputs. On the positive final 31,575,030-weight control it returns 54 with the same peak. No physical subset count or complexity result for arbitrary packet systems is claimed.
