# Exact counting by run cutwidth

**Algorithm, proof, and executable checks.** This note counts Subset Sum solutions for a single selection cycle by processing whole runs of equal target bits. It uses the [carry model in Note 02](02-counting-and-parameters.md#carries-as-the-search-variables). The matching conditional lower bound in the width parameter uses the alternating-target reduction of [Note 01](01-alternating-target.md).

## The width parameter

The input has $N$ bit columns, a selection cycle on those columns, and a target written on the same $N$ columns. Each selection edge between columns $i,j$ represents a weight $2^i+2^j$. A run is a maximal constant substring of the target in increasing bit order. Form a multigraph with one vertex per run. Include one edge for each selection wire whose ends belong to different runs, and one for each carry wire joining consecutive runs in bit order. Retain all parallel edges. Choose an order of the runs. Let $w$ be the largest number of wires crossing a prefix cut of this order.

**Theorem.** Given the order, the exact number of solutions can be computed in

```math
O\bigl(N\log(N+1)+N(w+1)2^w\bigr)
```

arithmetic operations and $O(N+2^w)$ arithmetic slots. The counts use $O(N)$ bits per slot. Under ETH, time $`2^{o(w)}\mathop{\mathrm{poly}}\nolimits(N)`$ is impossible uniformly, even with the order supplied.

## What a run contributes

At a column $v$ with target bit $t$, the incoming and outgoing carries $c,d$ determine the required sum $s=t+2d-c$ of the two selection bits. A zero run starts and stays in carry one with all degrees one, starts and stays in zero with all degrees zero, or switches from zero to one at a designated column. The switch puts degree two at that column, degree zero before it, and degree one after it. A one run has the complementary pattern $s\mapsto 2-s$ with carries complemented. Thus a run of length $\ell$ has $\ell+2$ options, each fixing both of its boundary carries. Impose carry zero at the two ends of the full bit order.

In cyclic order a proper run induces disjoint path fragments. With the carries of the run fixed, a fragment is a partial bijection from its entering selection bit to its exiting selection bit. At each column the transition is $b\mapsto s-b$ on the inputs for which the output is binary. For $s=0,1,2$, these transitions respectively pin zero, flip, and pin one. A composition preserves partial bijectivity. Every accepted pair of endpoint bits has exactly one internal selection. The whole-cycle case with one run is counted by summing the fixed points of its transfer over options having both external carries zero.

A balanced product tree per fragment maintains its transfer. Enumerate first the all-degree-one option, then the switch positions in bit order, then the all-pinned option. Consecutive options change at most two columns, so setup and updates for all runs use $O(N\log(N+1))$ operations. The fragment trees contain $O(N)$ entries.

## Counting across the cut

Keep a table indexed by the crossing wires. An entry counts compatible choices inside the processed runs. It starts with the empty assignment of count one. To add a run, separate the wires into three sets. Some cross both the old and new cuts, some end on the run from the processed side, and some start at the run toward the unprocessed side.

For one run option, filter old table entries by the fixed old carry values and the transfers of fragments with both endpoints on the old side. A fragment with one endpoint on each side determines the new bit from the old bit, possibly rejecting the old entry. Use the inverse partial map when the fragment points from new to old. Sum each surviving entry into a temporary table keyed by the common wires and the new bits determined by these mixed fragments. Then scan the new cut assignments. Keep those that satisfy the new carry values and the transfers of fragments with both endpoints on the new side. Add the temporary count matching their key. Each remaining fragment with endpoints on only the new side has exactly one internal selection for its chosen pair of endpoint bits.

The two scans have at most $2^w$ entries each. Fragment endpoints are distinct incident wires from the union of the old and new cuts. There are at most $2w$ such wires, so classifying the fragment transfers and doing the work per assignment costs $O(w+1)$. Summing over all $\sum_i(\ell_i+2)=O(N)$ options gives the stated bound. A subset fixes all selection bits and all carries, so each valid subset is counted once when the final table has empty boundary. The per-entry count is bounded by the number of assignments to $O(N)$ binary wires.

## Tightness and an example

In [Note 01](01-alternating-target.md), ETH excludes $`2^{o(N)}\mathop{\mathrm{poly}}\nolimits(N)`$ time even for alternating targets. For those instances, every run is one column and every order has $w\le 2N-1$ by the total wire count. Supplying bit order to an algorithm with time $`2^{o(w)}\mathop{\mathrm{poly}}\nolimits(N)`$ would give the excluded bound. This establishes the order of growth of the exponent in $w$. The separate question of a bound in the number of runs alone remains open.

For a family of width three, label the runs $0,\ldots,r-1$. Arrange two nonempty fragments per run in cyclic order

```math
0,1,\ldots,r-1,r-1,\ldots,1,0 .
```

For $r\ge2$, every proper prefix of the bit order has two selection wires and one carry wire across its cut. The arrangement inside any fragment is arbitrary. For example, with 40 runs of length 32, split each run into its first 16 and last 16 positions in bit order, placing the first halves on the forward pass and the last halves on the reverse pass. The implementation returns 22 solutions on this 1,280-column instance when the first run is zero.

## Two runs after gluing: a degree-balance filter

In bit order let the target be $0^p1^q$, with $p,q>0$ and $N=p+q$. The selection cycle can be in any order. Let $e_0,e_1$ count its edges internal to the respective runs and set $h=e_0+e_1$. Note 06's cut has width $N-h+1$: every cross-run selection edge and the single internal run-boundary carry cross it. The following filter is useful at the opposite extreme from small cutwidth.

**Lemma.** With carry one between the runs, let $j,k$ be their one-based switch positions. Every solution satisfies
```math
4-h\le j+k\le 4+h,\qquad j+k\equiv 4+h\pmod 2.
```
Indeed, the zero-run degrees are zero before $j$, two at $j$, and one afterwards. The one-run degrees are two before $k$, zero at $k$, and one afterwards. Their sums are $p-j+2$ and $q+k-2$. If $u,v$ count the selected edges internal to the respective runs, their difference equals $2(u-v)$, since selected crossing edges contribute once on each side. Applying the same incidence count to the whole cycle gives $p-q=e_0-e_1$. Thus $j+k=4+(e_0-2u)-(e_1-2v)$, proving the bounds and parity.

An exact counter first tests the zero boundary-carry case, which fixes every degree to its target bit. For boundary carry one it tests only pairs in the displayed band and the slot ranges. For each degree sequence, try both seeds on one cycle edge, propagate the next bit as the required degree minus the previous bit, reject nonbinary values, and require closure. Each accepted seed gives one subset and a subset determines its carries uniquely. Positive slots with $j+k\le h+4$ give $O((h+1)^2)$ candidates; looping over the clipped ranges takes $O(N(1+\min\{pq,(h+1)^2\}))$ time including the cycle scans. For the reverse bit pattern $1^p0^q$, monotonicity and the two zero external carries force the all-zero carry chain.

In the strictly interleaved family of [Note 01](01-alternating-target.md), $h=0$ and $p=q$. Only $(1,3),(2,2),(3,1)$ can survive gluing, omitting out-of-range slots. This yields linear time even for arbitrary orders within the two alternating vertex classes; the supplied-order cut has width $N+1$. The balance condition still needs the cycle check: if the two slot-2 vertices are adjacent, the pair $(2,2)$ would require their shared edge both selected and unselected. For unrestricted two-run orders $h$ can be linear, so the filter alone gives no uniform subquadratic pair bound.

### Updating the glued cycle and testing prefixes

Fix a cyclic traversal and index its vertices by $t=1,\ldots,N$. Given required degrees $d_t$ and a seed bit $x_0=b$ on the closing edge, set $P_0=0$ and $P_t=\sum_{u=1}^t(-1)^u d_u$. Induction in $x_t=d_t-x_{t-1}$ gives $x_t=(-1)^t(b+P_t)$. Closure alone is $P_N=0$ for even $N$ and $P_N=-2b$ for odd $N$. Independently, every even prefix must have $b+P_t\in\{0,1\}$ and every odd prefix must have $b+P_t\in\{-1,0\}$. Together the tests are sufficient: the reconstructed bits select actual edges, including the shared closing edge.

Use the balanced-product idea of [Note 02](02-counting-and-parameters.md#carries-as-the-search-variables) on the entire glued cycle. A leaf stores the partial map $b\mapsto d-b$ with outputs outside $\{0,1\}$ undefined. Concatenate intervals by composing right after left, propagating undefined; the root's number of fixed points is the count for that degree sequence. A forward move $j\to j+1$ changes exactly two zero-run degrees, $2\to0$ and $1\to2$. A forward move $k\to k+1$ changes two one-run degrees, $0\to2$ and $1\to0$. Reverse moves undo these edits. The vertices can be arbitrarily far apart on the cycle; an inverse position array locates the two leaves, and two root paths cost $O(\log N)$ operations.

Count the zero boundary-carry case once with degrees equal to target bits. For the switch case, scan the rectangle $1\le j\le\min(p,h+3)$, $1\le k\le\min(q,h+3)$ in successive rows of alternating direction. The balance bound above puts all feasible positive pairs in the rectangle. Consecutive cells are one switch move apart, including at row ends. Count the fixed points only at cells passing the band and parity tests. Building the initial products takes $O(N)$ time; writing $M=\min(p,h+3)\min(q,h+3)$, the total is $O(N+M\log N)$ word operations and $O(N)$ words. Counts fit in $O(\log N)$ bits since there are at most $2(1+pq)$ witnesses. Distinct fixed seeds differ on the closing edge, and unique carries separate different cells and the zero-carry case. This improves the cost per visited pair over rescanning the cycle. At large $h$ the rectangle can still have $pq$ cells.

**A hole after the closure test.** Take $p=2,q=6$ with bit-order labels $0,\ldots,7$, traversal $(6,1,0,3,4,5,2,7)$, and $j=1$. Here $h=6$. For $k=1,3,5$ the band and parity tests all pass and $P_8=0$ throughout these three candidates. At $k=1$ seed one is valid; at $k=5$ seed zero is valid. At $k=3$ the degrees in traversal order are $(1,1,2,2,0,1,2,1)$. Seed zero reaches $x_3=2$ and seed one reaches $x_5=-1$. Thus the feasible second-switch positions, even restricted to parity and closure and allowing either seed, need not form an interval. Filling the gap between feasible endpoints would overcount. Whether the prefix tests admit a more general batch count for arbitrary two-run orders remains open here.

As a finite check, the incremental tree count agreed with direct subset enumeration for all 20,159 labelled cycle and split pairs with $3\le N\le8$, identifying rotations and reversals and testing every $1\le p<N$.

### Counting closure candidates by signature

Assume even $N=p+q$ and carry one between the two runs. Colour the cycle alternately with signs starting at $+1$. Write $a_i$ and $b_i$ for the signs at slot $i$ of the zero and one runs respectively, in bit order. Define
```math
A_j=2a_j+\sum_{i>j}a_i,\qquad
B_k=2\sum_{i<k}b_i+\sum_{i>k}b_i.
```
These are the signed degree sums of the two runs. Thus closure is exactly $A_j=-B_k$ by the prefix identity (reversing all signs preserves its zero test). Closure already implies the band lemma's parity condition: modulo two the signed sum equals the total degree $N-j+k$, so $j+k$ is even. Also $h$ is even, since a closed cycle crosses between the two classes an even number of times and $N$ is even.

**Linear-time filter count.** Compute the signatures by prefix and suffix sums. For a fixed $j$, count the indices of signature $-A_j$ in the integer interval $[4-h-j,4+h-j]\cap[1,q]$. Sweep $j$ downwards and maintain frequencies for the current interval. Both endpoints move right; each $k$ enters and leaves at most once. An array indexed by signed sums in $[-2N,2N]$ gives constant-time insertions, removals and queries. This counts all switch pairs passing both closure and the band in $O(N)$ word operations and $O(N)$ words, even if there are quadratically many pairs. Each pair is counted once, independently of the seed. Binary prefix constraints and the separate zero boundary-carry case are outside this count.

**Quadratic collisions after the band.** Take $p=q=L$ for any even $L\ge2$ and traverse the cycle in increasing bit order. Then $h=2L-2$, and each run has signs $+,-,+,-,\ldots$. The formulas give $A_j=1,-2$ for odd, even $j$ respectively, and $B_k=-1,2$ for odd, even $k$. The band contains every possible sum, so precisely the $L^2/2$ same-parity pairs survive. Exactly one switch pair is binary-feasible. If $j>1$, the preceding zero-run vertex requires degree zero and its adjacent switch requires degree two; their shared edge cannot satisfy both. If $k>1$, the analogous adjacent degrees are two and zero. At $(1,1)$ the two switches pin opposite edge bits and each intervening chain of $L-1$ degree-one vertices flips an odd number of times, giving a unique closed selection. Thus this family defeats explicit listing after signature filtering, although its run cutwidth is only three. It provides no lower bound against other counting methods.

As a finite check, the sliding frequencies agreed row by row with direct integer propagation and the band/parity tests for all 17,949 cycle and split pairs at $N=4,6,8$, identifying rotations and reversals.

### Consecutive anchors and a quadratic family of solutions

Call each vertex of required degree zero or two an anchor. Its two incident bits must equal its pin, half its degree. Between consecutive anchors with pins $b,c$, let $t$ count the intervening vertices strictly along the traversal. Compatibility is exactly $c=b$ for even $t$ and $c=1-b$ for odd $t$, since each intervening degree-one vertex flips the bit. Apply this also from the last anchor back to the first across the closing edge. With at least one anchor these tests are necessary and sufficient and give exactly one selection: start from a pin and propagate through each gap. Adjacent anchors must agree; for a single anchor its only gap has $t=N-1$. Without anchors, all vertices flip, giving two selections for even $N$ and none for odd $N$.

**Quadratically many feasible switch pairs at linear width.** For $m\ge1$, take two runs of length $3m$ with one-based slots $A_i$ (zero) and $B_i$ (one). Concatenate these three lists in cyclic order, increasing the index within each list:

1. The pairs $(A_{2i},A_{2i-1})$ for $1\le i\le m$.
2. The pairs $(A_i,B_i)$ for $2m<i\le3m$.
3. The pairs $(B_{2i},B_{2i-1})$ for $1\le i\le m$.

There are $2m-1$ crossing edges inside the middle list and one on closing the cycle. Hence $N=6m$, $h=4m$ and $w=2m+1$. Choose switches $j=2u-1$, $k=2v-1$ independently for $1\le u,v\le m$. Start with zero on the closing edge. In the first list the degree pairs before, at and after pair $u$ are respectively $(0,0),(1,2),(1,1)$. They preserve zero, change zero to one, and preserve one. The middle list flips the bit $2m$ times. In the last list the corresponding pairs around $v$ are $(2,2),(1,0),(1,1)$, preserving one, changing one to zero, and preserving zero through closure.

Thus at least $m^2=N^2/36$ switch pairs pass the band, signature and every consecutive-anchor test. Each yields a unique subset, and the unique carries distinguish the pairs. Explicit listing therefore takes quadratic time on this family; whether the solutions can be counted in bulk for arbitrary orders remains open. As a finite check, enumeration of all edge subsets at $m=1,2,3$ gave multiplicity one for each of the predicted $1,4,9$ degree sequences, respectively.

### A fixed switch row with independently placed holes

Fix $j=3$ in a zero run of length six, followed in bit order by a one run of length $2+4m$, $m\ge1$. Start the cycle with
$(A_1,A_4,B_1,B_2,A_5,A_2,A_6,A_3)$.
Append $m$ blocks in increasing bit order of their first slots. Within each block label its four consecutive $B$ slots locally by $1,2,3,4$. Independently choose traversal $(4,1,2,3)$ or $(2,1,4,3)$.

For $k\ge3$, local slot 1 in every block is feasible; local slot 3 is feasible exactly in blocks of the second type. Even slots are excluded by the band parity. To see this, the prefix degrees are $(0,1,2,2,1,0,1,2)$, forcing zero on the closing edge and leaving one at entry to the blocks. Thus anchors from the two runs already interleave. Blocks before the active one have four degrees two and preserve one. Later blocks have four flips and preserve zero. The active block must take one to zero. At local slot 1 its traversal degrees are $(1,0,1,1)$ in either order, which works. At local slot 3 they are $(1,2,2,0)$ in the first order, impossible because the last two pins conflict, and $(2,2,1,0)$ in the second, which works.

Even the rejected odd slots pass closure: the two slot-3 degree vectors have the same alternating sum, as do the constant blocks in both orders. They also pass the band: the four cross-run edges give $h=N-4=4m+4$, and every odd $k$ in the blocks satisfies the band at $j=3$. Taking only the first block type therefore requires at least $m$ intervals even within the odd, closure-compatible slots. More generally the $m$ optional slots realize any prescribed subset independently. On this family the exact count for $k\ge3$ is simply $m$ plus the number of second-type blocks. The interval obstruction thus coexists with a count from local data; extending such a count to arbitrary cyclic orders remains open.

As a finite check, direct edge-subset enumeration for every choice of block types at $m=1,2$ gave the predicted multiplicity (zero or one) at every $k\ge3$.

### Linear time for a fixed switch row

Fix the zero-run switch $j$ and assume boundary carry one. The product tree above already counts the row in $O(N+q\log N)$ word operations after linear tree construction. A reverse sweep counts it in $O(N+q)$, using $O(N)$ words, even when the two runs' anchors interleave.

Start at $k=q$. Store all anchors in a cyclic doubly linked list in traversal order, with their pins and a pointer from each bit slot to its node. Between consecutive anchors the composition of the degree-one maps is the identity or the flip according to gap parity. With zero-based cycle positions $s,t$, the gap length is $(t-s-1)\bmod N$ in $[0,N-1]$, including the wraparound. In one cycle scan and a pass over the list, initialize a counter of directed gaps for which this composition fails to take the first pin to the second. By the consecutive-anchor lemma, the cell contributes one exactly when the counter is zero. The switch anchors fix the seed, so a passing cell has multiplicity one.

For $k>1$, moving to $k-1$ changes exactly two partial maps. Slot $B_k$ changes from pin zero to flip, and $B_{k-1}$ from pin one to pin zero. First unlink $B_k$, subtracting its two incident gap indicators and adding the indicator for the joined gap. Then relabel $B_{k-1}$, subtracting and recomputing its two incident indicators in the updated list. Both edits cost constant time from the stored pointers. Even if only two anchors remain, their two directed gaps are distinct. At every tested cell both switch anchors are present. Summing the counter-zero tests counts the row exactly because a subset determines its carries and hence its switches uniquely.

For the full switch rectangle one may sweep either coordinate backwards: on the zero run the deletion and relabelling are the same with pins complemented. Fixing the shorter coordinate gives $O(N\min(p,q))=O(pq)$ word operations for positive $p,q$, plus one $O(N)$ test for boundary carry zero. Space is $O(N)$ and counts fit in $O(\log N)$ bits. This bound visits every switch pair. Reusing a gap counter across whole rows faces a specific dependency: removing an anchor of the fixed run joins two gaps whose other endpoints depend on which moving-run anchors are still present at that cell. A constant-time edit at one cell therefore gives no row-wide correction by itself.

As a finite check, the reverse list sweep agreed cell by cell with multiplicities from direct edge-subset enumeration in all 22,534 switch cells over splits and cycles of sizes three through seven, up to cycle rotation and reversal.

### Threshold rectangles for directed anchor gaps

Fix a traversal and distinct endpoints $u,v$. Take the open cyclic arc from $u$ to $v$, wrapping at the closing edge when necessary. For each run $R$ of length $L_R$, let $a_R$ be the largest slot of its endpoints (default zero) and $b_R$ the smallest slot of its interior vertices (default $L_R+1$). With switches $(s_A,s_B)=(j,k)$, this directed gap exists exactly on the integer rectangle
```math
\max(1,a_R)\le s_R<b_R\qquad(R=A,B).
```
Indeed, the anchors of each run are precisely its prefix through the switch. Within this rectangle only the endpoint at the largest endpoint slot of a represented run can be its switch. For each such run split its interval at equality $s_R=a_R$, separating that singleton from the strict upper part. The resulting at most four rectangles have constant endpoint pins: a switch pins one in $A$ and zero in $B$, and earlier anchors pin the opposite bit. Keep a piece exactly when the XOR of its endpoint pins differs from the parity of the number of interior vertices. The union over ordered endpoints is exactly the set of infeasible switch cells by the cyclic anchor lemma. Two switch anchors always exist; the zero boundary-carry case is separate.

**Quadratic size even after closure filtering.** For even $L\ge4$, start with the traversal
```math
 A_1,\ldots,A_L, B_L,B_{L-1},\ldots,B_1,B_{L+1},B_{L+2}
```
and exchange the positions of $B_2$ and $B_{L+2}$. For each odd $3\le i,k<L$, the directed arc from $A_i$ to $B_k$ has precisely the higher $A$ slots through $L$ and the higher $B$ slots through $L$ in its interior. Its rectangle is the singleton $(i,k)$ because both successor slots occur inside. Its $2L-i-k$ interior vertices flip an even number of times between opposite switch pins. Thus these endpoints alone contribute $(L/2-1)^2$ distinct nonempty incompatible rectangles.

All those cells also pass the earlier filters. There are only two cross-run edges, so $h=2L$ and the band and parity hold. For closure, colour traversal positions alternately starting positive. Before the exchange, the signed degree sum on $A$ is $2-1=1$ for odd $i$. On the descending $B$ list the slots before $k$ in bit order contribute zero in cancelling pairs, the switch contributes zero, and the slots above $k$ through $L$ contribute one. The two appended flips cancel. Exchanging degree two at the positive position of $B_2$ with degree one at the negative position of $B_{L+2}$ subtracts two, giving closure sum zero. Direct checks at $L=4,6,8,10$ verified closure and the incompatible singleton gaps for all $1,4,9,16$ designated cells, respectively.

The worst-case number of pieces in this endpoint-by-endpoint representation is therefore $\Theta(N^2)$, with the upper bound from four pieces per ordered pair. This counts explicit pieces; the union may have a shorter description, and its cardinality may be computed by other means.

### Counting switch pairs by bichromatic box intersections

Fix the closing-edge seed $b$. Split a linear traversal into $f$ maximal fragments of one run (starting at a run boundary minimizes $f$). There is a count-preserving reduction to intersections between two labelled families of integer boxes in $f+1$ dimensions, one box per switch of each run. Only opposite-colour pairs are counted.

At prefix $t$ let $U_t(j)$ be $b$ plus the signed degree sum on zero-run vertices so far, and $V_t(k)$ the signed degree sum on one-run vertices so far, using sign $(-1)^i$ at traversal index $i$ starting at one. Then $x_t=(-1)^t(U_t+V_t)$. Binary validity over all prefixes is exactly that the minimum of $U_t+V_t+(t\bmod2)$ is at least zero and its maximum at most one. On each fragment one summand is constant. Give the passive run the singleton coordinate equal to that constant. For the active run let $m,M$ be the minimum and maximum of its own summand plus $(t\bmod2)$ over the vertices of the fragment. Give it the interval $[-m,1-M]$, dropping its whole box if the interval is empty. These two coordinates intersect precisely when every prefix in the fragment passes. Each nonempty active interval contains at most two integers.

For the last coordinate use the singletons $U_N(j)$ and $(-1)^N b-V_N(k)$. Their intersection imposes $x_N=b$: the total signed degree sum must be zero at even length and $-2b$ at odd length. Thus every intersecting pair reconstructs exactly one closed selection. Sum the two seed counts, retaining duplicate boxes with their switch multiplicities. Distinct seeds differ on the closing edge, and the selected edges determine the carries. The zero boundary-carry case is tested separately as above.

**Construction and cost.** A run's switch move changes two signed degrees, hence adds a constant to each of two suffixes of its prefix-sum array. Maintain that array with the parity offset included in a range-add tree storing minima and maxima. Two suffix updates and $f$ fragment queries give the next box in $O((f+1)\log(N+1))$ word operations (a passive singleton is obtained by a point query and removing its parity offset). Across both colours this costs $O(N(f+1)\log(N+1))$. Endpoints fit in a word of $O(\log(N+1))$ bits.

In particular this is ordinary offline dominance counting: for boxes $[l,r]$ and $[s,t]$ of opposite colours, count the points $(l,-r)$ coordinatewise at most $(t,-s)$. For fixed $f$, a range tree in dimension $2(f+1)$ with subtree counts gives $O_f(N\log^{2(f+1)}(N+1))$ total time, subquadratic in $N$. This recovers a tractable bounded-fragment case already covered by the width algorithm. The reduction also applies to arbitrary interleaving, but then $f$ can be linear and even writing its explicit coordinates can cost quadratic space. A uniform improvement would require exploiting structure beyond this fixed-dimensional bound. See the [range-tree construction](https://is.muni.cz/do/sci/UMS/el/geometricke-alg/pages/07-ortog-range-searching.html).

As a finite check, direct edge-subset multiplicities agreed with the box-intersection predicate for all 45,068 switch-pair and seed choices on cycles of sizes three through seven, over every split and up to rotation and reversal.

### The scalar prefix cost fails the Monge test inside a closure class

Fix a seed $b$ and put $y_t=U_t(j)+V_t(k)+(t\bmod 2)$. Write $C_b(j,k)=\sum_{t=1}^N y_t(y_t-1)$. Every summand is a nonnegative integer and vanishes precisely at zero and one. Thus zero cost tests binary validity; closure still requires $U_N+V_N=(-1)^N b$. For any two rows and columns in increasing switch order, the diagonal sum minus the off-diagonal sum is
```math
 C_b(j,k)+C_b(j',k')-C_b(j,k')-C_b(j',k)
 =2\sum_t (U_t(j')-U_t(j))(V_t(k')-V_t(k)).
```
Expansion cancels the linear and single-run terms. For consecutive switches each factor is a sum of two signed suffix updates, but their inner product can have either sign even within one parity and closure class.

Take $p=q=5$, label columns $0,\ldots,9$ in bit order, and traverse $(9,0,8,4,1,5,3,2,6,7)$ with seed zero on the edge from 7 to 9. The following are the scalar costs, with one-based switch slots.

| $j$ | $k=1$ | $k=3$ |
|---:|---:|---:|
| 1 | 0 | 6 |
| 3 | 10 | 8 |
| 5 | 4 | 14 |

All six cells close and pass the balance band ($h=4$). Since closure separates additively, the three rows have the same final zero-run signature and the two columns have the same final one-run signature. The consecutive two-row minors have mixed differences $-8$ and $12$. Moreover the unique row minima occur at columns $1,3,1$. Thus even on this submatrix neither orientation of the bit order gives monotone row minima, a weaker condition than Monge. Splitting by seed, switch parities and final signatures does not justify a monotone-minima search for zero cost. Other partitions or methods for counting zeros remain possible.

As a finite check, evaluating the signed prefixes reproduced the table, and the zero-cost test with closure agreed with direct edge-subset enumeration for all 45,068 switch-pair and seed choices over splits and cycles of sizes three through seven, up to rotation and reversal.

### Tabulating small switch rectangles

**Theorem.** For two runs in arbitrary cyclic order, the full switch rectangle can be counted deterministically in $O(N^2\log\log N/\log N)$ word operations and $O(N)$ words for sufficiently large $N$. Words have $\Theta(\log N)$ bits with shifts, masks and indexed memory access. The bound includes construction of the table and extraction of the fixed maps. It saves a logarithmic factor up to $\log\log N$ compared with the balanced quadratic case; the earlier $O(pq)$ sweep remains available for thin rectangles.

**Tile representation.** A tile is the product of contiguous intervals of allowed switch slots. Retain, in traversal order, every vertex whose slot is in its run's interval. Every omitted vertex has fixed degree throughout the tile: before the interval the degree is zero on the zero run and two on the one run, and after the interval it is one. Replace each fixed stretch by the composition of its maps, taking identity for an empty stretch. Keep a fixed cut edge and include both the leading and trailing stretches. For a chosen cell the ordered product takes the incoming bit on the cut edge to the outgoing bit on that same edge. Its number of fixed points counts closed selections, including when the fixed stretch across the cut is split between the two ends of the representation. Composition is constant time because a partial map on one bit stores just two outputs in $\{0,1,\bot\}$.

**One reusable table.** At leaf side lengths at most $B$, encode the two lengths, the run and relative slot of each retained vertex, and all intervening fixed maps including the two ends. At most $2B$ vertices and $2B+1$ maps occur. A fixed-length padded record uses $L=O(B\log(B+1))$ bits (the lengths determine how many fields to read). Identical records give identical counts: enumerate the local switch pairs, instantiate the retained degrees by comparison with the local slots, and sum the fixed-point counts. Invalid records may be skipped. Uniformly tabulating all bit strings costs $O(2^L B^3)$ word operations, by direct composition for at most $B^2$ pairs per record. Choose $B=\lfloor c\log N/\log\log N\rfloor$ with a sufficiently small fixed $c>0$ so $L\le(\log_2 N)/2$ for large $N$. The table then costs $O(N)$ to build and fits in $O(N)$ words. Given a leaf representation, packing its fields takes $O(B)$ word operations; only the subsequent lookup takes constant time.

**Extracting the stretches.** Start with the whole rectangle in the original cycle order. Bisect each nonsingleton interval at its midpoint until both lengths are at most $B$. To build each child, scan its parent's representation once. Keep vertices in the child's intervals, instantiate each newly fixed vertex by the before/after rule, and merge consecutive fixed maps in traversal order. Associativity proves the child invariant without rescanning any collapsed stretch. At depth $d$ there are at most $4^d$ nodes, each with $O(1+N/2^d)$ fields by rounded halving. With $D=\lceil\log_2(N/B)\rceil$, summing these scans through depth $D$ costs $O(4^D+N2^D)=O(N^2/B)$. Leaf packing fits the same bound, including clipped tiles. Depth-first construction needs $O(N)$ working words by the geometric decrease along a path. The leaves partition all switch pairs, and unique carries distinguish selections across cells. Add the separate zero boundary-carry test in $O(N)$ time.

As a finite check, recursive restriction and a cache keyed by the relative leaf records were tested at $B=1,2,3$. After adding the zero boundary-carry count, the result agreed with direct integer subset sums for all 2,519 cycle and split instances of sizes three through seven, up to rotation and reversal.

### Packed restriction of neighbouring switch tiles

**Theorem.** For two runs in arbitrary cyclic order the exact count takes $O(N+N^2(\log\log N/\log N)^2)$ deterministic word operations and $O(N)$ words for sufficiently large $N$, in the word model above. The leaf key still records the full relative permutation. The additional saving comes from constructing adjacent child keys a packet at a time using their common parent.

Set $B=\lfloor c\log N/\log\log N\rfloor$ and $S=B^2$, with a sufficiently small constant $c>0$. First use the ordinary recursive restriction down to tiles of maximum side at most $S$. Its extraction bound with cutoff $S$ is $O(N+N^2/S)$, including one scalar scan to pack each resulting tile. Within those tiles, retain the same midpoint subdivision down to side $B$, but switch representations.

**Packet invariant.** Store a sequence of tokens in traversal order followed by one trailing map. A token consists of the fixed map immediately *before* a retained vertex, its run, and its slot relative to the start of its current interval. The trailing map describes everything after the last retained vertex. Use the same field widths throughout the packed levels, reserving $\lceil\log_2 S\rceil$ bits for a slot. Store $B$ tokens per packet except possibly the last. This representation preserves both end stretches at the original cut edge.

To restrict a packet to a child, the table key consists of the packet bits, its valid length, the child's two half-open intervals in parent coordinates, and one incoming pending map. The table simulates the following left-to-right operation. Append each token's preceding map to the pending composition. For an omitted vertex append its fixed map by the before/after rule. For a retained vertex emit the pending map and the rebased token label, then reset the pending map to identity. Return the packed output, its length and the final pending map. Induction on tokens gives precisely the scalar restriction, including a packet with empty output. Start the first packet with identity; after the last, append the parent's trailing map to the pending composition to get the child's trailing map. The count in a leaf is the sum of fixed-point counts of its complete products, so closure and multiplicity use the same cut as at the root.

**Cost of producing a child.** Each lookup emits at most $B$ tokens. Append its result to a partly filled output packet by shifts and masks, flushing at most one full packet and keeping the remainder. Thus outputs from sparse packets are repacked densely in constant time per input packet. A node of side at most $s\le S$ can produce all its (at most four) children in $O(1+s/B)$ word operations. At side at most $B$, concatenate at most two packets, the side lengths and the trailing map into the leaf lookup key in constant time.

Both table keys use $O(B\log(S+1))$ bits including padding and metadata. Choose $c$ so that even the longer key uses at most $(\log_2 N)/2$ bits. There are at most $\sqrt N$ keys per table, and all outputs occupy a constant number of words. Build the restriction table by scalar simulation in $O(B)$ time per key and the leaf table by evaluating at most $B^2$ local pairs in $O(B^3)$ total per key; malformed keys may be discarded. Both builds together cost $O(N)$ for sufficiently large $N$.

At global depth $a$ the packed nodes have side at most $\lceil N/2^a\rceil$ and number at most $4^a$. Summing $O(4^a(1+N/(2^aB)))$ through $\lceil\log_2(N/B)\rceil$ costs $O(N^2/B^2)$, including short boundary tiles and the leaf lookups. The scalar levels cost the same order since $S=B^2$. Depth-first storage is linear, as the representations on a path decrease geometrically up to rounding. The zero boundary-carry case adds one linear scan. The bound improves the logarithmic saving for balanced two-run instances; for thin rectangles the earlier $O(pq)$ sweep is still available.

As a finite check, a packed-token simulation with memoized packet restrictions and packet capacities one, two and three agreed with direct integer subset enumeration on all 2,519 cycle and split instances of sizes three through seven up to rotation and reversal, with leaf side two. At leaf side three, split $(6,10)$ and traversal $(9,0,7,13,4,6,1,10,14,8,3,15,2,5,11,12)$, capacities one through four all gave the same three switch-case solutions as enumeration. This last case exercises repeated packed subdivision. The tests check the packed transition and counts; the table construction and its asymptotic cost are justified above.

### Skipping pairs outside complementary signature classes

**Sparse closure bound.** For a fixed cut-edge seed $b$, let $C_b$ be the number of switch pairs passing closure alone. Their exact solution count can be computed in $O(N(1+\sqrt{C_b}))$ deterministic word operations and $O(N+C_b)$ words, for arbitrary cyclic order and without any contiguity assumption on signature classes. In particular, $C_b=O(N^{2-\epsilon})$ for both seeds gives $O(N^{2-\epsilon/2}+N)$ total time for $0<\epsilon\le2$. The class sizes can be checked before allocating pair lists, so one can still use the packed algorithm on dense instances.

Use traversal signs $(-1)^t$ starting at $t=1$. Write $A_j,B_k$ for the signed degree sums contributed by the two runs (without the seed). Closure requires $A_j+B_k=z_b$, where $z_b=0$ for even $N$ and $z_b=-2b$ for odd $N$. Prefix and suffix sums in bit order compute all signatures in linear time. Bucket the second slots by signature in an array over $[-2N,2N]$ (treat out-of-range queries as empty). Summing the sizes of buckets $z_b-A_j$ gives $C_b$ in $O(N)$ time; walking those lists emits exactly the desired pairs in $O(N+C_b)$ time. If $C_b=0$, stop for this seed.

**Paying for jumps between slots.** Pad the slot grid to a square of power-of-two side $H$ with $N\le H<2N$, ignoring out-of-range slots. Split it into $g$ intervals per axis, where $g$ is the largest power of two at most $\sqrt{C_b}$. Direct-address the $g^2\le C_b$ tile lists and append each emitted pair to its tile. The side $s=H/g$ is $O(N/\sqrt{C_b})$. Construct the coarse tiles by the scalar parent-to-child restriction above. At depth $a$ there are at most $4^a$ records of length $O(1+H/2^a)$, including fixed maps. Thus all coarse extraction through depth $\log_2 g$ costs $O(g^2+Hg)$; depth-first traversal uses $O(N)$ working words besides the lists. No finer subdivision is needed. For each listed cell instantiate the at most $2s$ retained vertices and compose in traversal order, including both end maps. Accept exactly when the product maps $b$ to $b$. All cell tests together cost $O(C_b(1+s))$. Adding extraction and bucketing gives the claimed bound. This charges even for empty coarse tiles, but never evaluates an unlisted cell. Sum over seeds (distinct cut-edge bits) and add the separate zero boundary-carry case once.

**Balanced example with large width and large balance band.** Take $N=4m$, $p=q=2m$, and cyclic run labels $(A,A,B,B)^m$. There are $2m$ internal and $2m$ crossing selection edges, hence $h=2m$ and $w=2m+1$. Within each run assign its first $m$ bit slots to positive traversal positions and its remaining $m$ to negative positions, in any order within each sign. Each run has exactly $m$ positions of each sign. On either constant-sign stretch, advancing a switch by one changes its signed degree sum by minus that sign for $A$, plus that sign for $B$, by the two local degree edits. Thus any final signature occurs at most twice per run. It follows that $C_b\le2p=N$ and the algorithm takes $O(N^{3/2})$ time on this family. More generally the operative quantity is the sum of products of complementary class sizes; even many distinct classes can coexist with one dense product.

As a finite check, signature bucketing, coarse tile restriction and fixed-seed evaluation, including the zero boundary-carry case, agreed with direct integer subset sums on all 2,519 cycle and split instances of sizes three through seven up to rotation and reversal.

### Identical return excursions with different binary counts

The signed prefix sums of the slot signs are unit-step walks. The *final switch signatures* have increments $a_{j+1}-2a_j$ and $2b_k-b_{k+1}$, so steps of magnitude three also occur. Even knowing both complete sign walks, hence every excursion of both signature sequences between successive visits to a level, does not determine the binary count in a complementary class product.

To see this, take two runs of length $5m$ each. In each run partition its first $4m$ bit slots into consecutive quadruples. Use the two local orders from the fixed-row example: independently in each quadruple choose type I, $(4,1,2,3)$, or type II, $(2,1,4,3)$. Traverse the $A$ quadruples in increasing block order, then $(A_i,B_i)$ for $4m<i\le5m$ in increasing order, then the $B$ quadruples in increasing block order, and close. The width is $2m+1$ since the alternating middle and the closing edge give $2m$ crossings.

Use sign $-1$ at the first traversal position. Changing a block type exchanges two slots of the same sign. In bit order the first $4m$ signs of each run are $(+,-)$ repeated; the tail signs are all negative on $A$ and positive on $B$. Hence the *entire* signature sequences are identical for all $2^{2m}$ choices of types. On the odd slots through $4m$ the signatures are $1-m$ and $m-1$, respectively, while the intervening even slots have signatures $-2-m$ and $2+m$. Each successive return thus has the very same two-step excursion on its side. All $4m^2$ odd-slot pairs in this subgrid pass closure and the band ($h=8m$).

**Binary map on the return times.** Local slot 1 always works; local slot 3 works exactly in a type II block, independently on both axes. Indeed, starting with cut bit zero, the $A$ blocks before their switch pin zero, and those after it are four flips. The active $A$ block at slot 1 has degrees $(1,2,1,1)$ and maps zero to one. At slot 3 the degrees are $(1,0,0,2)$ for type I (incompatible adjacent pins) and $(0,0,1,2)$ for type II (zero to one). The middle has $2m$ flips. The $B$ blocks have complementary degrees, so the same criterion takes one back to zero. An accepted switch pins its incident bits, proving uniqueness. If $u,v$ count type II blocks on the two sides, the subgrid count is therefore $(m+u)(m+v)$. In particular it admits $2^{2m}$ distinct feasibility patterns with identical excursions: local slot 1 on the opposite side witnesses each independently chosen slot-3 bit.

The difference also persists for the *whole* complementary class. On tail slot $4m+r$ the signatures are $r-m-2$ and $m+r-2$, so at most one extra row and one extra column join the class. They add at most $4m+1$ feasible pairs. All-type-II and all-type-I instances consequently differ by at least $3m^2-4m-1$ feasible pairs in the full class, despite identical walks, return times and cycle run labels. The obstruction concerns aggregation by excursion data alone. On the displayed subgrid, recording just the active block's partial map distinguishes the two behaviours and gives the product count above.

A targeted check at $m=1,2,3$ compared the full signature arrays across all $4,16,64$ block-type assignments, respectively. Propagation from both seeds gave the stated unique or empty selection at every designated odd-slot pair.

### A neutral threshold-conflict gadget inside one closure class

A four-vertex block can reject precisely the simultaneous activation of two threshold bits. It uses two fresh consecutive bit slots from each run, traversed in the order $A,B,B,A$. Consider switch candidates outside both pairs. Write $u=1$ if the $A$ switch is later than its pair, and $v=1$ analogously on $B$. The two $A$ degrees are then both $1-u$, and the two $B$ degrees both $1+v$. Propagating the entering edge bit by $x'=d-x$ gives the complete binary transfer:

| $(u,v)$ | traversal degrees | partial map |
|---|---|---|
| $(0,0)$ | $(1,1,1,1)$ | identity |
| $(1,0)$ | $(0,1,1,0)$ | $0\mapsto0$ only |
| $(0,1)$ | $(1,2,2,1)$ | $0\mapsto0$ only |
| $(1,1)$ | $(0,2,2,0)$ | empty |

Thus zero is a common boundary state for all three allowed cases, with one internal selection each. Even the rejected case has zero alternating degree sum: the two occurrences of each run have opposite traversal signs.

**Realizing the thresholds with one switch per run.** In bit order give each run a list of disjoint consecutive pairs. Some are selector pairs (at least one per run); the other pairs are assigned one per gadget in that run. The designated switches are the first slots of the selector pairs. Each gadget pair can be inserted after any prescribed number of selectors, including zero or all; several at the same threshold still use distinct slots. In cycle order put all four-vertex gadgets first, then all $A$ selector pairs in their bit-order sequence, then all $B$ selector pairs likewise. Reverse the two vertices within every selector pair. This uses every physical slot exactly once.

For a designated $A$ switch the selector pairs before it have degrees $(0,0)$, its own pair has $(1,2)$ and later pairs have $(1,1)$. The whole selector segment has the single transfer $0\mapsto1$. The complementary $B$ segment has the single transfer $1\mapsto0$. They fix the closing seed at zero, even when every gadget acts as the identity. Hence a designated pair has exactly one selection if it passes every gadget and none otherwise. All designated switches lie in one complementary class product: using signs $-,+,-,+,\ldots$, each gadget contributes zero separately on each run, each constant selector pair cancels, and the two active selector pairs contribute $+1$ and $-1$. A linear number of selectors on each side thus gives a quadratic closure class product. This claim counts the designated subgrid; switches in other slots need their own tests.

**Exact expressive power on that subgrid.** Number the selectors $1,\ldots,P$ and $1,\ldots,Q$. If gadget $g$ follows $a_g,b_g$ selectors in the respective bit orders, it forbids exactly $j>a_g$ and $k>b_g$. The forbidden cells are therefore a union of upper-right quadrants. Conversely any prescribed list of such quadrants is realized by fresh pairs at those cuts. In particular the accepted rows are prefixes of lengths
```math
 L_j=\min\bigl(\{Q\}\cup\{b_g:a_g<j\}\bigr).
```
Bucket the minimum $b_g$ at each $a_g$ and sweep $j$ with a running minimum. This counts all designated selections by $\sum_j L_j$ in $O(P+Q+G)$ operations for $G$ gadgets, even when the cuts on the two sides have unrelated orders. The local test is the one-coordinate orthogonality test, but each candidate's active coordinates form a nested chain as its single switch moves. This explains both the linear count and why concatenating these gadgets alone cannot encode arbitrary Boolean vector lists.

As a targeted check, exhaustive edge-subset enumeration verified multiplicities on every designated cell for all nine placements of one gadget relative to two selectors per run, and for a sixteen-vertex example with two gadgets in opposite bit orders on the two sides. The signed closure test passed on all forty designated cells.

### Factoring a switch rectangle at permanent anchors

Let $R=J\times K$ be a nonempty integer rectangle of switch slots (boundary carry one). Mark every vertex whose required degree throughout $R$ is identically zero or identically two, and label it by its pin, half that degree. This takes constant time per vertex by comparing its slot with the interval endpoints, including the singleton case. With at least one mark, form the open segments between consecutive marks in traversal order, including the last-to-first segment. For a cell to pass, each segment's partial map must take its left pin to its right pin. This condition is sufficient: the pins identify the shared edge bits and each segment propagates uniquely. An empty segment tests equality of pins; a single mark gives one segment with the same pin at both ends. With no marks use one whole-cycle segment and test for a fixed point instead. Every cell still has its two switch vertices of degrees two and zero, so it has at most one fixed seed even when neither vertex is a permanent anchor.

**Local grids.** Write each slot interval in half-open integer form. For segment $s$, start with both ends of $J$ and insert the interior cuts $i,i+1$ for every zero-run slot $i$ in the segment. Partition $K$ analogously with its one-run slots. The required degree depends only on whether the switch is below, equal to or above the slot; thus each product of local intervals has one transfer. Let $u_s,v_s$ count the resulting intervals and put $D=\sum_s u_sv_s$. Each locally failing cell is one rectangle of forbidden *global* slot pairs. Their union is exactly the infeasible part of $R$. In particular, if $a_s,b_s$ count segment slots in $J,K$ respectively, then
```math
 D\le\sum_s(1+2a_s)(1+2b_s)=O\!\left(N+\sum_s a_sb_s\right).
```
The mixed term counts only opposite-run choices in the same segment.

**Counting without expanding the union.** Build a balanced product tree for each segment at its first local cell. Traverse each grid in alternating row directions. Crossing a cut $c$ can change only the two leaves at slots $c-1,c$ of that run, even when consecutive representative slots are far apart. The root gives the required pin or fixed-point test. Emit failing rectangles as pairs of start/end events at their global row boundaries. Sweep these boundaries, maintaining the length of the union of active column intervals in a segment tree (cover counters and covered lengths). Multiply that length by the row distance to the next boundary and sum, then subtract from $|J||K|$. Half-open boundaries count each forbidden pair once even with overlapping failures. Sorting cuts and events, updating products, and computing the union cost $O((N+D)\log(N+1))$ word operations and $O(N+D)$ words, since $D=O(N^2)$. With no permanent anchors this construction need not save any cells. The bound concerns one rectangle; disjoint rectangles can be summed, and the zero boundary-carry case remains separate.

**Dense test family.** Use the preceding threshold construction with $m$ selectors per run and $m$ four-vertex gadgets, all at the cut after $\lfloor m/2\rfloor$ selectors on both sides. Give $A$ a fresh prefix of $2(m+1)$ slots and $B$ a fresh prefix of two slots in bit order. Take the rectangle of *all* slots after these prefixes, including the gadget slots. In cyclic order insert an $A$ prefix pair before each gadget and one after the last gadget; insert the $B$ prefix pair between the two selector segments. These permanent pairs pin zero at the gadget interfaces and one at the selector interface. They preserve the transfers of all designated selector cells and each has zero signed degree sum. Thus the $m^2$ designated pairs still share one complementary signature product, with exactly $(m-\lfloor m/2\rfloor)^2$ forbidden there. Yet each mixed segment contains just two slots per run, and the two long selector segments are pure. Consequently $D=O(N)$ and the full rectangle, including the undesignated slots, is counted in $O(N\log N)$ time. Both the rectangle area and the designated class product are quadratic in $N$.

As a finite check, the union of the local failure rectangles agreed cell by cell with direct edge-subset multiplicities for all 741 nonempty slot rectangles on cycle and split instances of sizes three through five up to rotation and reversal. There were 51 rectangles with no mark, 188 with one and 502 with at least two.

### Planning an adaptive partition before extracting cycle maps

Fix $t$ witness vertices in traversal order. A witness is used on a rectangle $R=J\times K$ only when its degree is identically zero or two there. These marked witnesses suffice for the segment test even if other permanent anchors go unused. Let $H(R)=\sum_s a_sb_s$ over their open cyclic segments, using one whole-cycle segment if none is marked. Here $a_s,b_s$ count slots in $J,K$ in that segment. This certificate can be priced without constructing a single transfer for $R$.

Preprocess the open arcs between successive witnesses and the singleton witnesses as separate pieces (one piece if $t=0$). For each piece store prefix *counts in bit-slot order* for each run. This costs $O((t+1)N)$ time and words. Two differences per piece give its two counts for any rectangle. Test the witnesses from the slot interval endpoints, omit the marked singleton pieces, and add the remaining counts between successive marks, joining across the traversal cut. Taking a product only after summing both counts of a whole segment gives $H(R)$ in $O(t+1)$ operations, including the zero- and one-mark cases.

**Partition rule.** Supply a tree of trial rectangles rooted at the full grid. Each split has two to four nonempty disjoint children covering its parent. For example, one can try cuts just after witness slots and then bounded-depth midpoint subdivision. Let $T$ count all trial nodes, $s=\max(|J|,|K|)$ and $L=1+t+|J|+|K|$. Use the packet side $B$ from the packed restriction theorem. Compute the following score bottom-up, omitting the last option at trial leaves:
```math
 F(R)=\min\left\{(L+H(R))\lceil\log_2(N+1)\rceil,\quad
 L+\lceil s^2/B^2\rceil,\quad L+\sum_{Q\text{ child of }R}F(Q)\right\}.
```
The three choices solve by marked segments, solve by packets, or split. Induction shows that this minimizes the stated budget over all prunings of the trial tree. With constant work to generate each trial split, total time is $O((t+1)(N+T)+F(\mathrm{root}))$ word operations. The planning term is paid even for discarded trials. This is an oracle bound for the specified cuts and witnesses; searching arbitrary partitions has no such guarantee here.

To justify the execution charges, keep all witnesses as delimiters even when their maps become constant. Apart from those delimiters a record contains only in-range vertices and composed fixed stretches, hence has size $O(L)$. Each chosen child is obtained by one ordered parent scan, retaining its slots and composing newly fixed maps. Bounded fan-out charges $O(L)$ to the split, regardless of its balance. At a segment leaf the delimiters expose the chosen pins; the other fixed maps remain part of the segment products. The local grid bound gives $O(L+H(R))$ cells in total, and compressed event coordinates suffice for the rectangle-union sweep. At a packet leaf absorb fixed delimiters in $O(L)$ time and use the packed proof with initial side $s$ and the common tables for $N$. Its scalar levels down to side $B^2$ cost $O(L+s^2/B^2)$; its packed levels cost the same, including leaf encoding when $s\le B$. Build the tables at most once in $O(N)$. Thus only selected splits and leaves materialize maps. Add one linear zero boundary-carry test outside the partition.

**Four rectangles suffice on a family of growing width.** Take $m\ge1$. In bit order each run has a prefix (two slots on $A$, four on $B$), then $m^2$ consecutive pairs, then a tail of $m$ slots. Traverse the following lists in order.

1. The $A$ prefix, then all $A$ pairs in pair order, reversing each pair.
2. $B_1,B_2$, then the two tails interleaved $A,B$ in increasing tail-slot order, then $B_3,B_4$.
3. All $B$ pairs in pair order, reversing each pair; close to $A_1$.

The full grid has no permanent pin: each slot can be the switch and can receive a different degree elsewhere. Yet choosing the first bit slot of any reversed pair on each side gives $m^4=\Theta(N^2)$ feasible cells in one complementary signature product. Indeed, starting at zero, the $A$ prefix pins zero, the active pair takes zero to one, the two $B$ prefix pairs pin one around an even number of tail flips, and the active $B$ pair returns one to zero. Earlier pairs pin the entering bit and later pairs flip twice. Every such pair therefore closes; additive separation of closure on this Cartesian product forces one signature per side. The alternating tails alone give $2m-1$ crossing edges, so width grows at least as $\sqrt N$.

Use just $A_1,B_1,B_3$ as witnesses and split each slot range after its prefix. In three of the four rectangles one side has at most four slots, giving $H(R)=O(N)$ even without marks. On the remaining rectangle all three witnesses pin: the segment between $B_1$ and $B_3$ contains precisely $m$ in-range slots per run, and each other segment has in-range slots from only one run. Thus $H(R)=m^2=O(N)$. A five-node trial tree certifies $O(N\log N)$ for the *whole grid*, including extraction and the prefix strips. Direct propagation checked all 2,298 cells for $m=1,2,3,4$; in the large rectangle the measured mixed terms were $1,4,9,16$, respectively.

### Random cyclic order: a prefix cut and an opposite-pin certificate

Fix the bit order, the positive lengths $p,q$ with $p+q=N$, and the target $0^p1^q$. Draw a uniform cyclic permutation of the $N$ distinct column labels (equivalently shuffle then close the cycle). Orient it for the analysis. The algorithm is deterministic and exact on every order. Its expected running time in this model is $O(N\log(N+1))$ word operations. For every fixed $c>0$ it takes $O_c(N\log^2(N+1))$ with probability at least $1-N^{-c}$, with the cutoff constant chosen below. Both bounds are uniform in the run lengths.

**Deterministic certificate.** Cut both switch ranges after slot $t$, clipping to each length and omitting empty rectangles. Contract fixed stretches in the low-low rectangle in $O(N)$ and solve its at most $t$ by $t$ grid in $O(N+t^2)$ time, for instance by the packed-leaf bound above with the tables built once. In a high coordinate the first $t$ slots are permanent pins, zero on $A$ and one on $B$. Scan for an edge between the two prefixes when both high ranges exist. Such an edge rejects the entire high-high rectangle. Write $I=1$ if that rectangle exists and survives the test, otherwise $I=0$.

Let $G$ be the maximum number of unmarked vertices in a cyclic gap of either prefix used as anchors, taking zero if neither is used. In each high-low or low-high strip use just the high coordinate's prefix. Its mixed term $H=\sum_s a_sb_s$ is at most $tG$: at most $t$ slots of the low coordinate are distributed among gaps, each containing at most $G$ slots of the other side. If the high-high rectangle survives, using either prefix gives $H\le NG$. Scanning the cycle separately for at most three rectangles costs $O(N)$, without a many-witness planning table. The segment union algorithm gives the full deterministic time bound
```math
 O\bigl(t^2+(N+2tG+I N G)\log(N+1)\bigr).
```
This includes the zero boundary-carry scan. In a switch cell the switch pins give at most one closed selection; the segment test enforces wraparound and the disjoint rectangles count each admissible pair once. Short runs have only a low range, so no argument ever samples a prefix larger than its run.

**Largest gap.** The marginal positions of each used prefix are a uniform $t$-subset. The probability a specified cyclic interval of $g\le N$ positions misses it is at most $(1-g/N)^t$. A union bound over starts and the at most two prefixes gives $\Pr(G\ge g)\le 2N e^{-tg/N}$. This proves the proposed maximum-gap estimate without independence. For example $t=\lceil N^{2/3}\rceil$ gives $O_c(N^{4/3}\log^2(N+1))$ with high probability even without the opposite-pin test.

**Why a smaller cut suffices.** When both high ranges exist, the probability of *no directed edge* from the $A$ prefix to the $B$ prefix is exactly
```math
 \binom{N-1-t}{t}/\binom{N-1}{t}\ \le\ \exp(-t^2/(N-1)).
```
Delete the $t$ marked $B$ labels and root the remaining cyclic order at a fixed remaining label. Conditional on that order, their insertion counts in the $N-t$ gaps following remaining vertices form a uniform weak composition of $t$: every composition has the same $t!$ assignments of the deleted labels. The $t$ gaps following marked $A$ vertices must all be empty, which gives the ratio by stars and bars. Survival of the actual undirected test implies this directed event.

For the mean strip cost there is also an exact pair calculation. Two specified in-range slots of opposite runs are distinct from the strip's $t$ anchors. They lie in the same gap precisely when they are neighbours in the cyclic order induced by them and the anchors, an event of probability $2/(t+1)$, including $t=1$. Linearity gives $\mathbb E H=2|J||K|/(t+1)\le2N$ on each strip. No conditioning on the high-high test is needed.

Choose $t=\min(N,\lceil\sqrt{K N\log(N+1)}\rceil)$ for a sufficiently large constant $K$ (depending on $c$ for the stated tail). The initial square costs $O_K(N\log(N+1))$. Each strip has that same expected bound. The surviving high-high cost is always $O(N^2\log(N+1))$ and is paid with probability at most $\exp(-t^2/(N-1))$ when it exists. This proves the mean bound. With probability at least $1-N^{-c}$ the high-high rectangle is absent or rejected and $G=O_c((N/t)\log(N+1))$, giving the claimed tail bound. These are input-distribution guarantees; clustered prefixes can defeat both certificates on an individual cycle.

As a finite check, enumeration of all oriented cyclic orders at $(N,t)=(6,1),(7,2),(8,3)$ gave directed-edge absence frequencies $4/5,2/5,4/35$ and same-gap frequencies $1,2/3,1/2$, respectively.

### Linear expected time from a pin–flip–pin obstruction

**Theorem.** In the uniform cyclic-order model above the exact two-run count takes $O(N)$ expected word operations and $O(N)$ words. The algorithm is deterministic. It has an $O(N^2)$ time bound on every order. A triple of consecutive vertices with equal pins at its ends and degree one in the middle is impossible: the middle vertex would have to flip a bit to itself.

Call the longer run long (break ties in bit order), let its length be $L$, and write $u,v$ for the long and short switch slots. Set $h=\lfloor L/2\rfloor$ and $t=\lceil\sqrt{K N\log(N+1)}\rceil$ for a sufficiently large absolute constant $K$. Work at sufficiently large $N$ that $t<h$; the remaining finite sizes use the direct algorithm. Scan all cyclic triples, including those across the cut. Partition the switch grid as follows.

* For $u,v\le t$, clip to the actual lengths and contract the fixed stretches. The packed theorem costs $O(N+t^2/B^2)=O(N)$ including both tables, since $B=\Theta(\log N/\log\log N)$. Both side lengths, rather than just the number of local candidates, enter this bound.
* For $t<u\le h$ and any $v$, reject the whole rectangle if some triple has both ends among the first $t$ long slots and centre among the long slots above $h$. For $u\le t<v$ use instead the first $t$ short slots as ends and the same long centres. Each rule fixes equal pins at both ends and a flip in the middle, for either target-bit orientation. Skip an empty region. On a missed certificate evaluate that region exactly in $O(N^2)$ by fixed-row sweeps (count only its specified cells).
* For $u>h$, find the largest long slot $m>h$ occurring as a triple centre with both ends among the first $h$ long slots. If there is one, discard $h<u<m$ and sweep the last $D=L-m+1$ rows. Equality $u=m$ must be kept because the centre is then a switch. With no such centre sweep all $D=L-h$ rows. Each sweep takes $O(N)$ even if the long run is the one run, by the symmetric fixed-row algorithm.

These cases partition all cells. The usual fixed-point multiplicities and the separate zero boundary-carry scan still apply. Below, disjoint triples in a uniform random linear representative suffice to bound the probability of missing a certificate in the full cyclic scan.

**Two rare misses.** In either middle-bullet test the end set $X$ has size $t$ and the disjoint centre set $Y$ has size $L-h\ge N/4$. Assign independent colours to positions with probabilities $|X|/N,|Y|/N,1-(|X|+|Y|)/N$. Conditional on the two exact counts, this is the uniform placement of the specified sets. That conditioning event has probability at least $(N+1)^{-2}$: the first binomial count is at its integer mean, a mode; conditional on it, the second binomial count is likewise at its mean. Each mode has mass at least the reciprocal of the support size. Before conditioning, the $\lfloor N/3\rfloor$ disjoint triples have independent $XYX$ events of probability $(t/N)^2|Y|/N$. Hence the actual miss probability is at most $(N+1)^2\exp(-\Omega(t^2/N))$. Choose $K$ so it is $O(N^{-3})$. The two tests may be dependent; summing their expected fallback costs suffices.

**Constant expected terminal width.** Expose only the positions of the first $h$ long labels. Among the same disjoint triples let $Z$ count those with both ends exposed and centre unexposed. With probability $1-e^{-\Omega(N)}$, $Z\ge\delta N$ for an absolute $\delta>0$. Indeed, independent Bernoulli marks of density $h/N$ give a binomial triple count with mean $\Theta(N)$, since $h/N$ is bounded away from zero and one. The binomial lower-tail bound is exponential, and conditioning on exactly $h$ marks costs at most a factor $N+1$ by the mode argument. Given the exposed positions, the last $s$ long labels are uniformly placed without replacement on the complement, for $1\le s\le L-h$. If $D>s$, none hits the $Z$ centres. On $Z\ge\delta N$ this has probability at most $(1-\delta)^s$. Summing the tail, including the exceptional contribution $N e^{-\Omega(N)}$, gives $\mathbb E D=O(1)$. This argument uses the unconditional marginal of the terminal width, without conditioning on either earlier certificate. It accounts for the remaining $O(N)$ expected work.

As a check on rejection and its strict inequalities, for all labelled cycles through size eight starting at size four (up to rotation and reversal) and all two-run splits, a test with $t=\min(2,h)$ used just the disjoint triples of the chosen representative. Each of its 5,439 rejected switch cells was infeasible under direct propagation from both seeds. The expected-time claim follows from the probability bounds above.

### Tiles for a prescribed carry profile

For $r$ runs in bit order prescribe boundary carries $c_0,\ldots,c_r$ with $c_0=c_r=0$. On a run of target bit $t$, equal boundary carries $c$ force constant degree $t+c$. Unequal carries are locally possible only in direction $t\to1-t$: the opposite step would require degree $-1$ or $3$. Thus a changing run switches exactly once. Its degrees before, at and after the switch are $2t,2-2t,1$, respectively. These conditions classify local profiles completely; a locally possible profile can still have count zero after gluing the cycle. Equivalently the changing runs alternate zero-run rises and one-run falls, starting with a rise and ending with a fall (or there are none).

A changing run of length one has a forced slot. Let $d$ count only changing runs of length at least two, and for $d>0$ let $M$ be their maximum length. For fixed $d\ge2$, the count for this profile takes
```math
 O_d\bigl(N+M^d/B^{d-1}\bigr)
```
word operations and $O_d(N)$ words, with $B=\Theta_d(\log N/\log\log N)$ for large $N$. For $d=0$ or $1$ the time is $O(N)$. The input to this bound includes the profile. To obtain the total for fixed $r$, enumerate the at most $2^{r-1}$ internal boundary assignments, skip locally impossible ones and sum the per-profile bounds (allowing $O(r)$ to inspect each assignment). A selected edge subset determines every carry from the low end, hence its profile and all switch slots uniquely.

**Proof.** In one cycle scan compose all constant vertices, including forced switches, into the fixed stretches. Number the $d$ remaining runs and retain their vertices as in the two-run construction. Include their target bits in each table key: knowing only the local slot and dimension would lose the switch direction. A leaf contains at most $dB$ retained vertices. Record all $d$ side lengths, then the traversal-ordered dimension and relative slot of each vertex, with one fixed map per gap and separate initial and final maps at the same cut. These fields, padded to a common length, take $L=O_d(B\log(B+1))$ bits. Each cell instantiates its variable degrees by the three-way comparison above. Deterministic propagation gives exactly one selection per fixed seed of the product; distinct fixed seeds differ on the cut edge. In particular an all-flip even cycle has two fixed seeds. Keeping both end maps in order includes a fixed stretch split by the cut.

Take the constant in $B$ small enough that $L\le(\log_2 N)/2$. Filling the table costs $O_d(2^L B^{d+1})=O_d(N)$ by trying at most $B^d$ cells per record. Counts for a fixed profile are at most $2M^d$ when $d>0$, hence use $O_d(1)$ words. Packing a leaf takes $O_d(B)$ operations. At depth $a$ of simultaneous midpoint bisection there are at most $2^{da}$ nodes of size $O_d(1+M/2^a)$ after root contraction. Each of at most $2^d$ children is built by one ordered parent scan, instantiating newly fixed vertices and composing adjacent maps. Through depth $D=\max(0,\lceil\log_2(M/B)\rceil)$ the scan costs form a geometric sum for $d\ge2$, bounded by $O_d(N+M^d/B^{d-1})$ including leaf packing. Depth-first storage along a path is linear. In particular at $d=2$ the encoding, extraction and closure arguments recover the previous bound.

With no variable slot, compose once. With one variable slot, sweep it backwards using the cyclic anchor list above, complementing the pins for a zero run. Each step deletes the old switch anchor and relabels the preceding slot; all other runs stay fixed. A boundary profile has an even number of changes, so in this case another changing run has a forced switch anchor. At least two anchors therefore remain even after deletion. The directed-gap counter costs constant time per step after linear setup.

As a finite check, direct edge subsets were grouped by their recovered carry profiles. Recursive restriction with leaf sizes one and two matched each profile on all 440 cycles and targets at sizes three through five up to rotation and reversal, and on the twelve-column traversal $(0,4,8,1,5,9,2,6,10,3,7,11)$ with bit-order target $000111000111$, which permits four variable runs.

### Missing prefix conflicts can leave an arbitrary residual order

**Embedding at a fixed cut bit.** Take any two-run instance with lengths $p,q\ge2$, a cyclic traversal cut into a word $W$ of length $n=p+q$, and a prescribed seed $b$. For any even $t\ge2$, prepend $t$ new bit slots to each run and append two more slots $F_1,F_2$ to the zero run. Consider the rectangle of translated old switches $(t+j,t+k)$, $1\le j\le p$, $1\le k\le q$. On this rectangle the zero-run prefix pins zero, the one-run prefix pins one, and both appended vertices flip. Write $P_i$ for the entire new prefix pinning $i$. Use the cyclic traversal
```math
 P_b,\ F_1,\ P_{1-b},\ F_2,\ W .
```
The padding has partial transfer $b\mapsto b$ only: the first prefix forces its input, each flip changes the bit once, and the second prefix accepts the intervening value. Thus each translated cell has exactly the old multiplicity for seed $b$, including at odd cycle length. Restriction to $W$ recovers the old selection by identifying its two boundary edge bits; conversely all padding bits are forced. The separate signed degree sums of the two runs are unchanged: each constant prefix has even length, the two flips belong to the same run and have opposite traversal signs, and the even padding preserves all signs on $W$. Applying the construction once per seed recovers the unrestricted switch-case count by summing the two rectangle counts.

There is no edge between the two prefixes. No length-three conflict on the rectangle has two equal permanent pins around a permanent flip: the only permanent pins are the two contiguous prefixes, and their two separating gaps have lengths one and $n+1$, with opposite pins at either end. Every old vertex takes more than one degree on its slot range. Consequently even cutting at *all* permanent pins leaves every old slot in one segment, with mixed term $pq$. The segment transfer that remains to be tested is precisely the original traversal with its prescribed boundary bit, up to the known flip at its entrance. There is no restriction on the order within that segment.

**Dense balanced witness.** Use the return-excursion family above for $W$, with $p=q=5m$, all quadruples of type I, seed zero, and $t=2m$. Among the $4m^2$ old odd-slot pairs in one complementary signature product, precisely $m^2$ are feasible and $3m^2$ are infeasible. The embedding preserves these counts and signatures on their translated subgrid. The enlarged instance has $N=14m+2$ vertices; its long gap has length $10m+1$, its mixed term is $25m^2$, and the alternating middle inside that very gap retains $2m-1$ consecutive cross-run edges. Thus failure of the permanent opposite-edge and pin–flip–pin tests need not give either a subquadratic mixed term or sublinear interleaving in the surviving rectangle. This obstruction is specific to what can be inferred before subdividing the rectangle; it gives no lower bound for counting the residual instance.

For a finite check at $t=2$, direct edge-subset enumeration compared both run signatures and cell multiplicities on 548 cell/seed choices, using all cycle orders of sizes three through five up to rotation and reversal and all positive splits (including singleton runs for the embedding identity).

### A mixed segment that persists under every rectangular subdivision

Consider strategies that partition the integer switch grid into disjoint axis-aligned rectangles, by any adaptive cuts. Allow a leaf to certify constant feasibility throughout its rectangle at unit cost, or to select any subset of the permanent pins and visit the local interval-grid cells of each resulting segment as in the permanent-anchor algorithm (one whole-cycle grid if there are no pins). Charge one visit per local cell, even granting free partitioning, anchor discovery and map extraction. On a family of linear-size inputs, every such partition has total charge $\Omega(N^2)$. If one also allows a unit-cost table lookup for any rectangle of side lengths at most $B$, the charge is $\Omega(N^2/B^2)$ for $B\ge1$.

**Construction.** Take $p=3m+2$, $q=3m$, and read the following lists in order around the cycle.

1. $(A_{2i},A_{2i-1})$ for $i=1,\ldots,m$;
2. $(A_i,B_i)$ for $2m<i\le3m$ in increasing order, then $A_{3m+1}$;
3. $(B_{2i-1},B_{2i})$ for $i=m,\ldots,1$, then $A_{3m+2}$ and the closing edge.

Write $S=\{1,3,\ldots,2m-1\}$. Every cell in $S\times S$ is feasible with closing bit zero. In the first list the pairs before the active pair pin zero, its degrees $(1,2)$ take zero to one, and subsequent pairs flip twice. The middle list flips $2m+1$ times. In the third list the higher-slot pairs flip twice, the active degrees $(0,1)$ take zero to one, and the lower-slot pairs pin one. The last vertex flips back to zero. The switch pins give uniqueness. This is one complementary signature product on the designated subgrid, by additive separation of closure. The alternating middle also retains $2m-1$ consecutive cross-run edges.

**Rectangle-wise charge.** Suppose $R$ contains $r>0$ designated rows and $s>0$ designated columns. At the cell formed by the *least* such row $j_0$ and column $k_0$, every vertex strictly between $A_{j_0}$ and $B_{k_0}$ in forward traversal has degree one. This is why the two lists of pairs use opposite block orders. That open arc contains the vertices of every larger designated row and every larger designated column in $R$. No vertex on it can be a permanent pin on $R$, since it already flips at $(j_0,k_0)$. Thus all these later vertices belong to one segment for any choice of permanent pins, including a segment crossing the cut. If both lists of later vertices are empty, the leaf costs at least one.

On that segment every later designated slot contributes a distinct interior interval boundary at its own slot, strictly above the least designated slot. Consequently its local grid has at least $r$ row intervals and $s$ column intervals, also when one of $r,s$ is one. A constant-feasibility leaf containing a designated cell can contain at most one: between two designated slots on either axis lies an even slot, and pairing that slot with the other axis's odd slot violates total-degree parity ($N-j+k$ must be even). Therefore the charge of either kind of leaf is at least $rs$. Summing over leaves charges all $m^2$ designated cells once. A packet leaf covers at most $B^2$ of them per lookup, giving the second bound. Since $N=6m+2$, no repeated padding or extra input copies are needed.

This establishes a limit for explicit local-grid visits and bounded-size lookups under rectangular cuts. In particular it matches the order of the packed upper bound at its chosen $B$. Methods that recognize a nonconstant transfer pattern and sum it symbolically, regroup noncontiguous slots, or share whole leaf counts need a different analysis. As a targeted check, direct propagation verified every designated cell and the common-arc assertion was checked on all 15, 280 and 1,419 rectangles meeting the designated subgrid at $m=1,2,3$, respectively.

### Summing transfers across two cuts, with misplaced slots

Let $J,K$ be any nonempty sets of switch slots. Cut the cycle into two consecutive arcs. Suppose every degree on the first arc depends only on $j\in J$, and every degree on the second only on $k\in K$ (constant vertices may occur on either). Write $P_j,Q_k$ for the two partial transfers as $2\times2$ zero-one matrices, with input indexing the row. Then the exact count on $J\times K$ is
```math
 \operatorname{tr}\!\left(\left(\sum_{j\in J}P_j\right)\left(\sum_{k\in K}Q_k\right)\right).
```
For a prescribed cut bit take the corresponding diagonal entry. Indeed multiplication sums over the shared edge bit, the diagonal imposes closure, and distributivity sums over both choices with their multiplicities. A switch pins its incident edges, so every passing cell has a unique selection. This factorization of the *sum* does not require the feasible cells to form a Cartesian product. Both matrix sums can be computed in $O(N\log(N+1))$ word operations and $O(N)$ space: sweep all slots on each axis in bit order, update at most two leaves of the arc's product tree per move, and add its root only at designated slots. Counts are $O(N^2)$. For given slot sets the dependence test is linear: a vertex changes only between the below, equal and above categories for its slot, and the two extreme designated slots suffice to test constancy since the three degrees are distinct. After deleting constant vertices from the cyclic dependence labels, two homogeneous arcs exist exactly when there are at most two changes of axis around the cycle.

There is a quantitative repair when the two given arcs contain misplaced variable vertices. Let $e_A$ count variable $A$ vertices on the second arc and $e_B$ variable $B$ vertices on the first. Cut the corresponding slot axis at $i,i+1$ for every misplaced slot $i$, intersecting the resulting intervals with the designated sets. On each piece its misplaced degrees are constant. The formula now applies separately on at most $(2e_A+1)(2e_B+1)$ disjoint products, in total $O((e_A+1)(e_B+1)N\log(N+1))$ time and linear working space processing one product at a time. This parameter counts misplaced variable slots, independent of the number of interleaved constant vertices.

**Evaluation and a sharp one-swap defect.** On the preceding all-scales family take $J=K=S$. The reversed $A$ pairs alone have transfer $0\mapsto1$ only, for every $j\in S$. The remaining arc (odd flip bridge, $B$ pairs and final flip) has transfer $1\mapsto0$ only for every $k\in S$. Their matrix sums have a single entry $m$ each, giving $m^2$ by the trace formula, directly from the pair pattern. In fact any relabelling confined to one run leaves the other run's paired list intact with a slot-independent transfer (the $B$ list alone maps zero to one). All other vertices of that untouched run are constant flips. Thus feasibility can vary only along the relabelled axis, and the designated support is still Cartesian.

For $m\ge2$, exchange just $A_{2m-1}$ and $B_{2m-1}$ between the two lists. Their traversal positions are both even, so every row and column signature is unchanged, as are the run lengths and slot sets. The cutwidth increases by two: the exchanged vertices sit at the ends of the paired lists, with the $A$ vertex originally between two $A$ vertices and the $B$ vertex originally between an $A$ and a $B$. The designated count becomes $m^2-1$; the only missing cell is $(2m-1,2m-1)$.

To verify the defect, write $z=2m-1$. Immediately before the first exchanged position the incoming bit from seed zero equals $[j=z]$: the preceding $A_{2m}$ flips. The intervening bridge flips an odd number of times. When neither switch is $z$ both exchanged degrees are one. When only $j=z$, the degrees at the exchanged positions become $(1,2)$: starting at one they give zero, then the bridge gives one, then degree two gives one. When only $k=z$, the degrees become $(0,1)$: starting at zero they give zero, then one, then zero. In each case the outgoing bit equals its value before the exchange, so the rest closes as before. At $(z,z)$ the first exchanged degree is zero on input one and fails; the initial pinned $A$ pair forces seed zero. Every successful cell retains a switch pin, ruling out a second seed. The resulting support has full row and column projections with one hole, so a single transposition suffices to destroy Cartesian feasibility. Its two misplaced slots still admit the bounded-piece transfer count above.

For $m=2$, direct enumeration of all $2^{14}$ edge subsets in each traversal gave seed-zero multiplicities $(1,1,1,1)$ before the exchange and $(1,1,1,0)$ afterwards in row-major order. All seed-one multiplicities vanished and all four signed degree sums passed closure in both traversals.

**Sharing the sweeps across class products.** With the same two cuts, let $I_1,\ldots,I_u$ be the nonempty pieces of $J$ cut by the misplaced $A$ slots on the second arc, and $H_1,\ldots,H_v$ the analogous pieces of $K$ for the first arc. Then $u\le 2e_A+1$, $v\le2e_B+1$. All class products together can be counted in
```math
 O\bigl(N+(pv+qu)\log(N+1)+uv\bigr)
```
word operations using $O(N+uv)$ words. Here $p,q$ are the two run lengths. Only the table of class sums has a product-size cost.

Choose one representative $j_i,k_h$ per piece. For each $h$, hold $k_h$ fixed on the first arc and sweep all $A$ slots once. At each designated $j\in I_i$ add the product-tree root to the matrix $X_{ih}$. One sweep thus fills a whole column. On the second arc hold $j_i$ fixed and sweep the $B$ slots to accumulate $Y_{ih}$ for the whole row. The answer is $\sum_{i,h}\operatorname{tr}(X_{ih}Y_{ih})$: misplaced degrees are constant on their respective pieces, so distributivity applies inside each summand. Summing both tables before pairing them would also multiply terms from unmatched pieces.

Build each ordered product tree once. Between successive representatives, keep the swept coordinate at its current endpoint and reverse the next sweep. On the held axis, use the sorted events at slots $s,s+1$ for its misplaced vertices: over the entire monotone sequence of representatives each misplaced vertex changes at most twice. Apply only the crossed events to their leaves; constant vertices can retain their designated-domain values even at unqueried slots. Within a sweep an adjacent move changes at most two leaves. Mark designated slots and their class indices in arrays, building cuts and event lists in bit order in $O(N)$ time. This accounts for sparse slot sets, tree setup and sweep boundaries without rebuilding either arc per class. On the $m=2$ swapped traversal, with the cut after its first four vertices, the class-sum formula gave 3 on $J=K=\{1,3\}$ and 4 on $J=\{1,2,3,4,7\}$, $K=\{1,2,3,5\}$, matching direct fixed-point counts in both cases.

### Joint transfer words on many arcs

Partition the traversal into $f$ arcs, each depending on only one switch on the designated nonempty product $J\times K$. Constant arcs may be assigned to either side. For a slot $j$, let its **transfer word** be the ordered tuple of partial maps on *all* the $A$ arcs at that same $j$; define the $B$ words at $k$ likewise. Let $U,V$ be the numbers of distinct words, counting equality componentwise. Given the partition, the exact switch-case count takes
```math
 O\bigl(N\log(N+1)+fUV\bigr)
```
deterministic word operations and $O(N\log(f+1))$ working words. Arbitrary designated sets can be marked in bit order in $O(N)$ time.

For words $x,y$, interleave their components according to the fixed traversal, compose, and take the number $h(x,y)$ of fixed points (or test a prescribed seed). If $n_A(x),n_B(y)$ are the word frequencies, the answer is $\sum_{x,y}n_A(x)n_B(y)h(x,y)$. This groups actual switch pairs, including noncontiguous slots with the same word. Multiplying sums for individual arcs of the same axis could splice components belonging to different slots. Using the joint frequency prevents precisely those spurious combinations. Each accepted seed determines one closed selection and the selection fixes its switches.

**Constructing the classes without copying $f$ maps per slot.** Sweep each axis in bit order using a product tree on each of its arcs. Keep vertices that are constant on the designated domain at their common value throughout. Each adjacent switch move changes at most two leaves, so updating the arc roots costs $O(N\log(N+1))$ in total. Store the tuple of arc roots in a second, balanced binary tree padded to a power of two with identity maps. Retain each slot's version by copying only paths to changed components; an empty tuple has one identifier. At each height this creates $O(N)$ nodes across all versions. Assign exact equality identifiers bottom-up: leaves use their finite map codes, and at each height radix-sort pairs of child identifiers by two counting-sort passes and give equal pairs the same identifier. Each pass has $O(N)$ items and identifier range $O(N)$, hence all levels cost $O(N\log(f+1))$ time and words. Histogram the root identifiers at designated slots. Keep one representative tree per observed root; traversing its leaves in order costs $O(f)$ per word pair even with padding. No probabilistic fingerprint or precomputed product-size array is required.

**A full-grid regime beyond two-cut separation.** Suppose the bit slots of each run are partitioned into intervals, each occupying its own monochromatic arc; the cyclic order of the arcs and the order within each arc can be arbitrary. If that run has $b$ such intervals, it has at most $7b$ words on its entire switch axis. Indeed, fixing the interval of the switch fixes every *other* arc transfer on that axis. The active arc has at most seven partial bijections on two states (one empty, four singleton and two total). Thus for $f$ intervals altogether the full switch grid takes $O(N\log(N+1)+f^3)$ time. Add one linear test for the zero boundary carry.

For a concrete family let $m$ be even. On each axis make $m$ blocks of $2l$ slots. Traverse $A_1,B_m,A_2,B_{m-1},\ldots,A_m,B_1$, where subscripts here name blocks in bit order. Append two extra bit slots to the zero run, putting the first just after the middle pair of blocks and the second on the closing edge's vertex immediately after $B_1$. Treat each as a singleton arc. In each $A$ block take consecutive slot pairs in increasing pair order and reverse each pair. In each $B$ block take pairs in decreasing pair order without reversing the slots within a pair. There are $f=2m+2$ arcs. With $l=m^2$, $N=4m^3+2$, giving $O(N\log N)$ for the full grid versus the packed worst-case bound of order $N^2(\log\log N/\log N)^2$.

The family has quadratically many feasible cells: choose the first bit slot of any pair in the lower half of the blocks in bit order on each axis. Starting with zero, the active $A$ block sends zero to one, the middle extra vertex flips it back to zero, the active $B$ block sends zero to one, and the final extra vertex closes at zero. Before their respective active blocks the $A$ blocks pin zero and the $B$ blocks flip an even number of times; afterwards the $A$ blocks flip evenly and the $B$ blocks pin one. This gives $(ml/2)^2$ distinct selections. On the full axes every slot varies. In any cyclic interval the excess of ordinary $A$ slots over ordinary $B$ slots is at most $2l$ in absolute value: after deleting the extras the prefix imbalance of the alternating equal blocks ranges from zero to $2l$. Assigning an interval to $A$ and its complement to $B$ therefore misplaces at least $2ml-2l$ ordinary slots, for *every* two-cut choice. At least one opposite-axis class count in the preceding two-cut sweep is linear in $N$ for growing $m$, since each misplaced slot has its own switch equality on the full axis. The new bound relies on repetition of whole transfer words, and can grow large on arbitrary cyclic orders.

As a finite check, joint histograms and direct cell propagation agreed at $(m,l)=(2,1),(2,2),(4,3)$, with $(U,V)=(6,4),(6,4),(10,8)$ and switch-case counts $2,8,45$. Direct enumeration of edge subsets also gave two in the first instance.

### Summing histories by the rank of a monotone carry frontier

There is a different separator on which the product $UV$ does not appear. Fix a cut and direction on the selection cycle. For each run $R$ and each pair of consecutive bit slots $i,i+1$ in that run, draw the interval between their traversal positions. Let $h_R(t)$ count intervals crossing the traversal cut after the first $t$ vertices (exactly one endpoint processed). Thus the parameter measures overlap of intervals in *traversal time*; the slots of a monochromatic arc may have holes in bit order. For arbitrary designated sets $J,K$, exact switch-case counting takes
```math
 O\!\left(N+\sum_{t=0}^{N-1}(1+h_A(t))(1+h_B(t))\right)
```
word operations and $O(N+\max_t(1+h_A(t))(1+h_B(t)))$ words. There is no need to construct transfer words.

**State.** In the boundary-carry-one case normalize the carries on the one run by complementing them. On each run the normalized chain starts at zero, ends at one, and rises once at the selected switch. At a traversal cut record the carry on every crossing interval. Sorted by *bit-slot* index on a run these bits consist of zeros followed by ones, so just the number of leading zeros identifies all of them. Store the count for the two ranks, the incoming selection bit, and the fixed seed on the closing edge. Initially both ranks are zero and the incoming bit is the seed, with count one per seed.

**Update.** At slot $s$ of one run, temporarily augment that run's sorted frontier by its internal links $s-1,s$, omitting external links, whose values are fixed. Enumerate the ranks of this augmented list and of the untouched run. The bits $x,y$ on the two incident carry links are read from the augmented rank and the external endpoint convention. A rise is allowed only at a designated slot. The required degree is $2y-x$ on $A$ and $2-2y+x$ on $B$. Subtract the incoming edge bit, rejecting a nonbinary result. Project the augmented rank onto the old frontier to read the count and onto the new frontier to add it with the new edge bit. The new frontier keeps only links with exactly one processed endpoint. At the last vertex retain precisely the entries whose edge bit equals the seed. For a full-target count add the separate zero boundary-carry case once.

Projection loses no needed correlation: a full solution supplies one augmented rank at each step. Conversely, along any accepted history each internal link was assigned once when first encountered and read consistently at its second endpoint. Every adjacent carry pair is monotone with the required external values, so each run has exactly one rise. The degrees and closed edge bits therefore give a solution. Summing histories with a common frontier is valid because future vertices read only those shared links and the current edge bit. At any fixed frontier, the processed intervals of each run have their endpoint carries specified by that frontier or the external values. At most one such interval can contain a rise; its position has at most the run length many choices. The processed selection edges are then determined from the seed. Counts fit in $O(\log(N+1))$ bits.

Each projection subtracts from the augmented rank the number of omitted positions in its zero prefix; at most two positions are omitted for each projection. Their indices and the sorted frontier can be updated by a linear scan of the changed run's list once per vertex. Augmentation adds at most two ranks beyond the old range of ranks. Thus setup, table clearing and all updates are covered by the displayed bound. It can be evaluated before counting from the interval endpoints in linear time, so the earlier packet or word-frequency bounds remain available for large overlap.

**Separation from word-pair enumeration.** Take the alternating-block construction above with $l=2$ and $m$ divisible by four. On each axis pair up consecutive blocks in the upper half of *bit-block order*. For every such pair exchange the last bit slot of the earlier block with the first bit slot of the later block, leaving traversal positions fixed. These modified blocks each have a hole. In the traversal projected onto one run, the ordinary blocks are still visited in increasing block order on $A$ and decreasing block order on $B$. Each modified pair of blocks together occupies eight consecutive bit slots. Hence at any traversal cut all completed groups of ordinary slots form a prefix or suffix, with at most eight slots in a partly processed group; the two extra $A$ slots add at most two isolated positions. This gives $h_A,h_B=O(1)$ throughout, so the full grid costs $O(N)$.

All designated switches in the unmodified lower half from the preceding construction still work: every exchanged vertex is above these switches and hence flips. There are $\Theta(N^2)$ such feasible cells. On each axis choices in different lower-half blocks yield different transfer words: the active block has the singleton transfer zero to one, whereas an inactive block there either pins a constant or flips evenly. Thus $U,V=\Theta(N)$ for the indicated block partition, while $f=\Theta(N)$ and the run-label order remains highly interleaved. The separator algorithm sums the full grid without enumerating even the distinct word pairs. Its guarantee depends on the chosen traversal's overlap, which can grow on other orders.

As a finite check, rank projection agreed per closing seed with direct edge-subset multiplicities in 718 tests over all cycles and positive splits of sizes three through six up to rotation and reversal, using both the full and odd-slot axes. On the modified family at $m=4,8,16$ the two peak overlap sizes were five and three throughout; full-grid switch counts $20,68,260$ agreed with independent joint-word sums.

### A hybrid vertex order with selection bits and carry ranks

Fix a locally admissible boundary-carry profile with a fixed number $r$ of runs. Process columns in **any** supplied vertex order. After $t$ vertices let $s_t$ count selection edges with exactly one processed endpoint. For each changing run $R$, let $h_R(t)$ count its internal carry links (consecutive bit slots) with exactly one processed endpoint. Constant runs have fixed degrees. The dense frontier table size, up to a constant factor, is
```math
 D_t=2^{s_t}\prod_{R\text{ changing}}(1+h_R(t)).
```
The time bound is $O_r(N+\sum_{t=0}^{N-1}D_t)$ and space is $O_r(N+\max_t D_t)$ in addressable table words. For fixed $r$ and $\max s_t=O(\log N)$, ordinary $\Theta(\log N)$-bit words suffice. For larger cuts the dense table may require exponentially many cells and correspondingly wider addresses.

Use an explicit bit per crossing selection edge and one zero-prefix length per sorted carry frontier, complementing the one-run carries as above. Initially the empty entry has count one. At a vertex temporarily include both its selection edges and both its internal incident carry links on top of the old frontiers. Enumerate the augmented selection mask and ranks. Read the two incident carries, using prescribed endpoint values where necessary. For normalized incoming and outgoing carries $x,y$ the degree is $2y-x$ on a changing zero run and $2-2y+x$ on a changing one run. On a constant run use its fixed degree. Require the two incident selection bits to sum to this degree; a rise may also be restricted to a designated slot set. Add the old projected entry to the new projected entry. Project masks by dropping edges and project ranks by subtracting the number of dropped positions in the zero prefix. At termination read the single empty entry.

Each global assignment follows one sequence of augmented states. Conversely, each selection edge bit is chosen at its first endpoint, matched at its second and then forgotten. The same consistency on carry links and monotonicity at every vertex yield a single switch on every changing run. Thus the last step enforces the cycle constraint without a separate seed sum. Conditional on a frontier, each processed bit-order interval has specified endpoint carries. In each run at most one such interval can contain a rise. After fixing those positions, every processed selection path is determined from its boundary bits, with at most two choices if the whole cycle has been processed. This bounds entries by $2\prod_R |R|$ for fixed $r$. Two temporary edge bits and at most two additional carry links on one axis increase the number of states by at most a constant factor. Keep selection edges sorted by identifier and carry links by slot. Scan the changed lists once per step to find insertion and deletion positions; the scan costs are covered by $D_t$. Mask projections use a constant number of shifts and masks, and rank projections use at most two comparisons. This includes setup and clearing of successive tables.

**An order separating the bounds.** Take two runs of length $4m$ each. Write two lists of groups, indexed by $i=0,\ldots,m-1$. The odd list uses $(A_{4i+1},A_{4i+3},B_{4i+1},B_{4i+3})$, and the even list uses $(A_{4i+2},A_{4i+4},B_{4i+2},B_{4i+4})$. Traverse the odd list forward, then the even list in reverse vertex order, then close. Use the hybrid processing order $A_1,B_1,A_2,B_2,\ldots,A_{4m},B_{4m}$. It is constructed in $O(N)$ from the bit slots, including an inverse traversal array for finding incident cycle edges. In this order each run has at most one crossing carry link. Every selection edge joins slot numbers differing by at most two, including the turn and closing edge. Consequently every crossing selection edge has its processed endpoint within a constant number of slots of the current pair, and $s_t=O(1)$. The mixed table counts the full target in $O(N)$ time and space by evaluating the two boundary profiles.

Either whole-run order exposes all $4m-2$ cross-run selection edges at its middle cut. On the other hand, **every** rotation and either direction of a rigid cycle sweep has rank-table budget $\Theta(N^3)$ on the changing profile. To see this, call the two lists strands. Just before leaving the starting strand, some contiguous end portion of length $x$ of that strand and none of the other has been processed. After traversing the whole other strand, the unprocessed portion of the starting strand has length $4m-x$. At one of these cuts the portion contrasted with an entirely absent or entirely present strand has length at least $2m$. Whole groups in that portion contribute two vertices per run, each with its own odd/even partner on the other strand at a consecutive bit slot. Hence both carry frontiers have size $\Omega(m)$ at the same cut. Each size changes by at most two per vertex, so this remains true for $\Omega(m)$ steps, yielding the lower bound on the sum of the dense rank-table sizes. This comparison prices the respective explicit frontiers; it does not lower-bound all algorithms using a given order.

For $m=1,2$, the hybrid recurrence and direct enumeration of all edge subsets agreed separately for the two profiles: counts were $(1,1)$ and $(1,2)$ in order of increasing boundary carry. A four-run check with run lengths two also agreed for all eight internal boundary assignments, including the two profiles contributing one solution each.

### Finding an order by balancing cross-run incidences

For two runs, consider all shuffles preserving bit-slot order within each run. Each such shuffle keeps at most one internal carry link open per run. Let $S_*$ be the minimum possible **peak number of open selection edges** in this class. A deterministic $O(N)$ construction gives peak $W\le 2S_*+2$. There is also an exact peak optimizer whose search space can be measured in linear time before allocating it. The optimization is over monotone shuffles, not over all vertex orders or the sum of table sizes.

Let $X_i$ be the set of cross-run edges whose $A$ endpoint lies in the first $i$ slots, and $Y_j$ the analogous set for $B$. Store just their prefix cardinalities $x_i,y_j$ to construct the shuffle. At $(i,j)$ advance the unfinished side with smaller cumulative cardinality, breaking ties arbitrarily and taking the remaining side when forced. Each increment is at most two, and both final totals are equal, so $|x_i-y_j|\le2$ throughout, including flat stretches. The two arrays and the actual peak of the returned order are obtained by scanning incident edges.

**Peak guarantee.** Write $a_i,b_j$ for the open internal selection edges in each run and $d(i,j)=|X_i\mathbin{\triangle}Y_j|$. The total cut is $a_i+b_j+d(i,j)$. At a greedy cell $(i,j)$, an optimal path visits a cell $(i,j')$. Since the $Y$ sets are nested,
```math
 d(i,j)\le d(i,j')+|y_j-y_{j'}|
 \le 2d(i,j')+2\le 2(S_*-a_i)+2 .
```
The middle inequality uses the greedy imbalance bound and $|x_i-y_{j'}|\le d(i,j')$. Comparing instead to an optimal cell $(i',j)$ gives $2(S_*-b_j)+2$. Adding $a_i+b_j$ to the smaller bound proves the claim. Thus order construction and exact counting together cost $O(N2^W)$, linear for bounded $S_*$; for example $W\le(1-\epsilon)\log_2 N$ yields a polynomial saving over the packed bound for fixed $\epsilon>0$. This uses the carry ranks separately from the binary selection mask.

**Exact refinement.** Every optimal path lies in the corridor $|x_i-y_j|\le W$, since the imbalance alone lower-bounds its selection cut. For each $i$ the permitted columns form an interval; their endpoints move only right. Two pointers price the corridor by its cell count $K$ in $O(N)$ time. If desired, compute the minimax path there in $O(N+K)$ time and space: at each cell take the maximum of its cut and the smaller reachable predecessor budget, starting at zero and storing a predecessor. For any reachable predecessor its cut gives the new cut by toggling the at most two edges incident to the new vertex; whether a neighbour was processed follows from its slot and the two prefix lengths. Unreachable cells require no cut calculation. Rectangular rows need only their corridor slices. The optimal path is present, so backtracking recovers peak $S_*$. The resulting construction-plus-count bound is $O(N+K+N2^{S_*})$. If every value of $y_j$ occurs at most $g$ times then $K\le(p+1)(2W+1)g$; one may exchange the axes. Bounded stretches without cross-run incidences and bounded $S_*$ suffice for linear time even for the exact optimizer. When the measured corridor is large, the greedy order is already available.

**Why progress by slots can mislead.** With $p=q=2m$, traverse $A_1,\ldots,A_m$, then the pairs $(A_{m+i},B_i)$ for increasing $1\le i\le m$, then $B_{m+1},\ldots,B_{2m}$ and close. The traversal itself is a monotone shuffle of peak two, which is optimal on a simple cycle. Alternating one slot from each run leaves at least $2m-1$ cross edges open at $(m,m)$. Balancing incidences gives a constant peak without knowledge of the construction. On the preceding two-strand family the known bounded-peak monotone shuffle likewise certifies $S_*=O(1)$, so the greedy algorithm automatically finds a linear-time order there as well.

As a finite check, the greedy inequality and equality of corridor and unrestricted minimax budgets held for all 2,519 cycle and split cases of sizes three through seven up to rotation and reversal. On the unequal-progress example at $m=3,8$ the unrestricted optimum was two and the greedy peak was four, with ties taken on $A$.

### Simultaneous incidence bounds as slot precedences

Consider monotone shuffles of $r$ runs. Let $m$ count unordered interacting run pairs (at least one selection edge between them), and let $S_*$ be the smallest peak selection cut among these shuffles. There is a constructive order with actual peak
```math
 W\le rS_*+m b_*\le(r+m)S_* ,
```
where $b_*$ is the *minimum simultaneous peak pair imbalance*. The construction takes $O(N\log(b_*+2))$ time and linear space. It exactly minimizes the imbalance objective, which can differ from the selection-cut objective.

**Feasibility test.** For each interacting pair keep two endpoint lists, one per side, in bit-slot order and with repetitions when a vertex has two edges to that partner. No edge matching between lists is needed for this test. Impose the bit-slot chains as directed precedences. Given a nonnegative integer cap $b$ (also valid separately for each pair), for every incidence rank $k>b$ on one list require the vertex of rank $k-b$ on the opposite list to come strictly before the vertex of rank $k$. Do this in both directions. After placing a vertex all its incidences appear together: the last rank of a repeated slot imposes the strongest requirement. A shuffle obeys the caps exactly when it respects all the precedences. Necessity follows at the step that places rank $k$; conversely, if a processed prefix on one side contains $k>b$ incidences, at least $k-b$ have already appeared opposite it. Thus a topological order is a witness, and a directed cycle certifies infeasibility even when each pair alone is feasible.

The total list length is at most $2N$. For linear preprocessing, bucket directed incidence records by ordered run pair using two stable counting-sort passes on run IDs, starting in slot order. Each cap test then builds and tests a graph with $O(N)$ vertices and edges. Try zero, then double a positive cap until feasible and binary-search the bracket; feasibility is monotone and a cap of $N$ suffices. Finally scan the returned order to measure its actual peak.

**From imbalances to selection masks.** At a returned cut let $a_R$ count open internal selection edges of run $R$. For a pair $e=RT$, its open edge count $d_e$ is the symmetric-difference size of the edge sets reached from the two sides; denote the difference of their cardinalities in absolute value by $z_e$. Compare with a peak-optimal path at a cut having the same progress on $R$. There the $R$ set is identical and the $T$ set is nested with its present value. Its cardinality changes by at most $z_e+d_e^*$, where $d_e^*$ is the open count at that comparison cut. Hence $d_e\le 2d_e^*+z_e$. Use the *same* comparison cut for all pairs incident to $R$: their $d_e^*$ sum to at most $S_*-a_R$. Sum over runs and divide by two to get $\sum_R a_R+\sum_e d_e\le r S_*+\sum_e z_e$. The optimum for the true peak has every imbalance at most $S_*$, proving both inequalities in the display.

Every monotone prefix has at most one open internal carry link per run. For fixed $r$, the hybrid counter for a prescribed profile therefore takes $O_r(N2^W)$ in addition to order construction, with ordinary word addressing when $W=O(\log N)$. The same order can be reused over the at most $2^{r-1}$ boundary profiles. Bounded $r$ and bounded $S_*$ give linear construction and counting; for two runs even $W\le(1-\epsilon)\log_2 N$ gives a polynomial saving over the packed bound for fixed $\epsilon>0$. The guarantee concerns the peak of the binary selection mask in the monotone class, with a separate carry factor in the counting bound.

**Pairwise choices can conflict.** Take three length-three runs with zero-based column labels and traversal $(5,0,4,8,3,7,2,6,1)$. For each pair, in a suitable orientation its two lists of incidence increments are $(2,1,0)$ and $(0,1,2)$. In isolation cap one works: take the latter side's first two slots, the former side's first slot, the latter side's last slot, then finish. Globally every run's first slot contributes two incidences to a partner still at zero, so cap one admits no first move. A small minimax grid check gave $b_*=3$ and $S_*=4$ here. On all 120 cycle/split cases of size six with run lengths $(2,2,2)$ or $(2,1,1,2)$ up to rotation and reversal, exact grid minimization confirmed the precedence-test threshold and the stated peak bound.

### Expected widths for one prescribed profile

Fix a locally admissible carry profile **before** drawing the uniform cyclic order. Let its $d$ freely switching runs have lengths $l_i\ge2$, with $d$ fixed. Using triples entirely within individual runs, an exact deterministic counter takes expected word time
```math
 O_d\!\left(N+\prod_{i=1}^d \min\{l_i,N/\sqrt{l_i}\}\right).
```
In particular, the product is at most $N^{2d/3}$ and is $O_d(N^{d/2})$ when all free runs have linear length. A second regime has **linear expected time for every fixed $d$**: it suffices that at least $\alpha N$ fixed vertices pin the same bit, for constant $\alpha>0$. Fixed vertices may be pooled across runs. These bounds concern one profile; the deterministic worst-case time of the counter is $O_d(N+\prod_i l_i)$.

**Random widths from deterministic cuts.** For a free run of length $l$, put $h=\lfloor l/2\rfloor$. Scan cyclic triples whose two ends are in its first $h$ slots and whose centre is in its last $l-h$ slots. A triple with maximum end slot $a$ and centre slot $b$ forbids $a<j<b$ for this run's switch $j$, regardless of every other switch. Its ends pin the same bit and its centre flips. Keep an initial interval in $[1,h]$ of width $E=\min a$ and a terminal interval in $[h+1,l]$ of width $D=l-\max b+1$; if there is no triple, keep the entire two halves. These extrema may come from different triples since every excluded interval crosses the half boundary. Endpoints at equality are retained.

For disjoint labelled sets of sizes $x,y$, the probability of missing an end-centre-end triple of colours $X,Y,X$ is at most $2\exp(-c x^2 y/N^2)$ for an absolute $c>0$. Here is a comparison that avoids a polynomial conditioning loss. Independently colour positions with probabilities $x/(4N),y/(4N)$ and the remaining probability. The chance that both counts are at most $x,y$ is at least $1/2$ by Markov and a union bound. Given any such counts, fill the deficits by randomly allocating uncoloured positions; symmetry gives the uniform exact-size placement and filling preserves existing triples. Hence the exact-size miss probability is at most twice the unconditional independent-colour miss probability. The latter bound follows by testing $\lfloor N/3\rfloor$ disjoint triples. A uniform linear representative suffices because the algorithm also tests wraparound triples.

For $1\le s\le h$, $E>s$ requires missing the first $s$ ends against all $l-h$ possible centres. For $1\le s\le l-h$, $D>s$ requires missing the first $h$ ends against the last $s$ centres. The two tails are thus bounded by $2\exp(-c' s^2 l/N^2)$ and $2\exp(-c' l^2s/N^2)$ respectively. Summing the tails with weights $(s+1)^d-s^d$ gives
```math
 \|E\|_d=O_d(\min\{l,N/\sqrt l\}),\qquad
 \|D\|_d=O_d(\min\{l,N^2/l^2\}).
```
For $l\ge N^{2/3}$ the terminal scale is at most the initial scale, and for shorter runs use the deterministic cap $l$. Minkowski's inequality bounds the norm of $W_i=E_i+D_i$; Hölder's inequality gives $\mathbb E\prod_i W_i\le\prod_i\|W_i\|_d$ for $d\ge1$. This controls even products of terminal widths on the shared permutation.

**Fixed background.** If $f>0$ fixed vertices pin the same bit, use them as ends and look for the *latest* centre in each free run. Only slots from that centre onwards need be kept (all slots if none). The same miss lemma with $x=f,y=s$ bounds the $d$-norm of this width by $O_d(\min\{l,N^2/f^2\})$. If $g>0$ vertices are fixed flips, take them as centres instead: the earliest maximum of the two end slots in a free run bounds its retained prefix width, of norm $O_d(\min\{l,N/\sqrt g\})$. Intersect these additional restrictions with the two intervals above. The norm of the intersection width is bounded by the smallest applicable bound without conditioning on any other test. In particular $f\ge\alpha N$ gives $O_{d,\alpha}(1)$ expected candidate tuples by Hölder.

**Cost of testing the retained boxes.** The extrema are obtained in $O_d(N)$ time. For each of at most $2^d$ disjoint boxes, contract fixed stretches in traversal order as in the tile construction. A box of positive sides $w_i$ then takes $O_d(N+\prod_i w_i)$ time to count. To see the volume term, sweep a longest side of length $w$ for every setting of the others. After contraction the record has $O_d(w)$ fields. Each fixed stretch transfer can be represented by a bounded-length word of degree maps: the generated semigroup is finite, so keep one shortest representative per map, allowing the empty word for identity. This preserves the cut-edge fixed-point count. Each row now takes $O_d(w)$ including setup by the reverse anchor-list sweep: the old switch is deleted and the preceding slot relabelled. If deletion leaves just one anchor, its sole directed gap wraps back to itself; update each affected directed gap only once. A switch anchor is present at every tested cell. For $d=0$ simply compose once. Disjoint boxes and unique carries ensure that no selection is counted twice.

As a targeted check, 128 seeded shuffles for each of three profiles were tested: run lengths $(4,2,3,2),(3,4,3,2),(2,3,1,4)$ with boundary strings $01010,00010,01010$, respectively, all starting with a zero run. The internal, fixed-pin and fixed-flip tests rejected 66, 54 and 18 tuples respectively, with overlap. All 136 rejected tuples in their union failed direct propagation from both seeds.

### Counting local candidates before choosing a cycle algorithm

For a run of bit $t$ and length $\ell$, use the carry transfer $I+a_\ell E_{t,1-t}$, where $E_{uv}$ has a single one in row $u$, column $v$ (incoming carry indexes the row). Multiply in increasing bit order and take entry $(0,0)$. With $a_\ell=\ell z^{[\ell>1]}$ call the resulting polynomial $C(z)$; with $a_\ell=z^{[\ell>1]}$ call it $P(z)$. Then $[z^d]C$ counts local candidates (boundary profile together with all switch slots) with exactly $d$ freely positioned switches, and $[z^d]P$ counts their profiles. In the product expansion a diagonal step fixes every degree of that run, while an off-diagonal step chooses one of exactly $\ell$ slots. The exponent records only changes with more than one slot. The two external zeros select the desired entry. Cycle edges have not yet been tested.

The same product gives an instance-specific work bound for fixed $r$. To group by the maximum free length $m$, suppress off-diagonal terms for $\ell>m$, starting at threshold $m=1$, and difference consecutive products over the distinct thresholds (use zero as the baseline polynomial). This assigns the no-free-switch class to $m=1$. Write $P_{d,m},C_{d,m}$ for the two coefficient differences. All histograms cost $O(r^3)$ arithmetic operations: at each of at most $r+1$ thresholds a two-entry polynomial row is updated by scaled shifts of degree at most $r$. Coefficients fit in $O(r\log(N+1))$ bits.

Charge $O_r(NP_{d,m})$ for any nonempty class with $d\le1$ by the linear algorithms above. For $d\ge2$ a valid class budget in word operations is
```math
 O_r\!\left(NP_{d,m}+
 \min\left\{C_{d,m}\log(N+1),\;P_{d,m}\,m^d/B_d^{d-1}\right\}\right),
```
where $B_d$ is the leaf side from the fixed-profile bound. For the first term inside the minimum, traverse each profile's slot grid in reflected order (reverse the lower-dimensional sweep on alternate slices). Each move changes one slot by one, hence exactly two leaves of a balanced cycle-product tree. Setup costs $O(N)$ per profile and counting both fixed seeds costs constant time at the root. The other term uses tabulation. Enumerate only completable profiles by precomputing suffix reachability for the two carries and pruning dead branches; this costs $O(r)$ per emitted profile including traversal overhead. Compare the sum of the class budgets with the earlier $N\log(N+1)+N(w+1)2^w$ bound for an available order, using the smaller bound. For fixed $r$ the partial counts of the width algorithm also fit in $O_r(1)$ words: for a fixed cut assignment and run options each processed path fragment has at most one internal selection, and a whole cycle has at most two. This comparison chooses between worst-case bounds; it does not predict wall-clock time.

For four runs starting with zero, lengths $(2,1,2,1)$ give $P=1+3z+z^2$ and $C=1+6z+4z^2$. Lengths $(2,2,2,2)$ give $P=1+3z^2+z^4$ and $C=1+12z^2+16z^4$. Both have five profiles, but their candidate totals are 11 and 29. Direct enumeration of internal carry bits, retaining degrees in $\{0,1,2\}$ and grouping by boundary profile, confirmed the coefficients in both cases.

## Lean coverage

Two statements of the opening sections are verified. [RunCutwidth](../lean/OpenNotebook/RunCutwidth.lean) treats the [width-three family](#tightness-and-an-example) in the multigraph model of [Note 07](07-run-trees.md#lean-coverage): `family_cut` proves that every proper prefix of the bit order is crossed by exactly two selection wires and one carry wire, whatever the wires inside the fragments, and `family_width` that the width of the bit order is three for $r\ge2$. [DegreeBalance](../lean/OpenNotebook/DegreeBalance.lean) proves the [degree-balance lemma](#two-runs-after-gluing-a-degree-balance-filter) in the carry model of [Note 02](02-counting-and-parameters.md#lean-coverage): for the target $0^p1^q$, any cycle order and any solution with carry one between the runs, `degree_balance` gives $4-h\le j+k\le4+h$ and $j+k\equiv4+h\pmod2$, where $j-1$ and $k-1$ count the columns before the switch in each run. `zero_run_monotone` and `one_run_monotone` show that each run switches once, so these are the switch positions of the text.

The finite certificates of four reproduction sections are verified in the same carry model. [SwitchRelations](../lean/OpenNotebook/SwitchRelations.lean) treats the [exact-one relation on three switches](#eliminating-cycle-bits-can-leave-an-exact-one-constraint-on-three-switches). `profile_feasible` and `required_word` show that the displayed boundary carries, with the switches at any slots of the four runs, form an admissible carry vector whose required degrees are $(0,2,1)$ in a zero run and $(2,0,1)$ in a one run before, at and after the switch. With the fourth switch at slot 1, `count_eq` and `exact_one` prove that at each point of the displayed cube the number of selections with these degrees is one when $u+v+w=1$ and zero otherwise. `witness_233`, `witness_211` and `witness_431` check the three witnesses of the table, including their weighted sums, and `integer_closure` the integer outputs of the rejected $(2,3,1)$ from seed 1. `not_pairwise` proves the consequence. On any domain of positions of the first three switches, with the fourth at slot 1, that contains $(2,3,1)$, $(2,3,3)$, $(4,3,1)$ and $(2,1,1)$, no conjunction of unary and binary constraints describes feasibility, even together with integer closure. Slot parities are unary constraints and are therefore included. For the [splice](#two-copies-splice-exactly-but-their-switch-cannot-be-shared-by-a-stable-shuffle), `splice_count` proves that at each point of the product of two cubes the 26-column cycle has as many selections as the two copies together. `splice_total` and `splice_equated` give the nine solutions and, with equal first logical bits, the four plus one. `share_first`, `share_second` and `share_third` check the three rows of the sharing certificate. The reduction of a stable shuffle to these rows, through the forced cut edges, is not formalized.

[ExactOneLayout](../lean/OpenNotebook/ExactOneLayout.lean) treats the [passive Exact-One segment and the guard](#a-five-column-passive-exact-one-segment-and-a-two-position-guard) at the level of the required degrees. `segment_outputs`, `segment_iff`, `acceptance` and `segment_unique` give the successive outputs, acceptance exactly for Exact-One, the eight acceptance bits and the uniqueness of the witness. For every run with $n\ge3$ slots and every switch slot $1\le s\le n$, `guard_iff` proves that the guard accepts exactly when $s=1$ or $s=n$, and `guard_early_edges` and `guard_late_edges` check the stated outgoing bits. `anchored_iff` and `anchored_count` show that anchors of degree zero separate the segments of a cycle. `layout_iff`, `layout_count_le`, `encode_iff` and `encode_decode` then prove the statement for a layout with $m$ guards and at least one segment in all, with every switch inside its run and every port strictly between $P$ and $L$ of its run. The degree word of the single-cycle layout has a selection exactly when every switch is at $F$ or $L$ and the decoded assignment satisfies every clause with exactly one true literal; that selection is unique, and switch vectors correspond to assignments. `layout_length` counts the $6(m+h)$ columns. The numerical instance (column indices, bit order, the cycle as a permutation) and the computation that its prescribed profile requires these degrees are not formalized.

[CarryPin](../lean/OpenNotebook/CarryPin.lean) treats the [spurious tail carry and the carry pin](#a-spurious-tail-carry-and-a-transparent-six-column-carry-pin). `cyclic_triples` proves that the four cyclic triples have no exact-one assignment. `spurious_solution` and `spurious_carries` check that the displayed 48-column selection hits the target with the displayed degree and carry strings. `spurious_boundaries` checks that only $c_{32}$ differs from the prescribed boundary carries, and `pinned_excludes` that every admissible carry vector with the degrees of this selection has $c_{32}=1$. `pin_zero` and `pin_one` give the complete solution lists of the local pin equation for $U=42$ and $U=21$. The insertion of the pin into an instance, the bijection obtained by collapsing the path and the variable-parameter transfer are not formalized.

[IdentityMatrix](../lean/OpenNotebook/IdentityMatrix.lean) treats the [four runs with an identity matrix](#four-runs-with-an-identity-matrix-of-global-switch-compatibilities) for every $m\ge1$ and every $1\le j,k\le m$, on the numerical instance itself. It uses [CarryProfiles](../lean/OpenNotebook/CarryProfiles.lean), where `requiredAt_fun` and `carryFeasible_fun` compute required degrees and admissibility when the bits and carries are given by formulas. `order_perm` proves that the displayed cycle is a permutation of the $5m+4$ columns, `profile_feasible` that the carry vector with rises at $A_{2j-1}$ and $B_{2k-1}$ and both singletons resetting is admissible, and `required_word` that its required degrees are the anchored word of the text. `pair_degrees`, `types_accept`, `type_words` and `outputs` give the degree pairs by block, the identity relation on pair types, the bit words $0000,1110,1010$ and the outgoing bits. `extends_iff` and `identity_count_sel` prove that selecting $A_{2j-1}$ and $B_{2k-1}$ extends exactly when $j=k$, with a unique edge subset then, and `solutions` that this subset solves the weighted equation. `distinct_rows`, `label_bound` and `rect_bound` prove the consequences. The rows have distinct completion sets. A label from the first axis that answers every second-axis query takes at least $m$ values, and a cover of the accepting cells by all-accepting rectangles has at least $m$ rectangles. The remark on the weights of $V$, the statement about targets outside the compiler image and the linear-time count are not formalized.

[TwoRunCertificates](../lean/OpenNotebook/TwoRunCertificates.lean) treats three finite certificates of the [two-run section](#two-runs-after-gluing-a-degree-balance-filter). For all $p,q$ and all switch slots $1\le j\le p$, $1\le k\le q$, `switch_feasible` and `switch_required` prove that the carry vector rising at the zero-run switch and falling after the one-run switch is admissible. Its required degrees are $(0,2,1)$ in the zero run and $(2,0,1)$ in the one run, before, at and after the switch. `switch_solution` proves that a selection with these degrees solves the weighted equation and has no other carry vector. For the [hole after the closure test](#updating-the-glued-cycle-and-testing-prefixes), `hole_filters` checks $h=6$ and that the cells $k=1,3,5$ pass the band, parity and closure tests. `hole_seeds` checks the valid seeds, the degrees at $k=3$ and the outputs $x_3=2$ and $x_5=-1$. `hole_not_interval` proves that exactly $k=1$ and $k=5$ among them have a selection. For the [Monge test](#the-scalar-prefix-cost-fails-the-monge-test-inside-a-closure-class), `cost_mixed` proves the displayed identity for the mixed difference of the scalar costs, for every traversal, seed, pair of rows and pair of columns. `monge_table` checks the six costs of the table, $h=4$, and the band and closure tests of the six cells. `monge_minors` checks the mixed differences $-8$ and $12$ and the unique row minima at the columns $1,3,1$. `monge_zero_cost` checks that on the table zero cost at seed zero is exactly binary validity from that seed. For the [neutral gadget](#a-neutral-threshold-conflict-gadget-inside-one-closure-class), `gadget_degrees` and `gadget_degrees_one` derive the degrees $1-u$ and $1+v$ from the switch positions. `gadget_table` checks the four partial maps and the zero alternating degree sums. The realization of the thresholds by selector pairs and the count $\sum_jL_j$ are in [ThresholdGadgets](../lean/OpenNotebook/ThresholdGadgets.lean).

[TwoRunFamilies](../lean/OpenNotebook/TwoRunFamilies.lean) treats two families of the same section for every value of their parameter. `closes_of_selection` proves that the degree word of any selection passes the closure test, since its signed degree sum telescopes. For the [quadratic collisions after the band](#counting-closure-candidates-by-signature), let $L\ge2$ be even and traverse the cycle in increasing bit order. `coll_internal` proves $h=2L-2$ and width three. `coll_signatures` gives $A_j=1,-2$ and $B_k=-1,2$ for odd and even slots. `coll_closes` and `coll_band` prove that closure, equivalently $A_j=-B_k$, and the band with its parity test each keep exactly the pairs of equal parity. `coll_collisions` counts $L^2/2$ surviving pairs and exactly one feasible cell. `coll_count` proves that only $(1,1)$ has a selection, with the two adjacent-anchor conflicts of the text. `coll_solution` proves that this selection is unique and solves the weighted equation. For the [quadratic family of consecutive anchors](#consecutive-anchors-and-a-quadratic-family-of-solutions), let $m\ge1$. `anchorOrder_perm` proves that the three lists form one cycle through the $6m$ columns, and `anchor_filters` proves $h=4m$ and width $2m+1$. It also proves that every cell $(2u-1,2v-1)$ passes the band, parity and closure tests. `anchorWord_eq` gives the degree pairs of the text, and `anchor_count` proves that each of these $m^2$ cells has exactly one selection. `anchor_solutions` proves that this selection solves the weighted equation and that different cells have different selections (`switchCarries_inj`). The linear-time filter count and the other families of the section are not formalized.

[ConsecutiveAnchors](../lean/OpenNotebook/ConsecutiveAnchors.lean) proves the [consecutive-anchor lemma](#consecutive-anchors-and-a-quadratic-family-of-solutions) for every cyclic degree word with entries at most two. `exists_word` writes such a word as anchors, each preceded by its run of degree-one vertices, followed by a final run. `ps_word` proves that along a path each degree-one vertex flips the bit and each anchor requires its pin on both edges. `anchor_lemma` proves that with at least one anchor there is exactly one selection when every gap test passes, including the gap across the closing edge, and none otherwise. `single_anchor` treats the single gap $N-1$, and `no_anchor` gives two selections for even $N$ and none for odd $N$ without anchors. `anchor_subsets` transfers the counts to edge subsets, so a word with an anchor has at most one.

[ReturnExcursions](../lean/OpenNotebook/ReturnExcursions.lean) treats the family with [identical return excursions](#identical-return-excursions-with-different-binary-counts) for every $m\ge1$ and every choice of quadruple types on both sides. `excOrder_perm` proves that the traversal is one cycle through the $10m$ columns, and `excWord_eq` gives the degrees of every cell with both switches among the first $4m$ slots. `exc_ps` and `exc_count` prove that such a cell has exactly one selection, with seed zero, when each switch is at local slot 1 or at local slot 3 of a type II quadruple, and none otherwise. `exc_total` then gives the subgrid count $(m+u)(m+v)$. `exc_pattern` proves that local slot 1 on the opposite side witnesses every chosen type, so the $2^{2m}$ choices give distinct feasibility patterns. `altSum_excOrder` computes the signed degree sum block by block, and exchanging the two slots of one sign leaves each block unchanged. Hence `exc_signatures` proves that the signature sequences of both runs do not depend on the types. Their values are $1-m$ and $m-1$ on odd slots through $4m$, $-2-m$ and $2+m$ on even slots, and $r-m-2$ and $m+r-2$ on the tail slot $4m+r$. `exc_filters` proves $h=8m$ and width $2m+1$, and shows that all odd pairs through $4m$ pass the band, parity and closure. `inClass_iff` proves that the complementary class of the odd slots gains only the tail row $4m+3$ and the tail column $4m+1$. `count_le_one` bounds every cell by one selection. Together they give `class_gap`: in the whole class, the all-type-II instance has at least $3m^2-4m-1$ more solutions than the all-type-I instance.

[TwoRunThresholds](../lean/OpenNotebook/TwoRunThresholds.lean) treats the family showing [quadratic size even after closure filtering](#threshold-rectangles-for-directed-anchor-gaps) for every even $L\ge4$. `thrOrder_perm` proves that the traversal with $B_2$ and $B_{L+2}$ exchanged is one cycle through the $2L+2$ columns. `thr_arc` proves that the open arc from $A_i$ to $B_k$ consists of the higher slots of both runs through $L$. `thr_gap` proves that for odd $3\le i,k<L$ this directed gap exists, with both endpoints anchors and only degree-one vertices inside, exactly at the switch cell $(i,k)$. `thr_cells` proves that this cell has no selection, since opposite switch pins are joined by an even number of flips (`ps_gap`). The same theorem proves that the cell passes the band and parity with $h=2L$, and the closure test. `thr_designated` counts $L/2-1$ odd slots on each side, hence $(L/2-1)^2$ distinct singleton rectangles. The general rectangle description and its four pieces per ordered pair are not formalized.

[TwoRunHoles](../lean/OpenNotebook/TwoRunHoles.lean) treats the [fixed switch row with independently placed holes](#a-fixed-switch-row-with-independently-placed-holes) for every $m\ge1$ and every choice of block types. `rowOrder_perm` proves that the prefix and the $m$ blocks form one cycle through the $8+4m$ columns. `rowWord_eq` gives the prefix degrees $(0,1,2,2,1,0,1,2)$ at $j=3$ and every $k\ge3$, with degree two in the earlier blocks and four flips in the later ones. `row_ps` proves that the seed on the closing edge must be zero and that the active block must take one to zero. `row_count` then proves that for $k\ge3$ local slot 1 has exactly one selection in every block, local slot 3 exactly in the blocks of the second type, and the other slots none. `row_subset` restates this for any prescribed set of second-type blocks. `row_total` proves that the exact count over $k\ge3$ is $m$ plus the number of second-type blocks. `row_filters` proves $h=4m+4$ and that, at $j=3$, the band keeps exactly the odd $k$, every one of which passes closure, the rejected ones included. `row_intervals` proves that with only the first type the feasible odd cells are separated by rejected odd cells passing both tests, hence form $m$ separate intervals. `row_solutions` proves that the same counts hold for actual edge subsets and that each subset solves the weighted equation.

[ThresholdGadgets](../lean/OpenNotebook/ThresholdGadgets.lean) treats the [realization of the thresholds](#a-neutral-threshold-conflict-gadget-inside-one-closure-class) for every layout. The bit order of each run is any list of selector pairs and gadget pairs, with one pair of each of the $G$ gadgets on each side. A gadget pair can follow any number of selectors, and several pairs can share a threshold. The traversal takes the gadgets in increasing order, each $A,B,B,A$. It then takes the reversed selector pairs of $A$ and of $B$ in bit order. `gadOrder_perm` proves that this uses every physical slot exactly once, and `map_rank` numbers the selectors $1,\ldots,P$ in bit order. For designated switches at first slots of selector pairs, `gadget_block` derives the gadget degrees $1-u$ and $1+v$. `gadWord_eq` gives the selector pairs $(0,0),(1,2),(1,1)$ and $(2,2),(1,0),(1,1)$, and `gad_segments` the single transfers $0\mapsto1$ and $1\mapsto0$. `gad_ps` proves that the closing seed is zero. `gad_count` proves that a designated cell has exactly one selection when no gadget has $j>a_g$ and $k>b_g$, and none otherwise. `gad_solutions` transfers this to edge subsets, which solve the weighted equation. `gad_signatures` proves that the two runs have signatures $+1$ and $-1$ at every designated switch, so every designated cell lies in one complementary class product and passes closure. `rowLen_iff` and `gad_rows` prove that the accepted columns of row $j$ are the prefix $k\le L_j$, and `gad_total` that the designated count is $\sum_jL_j$. `realize` proves the converse: every list of thresholds $a_g\le P$, $b_g\le Q$ comes from a layout. The bucketed sweep and its running time are not formalized.

[BalancedSignatures](../lean/OpenNotebook/BalancedSignatures.lean) treats the [balanced example with large width and large balance band](#skipping-pairs-outside-complementary-signature-classes) for every $m\ge1$. The traversal is cut before an $A$ pair, with sign $-1$ at the first position. Each run puts its first $m$ bit slots at positive positions and its last $m$ at negative positions, under four arbitrary permutations. `balOrder_perm` proves that the traversal is one cycle through the $4m$ columns. `altSum_balOrder` proves that the signed degree sum of any degree assignment does not depend on the permutations. `bal_internal` proves $h=2m$ and width $2m+1$. `bal_signatures` gives the signatures $2-j$ and $j-2m-2$ of the zero run and $k-2$ and $2m+2-k$ of the one run on the first and last $m$ slots. `bal_twice` proves that every signature value occurs at most twice per run, and `bal_closure` that at most $2p=N$ switch pairs pass closure alone. The running time of the algorithm on this family is not formalized.

[FourRectangles](../lean/OpenNotebook/FourRectangles.lean) treats the family of [four rectangles of growing width](#planning-an-adaptive-partition-before-extracting-cycle-maps) for $M$ pairs and tails of length $m$; the text takes $M=m^2$. `fourOrder_perm` proves that the three lists of the text form one cycle through the $p+q$ columns. `four_no_pin` proves that no vertex has a permanent pin on the full grid. With both switches at the first bit slot of a reversed pair, `fourWord_eq` gives the degrees of the text. `four_ps` and `four_count` prove that each of these cells has exactly one selection, with seed zero. `four_total` counts $M^2$ such cells, that is $m^4$ for $M=m^2$, and `four_solutions` transfers the count to edge subsets, which solve the weighted equation. `four_signatures` proves that the signatures are $1-m$ and $m-1$ on all of them, so they lie in one complementary signature product and pass closure. `four_width` proves that there are $2m+2$ crossing selection edges, so the width is $2m+3$, and that its square is at least $N$ for $M=m^2$. `four_segments` proves that on the rectangle after both prefixes the witnesses $A_1,B_1,B_3$ have the constant degrees $0,2,2$. The three open segments they cut hold $(2M,0)$, $(m,m)$ and $(0,2M)$ in-range slots of the two runs, so $H(R)=m^2$. The other three rectangles, the trial tree and the running time are not formalized.

Not formalized: the counting theorem and its running time and space bounds, the run transfers and the table algorithm, the ETH lower bound, the exact counter built on the filter, the other statements of the two-run section, the reproduction sections from [updating all second-switch positions](#updating-all-second-switch-positions-by-nearest-anchor-records) on, and the later sections of this note.

## Reproduction

`count_by_runs` in [run_counting.py](../run_counting.py) takes the target bits least significant first, the cyclic list of columns, and an optional run order. The default is bit order. Run `python verify.py` from the repository root. It compares the resulting counts with exact integer subset search on all 440 simple cycle and target cases with three to five columns up to cycle rotation and reversal, and on 240 further seeded instances with up to twelve columns. Each case uses bit order and a seeded permutation of the runs.

### Eliminating cycle bits can leave an exact-one constraint on three switches

Even one fixed carry profile on four runs can induce a genuinely ternary relation on the switch coordinates. Take run lengths $(4,3,3,3)$, target bits $0000\,111\,000\,111$ in increasing bit order and boundary carries $(0,1,0,1,0)$. Number columns from zero and traverse the simple selection cycle in order
$$
 (3,12,6,2,1,9,4,5,11,0,10,8,7).
$$
Fix the fourth switch at slot 1. In the first three coordinates restrict to the one-based pairs $(2,4),(3,1),(1,3)$ respectively. Encode each pair's first entry by zero and its second by one. After eliminating all selection bits the relation on this cube is exactly $u+v+w=1$.

The table gives the complete verification. Bits of a witness are on the outgoing edges in traversal order. A dash means neither cyclic seed works.

| First three switches | Outgoing edge bits | First three switches | Outgoing edge bits |
|---|---|---|---|
| $(2,3,1)$ | — | $(4,3,1)$ | 1000011100011 |
| $(2,3,3)$ | 1001111100000 | $(4,3,3)$ | — |
| $(2,1,1)$ | 0101100100011 | $(4,1,1)$ | — |
| $(2,1,3)$ | — | $(4,1,3)$ | — |

To reproduce each entry, assign degrees before, at and after the switch as $(0,2,1)$ in a zero run and $(2,0,1)$ in a one run. For seeds 0 and 1 iterate $x_i=d_i-x_{i-1}$ around the listed cycle and require binary outputs and return to the seed. Direct enumeration of all $2^{13}$ edge subsets gives the same table. The rejected $(2,3,1)$ even passes integer closure with seed 1: the first three outputs are $0,1,-1$, and the final output is 1. All switches in each displayed pair have identical parity.

Every pair of entries of $(2,3,1)$ occurs in a feasible triple, as witnessed by changing just the remaining coordinate. Consequently a conjunction of unary and binary constraints on the original switch positions cannot describe feasibility, even augmented with integer closure and slot parities. Restricting larger slot domains to the displayed pairs preserves any such description, so the obstruction applies to the unrestricted instance with the fourth coordinate fixed as well. This concerns direct constraints after eliminating the edges; auxiliary states or a sum of pair costs tested by a global equation have different expressive power.

### Two copies splice exactly, but their switch cannot be shared by a stable shuffle

Concatenate the two 13-column bit orders with the displayed carry profile in each copy (in particular carry zero at the join). In each selection cycle cut the edge from column 10 to column 8 and reconnect each 10 to the other copy's 8. This makes one simple 26-column cycle. Column 10 is the fourth run's first slot, with required degree zero. Both new edges must therefore be absent; restoring the two absent old edges is a bijection to independent selections on the original cycles. On the displayed cube there are nine solutions. Externally equating the first logical bits would leave five, four with that bit zero and one with it one. The splice itself imposes no such equality.

**Sharing test.** Keep this splice, the fourth switches, and the indicated slot pairs of the other coordinates. Replace the two copies of one logical run by any stable shuffle of their columns into one changing run of the same target bit. Even allowing the single switch *anywhere* in that shuffle, no selection exists. This obstruction concerns the degree constraints alone, so no assumption about how the other run boundaries could be laid out is needed.

Indeed at least one copy misses the unique switch. In that copy the degrees on the shared coordinate, in its original slot order, are $p^a1^{L-a}$, where $p=0$ for a zero run and $p=2$ for a one run, and $0\le a\le L$. These are the degrees before and after the other copy's switch. The splice still forces both cut edges absent. The following finite certificate tests the missed copy on its original cycle, allowing either logical value on each remaining free coordinate:

| Shared coordinate | $L$ | Feasible combinations of the other two bits, by $a=0,\ldots,L$ (counts) |
|---|---:|---|
| first | 4 | 0, 0, 0, 0, 0 |
| second | 3 | 0, 0, 0, 0 |
| third | 3 | 0, 0, 0, 0 |

To reproduce the certificate, form the four degree words exactly as in the preceding table, replacing only the tested word by $p^a1^{L-a}$. For each combination try both cyclic seeds in the displayed traversal, discarding a nonbinary output or a failed return. Equivalently enumerate the 8192 edge subsets once and look up the resulting degree vectors. Thus even a change of local edge witnesses cannot rescue this particular interleaving. The two-position domains and fixed profile are external restrictions throughout. A different port could read a column strictly between two candidate switches: on a zero run its degree is one for the earlier switch and zero for the later one, without ever being the switch itself. The splice test leaves open how to use that signal in a composable clause gadget.

### A five-column passive Exact-One segment and a two-position guard

Prescribe a rising zero run for each variable. In bit order use a first slot $F$, a private slot $P$, one port per occurrence, and a last slot $L$. Encode false by a switch at $F$ and true by a switch at $L$. Every occurrence port then has degree $1-x$ for logical bit $x$. The cycle order can send different ports of the same run to different clauses.

For a clause on $x,y,z$ put five columns of degrees $(1-x,1,1-y,1,1-z)$ in traversal order between zero edge bits. Starting from zero, the successive outgoing values are
$$
  1-x,\quad x,\quad 1-x-y,\quad x+y,\quad 1-x-y-z .
$$
The last is zero exactly for Exact-One. In all three one-hot cases each intermediate value is binary, so the witness is unique. For the eight inputs in lexicographic order the acceptance bits are $0,1,1,0,1,0,0,0$.

**Guard.** In a separate zero-ended segment use the traversal $(P,F,1,L,1)$, where the two numerical entries denote constant-degree-one columns. For an early switch the degrees are $(1,2,1,1,1)$ and the outgoing bits are $(1,1,0,1,0)$. For a late switch the degrees are $(0,0,1,2,1)$ and the bits are $(0,0,1,1,0)$. At any strictly interior switch $F$ has degree zero and $L$ degree one. The edge leaving $F$ must then be zero, and the last three columns are three flips, contradicting the zero exit. Thus under the prescribed profile the gadget itself enforces the two positions, independently of the occurrence count.

**Single-cycle layout under the profile.** For $m$ occurring variables and $h>0$ clauses, follow each rising zero run in bit order by a singleton falling one run (degree zero). Append a flat zero run of length $h$ and a flat one run of length $2m+2h$, both with boundary carries zero. These supply exactly $m+h$ zero anchors and $2m+2h$ degree-one fillers in total. In traversal order concatenate the $m$ guards and $h$ clause segments, inserting one anchor before each segment, and close to the first anchor. All columns occur once on this simple cycle, including distinct ports for repeated occurrences. Every anchor forces both incident bits zero. Consequently each source solution gives exactly one selection with this profile, and each such selection decodes to a source solution. There are $6(m+h)$ columns and $2m+2$ target runs, independent of how the $3h$ occurrences are distributed among the variables.

The remaining external restriction is the run-boundary carry profile. The proof forces the two allowed switch slots *within* that profile; it does not exclude solutions using another profile of the numerical instance.

### A spurious tail carry and a transparent six-column carry pin

The four cyclic triples $(x_i,x_{i+1},x_{i+2})$ modulo four are unsatisfiable, since summing gives $3\sum_i x_i=4$. Nevertheless the preceding unpinned layout can hit its target. Take the 48 target bits $(0^6 1)^4 0^4 1^{16}$ in increasing bit order. Use the following traversal (one anchored segment per line), with outgoing selection bits alongside:
```
 6  1  0 32  5 33     011100
13  8  7 34 12 35     011010
20 15 14 36 19 37     011010
27 22 21 38 26 39     011010
28  2 40  9 41 16     010101
29 10 42 17 43 23     101010
30 18 44 24 45  3     101010
31 25 46  4 47 11     101010
```
The degree string and carry string (including both ends) in bit order are respectively
```
211111021111102111110211111002112011111111111111
0111111011111101111110111111001111000000000000000
```
Each column satisfies the carry equation and summing the selected weights gives the target $281470817017920$. Of the prescribed run-boundary carries, only $c_{32}$ differs: the tail zero run rises and the final one run falls. Pinning this boundary excludes this witness.

**Carry pin that transmits either selection bit.** At any chosen bit boundary insert six consecutive columns, numbered locally from zero. Independently choose any selection edge and replace it by a path through those six columns in traversal order $(1,2,5,4,0,3)$. Use local target $U=42$ to pin zero or $U=21$ to pin one. Write the seven path-edge bits from entrance to exit, including the two terminal edges. The complete list of solutions to the local weighted equation is

| $U$ | incoming and outgoing carries | path words |
|---|---|---|
| 42 | $(0,0)$ | 0110000, 1100111 |
| 21 | $(1,1)$ | 0011000, 1001111 |

To verify completeness, enumerate $e\in\{0,1\}^7$ and retain $\sum_{j=0}^5(e_j+e_{j+1})2^{p_j}=U+64c_{\rm out}-c_{\rm in}$ for each binary carry pair and the stated permutation $p$. Local weighted equality gives the unique binary carry chain by the column equation. In each row the terminals agree and each terminal value has exactly one extension. Collapsing the path thus recovers exactly the old selections having the specified boundary carry, with degrees at both old endpoints preserved. Subdividing an edge retains a simple single cycle.

Consequently all $2m+1$ internal run boundaries of the passive layout can be pinned successively, using either row as required. This makes its prescribed-profile bijection unconditional on the augmented instance. Each insertion increases the run count by at most seven (six inserted bits and two new interfaces replacing one old interface). The total is at most $2m+2+7(2m+1)$ runs and exactly $6(m+h)+6(2m+1)$ columns. The pins cost a constant per original run boundary regardless of occurrence counts.

**Variable-parameter transfer.** Let a uniform single-cycle algorithm decide existence in time $2^{g(r)}N^{O(1)}$, where $g(r)=o(r)$. Then Positive Exact-One 3-SAT on $m$ occurring variables and $h$ clauses is decidable in $2^{o(m)}(m+h)^{O(1)}$ time, without a bound on occurrences per variable. The same implication holds from exact subset counting to exact assignment counting by the bijection. Indeed the pinned construction has $N=18m+6h+6$ and $r\le16m+9$; even for nonmonotone $g$, its maximum over $1\le r\le16m+9$ is $o(m)$, by splitting off a fixed initial interval. Constructing the instance takes polynomial time. Here $N$ counts columns: the $N$ ordinary binary edge weights together have $\Theta(N^2)$ digits, since each position occurs twice and an edge weight has length one plus its larger endpoint index. Explicit serialization therefore fits the polynomial factor. The premise concerns an algorithm for the cycle and the conclusion concerns positive exact-one clauses; transferring the conclusion further to general 3-SAT would require a separate parameter analysis. The implication itself uses neither ETH nor its counting analogue.

### Four runs with an identity matrix of global switch compatibilities

Consider summarizing a switch slot of one run by a class label: two slots may share a label only if every choice in the other run has the same feasibility after closing the selection cycle. Even at four runs the number of necessary classes is unbounded. In fact an identity submatrix survives closure.

For $m\ge1$ take target runs in bit order of lengths $(3m+2,1,2m,1)$ with bits $(0,1,0,1)$. In the first zero run name the first $m+2$ slots $H_1,\ldots,H_{m+2}$ and its remaining slots $A_1,\ldots,A_{2m}$. Name the second zero run's slots $B_1,\ldots,B_{2m}$ and the singleton one columns $U,V$ respectively. In each zero run designate its odd *labelled* slots as candidate rises. On these choices both singletons must reset the carry: the second rise requires an incoming zero and the final carry is zero. All $H$ slots and both resets have degree zero. This restricts a submatrix of the instance's actual solution relation; other switch choices need not be excluded.

Use one cycle consisting of the following blocks for $i=1,\ldots,m$, followed by $(H_{m+1},V,H_{m+2},U)$ and closure:
$$
  (H_i, A_{2i}, B_{2i-1}, A_{2i-1}, B_{2i}).
$$
All $N=5m+4$ columns occur exactly once. The highest column $V$ touches only low prefix slots below $U$, so even its two weights are strictly below the target. For either axis the degree pair in labelled order within block $i$ is $(0,0)$ before the chosen block, $(2,1)$ at it, and $(1,1)$ after it. Write the two pairs as $(a,b),(c,d)$. Anchors require zero edge bits at both ends of the four-column word $(b,c,a,d)$. Starting at zero, the outgoing bits are $b,c-b,a-c+b,d-a+c-b$. Testing the three pair types on each side gives the identity relation on types. For equal types in the order just given the bit words are $0000,1110,1010$ respectively; for unequal types some bit is nonbinary or the last bit is nonzero.

Thus selecting $A_{2j-1}$ and $B_{2k-1}$ extends precisely when $j=k$, with a unique full edge subset then. The $m$ rows have distinct completion sets, witnessed by the $m$ columns. A label sent from the first axis that must answer every second-axis query needs at least $m$ values; likewise a union of all-accepting Cartesian rectangles needs at least $m$ rectangles on this submatrix. This lower bound already applies after gluing, on targets outside the alternating compiler image. Equality of the two indices itself gives a succinct joint rule and a linear-time count of the designated cells; the bound concerns row equivalence and rectangle covers.

### Updating all second-switch positions by nearest-anchor records

Fix a four-run profile with exactly two free switches $j,k$ on runs $A,B$ of lengths $p,q$. All other degrees are prescribed. Read just the $B$ slot numbers in cyclic traversal order, cut this list at any supplied point, and let $H$ be the height (in vertices) of its min-Cartesian tree: the smallest slot is the root and the lists to its left and right define its subtrees. The entire profile can be counted deterministically in $O(N\log(N+1)+p(1+H)\log(N+1))$ word operations and $O(N)$ words. The roles can be exchanged. This bound permits arbitrary placement and ordering of the other run and arbitrary interleaving. For example, arranging the $B$ slots in the inorder of a balanced tree labelled in heap order gives $H=O(\log q)$ and near-linear time even for two linear-sized axes.

**Invariant.** Maintain one integer per $k$, the number of incompatible directed gaps between consecutive anchors in cyclic order. A gap fails if the two pins differ by a bit other than the parity of the number of intervening vertices. A zero count means one solution: the switch pins fix the seed and compatible gaps propagate it around the whole cycle. Positive counts mean none. Initialize for $j=1$ by sweeping $k$: the initial anchor list and count take a scan, and advancing $k$ relabels its old switch and inserts the next one, editing only incident gaps. Ordered-set updates cost $O(\log N)$. Store the resulting array in a range-add tree with minimum and number attaining the minimum. Its root gives the row count in constant time (zero if the minimum is positive).

**Whole-row update.** Advancing $j$ likewise relabels one anchor and inserts one at a former flip. At the edit position obtain, for every $k$, the nearest *other* anchor and its pin on each side. For an insertion replace the old predecessor-to-successor gap by two gaps. For a relabelling subtract the two old incident failure indicators and add the two new ones. On each interval of $k$ with constant neighbour identities and pins the resulting increment is constant, so add it once over the interval. If predecessor and successor coincide, the old insertion gap goes all the way around the cycle; count it once. During a relabelling there is always another anchor because slot 1 of $B$ is active for all $k$.

To find the intervals, maintain the fixed and currently active $A$ anchors in cyclic order, including $B$ slot 1 as a permanent stopping point whose pin depends on $k$. For each direction from the edited vertex, stop at the first such other point. Among the $B$ slots encountered strictly before the stop, the nearest active one is the first with slot number $i\le k$. Only strict record minima in that directed scan can be answers. Their thresholds, and the singleton equality cases $k=i$ where the switch pin reverses, suffice; include $k=1$ for the stopping pin as well. Overlay the two breakpoint lists, splitting at $i$ and $i+1$ inside the domain. This partitions by the *change in gap count*, even if the valid positions themselves have many holes.

For implementation, precompute the first $B$ in either direction and next-strictly-smaller links on doubled $B$ lists by monotone stacks. Jump from record to record until passing the stop, using cyclic distances. On any nonwrapping sublist its successive record minima are ancestors of the starting slot in the min-Cartesian tree: each is the minimum between itself and that slot. The same holds in reverse. A wrapping scan splits into two such sublists, giving at most $2H$ records per side. Each record's answer interval follows from its threshold and the preceding record's threshold. Sorting or merging the endpoints and applying the range additions costs $O((1+H)\log(N+1))$ per edit, including maintenance of the stopping set. Sum the root counts over $j$ for counting, or stop at the first positive row for decision. Counts of pairs fit $O(\log(N+1))$ bits. A monotone slot list can have linear height, so the bound claims a gain under a testable order condition.

### Parity range updates on monotone batches of switch slots

Keep the preceding two-switch profile. Number traversal positions $0,\ldots,N-1$ from a fixed cut, and write $z(k)$ for the position of the $k$-th slot of run $B$. Partition its **slot indices** into $t$ consecutive batches on each of which $z$ is increasing or decreasing. Different batches may be interleaved arbitrarily on the cycle. Exact counting takes $O(tN\log(N+1))$ word operations and $O(N)$ words. One can obtain a partition in linear time by repeatedly taking a longest monotone prefix of the remaining indices. In particular if both run orders are increasing in traversal order, both Cartesian heights are linear, yet a single batch suffices even for linearly many interleaved fragments.

For a directed gap from $x$ to $y$, put $\lambda(x)=\mathrm{pin}(x)\mathbin{\mathrm{xor}}(x\bmod2)$. Compatibility is exactly
\[
 \lambda(x)\mathbin{\mathrm{xor}}\lambda(y)
 =1\mathbin{\mathrm{xor}}\bigl((N\bmod2)[y\le x]\bigr).
\]
Indeed the number of intervening flips is $y-x-1+N[y\le x]$, including the full turn when $x=y$. Thus a moving endpoint of known pin only needs its position parity once relative order is fixed.

Process one batch $[l,h]$ at a time, sweeping $j$ anew. Slots of $B$ below $l$ are permanent prefix pins, those above $h$ are flips. Use the previous gap-count invariant, but store two range-add minimum/count trees: the batch indices in increasing order separately for each parity of $z(k)$. Each interval restricted to one parity occupies a contiguous range in its tree. Initialize the first row by a cycle scan and the usual successive $k$ edits. For each row sum the multiplicities of zero minima in the two nonempty trees.

**Why each edit costs only logarithmic time.** For an edit at $e$ obtain the two nearest other stopping anchors from the ordered set of fixed pins, current $A$ pins and $B$ slots through $l$ (slot $l$ is always active). Split the monotone batch according to the position of $z(k)$ relative to $e$ and those two stops, isolating equalities. Also isolate the first rank of each piece and $l$, to distinguish a switch pin from a prefix pin. There are constantly many pieces, found by binary search. On an open position piece before this singleton refinement, all batch slots of earlier rank pieces are active and all later pieces inactive. The active prefix of the current piece has two extremal positions: its first slot and $z(k)$. Viewed from $e$ up to either stop, this piece lies wholly inside or wholly outside that directed arc. When inside, the nearest active slot it supplies is one of those two extrema, according to the scan direction. Accordingly each actual neighbour is fixed or is $z(k)$, with a fixed pin type on the refined piece. Comparisons against neighbours from other pieces cannot switch inside it because their position ranges are disjoint. The cyclic seam also has fixed crossing status, including coincident neighbours. By the displayed identity, the change of the incident gap failures is constant on each refined piece of each position parity.

Use one representative of each nonempty parity range to compute its increment. Actual neighbours there can be obtained in $O(\log N)$ by predecessor/successor search on the monotone active prefix $[l,k]$ and comparison with the two stops, cyclically. Add the increment to the range; take parity-specific endpoints by binary search. This charges the construction and the $O(p)$ edits per batch, without visiting all second-axis positions per row. It also preserves the unique selection of each zero entry. The minimum on an unrestricted interval need not move uniformly: the two trees are what allow alternating position parities to affect the minimum differently. The bound depends on the number of monotone batches, which can itself be linear.

### A joint sweep for noncontiguous monotone slot subsequences

For the same two-switch profile let $z(k)$ be the cycle position of slot $k$ on the second axis. Suppose the indices can be coloured with $t$ colours such that $z(k)$ is increasing within each colour, even though the colours may alternate in both orders. Let $C$ be the number of distinct signatures defined below. The whole profile can be counted deterministically in
$$
 O((N+q t^2+p C(t+1)^3)\log(N+1))
$$
word operations and $O(N+qt)$ words ($p,q$ are the two domain sizes). In particular two interleaved increasing subsequences suffice for $O(N\log N)$, even when the previous contiguous-batch and record-height bounds are both quadratic up to logarithms. One can construct the colouring in $O(q\log(q+1))$ by appending each position to the subsequence with largest last position smaller than it, opening a new one if necessary. The bound uses the actual number of colours obtained.

For each threshold $k$ record the last active slot in each colour (its **tip**), or absence if it has none. The signature stores the active colours in order of their tips' cycle positions, the position parity of each tip, and the colour containing slot $k$. Only this last tip has the switch pin; all other active slots have the prefix pin. There are $C\le\min(q,\, t\,t!\,4^t)$ signatures: encode the active subset, its order, tip parities and switch colour. Build these lists by scanning the thresholds, sorting the signatures lexicographically, and retaining the sorted threshold indices of each class. Each class has its own range-add minimum/count tree initialized by the ordinary first-row sweep. Maintain the sum of their zero multiplicities by subtracting and restoring a root contribution at each update.

Fix an insertion or relabelling at position $e$ of the first axis. In each direction take the arc strictly before the next stopping anchor as in the record sweep (slot 1 is always a stop). Cut each arc at the traversal seam if needed. In each resulting ordinary interval, the slots of any one colour form a contiguous slice of its list. Find the two slice ends by binary search. With increasing positions, the first active slot on a forward scan is the first of the slice once activated. On a backward scan the first active slot is absent, the colour tip, or the last slot of the slice, according as the threshold is before, inside or after its rank range. Split at both endpoint ranks and just after each to distinguish the switch pin. Isolate $k=1$ for the stopping pin. This produces $O(t)$ threshold intervals. Within one such interval the candidate list on each side consists of fixed positions and named tips. A tip can cross a fixed candidate at most once because its positions increase: for each possible tip and each of the $O(t)$ fixed slice ends and stops, add cuts for the first threshold at or beyond, and strictly beyond, that position (binary search in the tip's colour list). These additional $O(t^2)$ cuts are shared by *all* intervals of this edit.

Within each refined interval and signature, all comparisons are fixed: tip against tip by the recorded order, tip against a fixed endpoint by the extra cuts. Wrapping arcs have already been split into ordered pieces; coincident predecessor and successor give the full-turn gap. Both pins and position parities of the winning neighbours are known. The preceding parity formula therefore gives a constant change in the number of failed gaps throughout this class subrange. For each nonempty subrange evaluate one representative in $O(t\log(N+1))$ by searching the colour lists and apply one range addition. This accounts for all active colours jointly, with no product of independent colour counts. Each row contributes its exact number of feasible pairs, with one closed selection per pair. Summing the edit costs gives the displayed bound.

**Test of the shortcut.** Place the successive second-axis slots at positions $4i+2,4i$ for $i=0,\ldots,h-1$. They form two increasing subsequences but require linearly many contiguous monotone batches; their traversal-order rank list $2,1,4,3,\ldots$ has linear Cartesian height. From a position just beyond them, looking backwards with no intervening stop, the nearest active slot is the running maximum position. Apart from the initial pair it belongs to the switching colour at odd thresholds and to the *other* colour at even thresholds. All its positions have the same parity. Ignoring that other colour gets even the nearest pin wrong. For a two-sided separation place the first-axis slots in the remaining odd positions in the same swapped-pair order, with two fixed reset columns appended after both lists. Both axes then have linear batch count and linear height. The running-maximum test itself concerns an unobstructed arc; actual edits use the stopping anchors described above. The joint sweep processes the entire layout with two colours. For arbitrary permutations neither a bounded colour count nor a bounded number of signatures follows from existence of a long monotone subsequence. This result gives a conditional speedup; the packed-tile bound above remains the guaranteed arbitrary-order saving.

### Two prefix dictionaries for arbitrary cyclic orders

**Theorem.** For any fixed carry profile with two free switches the exact count takes deterministic $O(N^{3/2}\log^2(N+1))$ word operations and $O(N^{3/2}\log(N+1))$ words, with no hypothesis on the two permutations. In particular this improves the packed-tile time bound for balanced domains, at a higher space cost. The two-run problem needs at most a constant number of profiles. Thin domains can still use the earlier sweep.

**Rank normalization.** Cut the selection cycle, fix the incoming seed $e$, and number traversal positions $t=0,\ldots,N-1$. Let $F$ be the fixed anchors; let $A_{\le j},B_{\le k}$ be the active slot prefixes including their switches. For a vertex set $D$ write $P_D(t)$ for the parity of the number of its members at or before $t$. A degree-one vertex flips the bit; an anchor preserves it modulo two. The only possible outgoing bit modulo two is therefore
$$
 e\oplus ((t+1)\bmod 2)\oplus P_F(t)\oplus P_{A_{\le j}}(t)\oplus P_{B_{\le k}}(t).
$$
This candidate solves the integer equations exactly if it equals the required pin at every anchor and $N-|F|-j-k$ is even. Indeed equal incoming and outgoing bits at an anchor give exactly twice the bit as degree, while unequal bits give degree one elsewhere. The parity condition returns to the seed even on odd cycles.

**Mutual prefix tests.** Build the first dictionary in coordinate order “all $F$ in a fixed order, then all $A$ in bit-slot order”. Its stored word for threshold $k$ is $P_{B_{\le k}}(t)$ read in that coordinate order. For $j$ the desired prefix, of length $|F|+j$, has letter
$$
 \mathrm{pin}_j(t)\oplus e\oplus((t+1)\bmod2)\oplus P_F(t)\oplus P_{A_{\le j}}(t).
$$
It enforces every fixed and active $A$ anchor at once. In the second dictionary read only the $B$ slots in bit-slot order, store $P_{A_{\le j}}(t)$ for each $j$, and query the analogous length-$k$ prefix (including $P_F$ in its formula). This enforces the active $B$ anchors. The dictionaries are sorted lexicographically, breaking ties by threshold index. Every query yields one interval of ranks by two binary searches. No interval assertion in the original slot order is required.

At the rank of $j$ in the second dictionary, draw a vertical segment spanning its answer interval of $k$ ranks in the first. At each $k$ rank draw a horizontal segment spanning its interval of $j$ ranks. Omit empty intervals. The intersections are precisely the pairs passing both tests. Count them by sweeping $j$ ranks, adding and removing horizontal segments at their inclusive interval endpoints (remove after the query), with a range-sum tree on $k$ ranks. Separate the two parities of $k$ to enforce closure. This costs $O((p+q)\log(N+1))$ after the intervals are found. Sum over both seeds; every feasible pair has one selection because a switch is an anchor.

**Exact implicit comparisons.** Explicit strings would cost quadratic time. In each dictionary extend every query arbitrarily beyond its tested prefix by using the ordinary prefix pin of its run everywhere on that run except at the switch, where it reverses. Each list of successive stored words or extended queries is now generated from its first word by complementing a traversal suffix (the newly active slot's contribution to $P$) and at most two point flips (moving the exceptional pin). Compute initial words by traversal scans.

Partition the dictionary coordinates, in *string order*, into blocks of $D=\lceil\sqrt N\rceil$ letters. Within each block store bits in *traversal order*, using a balanced binary tree. For every version save the block root identifiers. Intern ordered pairs of child identifiers in a deterministic balanced search dictionary shared by stored words and queries within that block. Store each identifier together with the identifier of its bitwise complement, constructing both from the children. Thus complementing a whole subtree takes constant time. A suffix update restricted to a block is a suffix in its tree order; binary search and path copying need $O(\log(N+1))$ nodes per block, including the point edits. Interning costs an additional logarithmic factor. Equal root identifiers are exact equality certificates in either order, since the coordinate permutation is fixed for that block. The $O(N)$ versions use $O(N(1+N/D)\log(N+1))$ nodes and root references in total.

To compare strings up to any prefix length, skip equal complete blocks by root ID. In the first unequal or partial block inspect at most $D$ bits in string order using precomputed traversal indices and tree access. Each comparison costs $O(1+N/D+D\log(N+1))$. Sorting and all interval searches use $O(N\log(N+1))$ comparisons. These bounds include construction, give the claimed complexity, and use no fingerprints with collision risk. As a separate check on the reduction, explicit dictionary sorting and prefix intervals on 600 seeded cyclic layouts agreed with direct integer propagation on all 35,908 pair/seed tests (198 accepted).

### Streaming the two prefix dictionaries in near-linear space

For the same fixed profile with two free switches in arbitrary cycle order, the exact count takes deterministic time $O(N^{3/2}\log^2(N+1))$ and **$O(N\log(N+1))$ working words**. The reduction in space comes from computing only those first differences that separate groups of thresholds. The time exponent stays the same.

Process one dictionary and one seed at a time. Include both stored words and the full extensions of queries described above, with distinct identities even for duplicates. There are $M=O(N)$ words. Read the dictionary-coordinate blocks from left to right, retaining ordered buckets of words equal on the processed prefix. Initially there is one bucket. For the current block alone, replay both histories using the shared intern table, traversal-suffix updates and point edits above. With block length at most $D$, this costs $O(N\log(D+1)\log(N+1))$ time and $O(N\log(D+1))$ words, including all versions of this block. The initial letters and update lists for the two histories can be prepared once in linear space.

Within each bucket group by root identifier in $O(M\log(M+1))$ total time per block. A bucket with one group needs no letter inspection. If it splits into $h$ groups, sort one representative per group by block content. Inspect the letters in dictionary order using traversal-tree lookups, at cost $O(D\log(D+1))$ per comparison. Between consecutive children store the common-prefix length of their representatives, including the earlier blocks. All descendants on the two sides share this same first difference. Thus each old separator survives refinement, and an ordered list of buckets with labelled gaps suffices. Discard all block roots and nodes before advancing.

Over the entire scan the sum of $h-1$ over splits is at most $M-1$, since each split increases the bucket count by exactly that amount. Hence the sum of $h$ at branching buckets is at most $2(M-1)$. Sorting their representatives and labelling their gaps together require $O(M\log(M+1))$ expensive comparisons **in total**. With $D=\lceil\sqrt N\rceil$ this cost and the construction of at most $1+N/D$ block tables fit the stated time. Only one table is live. Break final ties in threshold order within each family, assigning full word length to the gaps between duplicates.

For a query of length $u$, start at its own extended word in this joint order. Its matching interval ends at the nearest gap of label less than $u$ on either side, or at the dictionary boundary. This follows because words with a common prefix form an interval and every adjacent pair inside it agrees on that prefix. A range-minimum tree finds each boundary by a directed descent in $O(\log(M+1))$ time. Prefix counts of stored identities project the interval to stored ranks, retaining all multiplicities, including at $u=0$. This gives exactly the two rank intervals needed by the preceding intersection sweep, including comparisons across families. As a check of refinement and projection, all 4,096 ordered quadruples of three-bit words with alternating stored/query identities agreed with explicit sorting, adjacent common-prefix lengths and direct prefix filtering for every query length and all three block sizes.

### Three free switches by batching traversal cuts

For a fixed profile with three free switches $j,k,\ell$ on runs $A,B,C$ in arbitrary cycle order, the exact count takes deterministic $O(N^{9/4}\log^2(N+1))$ word operations. The improvement over fixing $\ell$ and rebuilding the two-axis index uses two different orders: batch consecutive *slots* of $C$, then cut in *cycle traversal* order at their positions.

**The third test is an equality of colours.** Write $P_X$ for the inclusive traversal-prefix parity of the active slots of $X$, and put $u(t)=e\oplus((t+1)\bmod 2)\oplus P_F(t)$ for seed $e$. At every active anchor we need
\[
 P_A(t)\oplus P_B(t)=u(t)\oplus P_C(t)\oplus\mathrm{pin}(t).
\]
On the dictionary $F,A$ use stored words $P_B$ and queries $P_A\oplus u\oplus P_C\oplus\mathrm{pin}_j$, tested through $|F|+j$. On $B$ interchange $A,B$ and test through $k$. Use the preceding ordinary-pin extension past each switch. On the third dictionary, in $C$ slot order, give $j$ the word $P_A$ and $k$ the word $P_B\oplus u\oplus P_C\oplus\mathrm{pin}_\ell$. Jointly sort these last words truncated to length $\ell$, giving equal words the same colour. In the two-rank segment sweep count only intersections of equal colour (run separate sweeps by colour), with $N-|F|-j-k-\ell$ even. The two intervals enforce the first two tests and colour equality enforces the third. The seed determines every edge and the parity closes the cycle. Summing over seeds counts exactly the selections.

**One index per batch.** In a batch of at most $L$ choices of $\ell$, use as reference $P_C$ at the threshold immediately before the batch (possibly zero). Isolate each batch slot as a singleton in traversal order and take the intervening stretches, including the ends, as separate slabs. There are at most $2L+1$ nonempty slabs. Relative to the reference, $P_C$ changes by a constant bit on each slab for any threshold in the batch. In the third dictionary use the ordinary $C$ pin as reference: its switch exception is another constant toggle on its singleton. Thus in each dictionary and slab, a requested word equals its reference restriction or the complement. This holds also in comparisons within one family. Slab signs for all thresholds can be obtained by scanning the slabs for each threshold in $O(L^2)$ time per batch.

For a slab of $m$ traversal vertices, build a joint sorted index of its distinct necessary reference versions from both families **and their complements**, restricted to its dictionary letters in their original dictionary order. Only $O(m+1)$ versions per family need be generated up to complement. Indeed each threshold step contributes a traversal suffix and at most two point edits at the old and new exceptional slots. A suffix starting outside the slab acts uniformly there. Across a history at most $O(m)$ steps start a suffix inside or edit a point inside, since each slot enters once and is exceptional once. Replay only these events locally, keeping uniform complements as a sign (all flips commute). The map from every threshold to its local version and sign can even be filled by a full history scan per slab in $O(NL)$ per batch. Initial letters and ordered local coordinate lists can be constructed by scans of the traversal and dictionary orders.

Apply the preceding streaming refinement to these local histories, with local block size $\lceil\sqrt m\rceil$, including complemented histories in the same intern table. It gives sorted ranks and adjacent common-prefix lengths in $O((m+1)^{3/2}\log^2(N+1))$ time. An interval minimum of adjacent lengths gives the local common-prefix length of any two ranks in $O(\log(N+1))$ time (identical ranks agree throughout). Skip empty restrictions. Map the first unequal local letter back to its global dictionary index. Taking the earliest such index across slabs gives the **exact global first difference**, including for stored versus query words. The local rank order at the winning slab gives the direction. Truncation just compares this index with the tested length. Interleaving slab letters in dictionary order causes no loss in taking the minimum.

Since slab sizes sum to $N$, the indices cost $O(N^{3/2}\log^2(N+1)+NL)$ per batch. For each $\ell$, sorting stored words, prefix interval searches and joint colour sorting take $O(N\log(N+1))$ comparisons, each costing $O(L\log(N+1))$. The grouped sweeps add $O(N\log(N+1))$ time. With $L=\lceil N^{1/4}\rceil$ there are $O(1+N/L)$ batches, giving the claimed bound; the explicit threshold maps use $O(NL+N\log(N+1))$ working words including local indices. All constants allow both seeds. This bound concerns one prescribed profile. As a finite check, on 240 seeded layouts with three domains of size 2 through 6, slab signs, the three tests and closure agreed with direct integer edge propagation on all 31,262 threshold/seed tuples (99 accepted).

### Four free switches with a joint colour and simultaneous batches

For one prescribed profile with four free switches and arbitrary cyclic interleaving, the deterministic exact count takes $O(N^{19/6}\log^2(N+1))$ word operations and $O(N^{7/6})$ working words. Applying the three-switch bound at each fourth threshold would give exponent $13/4$.

Fix the seed and the thresholds $\ell,h$ of runs $C,D$. Write $w=u\oplus P_C\oplus P_D$ with the inclusive prefix and seed conventions above. Keep the segment geometry of $A,B$, replacing $u\oplus P_C$ by $w$ in both interval tests. On each of $C,D$, jointly rank the two families of truncated words: $j$ contributes $P_A$, and $k$ contributes $P_B\oplus w\oplus\mathrm{pin}$, in the slot order of that run through its fixed threshold. Give equal words the same rank. The colour of each segment is the ordered pair of its two ranks. Indeed, equality of the first components enforces the edge recurrence at every active $C$ anchor and equality of the second enforces it at every active $D$ anchor, for the **same** pair $(j,k)$. Separate sweeps by joint colour count exactly the intersections passing both tests. Split by parity as before to require $N-|F|-j-k-\ell-h$ even. Each selection has one seed and uniquely determined switches for the fixed profile.

Batch both fixed axes into groups of at most $L$ consecutive slots. For a pair of groups, take both reference thresholds immediately before their groups. In traversal order isolate **the union** of the two groups' slots as singletons: these and the intervening stretches give at most $4L+1$ nonempty slabs. Both prefix corrections are constant on each slab, hence so is their XOR. Each exceptional switch pin on $C$ or $D$ lies on its own singleton. This permits one set of reference indices for the whole group pair, including both colour dictionaries. Store the two lists of slab signs separately in $O(L^2)$ time and space by scanning the ordered cuts for each threshold; combine their entries by XOR at comparison time.

The preceding local-index proof applies to all four dictionaries: only the $j,k$ histories are indexed, with $O(m+1)$ local versions up to complement on a slab of size $m$. Thus a group pair costs $O(N^{3/2}\log^2(N+1)+NL)$ to prepare. Each individual threshold pair costs $O(NL\log^2(N+1))$ for the two interval tests, two colour rankings and grouped sweeps. There are $O((1+N/L)^2)$ group pairs and at most $N^2$ threshold pairs. Taking $L=\lceil N^{1/6}\rceil$ balances $N^{7/2}/L^2$ with $N^3L$. Processing one group pair at a time needs $O(NL+N\log(N+1))$ words. Short final groups and either seed obey the same bounds. On 180 seeded layouts with four domains of sizes 2 through 5, a direct check of slab signs, joint colour, the remaining anchor equations and closure agreed with integer edge propagation on all 56,388 threshold/seed tuples (54 accepted).

### Any fixed number of switches, and summing the boundary profiles

Let $s\ge2$ count switching runs with at least two slots in a prescribed profile. Singleton switches have a fixed pin and belong to $F$. Simultaneous batches give the proposed exponent $s-1+1/(2(s-1))$. In fact, adding regularly spaced cuts in traversal order improves it to
\[
 g(s)=s-1+1/(2s-1)
\]
for deterministic exact counting, up to $O_s(\log^2(N+1))$ factors, including $g(2)=4/3$.

Keep two interval axes and batch the $d=s-2$ remaining axes. For each fixed tuple on these axes, replace the two residual ranks of the four-switch construction by a tuple of $d$ ranks (empty for $d=0$). On each residual run rank both families on its active prefix with $w=u\oplus\bigoplus_{i=1}^d P_i$. Equality compares $P_A$ with $P_B\oplus w\oplus\mathrm{pin}$ there. Equality of the tuples therefore enforces every residual anchor at the same intersection. The two interval tests cover the other anchors. Retain closure by parity of the total number of flips and sum over the two seeds.

Take groups of at most $L$ slots per residual axis. A group tuple isolates at most $dL$ switch singletons. **Also cut every $\lceil N/L\rceil$ vertices of the traversal**, even if no switch occurs there. All slab signs remain constant, there are $O((d+1)L)$ slabs, and each size $m$ is at most $\lceil N/L\rceil$. Hence the sum of local-index construction costs, apart from logarithms, is $O(\sum m^{3/2})=O(N\sqrt{N/L})$ per dictionary. This bound uses actual slab sizes, irrespective of where dictionary letters occur. The preceding local-history construction still applies since its event bound is per traversal vertex. Full threshold maps cost $O_s(NL)$ per group tuple. Signs can be tabulated for each residual axis separately and combined in $O_s(1)$ per slab access. A fixed threshold tuple costs $O_s(NL\log^2(N+1))$ for comparisons, ranks and sweeps. Working storage is $O_s(NL+N\log(N+1))$ words.

There are at most $(2N/L)^d$ group tuples and $N^d$ individual tuples ($1\le L\le N$). Ignoring logarithms and factors depending only on $s$, the two terms to balance are $N^{d+3/2}/L^{d+1/2}$ and $N^{d+1}L$; the map construction also fits the latter. Choosing $L=\lceil N^{1/(2d+3)}\rceil$ proves the stronger bound. Without regular cuts, the first term is $N^{d+3/2}/L^d$, giving the proposed exponent instead. For $d=0$ the single group tuple needs no residual signs, and the regular cuts alone give the improvement.

**Unrestricted profiles on the promised cycle.** Enumerate the $2^{r-1}$ internal boundary-bit assignments for the $r$ nonempty maximal target runs, with both external carries zero. Equal carries $c$ give constant degree $t+c$ on a run of target bit $t$. A change must start at $c=t$, with degree $2t$ before its switch, $2-2t$ at the switch and one afterwards. Discard other profiles. The number of changing runs is even because the external bits agree, so $s\le R=2\lfloor r/2\rfloor$ even after singleton switches are absorbed. For $s=0$, compose all fixed maps and count both fixed seeds in linear time (this includes a cycle made entirely of flips). For $s=1$, initialize the cycle product and move the sole switch one slot at a time, updating the two changed leaves of a balanced product tree in $O(\log(N+1))$ per move. For larger $s$ use the theorem. Each selected subset determines the seed and, starting from zero, its unique outgoing carry at each column by the degree equation. Hence no profile or switch position duplicates a witness.

For $r\ge2$ a conservative uniform time bound on column input is $O(8^r(r+1)^6 N^{g(R)}\log^2(N+1))$ word operations; one run takes linear time. Indeed the group-count ceiling costs at most $2^d$, the profile count at most $2^{r-1}$, and the remaining loops over dictionaries, signs, slab lists and tuple coordinates use polynomial factors in $r$ (at most four nested such factors). Count accumulation needs $O(r+1)$ ordinary words since there are at most $2^r\cdot2N^r$ witnesses by this enumeration. This improves the power of $N$ over $N^r$ for fixed $r\ge2$ and gives an XP bound in $r$. The exponent still grows with $r$. Reading ordinary explicit binary edge weights separately costs $\Theta(N^2)$ digit inspections in a sequential digit scan to extract their two endpoints; the column algorithm takes the cycle order and target bits as input. As a check on the profile sum, for one seeded cycle order at each size 3 through 10, all 2,040 possible $N$-bit targets agreed with direct subset counts.

### Sharing one index across short switch domains

For a fixed number of switching runs, leave the two longest free domains on the geometric axes. Let $Q$ be the product of the remaining free lengths and $S$ their sum (empty product one). For any integer $1\le K\le N$, one batch per residual axis gives a deterministic column-input time bound
\[
 O_s\big((N\sqrt{N/K}+QN(K+S))\log^2(N+1)\big).
\]
Indeed, isolate all $S$ residual slots in traversal order and also cut every $\lceil N/K\rceil$ vertices. There are $O(K+S)$ slabs with maximum size $\lceil N/K\rceil$. For each dictionary the sum of the local construction costs before logarithms is $O(N\sqrt{N/K})$, paid **once**. Filling the threshold maps costs $O_s(N(K+S))$. Sign tables for individual residual axes fit this same bound since $S\le N$. All $Q$ tuples reuse these indices. Each tuple uses $O_s(N\log(N+1))$ comparisons on at most $O(K+S)$ slabs plus the joint-colour sweep. Reference words still include all fixed columns even when the switch domains are short. This bound is monotone in both $Q$ and $S$, which justifies leaving the two longest domains out of them.

If $S\le (N/Q^2)^{1/3}$ and $Q\le\sqrt N$, take $K=\lceil(N/Q^2)^{1/3}\rceil$. The time becomes $O_s(N^{4/3}Q^{1/3}\log^2(N+1))$, compared with the bound $O_s(QN^{4/3}\log^2(N+1))$ from rebuilding a two-axis index for each tuple. Space with explicit threshold maps is $O_s(N(K+S)+N\log(N+1))$ words.

For an unrestricted-profile example take target bits $0,1,0,1$ in increasing bit order with lengths $M,M,q,1$, where $q=\lfloor M^{1/8}\rfloor$ and $N=2M+q+1$. The cycle permutation is arbitrary. A legal profile changes in all four runs, leaving three free axes when $q\ge2$. Here $Q=S=q$, and the one-batch bound is $O(N^{11/8}\log^2(N+1))$, against $O(N^{35/24}\log^2(N+1))$ by separate two-axis calls. Every other legal profile changes in at most two runs (the total is even), so it costs at most $O(N^{4/3}\log^2(N+1))$. There are only eight boundary assignments and unique carries separate their counts. Thus the improved bound holds for the sum on this family as well. These are comparisons of algorithmic upper bounds on column input; the separate cost of scanning explicit binary weights still applies.

### Meeting two halves by intersection of rank boxes

For a prescribed profile partition its $s\ge2$ free runs into two nonempty sets $I,J$. Write $U,V$ for the products of their respective domain lengths and $M=U+V$. For fixed $s$ the following deterministic exact counter takes
\[
 O_s\big(MN\log(M+1)+M\log^{2s}(M+1)\big)
\]
word operations. In particular splitting by number of runs gives $\widetilde O_s(N^{1+\lceil s/2\rceil})$. For every fixed $s\ge4$ this strictly improves the exponent $s-1+1/(2s-1)$ on balanced domains. Actual domain products can instead guide the split. The bound concerns column input and a fixed profile.

For a seed $e$ enumerate the tuples of each half separately. A tuple $a$ specifies a binary word $X_a(t)$, the XOR of the inclusive traversal-prefix parities of its active slots. Write $Y_b$ for the other half and $u(t)=e\oplus((t+1)\bmod2)\oplus P_F(t)$ as above. At every anchor the exact condition is $X_a(t)\oplus Y_b(t)=u(t)\oplus\mathrm{pin}(t)$. Each free run owns its anchor mask and all pin values on that mask: its active prefix ends at its exceptional switch slot. Assign the fixed anchors $F$ to the first run by prepending them to its dictionary. The resulting masks cover all anchors once.

Use one dictionary coordinate **per run**. For a run owned by $I$, sort the $V$ words $Y_b$ on its dictionary letters, with a distinct rank per tuple even in a tie. Each $a$ asks for the prefix $X_a\oplus u\oplus\mathrm{pin}$ through its active mask. Matching stored ranks form a closed interval, found by two prefix searches; discard a tuple with any empty interval. Coordinate $i$ thus gives $a$ an interval and $b$ its singleton rank. Reverse the roles on runs owned by $J$. Keep the original ranks when discarding tuples. Each tuple now owns one closed box in $s$ dimensions. Two boxes intersect exactly when the **same** pair passes every run test, since a singleton must lie in the opposite interval in each coordinate. Split by the parity of the two half-sums of thresholds to require $N-|F|-\sum h_i$ even. This supplies cyclic closure. Summing both seeds counts each selection once by uniqueness of its carries and closing edge bit.

Generating each half-word costs $O_s(N)$ by a traversal scan. Even naive letter-by-letter sorting and prefix searches cost $O_s(MN\log(M+1))$ altogether. To count intersections without visiting the product, let $[l_i,r_i]$ be a left box and $[p_i,q_i]$ a right box. Store the left point $(l_i,-r_i)_{i=1}^s$ and count points coordinatewise at most $(q_i,-p_i)_{i=1}^s$ per right box. These weak inequalities include coincident endpoints. A static range tree recursively stores the next-coordinate index on canonical subsets of a balanced tree in the current coordinate; each prefix query uses $O(\log(M+1))$ subsets per level. With multiplicities at the leaves, construction and all queries cost $O_s(M\log^{2s}(M+1))$, and the explicit words and trees fit in $O_s(MN+M\log^{2s}(M+1))$ words. This eliminates enumeration of cross-half pairs even when a mask varies at every threshold. For four free runs the exponent is 3, and for six it is 4, up to logarithms. As a check, explicit rank boxes on 80 four-run and 20 six-run seeded layouts agreed with integer propagation on all 43,720 tuple/seed cases (17 accepted).

### Ranking serpentine histories without materializing the half-words

For the same split, put $T=N+M\lceil\log_2(N+1)\rceil$. The dictionaries together take $O_s(T\log^2(T+1))$ deterministic time and $O_s(T)$ working words. Including box counting gives $O_s(T\log^2(T+1)+M\log^{2s}(M+1))$ time and $O_s(T+M\log^{2s}(M+1))$ space. Thus the fixed-profile time is $\widetilde O_s(N+U+V)$, or $\widetilde O_s(N^{\lceil s/2\rceil})$ for a balanced split by number of axes. The index works offline and requires no fingerprints.

Enumerate each half-grid in reflected mixed-radix order: traverse the lower-dimensional list forward and backward on alternate slices of the last axis. Consecutive tuples differ by one unit on one axis, including at slice boundaries. Adding or removing the corresponding active slot toggles precisely its inclusive traversal suffix. For each dictionary extend the owner query with the ordinary pin past its threshold, retaining the exceptional pin at the switch and fixed pins on $F$. When its own axis moves, the old and new switch positions are toggled in addition to the suffix. Other moves only toggle the suffix; the stored half uses no pin correction. This holds in either direction and point edits combine by XOR. Initial words for both histories cost $O_s(N)$.

Build a balanced binary tree on this dictionary's letters in traversal order, recording their distinct **global dictionary indices** at its leaves. A restricted traversal suffix starts at a position found by binary search. Use persistent path copying for both histories on the same tree shape. A reference to a node carries a complement bit: full cover toggles that bit, and on partial cover distribute the parent sign to both child references before copying. Each suffix or point edit creates $O(\log(N+1))$ records, since a suffix has only one partial interval per depth. Store the two initial trees, all roots and both orientations of each record. Children of the complementary orientation are just the two complemented child references. The total size is $O(T)$ even without interning equal contents.

**Bottom-up merging in the permuted order.** At each physical tree interval jointly sort all its signed records from both histories by their contents read in dictionary order. For adjacent ranks store the global index of the first differing letter, or infinity for a tie. For arbitrary ranks the minimum intervening gap label gives their first difference: all adjacent words agree before that index, and a lexicographically sorted chain agreeing on that earlier prefix can only change from zero to one there. Thus finite minima also give the comparison direction from rank order. A linear-space range-minimum tree answers in logarithmic time; equal ranks agree throughout.

At a leaf the index and bit suffice. To compare two parent records, ask each child index for its first difference and take the smaller global index. If finite, the winning child's rank comparison supplies the direction; two infinities mean equality. This merges interleaved coordinate orders exactly and never recursively scans descendants during a comparison. Once the parent records are sorted, the same two-child operation labels adjacent gaps. An interval with $k$ records takes $O(k\log(k+1)\log(T+1))$ time including its gap index. Summing over physical intervals uses the total record bound, with linear total storage.

At the root take only requested tuple identities in ordinary orientation. Duplicate stored words receive distinct positions with a fixed tie break. In the joint root order a query of length $u$ matches up to the nearest gap on each side with first-difference index less than $u$ (zero-based); range minima find these boundaries, and prefix counts of stored identities project them to stored ranks. Extra signed records may remain in the order with weight zero; repeated root identities can equivalently be expanded into ties with infinite gaps. This covers empty and full prefixes. The closure parity split and seed multiplicity are unchanged since the root positions retain the tuple identities. A direct check on two independent suffix-and-point histories per permuted layout agreed with materialized words on all 221,184 ordered root comparisons, including their exact first-difference indices. The earlier four- and six-run box audit was also rerun (43,720 tuple/seed cases).

### Distinguishable half-tuples after closure, and factoring before the split

Unprojected half-words are already injective on the full switch domains: taking successive XOR differences in traversal order (with initial parity zero) recovers the indicator of the union of the half's active slots. Restricting that indicator to each labelled run recovers its threshold. A stronger test is equivalence under **every feasible completion query** on the other half. With three balanced axes per side, even that equivalence can have cubic size.

Take $t$ disjoint copies of the four-run identity-submatrix construction above, with the same $m$. Concatenate their bit orders, prescribe rises on both zero runs and falls on both singleton one runs in each copy. Each copy starts and ends in carry zero. In selection order cut each cycle immediately after its final singleton $U$ in the displayed traversal and join the paths in a ring. Each removed or replacement edge leaves a degree-zero $U$ and hence is forced absent, even for switch choices outside the designated submatrix. Cutting those edges and restoring the old ones is a bijection on selections for **every** tuple of the fixed profile. This uses $t(5m+4)$ columns, $4t$ maximal target runs and $2t$ genuinely free domains of lengths $3m+2$ or $2m$.

Put all $A$ axes on the left and all $B$ axes on the right. On the $m$ designated odd labelled slots per axis, the closed completion-count matrix is exactly the identity of order $m^t$: copy $i$ has a unique selection if its two indices agree and none otherwise. Thus each of these rows has its own distinguishing opposite tuple, even when arbitrary other slots are allowed in the full domains. For $t=3$ this gives $\Theta(m^3)$ different completion rows, a constant fraction of the full balanced list in asymptotic order. It does not assert feasibility for every undesignated slot. Moreover any exact separated formula $\sum_{h=1}^k f_h(a)g_h(b)$ over a field needs $k\ge m^t$ on this submatrix, by ordinary matrix rank. This targets row merging and sums of separated products; coordinatewise equality itself has a short joint description. Direct propagation of both seeds on the spliced cycle gave exactly 8 and 27 accepted diagonal pairs out of 64 and 729 designated pairs for $t=3$, $m=2,3$.

**An alternative to compressing either list.** For a fixed profile, cut at edges incident to permanently pinned vertices, recording their forced bits and rejecting inconsistent endpoint demands. The remaining vertex paths between cut edges have prescribed boundary bits (adjacent cuts may enclose one vertex). Each path imposes a Boolean test on just the free runs having slots on it: from the prescribed entering bit its transfer either reaches the prescribed exit or fails. With at least one cut, each passing tuple determines one selection. Form the bipartite incidence graph of paths and free runs by a traversal scan. Tests with no incident run are constants. Assignments on separate connected components have independent domains, so the full count is the product of their counts. This criterion only uses pins known throughout the profile and makes no claim when no edge can be cut.

In the displayed family cutting just the edge after each $U$ separates the copies for the *full* domains. Close each factor back to its original cycle using its forced zero edge. The two-axis theorem then counts each independently in $\widetilde O(m)$ time, including its undesignated slots. The full count costs $\widetilde O_t(m)$ for fixed $t$, despite the cubic row lower bound at $t=3$. Thus factoring the constraint system before choosing the halves can outperform even an optimal merging of equal completion rows for the prescribed split.

### Weighted messages on a connected tree of pinned paths

For a prescribed profile, cut at a nonempty set of consistently forced edges. Suppose every resulting path involves at most two free runs and the run/path incidence graph is a forest. Its full count takes $\widetilde O(N+I)$ word and exact arithmetic operations, where $I$ counts distinct path/run incidences. In particular a high-degree run need not have its entire domain scanned once per neighbour.

**One message.** On a path of $m$ vertices with prescribed incoming bit $e$ and outgoing bit $f$, use the two mutual-prefix dictionaries with their parity scans restarted at the first path vertex. In each run retain its slots on this path in bit-slot order. The queried prefix includes exactly those at or before the global threshold; reverse the exceptional pin only if that threshold itself occurs here. Prepend the fixed anchors $F$ to the first dictionary as before. Indeed a flip changes the propagated bit and an anchor preserves it and checks its pin. After the two anchor tests the remaining endpoint condition is
\[
 e\oplus f=(m-|F|-a-b)\bmod 2,
\]
where $a,b$ are the **local active counts**. This includes the closing cut when there is only one path. With fixed input bit a passing tuple has exactly one internal selection.

A run with $k$ slots here partitions its entire threshold domain into at most $2k+1$ intervals: singleton local slots and the nonempty gaps before, between and after them. Each interval has constant local word, prefix length, exceptional pin status and endpoint parity contribution. Generate one representative per interval in increasing order. Going from one representative to the next activates at most one local slot and moves or clears the exceptional pin; hence the signed persistent dictionary construction above takes $\widetilde O(m+1)$ time and space for both lists. Empty tested prefixes impose no restriction. Intervals tied as words can retain distinct ranks.

Give each child interval the sum of the incoming weights of its thresholds. Sweep the parent ranks with the child's segments active on their inclusive parent-rank intervals. Insert and remove their **weights** in a range-sum tree keyed by child rank, keeping separate sums by local parity. For each parent rank, query its child-rank interval with the required parity. The result is exactly the weighted sum of compatible child thresholds, constant throughout that parent interval. This computes all outputs in $\widetilde O(m+1)$ operations given the interval weights. Unary factors use a fixed dummy choice on the missing side, and constant paths can be propagated directly.

**Across the tree.** Root each component at a run. At that run multiply the incoming step functions from child paths pointwise. Their partitions can be formed from the slot lists by scanning the columns and sorting the local ranks. To avoid division by zero and repeated full-domain scans, store each constant interval multiplier on the canonical nodes of a segment tree on the run's domain. A single downward product traversal gives the weights of every threshold. Prefix sums then give all interval masses requested by the one parent path; at a root sum the weights instead. Independent subtrees multiply conditional on the common threshold, and sending one weighted sum eliminates it exactly once. Multiply root totals, including any isolated run's domain size. The path lengths and the run-domain lengths each sum to at most $N$, and all interval lists together have size $O(N+I)$. This pays for identifying the forest, building indices, and constructing the messages. Working space is $\widetilde O(N+I)$ words or count registers. Counts and partial subtree products need $B=O(1+\sum_i\log_2(n_i+1))$ bits for domain lengths $n_i$: they count assignments on disjoint eliminated runs, with unit path multiplicity. For example schoolbook arithmetic gives a conservative $\widetilde O((N+I)(B+\log(N+1))^2)$ bit bound on column input. A check on random projected paths with gaps, integer child weights and both endpoint bits gave agreement with direct edge propagation on 4,000 weighted row totals.

**A connected family.** Take $t\ge2$ copies of the preceding identity construction with even $m$. Link the $A$ runs in a chain. For each link insert a fresh port slot in each of its two runs immediately before $A_{m+1}$ in bit order (two ports there may be ordered arbitrarily). In cycle order use, for each copy, $U$, its original five-vertex blocks, $H_{m+1},H_{m+2}$, then $V$, followed by the two ports of its outgoing link, if any. Close the last $V$ to the first $U$. All columns occur once. Both singletons in each copy are falling and force zero, so cutting their incident edges gives one binary core on $(A_i,B_i)$ and one binary link on $(A_i,A_{i+1})$ per chain edge, besides constant paths. The incidence graph after removing constants is a tree. On the designated odd labelled switches the core still tests equality: the displaced singleton $V$ only separated degree-zero tail vertices. Each port has degree one for a switch in the first half of the blocks and zero for one in the second half. The two-port path with zero endpoints accepts exactly equal port degrees. Hence each link genuinely couples neighbouring choices, and the designated count is $2(m/2)^t$. The tree algorithm also counts **all** thresholds of this profile in $\widetilde O_t(m)$ operations, while the preceding global half-list construction on these $2t$ linear domains enumerates $\Theta_t(m^t)$ half-tuples even for the balanced split.

### All parent thresholds in one weighted half-box computation

Let a pinned path factor $P$ have $m$ columns and $h\ge2$ incident free runs, including parent $p$. For run $i$ use the preceding local threshold partition: $d_i\le 2k_i+1$ classes for its $k_i$ slots on the path. For each child $i$ assign class $c$ its total subtree weight $w_i(c)$ by a prefix sum of the global threshold weights. For the parent the desired output is a value **per threshold** constant on each class; give no weight or class-size multiplier to the parent.

Split the runs into nonempty groups $L,R$ with $p\in L$, and put $U=\prod_{i\in L}d_i$, $V=\prod_{i\in R}d_i$. Build the mutual rank boxes for the two lists of local class tuples. Prefix parities restart at the supplied entering edge bit. Closure here requires the supplied exit bit, using the parity of the number of path flips as in the binary path lemma. In each projected dictionary the prefix uses the local active count and the exceptional pin appears only when the global switch belongs to this path. Reflected enumeration of class representatives preserves the signed-history bound: consecutive classes change at most one local active slot plus the switch pin edits. An empty local prefix is valid.

Store the right boxes as weighted dominance points with weight $W_R(b)=\prod_{i\in R}w_i(b_i)$, separated by their local active-count parity. For every left box $a$, one dominance query in the appropriate parity class returns the sum $D(a)$ of the weights of all compatible right boxes (interchange left and right in the earlier endpoint encoding). Range-tree canonical subsets are disjoint in a query, so storing sums preserves multiplicity, including points tied in every coordinate. Add $D(a)\prod_{i\in L\setminus\{p\}}w_i(a_i)$ to the output bucket $a_p$. Each passing tuple contributes to exactly one bucket, with precisely its child weights. This obtains all parent values in one batched computation, with no separate index or traversal per parent threshold.

For fixed maximum arity $H$, time and storage per factor are $\widetilde O_H(m+U+V)$ operations and registers by the signed index and the $2h$-dimensional range tree; the logarithmic powers can depend on $H$. Choose the split by the local products and orient the side containing the parent as $L$. For three runs, sorting their class counts as $d_1\ge d_2\ge d_3$, isolating the largest gives $\widetilde O(m+d_1+d_2d_3)$, independent of which run is the parent. This bound remains quadratic for three comparable local class counts.

On an incidence forest use these messages in a single bottom-up pass, with the earlier interval multiplication at each run. With $I$ incidences the total time is $\widetilde O_H(N+I+\sum_P(U_P+V_P))$ using the earlier linear treatment for arities zero and one. Splitting each factor by number of axes and summing powers of path lengths yields $\widetilde O_H(N^{\lceil H/2\rceil}+I)$ for $H\ge2$, even for arbitrarily long ternary chains. The same bound suffices for registers; the count-bit bound from the tree theorem still holds because the weighted sums count disjoint child assignments. This is a column-input bound for a fixed profile.

**Why two independent binary projections lose information.** In the five-column Exact-One port path above, with parent bit $x$ and child weights $f_y,g_z$, the two correct messages are $m(0)=f_1g_0+f_0g_1$ and $m(1)=f_0g_0$. At $x=0$ both parent-child projections permit both child bits. Even intersecting all three pair projections admits 000, though the prescribed exit rejects it. The message at zero has coefficient matrix of rank two, so it cannot be a single product of independent child sums. This example is realized on an incidence tree by taking clauses $(x_{i-1},z_i,x_i)$ with private $z_i$ in the earlier guarded single-cycle layout: cutting at its zero anchors gives the ternary chain with unary guard leaves. The obstruction concerns independent projection; it gives no quadratic lower bound. A separate check on 96 seeded projected paths, all four endpoint choices and integer child weights compared 1,920 parent-threshold totals from weighted rank-box intersections with direct integer propagation.

### Certifying seam carries before choosing any run profile

Suppose a partition into bit intervals is supplied, each interval also forming a contiguous selection path. The paths can occur in **any permutation** around the cycle. In one scan check the partition and record the actual traversal order (choose a seam for the closing edge). For each block $i$ compute the sixteen counts $T_i(c,d;e,f)$ with incoming/outgoing carries $c,d$ in bit order and selection bits $e,f$ in traversal order. These tables sum over internal profiles. For example, for length $n_i$ and $h_i$ local target runs, enumerate the at most $2^{h_i+1}$ boundary carry strings, reject illegal transitions, enumerate the switch slots and propagate both seeds along the path. This costs at most $O(2^{h_i+1}(n_i+1)^{h_i}n_i)$ operations per block; alternatively enumerate the $2^{n_i+1}$ path-edge strings and both initial carries. Splitting a global target run across a seam is allowed: matching its carry restores every column equation.

Project each table to a Boolean relation on $c,d$ by existentially forgetting $e,f$. Starting and ending at carry zero, run forward and backward reachability along the **bit** chain. At each seam intersect the reachable and co-reachable bits. An empty support certifies zero solutions; a singleton certifies a carry uniformly over every solution. The relaxation may leave spurious bits. Let $p$ be the number of internal seams still admitting both bits. For each of at most $2^p$ assignments to these seams, use the certified values elsewhere, take the $2\times2$ selection matrix $T_i(c_i,c_{i+1};\cdot,\cdot)$ from every block and take the trace of their product in **selection traversal** order. Sum the traces. Matrix multiplication identifies each shared selection bit exactly once, including the closing edge; the bit chain identifies all shared carries. Conversely each subset determines its seam states, so this counts without overlap. It costs $O(b2^p)$ arithmetic operations after local tables and linear-time support propagation on $b$ blocks. Counts need $O(N)$ bits. For bounded local run count and $p=0$ the resulting polynomial exponent is independent of the total number of target runs. Selection edges need not be forced for the trace algorithm. Forced edges can also be certified when every locally supported entry consistent with the surviving carry pair supports gives the same bit there.

**A family with exponentially many actual profiles.** Repeat the four-column bit interval with local target 9 (bits 1001 in increasing order), visiting its columns as $(3,0,1,2)$. The blocks may be permuted arbitrarily around one cycle. For the five path-edge bits $x_0,\ldots,x_4$ the local equation is
\[
 c+8x_0+9x_1+3x_2+6x_3+4x_4=9+16d .
\]
Checking the 32 strings gives exactly $(c,d;x)=(0,0;00110),(0,0;01000),(1,0;10000),(1,1;11101)$. Thus incoming zero forces outgoing zero *before* imposing the selection seam conditions. Induction in bit order gives $p=0$; both surviving strings have zero at each terminal edge. Their outgoing carries on the four individual columns are respectively 0110 and 0000 in increasing bit order, differing at the internal run boundary after column 2. Both choices therefore glue independently in any traversal permutation. With $b$ blocks the target has $2b+1$ runs and exactly $2^b$ solutions in $2^b$ distinct boundary profiles. The partition is read directly in groups of four and the count takes $O(N)$ arithmetic operations from the constant table. Direct cycle enumeration for one, two and three blocks in reverse block order gives 2, 4 and 8. This certificate uses the local target and the visit order and applies to the full numerical instance.

### Contracting uncertain seams, with a family having no fixed seam bits

After constructing the block tables, substitute certified bit values. Form a multigraph on blocks with one wire for each remaining numerical seam and each remaining cyclic selection seam, including the closing seam. Given a block visit order, let $w$ be the maximum number of these wires crossing a prefix. The seam contraction costs $O(b(w+1)2^{w+4})$ arithmetic operations and $O(2^w+b)$ working words/count registers with precomputed tables (frontier permutations can also be precomputed or generated as needed). To find the width for the supplied order, add each wire to the cut counts from its earlier endpoint up to but excluding its later endpoint, using prefix differences. Parallel wires have separate bits. Sum a self-loop locally over its two equal terminal indices.

The dynamic table on a cut counts partial selections conditional on its crossing bits. At the next block read already assigned incident bits, try the at most four new incident bits, multiply by the local table entry and accumulate on the new cut. The empty final entry is the full count. Each product glues the prescribed terminal bits exactly once, and the original zero external carries are constants. All column equations, including their parities, are already enforced in each entry. Partial counts use $O(N)$ bits since a partial labelling and its local witnesses use only $O(N)$ binary degrees of freedom. This is the usual frontier contraction; the point here is that its small width can coexist with linearly many *genuinely free* seams of both kinds.

**An eight-column witness.** Use target $228$ per bit block and local traversal $(3,6,7,5,2,1,4,0)$, with positions numbered from zero. The following gives the complete nonzero selection endpoint pairs $ef$ at carries $cd$, each of multiplicity one:

| $cd$ | allowed $ef$ |
|---|---|
| 00 | 00, 01, 10, 11 |
| 01 | 00, 01 |
| 10 | 00, 10 |
| 11 | 00 |

To verify the finite certificate enumerate $x_0,\ldots,x_8\in\{0,1\}$ and test $c+\sum_{j=0}^7 2^{\pi_j}(x_j+x_{j+1})=228+256d$, with $e=x_0,f=x_8$. In particular all four carry pairs admit $ef=00$, while $cd=00$ admits every selection pair. These choices do interact: for instance $cd=11$ excludes $ef=11$.

Repeat for $b$ blocks. With all selection seams zero, **every** assignment to the $b-1$ internal carries extends, giving $p=b-1$ and at least $2^{b-1}$ distinct actual run-boundary profiles (the low and high bits of 228 differ). Conversely with carries zero every assignment to the $b$ selection seams extends. Thus even exact tests of individual seam bits cannot fix any of them. Arrange the selection cycle by visiting one subsequence of block labels in increasing order and the complementary subsequence in decreasing order; for instance use odd labels ascending then even labels descending. In the numerical block order any proper prefix occupies a single cyclic interval: its visited labels are a prefix of the increasing chain and a suffix of the decreasing chain meeting at the closing seam. At most two selection and one carry wire cross, so $w\le3$ without conditioning any uncertain seam. The order is constructed in linear time and the full count takes $O(N)$ arithmetic operations, including the constant-size local table computations. With odd labels ascending and even labels descending, independent subset-sum enumeration and table contraction both gave 2, 6, 18 and 39 for one through four blocks.

### Finding a nested partition without a supplied cycle cut

Fix $k\ge2$. Recognize the following promise on the two input orders: for **some** cut of the selection cycle there is a rooted partition tree with singleton leaves, each node contiguous in both linear orders and each internal node having between two and $k$ children. Common intervals and substitution decomposition of linear permutations are classical (see [Albert and Atkinson](https://doi.org/10.1016/j.disc.2005.06.016)). The application here is a cut-independent recognition test coupled to the four-bit counting tables and a family separating this parameter from numerical-order frontier width.

Start with singleton blocks on a directed circular list. Merge any consecutive $h$ current blocks, $2\le h\le k$, whose union is one numerical interval. Test this by comparing their total lengths with the span from their smallest to largest label, inclusive. Record both child orders. At the last merge take the selection cut immediately before its first child; no earlier block is split by that cut.

**Why any legal merge is safe.** In a quotient admitting a witness tree and cut, delete all but one representative of the proposed arc. Restrict the witness's two orders and tree to the surviving leaves, erasing empty nodes and suppressing unary ones. Contiguity and the arity bound survive restriction. Up to numerical relabelling and cyclic rotation, the surviving orders are precisely those of the contracted quotient, even if the arc crossed the old cut. Thus the quotient still admits a witness. Conversely, expand the new leaf of any successful quotient hierarchy into the merged children in their recorded orders. A root boundary chosen between children of the final merge serves for the whole expansion. Finally any witness on at least two current blocks has a deepest internal node with only leaf children, providing a legal merge. Hence getting stuck certifies failure of this particular arity promise for *all* cycle cuts.

Recognition costs $O(Nk^2)$ operations. Initially queue every possible starting block. At each live start inspect up to $k$ distinct blocks using running extrema and total length. After a merge only the new block and at most $k-1$ predecessors can start a newly available arc; enqueue these, skipping stale entries at removal. There are at most $N-1$ merges. For counting, initialize a leaf by the indicator of $c+e+f=t+2d$. At a node of arity $h$, for each of its sixteen terminal assignments sum products of child entries over the $h-1$ intermediate carry bits in numerical order and the $h-1$ intermediate selection bits in traversal order. This gives its exact conditional count by unique restriction and gluing. At the root sum $T(0,0;e,e)$ over the two seeds. The total including recognition is $O(Nk^2+Nk4^k)$ operations; counts require $O(N)$ bits. The method searches for bounded arity, a sufficient certificate of small quotient width.

**Separation.** On $2m$ columns use cyclic traversal $0,2m-1,1,2m-2,\ldots,m-1,m$. Every suffix in this display is a numerical interval: removing the first remaining column removes an extremum. Splitting off that singleton recursively gives arity two. Yet the numerical prefix of length $m$ has all $2m$ selection edges crossing it. For a version with genuinely uncertain seams, replace each label by the preceding eight-column target-228 block. The hierarchy then has arity at most eight, and all $2m$ between-block selection edges crossing the middle cut are individually free in actual solutions. Every internal between-block carry assignment is also realized. Recognition and exact counting cost linear arithmetic operations on this family without being told its blocks. This separation concerns the specific numerical visit order.

As checks, greedy recognition agreed with an independent interval-partition recurrence trying every cut on all 5,040 directed cyclic orders of eight labels modulo rotation, for each $k=2,3,4$. On the alternating-extrema family, nested contraction agreed with direct subset sums for all 1,360 targets at sizes 4, 6, 8 and 10, varying the input rotation.

### Testing planarity before using a positive Exact-One layout

Fix the actual cyclic order of the columns, including the closing selection edge. Make a conflict graph with a vertex for each carry edge $(i,i+1)$. Two vertices conflict exactly when their four distinct endpoints alternate around the selection cycle. **The full column graph is planar if and only if the conflict graph is bipartite.** In a planar embedding the selection cycle is a Jordan curve; each carry edge lies on one side and interleaving edges must take opposite sides. Conversely draw the cycle on the equator and draw each colour in its own disk as noncrossing chords, using the second hemisphere for the second colour. Edges sharing an endpoint need no constraint, and a carry edge parallel to a cycle edge can be drawn next to it. The two external carry pins are leaves or fixed indices and add no crossing. Thus two-colouring after an $O(N^2)$ pair scan is an exact embedding test; an odd conflict cycle certifies failure even if the source incidence drawing is planar.

**An unavoidable obstruction in the alternating compiler.** The stitching bridge in the notebook's [executable layout](../verify.py) has local selection order $(0,3,2,5,1,4)$ and is followed numerically by another block (at least the closure block). Write $v$ for the next numerical column. The three carry edges $(0,1),(3,4),(5,v)$ occur at pairs of cycle positions $(0,4),(1,5),(3,j)$, with $j>5$ after cutting at local 0. They conflict pairwise, regardless of the surrounding order, also under traversal reversal. Every nonempty source has multiple core path components: even a separator appended by the core is isolated before stitching. Thus a bridge occurs irrespective of formula ordering. For a single clause $(x,y,z)$ the source incidence graph is a tree and the clause has three solutions. Running the actual core and cycle layout gives 158 columns; the bridge starting at 67 gives carry edges $(67,68),(70,71),(72,73)$ with endpoint positions $(0,4),(1,5),(3,11)$ measured from 67. Reordering an embedding of the source alone cannot repair the bridge.

**The passive compiler and a local repair.** The six-column transparent carry pin (target 42 or 21) has selection order $(1,2,5,4,0,3)$. The edges $(0,1),(2,3),(5,v)$ now occupy $(0,4),(1,5),(2,j)$, again a triangle for any exterior numerical successor $v$. Apply this to the last pin inserted at an internal run boundary: it has an exterior numerical successor and its selection path is still uninterrupted, even if earlier pins were subdivided. This rules out the published pinned layout as a planar reduction independently of the source incidence graph.

There is a different transparent zero-carry pin with seven consecutive columns, traversal $(1,2,0,4,5,3,6)$ and local target 83. Enumerating its eight path-edge bits by the local weighted equation gives exactly 01100010 and 10010001, both with incoming and outgoing carry zero. Each selection terminal bit is transmitted with one extension. Complementing all bits gives a one-carry pin with target $127-83=44$. To check the geometry, append the external numerical predecessor $-1$ and successor 7 to the local cyclic list. Colour the eight edges $(i,i+1)$ in increasing $i=-1,\ldots,6$ by 00011001 if the appended order is $(-1,7)$ and by 00011000 for $(7,-1)$. Direct endpoint comparison finds no alternating pair of the same colour. Thus either exterior order permits the pin and its incident carry edges locally. Other exterior carry edges can still create conflicts.

For reproducibility, minimality for this local test can be checked by the following finite enumeration. For each length $2\le n\le6$ and permutation $p$, try both exterior orders, rejecting the permutation if neither conflict graph on the $n+1$ carry edges is bipartite. For each survivor and each $x\in\{0,1\}^{n+1}$ and $c\in\{0,1\}$, compute $(d,U)=\operatorname{divmod}(c+\sum_j(x_j+x_{j+1})2^{p_j},2^n)$ and increment the $(c,d,x_0,x_n)$ entry for $U$. No target has exactly the two required unit entries $(0,0,0,0),(0,0,1,1)$ and zeros elsewhere. Length one also fails by the column equation. This search allows arbitrary local target bits but requires a single common path with two distinct exterior numerical neighbours. The seven-column replacement preserves the arithmetic pin bijection; deciding whether all the guards, clause ports and pins can be routed together for a significant planar source class remains open.

### Substituting the seven-column pins: an external clique survives

The [passive compiler](../passive_cycle.py) materializes target bits and the selection permutation. It takes variables in first-occurrence order, ports in clause/slot order, then visits all guards followed by all clause segments. Resets anchor the guards, the flat zeros anchor the clauses, and flat-one fillers are allocated in traversal order. In numerical order insert target 44 after each variable run, target 83 after each reset and target 83 between the two flat tail runs. In selection order concatenate the uninterrupted pin paths on the old closing edge in the same order as their insertions. The result has $6(m+h)+7(2m+1)=20m+6h+7$ columns. Each pin transmits its incident edge bit with exactly one extension and forces the prescribed carry on both sides. Collapsing all pins therefore gives a bijection with the old prescribed-profile layout and hence with positive Exact-One assignments, including repeated slots. The final flat-one tail also puts the target above any two-bit weight.

**Eliminating internal colours.** Give each selection segment a label. A carry wire is internal when its endpoints belong to the same segment. In the conflict graph two-colour each connected component of a segment's internal wires (reject an odd cycle). Write its colours as a free component bit XOR a fixed vertex parity; give each external wire its own bit. Each conflict between vertices with local parities $a,b$ becomes the equation $z_i\oplus z_j=1\oplus a\oplus b$. This quotient is equivalent in both directions by substitution, including contradictory parallel equations. For the seven-column pin index internal carry wires by their lower local slot. The internal conflicts are precisely $(0,2),(2,5),(3,5)$: wires 0 and 5 agree, and 2 and 3 have their opposite colour. Wires 1 and 4 are isolated. The predecessor-to-0 wire crosses only wire 2 among these six, fixing its colour equal to wire 0; the 6-to-successor wire crosses none of the six. Other wires entirely outside the uninterrupted pin cannot cross its internal chords. Conflicts **between** exterior wires still have to be enforced, including between the two attachment wires when their endpoints alternate. This describes the pin's exact contribution in this placement.

**The next obstruction is between guards and clauses.** For each variable take the carry wire from its private slot $P$ to its first numerical occurrence port. All $m$ private endpoints precede all the port endpoints in selection order. With the compiler's orders the two lists have identical variable order, so every two of these wires alternate. They give an external $K_m$ unchanged by the internal contractions. For the single clause $(x,y,z)$ the three wires have numerical endpoints $(1,2),(20,21),(39,40)$ and their traversal-position pairs are $(1,19),(7,21),(13,23)$. For the incidence-tree chain $(x_{i-1},y_i,x_i)$, $1\le i\le h$, all $2h+1$ first-port wires form the clique. Any insertion merely subdividing selection edges and pinning only run boundaries preserves these alternations. Changing the pins alone cannot repair them.

For a different guard permutation with all guards still preceding all clauses, this particular wire set is two-colourable exactly when the list of first-port visit ranks in guard order has no increasing subsequence of length three. Indeed conflicts are the increasing pairs; absent an increasing triple, colouring by longest increasing subsequence ending at each entry uses at most two colours and separates every conflict. Reversing the guard order removes this clique, but other wires still require the full quotient test. The notebook checker verifies the pin tables, the quotient clique and component parities for chains of lengths 1, 2 and 3. Independent numerical subset counts for lengths 1 and 2 are respectively 3 and 5.

### An odd cycle inside every whole-guard ordering

Permute only the selection traversal of the complete six-column guard segments, carrying each guard's leading zero anchor and its two fillers with it. Keep numerical order, occurrence slots, clause segments, and the closing chain of pins in their previous orders. The compiler accepts this permutation through its optional guard_order argument. Every pin still transmits the old closing-edge bit with a unique extension. After collapsing the pins, each guard and clause segment still starts and ends on a zero edge. Thus their local tests and unique extensions prove the same bijection for every guard permutation. Reversing first-occurrence order makes the previously exhibited private-to-first-port wires nested.

**A different triangle survives every permutation.** Pick any variable except the first in numerical order. Let $P,F,L$ be its private, first and last slots, $O$ its first occurrence, $D$ the final numerical column of the pin immediately before $F$, and $A$ the initial numerical column of the pin immediately after $L$. The carry wires are $(P,O),(F,D),(L,A)$. Their endpoint subsequence in cyclic traversal is always
\[
 P,\ F,\ L,\ O,\ D,\ A .
\]
The first three are in a single guard, the fourth is in a clause, and the last two belong to distinct pins on the closing edge, visited in numerical block order. Each wire therefore crosses the other two in the conflict test. All three are external to the contracted internal components, so their three required XORs are one, one, one, an inconsistent cycle. This works with repeated occurrences as well. For two or more variables even the entire family of guard permutations is ruled out. With unchanged internal guard order and all pins after the clauses, avoiding this particular triangle requires visiting the post-variable pin before the pre-variable pin for each noninitial variable; this is only a necessary precedence.

On the reversed single-clause layout, the three wires for the second numerical variable occupy sorted position pairs $(7,21),(8,37),(10,40)$. The checker builds the full quotient including every closing-pin attachment, tests its signed consistency, and verifies the triangle for every noninitial variable. All six guard orders for one clause and all 120 for the two-clause chain failed; the reversed three-clause chain also failed. Independent numerical counts on the reversed one- and two-clause instances were 3 and 5. This identifies the routing of guard endpoints to the closing pins as the next obstruction beyond the order of first ports.

### Reversing the guards: pin precedences and a pin-independent triangle

Keep the reversed whole guards and the fixed clause, numerical and filler orders above. Permute the uninterrupted pin paths after the clauses. Number pins from zero in numerical order. For numerical variable $j\ge1$ (zero-based), the guard triangle above requires pin $2j$ before pin $2j-1$. More generally, let a carry chord between two core columns enclose two distinct core attachment points in the core interval between its endpoints. Both attachments connect out to the tail. To avoid a triangle their two pin endpoints must occur in reverse attachment order. This rule uses clause and filler chords as well as guard chords.

Already on one distinct-variable clause there are contradictory precedences. Write $i$ for the carry wire $(i,i+1)$. Wire 70 joins the second filler of the first visited guard to the first clause filler (core positions 5 and 20). Inside this interval the core endpoints of wires 64, 3 and 57 occur at positions 15, 16 and 18. Their pin endpoints belong respectively to pins 6, 0 and 6. The first pair forces pin 0 before 6; the second forces 6 before 0. This is independent of the other five pins. Thus even a permutation satisfying every variable precedence cannot satisfy the clause-side precedences.

**Moving pins still leaves a core obstruction.** For the same clause, wires 68, 70 and 20 have projected core position pairs $(3,11),(5,20),(7,21)$. All six endpoints are original columns. They alternate pairwise under every tail permutation and under any relocation of intact pin paths by selection-edge subdivision. More generally let $z,y$ be the last and penultimate numerical variables for $m\ge3$ variables in first-occurrence order. The three wires join (i) the first filler of guard $z$ to the second filler of guard $y$, (ii) the second filler of guard $z$ to the first clause filler, and (iii) the private slot of $y$ to its first port. Each pair is numerically consecutive. In reversed guard traversal their starts occur in order (i),(ii),(iii), and their ends in that same order: the first port of $y$ is later than the first clause filler since $y$ is not the first occurring variable. This includes all the distinct-variable incidence chains tested above. The next repair must change at least one of these core wires or their endpoint order, for example by reassigning the flat-one fillers.

As a direct test, reverse all seven pins for the single clause, satisfying the variable precedences. Then move only pin 6 from that tail onto the selection edge immediately before the third visited guard. Its two core attachment wires 64 and 57 now both avoid wire 70, breaking the particular contradictory pin-precedence witness. The all-core triangle persists in the full signed quotient in both layouts. Numeric bits and internal pin order are unchanged; collapsing each transparent pin restores the same core selection, including on the subdivided closing edge. The checker independently counts three numerical subsets in each layout. No permutation search is needed.

### Permuting the degree-one fillers: a planar core and an incompatible pair of pins

The final flat-one run supplies all $2(m+h)$ guard and clause fillers. Its target bit is one and both boundary carries are zero, so the carry stays zero and every filler has degree one. Any permutation of these numerical labels among their selection positions preserves the bijection: keep the edge bits indexed by cycle position and keep the carries indexed by numerical column. Every relocated label still sees two incident bits summing to one, and all other degree equations are unchanged. The inverse permutation recovers the original witness. The transparent pins enforce the profile under either layout.

For the single distinct-variable clause with reversed guards, put the filler labels $65,66,67,68,69,70,71,72$ in that order in their eight traversal positions instead of $69,70,67,68,65,66,71,72$. This certificate eliminates the previous triangle and colours the entire set of carry chords having both ends in the unpinned core: give all seven filler-to-filler chords one colour and the remaining core chords the other. Consecutive filler chords do not interleave. For each variable the other wires are $F$ to $P$ (consecutive in traversal), and the two wires from $P,L$ to the same occurrence. Across variables these latter pairs nest because the guards precede the clause in reverse variable order. Equivalently one can check every same-colour pair on the 24 core positions.

**A filler-independent obstruction.** Number variables in numerical order starting at zero. For any $j\ge1$, wire $(P_j,O_j)$ from the private slot to the first port encloses, in order, the three attachment points $F_j,L_j,R_{j-1}$, where $R_{j-1}$ is the reset anchoring the next visited guard in reverse order. Their respective attachment wires go to (i) the end of the pin between $R_{j-1}$ and $F_j$, (ii) the start of the pin after $L_j$, and (iii) the start of the very same pin as in (i). If those two intact pin paths lie after the clauses, all three wires interleave $(P_j,O_j)$. To avoid a triangle with it, the first and second attachments require the second pin before the first; the second and third require the first pin before the second. Hence every order fails. None of the four wires touches a filler. The argument survives arbitrary filler permutations and moving the last flat-tail pin as in the preceding test.

With reversed pins, the surviving triangle for $j=1$ has lower numerical wire indices $11,20,22$. The full signed quotient contains all three pairwise inequalities both with the last pin in the tail and with it moved before the third guard. The independent subset counts for the new filler permutation are three in both layouts. To evade this certificate while retaining reversed guards one must change the routing of at least one of the two implicated pins or the order of its core attachments.

### Reversible pins and a common-gap obstruction

Keep numerical columns fixed. Reversing an uninterrupted pin's selection path reverses its edge-bit string and swaps its selection terminals. Every column keeps its two summands up to exchange. Since both pin tables transmit equal terminal bits with one extension, reversal preserves the entire table. It cannot break the tail triangle on wires 11, 20 and 22: each implicated pin contains only one of its six endpoints, so reversing either interval preserves their cyclic subsequence.

**Interface criterion.** Collapse each intact seven-column pin to a point in the cyclic order. Assume its two numerical neighbours are distinct core columns, as in this compiler. Retain both attachment chords, discard internal chords and impose opposite colours on each pair with four distinct alternating endpoints. This system is consistent exactly when some independent choices of pin orientations give a planar expansion. Indeed all these alternations survive expansion. The only undecided exterior pair consists of the two attachments of the same pin. Reversal exchanges their local endpoint order, so exactly one orientation avoids that crossing. Choose it independently at every pin (for a prescribed orientation add an inequality if its attachments cross). The internal component can then be coloured to match the predecessor attachment: only internal wire 2 crosses it, and no internal wire crosses the successor attachment. Reversal preserves these internal tests. This extends any skeleton colouring, including across the closing edge.

**A single pin already has nowhere to go.** Use the reversed guards and traversal-ordered fillers of the preceding single-clause test. Number gaps by the zero-based position of the following core column, including the closing gap 0. Keep all chords between numerically consecutive core columns. For a proposed gap insert one point and just the chord from core column 11 to that point. The resulting chords admit a two-colouring exactly in gaps
$0,1,2,3,5,11,12,13,14,15,20,21,23$.
Repeating with column 19 alone gives $6,7,8,9,10$. These sets are disjoint. The pin on columns 12 through 18 needs both attachments in the same projected gap, even if other pins share it. Hence arbitrary relocations and reversals of **all** intact pins fail for this fixed core. The gap lists can be reproduced by inserting the point before each entry of
`[49,39,38,65,41,66,30,20,19,67,22,68,11,1,0,69,3,70,57,2,71,21,72,40]`
in turn, joining alternating pairs in the conflict graph and testing bipartiteness.

For the chain $(0,1,2),(2,3,4)$ with the same order rules, wires 39, 96 and 116 already occupy sorted core position pairs $(13,35),(30,36),(34,38)$. They alternate pairwise. Both certificates require changing the core layout to pursue planarity with these intact pins. They concern the indicated filler and guard orders.

### A planar cycle requiring different scans on its two halves

Measure a column frontier by the number of selection and carry wires with exactly one endpoint processed. The numerical scan processes increasing bit positions; the cycle scan follows consecutive selection vertices. These are physical column cuts. Note 02's enumeration of monotone carry histories and this note's opening theorem on orders of *whole runs* measure different things.

For $m\ge2$ use $N=4m$ columns, split numerically into halves $A,B$ of length $2m$. In each half use local labels starting at zero. Concatenate the following selection paths and close the cycle:
- $A$: list the pairs $(i,2m-1-i)$ for $i=0,\ldots,m-1$;
- $B$: list the even labels increasingly, then the odd labels decreasingly.

These are simple cycles, with distinct two-bit weights. For example target $2^N-1$ exceeds every weight and either alternating edge set attains it. The layout bounds below hold for every target.

**Two-page certificate.** Number positions within the displayed traversal of $A$ from zero. Its internal carry chords connect consecutive even positions, consecutive odd positions, and the last two positions. Give the even chain one page and the odd chain the other; the last chord lies on the rim. In $B$ the internal carry chords do not cross one another: each joins an even label to a neighbouring odd label, and disjoint pairs occur in opposite orders on the two lists. The single carry from $A$ to $B$ leaves position 1 of $A$ for the first position of $B$. Its only crossing is with positions 0 and 2 of $A$, so give it the odd chain's page. This colours the full conflict graph; the closing selection edge is on the rim.

**Linear cuts in both natural scans, bounded mixed frontier.** After the first $m$ numerical columns, every one of the $2m-1$ internal selection edges of $A$ crosses. Across the set of even labels of $B$, all $2m-1$ internal carry wires of $B$ cross. These evens are a single cyclic interval. For *any* starting vertex and either direction of the cycle scan, its two ends define two prefix cuts: their symmetric difference, possibly complemented, is that interval. Each crossing wire is open at one of those cuts, giving peak at least $m$. This rotation argument avoids assuming a favourable starting edge.

Instead process $A$ in selection order and $B$ in numerical order. In the current half one path contributes at most one internal crossing, the other at most three (two monotone chains and their joining edge). Outside these, only two selection seams and one carry seam exist. Thus at most seven bits suffice. This also gives a constructive counting criterion beyond the displayed permutation: given consecutive halves in both orders, check the four internal path cutwidths by prefix difference arrays, and independently choose the cheaper of the two scans in each half. Each edge increments the interval of cuts between its endpoints, so this costs linear time. For internal peak $q$ the resulting bound is $q+3$. At each column enforce the carry equation, summing counts of histories agreeing on the surviving crossing bits; closed internal choices are counted at their last endpoint. The two exterior carries are zero and the closing selection wire is included. Here this takes $O(N)$ arithmetic operations on $O(N)$-bit integers in the column representation. A large physical cut alone gives no lower bound on the number of occupied history states or on other algorithms.

For a test with variable carries take $m=2$, traversal $(0,3,1,2,4,6,7,5)$ and target 202. The edge weights in traversal order are $9,10,6,20,80,192,160,33$. Direct enumeration of all 256 masks gives precisely $10+192$ and $9+160+33$. Their incoming carries are respectively all zero and one exactly at columns 1 and 6. In particular the bounded mixed scan must retain multiplicity even when carry histories differ.

### Finding a mixed scan without a supplied interval tree

Allow a numerical interval which is also a cyclic arc to be scanned directly in either of its two orders, in either direction. At the root the cycle scan may start anywhere. Alternatively split the interval into two common intervals and finish either child before beginning the other, applying the rule recursively. The [scan optimizer](../mixed_scan.py) finds the **minimum peak physical frontier in this class** and returns a witnessing order in $O(N^3)$ time and $O(N^2)$ words. It chooses the intervals as well as their orientations. It applies to arbitrary selection permutations and target bits.

For an interval $I$ keep one entry per status vector on its at most four boundary wires. A status records whether that wire's *outside* endpoint was already visited. Keep parallel selection and carry wires distinct; the fixed external carries require no wire. The entry is the least attainable maximum number of open wires **incident to** $I$, including the initial and final cuts. This convention keeps an arbitrarily large number of already open bypass wires out of the table. For a direct scan start with exactly the marked boundary wires open and toggle the incident wires at each visited vertex.

For a split, while visiting child $J$, all vertices of its sibling have the same status $h$ (zero before that sibling, one afterwards). Inherit the parent status on shared boundary wires and use $h$ on all child-to-sibling wires. Add to the child's optimum the number of parent boundary wires incident to the sibling whose outside status differs from $h$. These are exactly the open parent wires bypassing the child: no wire internal to the sibling is open. Take the maximum of the two adjusted child optima, then minimize over both child orders, legal splits and direct scans. Every allowed schedule has one of these forms. Conversely the minimizing child schedules concatenate with precisely the specified contexts, proving the recurrence by induction. The root has empty context and includes the closing selection edge. The context bits describe visit status, independently of the arithmetic values later carried on the wires.

There are at most $N(N+1)/2$ numerical intervals. Testing cyclic consecutiveness and collecting boundary wires by a linear scan per interval suffices. Each interval has at most sixteen entries and $O(N)$ split or direct-scan work per entry, except for the root's $O(N^2)$ scan over rotations. Store one recipe per entry. For width $w$ the recovered order gives exact subset counting in an additional $O(N(w+1)2^w)$ arithmetic operations: introduce at most four incident binary wires per column, enforce its equation and aggregate equal surviving assignments. Counts have $O(N)$ bits. This optimizes over recursive scans; a visit that interleaves unfinished siblings is outside the guarantee.

The preceding planar family always admits its two-half schedule, so the optimizer recovers width at most seven without being told the halves. At $m=2,3$ the exact width is four; the target-202 example retains both of its distinct carry histories. Nesting gives a strict improvement on traversal $(7,6,2,4,3,1,5,0,8)$: allowing at most one split gives six, while recursive splits attain four in order $(0,8,7,6,5,1,2,3,4)$. Target 493 gives exactly two subsets (edge masks 141 and 177, starting with the first displayed edge at bit zero). As an independent small check, enumerate the direct scan words at each common interval and concatenate all legal pairs of child words in both orders. Scoring these words by explicit prefix cuts agreed with the unrestricted-depth recurrence on all 152 directed cycles of sizes three through six modulo rotation, and on the nine-column example.

### Permuting simple quotients and a sweep certificate for monotone nodes

Cut the traversal immediately before its supplied first column **for tree construction only**. Use the strong common intervals of the two resulting linear lists: a common interval is strong when any other common interval intersecting it is contained in it or contains it. Maximal proper strong subintervals partition each nonsingleton node. In numerical child order the traversal quotient of the standard permutation decomposition is increasing, decreasing, or simple (no proper nonsingleton common interval). The closing selection edge remains a physical wire in every width computation.

Enable `simple_nodes=True` in the scan optimizer. Keep *all* direct scans and cyclic common-interval binary refinements from the preceding theorem. In addition, at any simple strong node allow any permutation of its complete children, using the same recursive rules inside each. Thus the optimum is for this intermediate class, with a fixed tree-construction seam; in particular it dominates the earlier binary optimizer. Running each of the $N$ seams and taking the minimum removes the choice of seam at that extra factor in time.

For fixed parent context let $D(S)$ be the minimum peak so far after completing precisely the children in $S$. Start at zero with the empty set. For an unvisited child $j$, mark each exterior end of its ports by the parent context or by membership of its sibling in $S$. Among quotient wires bypassing $j$ (including parent ports), count those whose endpoint statuses differ, retaining parallel wires. The transition to $S\cup\{j\}$ takes the maximum of $D(S)$ and the sum of this bypass count and the child's optimum for its marked context; minimize over predecessors. Empty and full cuts during the visit are included. Internal sibling wires contribute zero. This proves the recurrence by restricting and concatenating visits: all information from earlier siblings affecting the next visit is determined by $S$. With $k$ children there are $O(k)$ quotient wires from the two orders. Scanning them per transition costs $O(k^2 2^k)$ per parent context. The implementation enumerates $O(N^2)$ linear common intervals and tests overlap pairwise. With maximum simple arity $p$ (zero if absent), total time is $O(N^4+N(p+1)^2 2^p)$ and space $O(N^2+(p+1)2^p)$ words, including reconstruction. At monotone nodes the binary refinements already optimize all recursively grouped consecutive child ranges in polynomial time.

**When a monotone sweep is exact even against arbitrary sibling permutations.** Suppose a proper monotone node has all four exterior wires. Orient its child list from one end to the other. Assume both exterior statuses at the starting end are processed and both at the finishing end unprocessed, with ends interpreted in child order even if the traversal quotient decreases. Then sweeping in this orientation minimizes the peak over *every* whole-child order, for any fixed menus of internal child scans. To prove it, freeze a prefix during a visit to child $j$ in a competing order. Along each of the two wire types, follow the quotient chain from the starting exterior endpoint to the corresponding terminal of $j$, and similarly from the finishing exterior endpoint. On each of these four edge-disjoint chains sibling statuses are constant within each contracted sibling. If the exterior status differs from the visited status of the terminal in $j$, at least one wire of that chain crosses the cut. In the oriented sweep with the same internal prefix there is exactly one such crossing for a mismatch and zero otherwise. All internal cuts of $j$ are identical. Thus copying the competitor's child scans into the sweep never increases its peak. This is a certificate for the stated contexts; arbitrary contexts at high-degree monotone nodes are still optimized only over the permitted refinements. For a proper node with traversal $(0,2,4,1,3,5,6)$ the four children are the singleton 0, interval $[1,4]$ and singletons 5,6. Testing all $24$ sibling orders and $24$ internal orders of the middle child gives peak four in either coherent context, attained in the corresponding sweep direction.

**Strict gain.** For traversal $(1,3,0,5,2,6,4)$ the linear root quotient is simple with seven singleton children. The earlier cyclic binary optimum is six. The extended scan attains five in order $(0,1,3,2,4,5,6)$; independent scoring of all $7!$ column orders gives minimum five. This particular optimum is global because the root's children are singletons.

### First and last visits suffice to normalize a monotone quotient

**Theorem.** Fix any exterior visit statuses at a monotone common-interval node. Fix even the scan *within each child*. Every permutation of whole children can be replaced, without increasing peak physical frontier, by a recursive binary grouping of consecutive child ranges, with either range allowed first. The replacement copies all internal child scans. In particular the theorem applies to mixed statuses at either end, increasing and decreasing quotients, and a selection cycle closed at the root.

**Flattening one range.** Freeze a prefix during a visit outside a consecutive child range $R$. Suppose $R$ contains a whole child of uniform visit status $h$. Change all vertices of $R$ to status $h$, keeping everything outside fixed. This cannot increase the cut. For each wire type separately, $R$ is a single path segment in that order. On the path from the preceding exterior endpoint through $R$ to the succeeding exterior endpoint, the original statuses pass through $h$. Thus the number of original disagreements is at least the sum of the disagreements of the two exterior statuses with $h$. Flattening attains precisely this sum. If one exterior wire is absent, use only the path from the surviving endpoint to the witness of status $h$; if both are absent the new contribution is zero. The cyclic path through $R$ includes the closing edge whenever appropriate. Even if its two exterior endpoints coincide, the two incident wires are counted separately. All other wires retain their contributions. This argument uses physical crossings on the two orders; an arbitrary table of context-dependent visit penalties need not satisfy it.

**Split and recurse.** For two or more children, choose any numerical child boundary separating the first visited child from the last. Call the range containing the first $A$ and the other $B$. Stably partition the schedule into its $A$ visits followed by its $B$ visits. During every copied $A$ visit, compare the same internal prefix in the original schedule: the last child, in $B$, is still wholly unvisited. Flattening $B$ to zero proves domination at that cut. During every copied $B$ visit the first child, in $A$, was already complete, so flatten $A$ to one. This covers the cut between the two ranges as well as all internal prefixes. Now normalize each range recursively with its sibling frozen. The actual exterior statuses seen by the range may be mixed; the flattening argument used no equality between them. Induction produces the claimed grouping. It requires whole-child visits, and does not require the processed children to form a single interval at every cut.

**Algorithmic consequence.** In the preceding optimizer's grammar one may now permit arbitrary permutations of whole children at *all* monotone strong nodes without changing the returned optimum or the time bound $O(N^4+N(p+1)^2 2^p)$ for a fixed tree-construction seam. Every range introduced by normalization is common in the two orders and is already available as a binary split. The subset DP is needed only at simple nodes. To optimize specifically over schedules respecting the linear strong tree, use singleton leaves, the subset recurrence at simple nodes and the binary interval recurrence on consecutive child ranges at monotone nodes. A range visit uses the actual ports, including the root closing wire. This restricted version has the same upper bound (a degree-$k$ monotone node uses $O(k^3)$ split trials across its ranges). The existing implementation additionally permits direct scans and cyclic common-interval splits. Neither rule establishes optimality over arbitrary interleavings of children.

**Finite falsification test.** In the seven-column node above, compare all 24 child permutations with the 22 recursively binary ones, separately for each of the 24 orders inside the four-column child and all 16 exterior bit patterns. Repeat with reversed child order in the selection path while preserving that child's internal traversal. The two minima agree in all 768 comparisons by direct physical prefix scoring in the notebook checker. These ports can be distinct in a single cycle: shift local labels by two and use the cyclic list consisting of 0, the shifted path, then 10,1,9. The exterior selection neighbours are 0 and 10, whereas the exterior carry neighbours are 1 and 9, so every tested status pattern can be induced by visiting its marked exterior columns first.

### Two four-port children that every optimal scan must interrupt

Use the twelve-column selection cycle $(0,5,3,4,1,2,11,6,8,7,10,9)$. Its conflict graph consists of the path on carry-wire indices $4,2,0,5,10,8,6$ and isolated vertices, so the full layout is planar. Its unrestricted minimum physical frontier is **five**, attained by $(3,4,5,0,1,2,9,10,11,6,7,8)$. Let $L=[1,5]$ and $R=[6,10]$ (inclusive). Both are cyclic arcs with two carry and two selection ports. Requiring just $L$ to be contiguous in the visit raises the optimum to **six**, even with complete freedom elsewhere; requiring just $R$ has the same effect. The displayed visit interrupts $L$ with column 0 and $R$ with column 11.

Here is a finite certificate for the lower bounds. For a collection of compulsory blocks and each column mask $S$, set $D(0)=0$ and initialize other entries to infinity. With $v$ outside $S$, allow the addition of $v$ exactly when it belongs to every block that meets both $S$ and its complement. Minimize $D(S+v)$ over the candidates $\max(D(S),|\delta(S+v)|)$, retaining parallel wires in the cut. Induction on prefix size gives the minimum peak among precisely the orders visiting the blocks contiguously. On the 4096 masks the empty collection and the two single-block collections give $5,6,6$. This rules out every displacement or internal reordering that would finish either child at width five.

For each of the twelve seams enumerate the intervals common to the numerical list and the linearized traversal, retaining those overlapping no other common interval. At least one of $L,R$ is strong at each seam. Requiring all strong intervals to be contiguous gives width seven for seams immediately before columns 5 and 6 in the displayed traversal and six for the other ten. Reversing each linearized list preserves its interval sets. The preceding optimizer with its additional cyclic splits and direct scans gives six for all 24 oriented lists. Thus even choosing the best seam leaves a strict gap. The earlier monotone normalization applies after imposing whole-child visits; here making a visit whole is itself costly.

For target 2113, above every edge weight, exhaustive subset addition gives exactly the four edge masks 2822, 2842, 3078 and 3098 (bit zero on the first displayed edge). For example the incoming carry at column 2 is zero for 2822 and one for 2842. The [checker](../verify.py) verifies the cuts, seams, conflict path and subsets. This finite separation concerns the peak number of physical wires and gives no lower bound on the memory of an exact counter.

### What must survive one suspension

In the twelve-column example, fix the two phases: process the six low columns, with column 0 inserted somewhere in the visit to $L$, then the six high columns, with 11 inserted into the visit to $R$. Allow every internal order in both phases. Width five forces **exactly** the paused subsets $\{3,4,5\}$ before 0 and $\{9,10\}$ before 11. These are conditional uniqueness statements for this phase schedule.

**Single-suspension composition.** Let $J$ be a child, $P$ the already visited exterior, and $X$ a disjoint ordered exterior excursion. Write $C(U)$ for the full physical cut. For each $S\subseteq J$, minimize the prefix peak $A(S)$ for visiting exactly $S$ with exterior $P$ frozen. Minimize the suffix peak $B(S)$ for completing $J$ from $S$ with exterior $P\cup X$ frozen. Include both endpoints of each scan. For a specified pause signature (the visit bits of the four internal port endpoints), minimize over subsets with that signature:
$$
 \min_S\max\{A(S),\ H(S),\ B(S)\},\qquad
 H(S)=\max_{Y\text{ prefix of }X} C(P\cup S\cup Y).
$$
Indeed the two optimal scans concatenate whenever they use the *same* $S$, and restricting any schedule to its three pieces gives the reverse bound. For unrestricted internal orders the forward subset recurrence takes the maximum of the current cut and the minimum predecessor peak; the backward recurrence uses successors. For fixed signature, $H(S)$ equals the number of open wires internal to $J$ at $S$ plus a common excursion cost: every other wire has its cut status determined by the signature and exterior prefix. Thus for this excursion and fixed outside contexts it suffices to retain jointly attainable nondominated triples (prefix peak, internal cut at pause, suffix peak). For a single exterior column the two endpoint cuts already cover $H$, so attainable pairs suffice.

**False splice on the actual layout.** In the low phase prescribe that exactly terminals 1 and 2 have been visited (terminal 5 carries two ports). The four possible paused subsets are $\{1,2\}$ with any subset of $\{3,4\}$ added. In order of adding neither, just 3, just 4, or both, the optimal prefix/suffix peak pairs are $(4,7),(6,7),(6,7),(6,5)$. The first and last even have identical full cut sizes immediately before and after column 0, namely 4 and 5. Independent minima would admit width five for this signature; its true minimum is six. The high phase exhibits the same failure with only terminal 6 visited: its nondominated pairs are $(5,6),(7,4)$. The checker independently enumerates the 120 orders and six insertion positions per phase. These tradeoffs rule out merging the two sides by separate minima even with the instantaneous cut recorded. The lemma gives no size bound on profiles for repeated suspensions.

### Shortening a fixed scan between port events

Fix the internal and exterior visit orders. On a closed stretch of internal prefix indices $p,\ldots,q$ with constant internal port signature, the full cut at exterior index $j$ is $a_i+b_j$: $a_i$ counts open internal wires, while $b_j$ includes the exterior cut and all port mismatches for this signature. Exterior port events are therefore allowed. If every $a_i$ on the stretch lies between $a_p$ and $a_q$, keeping just the two endpoints preserves shuffle feasibility at every threshold, for every exterior profile. Each move advances exactly one index.

Indeed, take a feasible full shuffle and isolate the subpath from its first arrival at $p$ to its first arrival at $q$. If $a_p\le a_q$, replay all exterior moves of this subpath at $p$, then take the shortened internal step at the final exterior index. Every replayed state costs at most its original cost there, and the arrival state at $q$ is unchanged. If $a_p>a_q$, take the step at the initial exterior index, then replay the exterior moves at $q$; the departure from $p$ was feasible and $a_q$ is the minimum. The rest of the shuffle is unchanged. Conversely, expand any shortened step at its fixed exterior index $j$ by replaying the original internal moves there: every intermediate cost is at most $\max(a_p,a_q)+b_j$, already allowed by the two endpoint states.

In particular the minimum peak is preserved. Keep the internal moves changing the port signature and both sides of each such move intact. Only the representation of a single fixed scan is shortened: expansion restores its own intermediate subsets. The conclusion concerns existence of a shuffle; several full shuffles can compress to the same one.

### Counting through four-port tables and planar quotients

The shuffle discussion optimizes a *linear visit order*. Exact solution counting does not require that order. A common interval can instead be eliminated as a four-port table, which gives a bound in the maximum simple arity $p$ rather than the best frontier of a linear scan.

**Proposition.** Suppose the multigraph on the $N$ columns formed by the selection cycle and numerical carry path is planar after identifying parallel copies for the planarity test; keep the two kinds of wires distinct for counting. Fix a seam of the selection traversal and construct the strong common-interval tree of the resulting permutation. Let $p$ be the maximum arity of a simple (nonmonotone) quotient node, or zero if none. The number of subsets reaching the specified target is computable with $O(N\,2^{O(\sqrt p)})$ arithmetic work after a polynomial structural preprocessing step (e.g. $O(N^4)$ by the interval construction above, plus separator construction). Table entries need $O(N)$ bits. No width-minimizing scan is needed.

At a column use the indicator of $x+y+c_{\rm in}=b+2c_{\rm out}$, with end carries fixed to zero as usual. For an interval $I$ that is consecutive in both linear orders, define $F_I$ on the at most four crossing wires (two of each kind). A value counts all assignments to the internal wires satisfying the column equations, conditioned on the specified port values. In particular the closing selection edge contributes to the boundary of a proper interval containing only one end, or to an internal wire at their lowest common ancestor. It is never deleted. The root has no ports. A selection assignment determines the carries uniquely from the least significant column to the most significant, so the scalar at the root counts subsets, not projected tables with spurious multiplicity.

For a node with $k$ children, contract the numerical path inside each child to a vertex, remove loops, and retain all wires between children with their identities. This is a planar multigraph minor of the induced graph on $I$, since each child is connected along its carry path. Fix the at most four inherited port bits. The tensor at a quotient vertex is its child's table with those inherited bits fixed where applicable; the degree counting incident wires and ports is at most four. The parent table entry is the sum over internal quotient wires of the product of child entries. Every internal wire is summed exactly at the node where its ends lie in different children. The parent-to-child identity therefore follows by conditioning and independent multiplication, irrespective of how a visit order could interleave the children.

**Monotone quotients.** In child numerical order both quotient paths connect consecutive children, the selection path possibly in reverse. The root can also have the closing edge from last to first. A left-to-right contraction keeps at most two wires at the next child boundary, plus the closing edge when present; inherited ports have already been fixed. This costs $O(k)$ arithmetic operations per inherited port assignment, even when $k$ is large.

**Simple quotients.** For a planar quotient with $k$ vertices use the [Lipton–Tarjan separator theorem](https://doi.org/10.1137/0136016) on its underlying simple graph; at most $c\sqrt{k}$ vertices form a separator whose removal leaves parts of size at most $2k/3$, with no edges between them. Enumerate the values of the still-unfixed wires incident to the separator (at most $4c\sqrt{k}$, including distinct parallel wires), evaluate separator factors, and recursively evaluate the two parts conditioned on their newly fixed boundary bits. Multiply the three factors and sum. There is no conditioning on unknown edges to earlier separators: those values are already fixed. On any root-to-leaf branch the exponents add at most $4c\sqrt{k}\sum_{j\ge0}(\sqrt{2/3})^j=O(\sqrt{k})$. The separator decomposition has $O(k)$ vertices in total and evaluating factors and combining products yields $O(k\,2^{O(\sqrt{k})})$ arithmetic work. Each quotient can use the same decomposition for all (at most sixteen) inherited port assignments. The bound does not accumulate exponentially across levels of the common-interval tree: the complete child table is computed once, not recursively recomputed for each parent assignment. Summing child arities over the tree gives $O(N)$. Partial counts are bounded by the number of assignments to $O(N)$ wires, giving the bit-size claim.

**Finite check.** Independently compared the quotient sum to numerical subset enumeration on all 152 directed cycles modulo rotation on three through six labelled columns, for every $N$-bit target (8,560 comparisons). The checker finds small balanced separators by exhaustive vertex-subset search and keeps parallel wires distinct. It also recovers counts 2 for target 202 on $(0,3,1,2,4,6,7,5)$ and 4 for target 2113 on $(0,5,3,4,1,2,11,6,8,7,10,9)$. These checks concern the counting recurrence; the separator theorem, not exhaustive separator search, gives the asymptotic guarantee.

This uses standard separator-based tensor contraction (compare [Markov–Shi](https://doi.org/10.1137/050644756) and [Note 07](07-run-trees.md)). The particular bound is obtained by spending separator work only on the simple quotients, not on all $N$ columns. When the root itself is simple, $p=N$ and this does not improve the generic planar square-root exponent. The argument does not apply to a nonplanar quotient by the same bound, assert an optimal exponent, or resolve the general counting problem.

<details>
<summary>Small exhaustive checker (JavaScript)</summary>

```js
console.log((() => {
function calc(c,target){
 const n=c.length, bit=(x,j)=>(x>>j)&1, e=c.map((u,j)=>[u,c[(j+1)%n]]).concat(Array.from({length:n-1},(_,i)=>[i,i+1]));
 const inc=Array.from({length:n},(_,i)=>e.flatMap(([u,v],j)=>u===i||v===i?[j]:[]));
 const pos=Array(n);c.forEach((v,i)=>pos[v]=i);
 const ints=[];for(let a=0;a<n;a++)for(let b=a+1;b<=n;b++){let p=pos.slice(a,b);if(Math.max(...p)-Math.min(...p)===b-a-1)ints.push([a,b]);}
 let overlap=([a,b],[u,v])=>a<v&&u<b&&!(a<=u&&v<=b)&&!(u<=a&&b<=v);
 const strong=ints.filter(i=>!ints.some(j=>overlap(i,j)));
 let data=strong.sort((i,j)=>(i[1]-i[0])-(j[1]-j[0])).map(([a,b])=>({a,b}));
 const contain=(x,y)=>x.a<=y.a&&y.b<=x.b;
 for(let j=0;j<data.length;j++){let I=data[j],{a,b}=I;
  let inI=u=>a<=u&&u<b;
  I.ports=e.flatMap(([u,v],i)=>inI(u)!==inI(v)?[i]:[]);
  if(I.ports.length>4)throw Error('ports'); I.t=[];
  let kds=data.slice(0,j).filter(J=>contain(I,J)).filter((J,_,a)=>!a.some(K=>K!==J&&contain(K,J)));
  let edges=e.flatMap(([u,v],i)=>{if(!inI(u)||!inI(v))return [];let U=kds.findIndex(J=>J.a<=u&&u<J.b),V=kds.findIndex(J=>J.a<=v&&v<J.b);return U!==V?[[U,V,i]]:[];});
  let x=Array(e.length);
  const rec=vs=>{
   if(vs.length===0)return 1;
   if(vs.length===1){const J=kds[vs[0]];let z=0;J.ports.forEach((w,h)=>{if(x[w]===undefined)throw Error('edge not set'); z|=x[w]<<h;});return J.t[z];}
   let chosen, comps;
   for(let size=1;size<=vs.length&&!chosen;size++)for(let m=1;m<(1<<vs.length);m++){let S=vs.filter((_,k)=>bit(m,k));if(S.length!==size)continue;let rem=new Set(vs.filter(v=>!S.includes(v))),C=[];
    while(rem.size){let y=rem.values().next().value, part=[y]; rem.delete(y); for(let v of part)for(let [u,w] of edges){let z=u===v?w:w===v?u:-1;if(rem.delete(z))part.push(z);}C.push(part);}
    if(C.every(p=>3*p.length<=2*vs.length)){chosen=S;comps=C;break;}
   }
   const free=edges.filter(([u,v,h])=>x[h]===undefined&&vs.includes(u)&&vs.includes(v)&&(chosen.includes(u)||chosen.includes(v))).map(z=>z[2]);
   let total=0;for(let m=0;m<(1<<free.length);m++){free.forEach((w,k)=>x[w]=bit(m,k));let product=1;for(let v of chosen)product*=rec([v]);for(let C of comps)product*=rec(C);total+=product;}
   free.forEach(w=>x[w]=undefined);return total;
  };
  for(let m=0;m<(1<<I.ports.length);m++){
   I.ports.forEach((w,k)=>x[w]=bit(m,k));
   if(b-a===1){
    const from=a===0?0:x[n+a-1],to=a===n-1?0:x[n+a];
    let local=inc[a].filter(w=>w<n).reduce((s,w)=>s+x[w],0);
    I.t[m]=+(from+local===bit(target,a)+2*to);
   }else I.t[m]=rec(kds.map((_,k)=>k));
   I.ports.forEach(w=>x[w]=undefined);
  }
 }
 return data.at(-1).t[0];
}
function *perm(a){if(!a.length){yield [];return;}for(let i=0;i<a.length;i++)for(let t of perm(a.filter((_,j)=>i!==j)))yield [a[i],...t];}
let cases=0,cycles=0;
for(let n=3;n<=6;n++)for(let tail of perm(Array.from({length:n-1},(_,i)=>i+1))){
 let c=[0,...tail],w=c.map((v,i)=>(1<<v)+(1<<c[(i+1)%n])),b=Array(1<<n).fill(0);
 for(let m=0;m<(1<<n);m++){let s=w.reduce((x,k,i)=>x+((m>>i)&1)*k,0);if(s<b.length)b[s]++;}
 for(let t=0;t<b.length;t++){let v=calc(c,t);if(v!==b[t])throw Error(JSON.stringify({c,t,v,expected:b[t]}));cases++;}
 cycles++;
}
return {cases,cycles,target202:calc([0,3,1,2,4,6,7,5],202),target2113:calc([0,5,3,4,1,2,11,6,8,7,10,9],2113)};
})());
```

</details>


## Local planarity suffices

The preceding bound $O(N\,2^{O(\sqrt p)})$ in arithmetic operations after structural preprocessing holds if **each simple quotient** is planar, even when the full column graph is not. The four-port table identity does not use a planar embedding. The embedding is needed only for separators of simple quotients, while monotone quotients already have the rolling contraction. No artificial closing edge is added to a proper quotient. More generally, if a set of at most $s$ vertices per simple quotient is supplied whose deletion makes it planar, enumerate the still-unfixed wires incident to that set first, at most $4s$, and apply the planar recursion on the remainder with these bits fixed. This gives $O(N\,2^{4s+O(\sqrt p)})$ arithmetic operations, without counting the cost of finding the deletion sets.

**Strict inclusion.** For any $g\ge1$, concatenate $g$ shifted copies of $(0,2,4,1,3,5)$ as the selection order on $N=6g$ columns, closing the selection cycle only at the end. In each block the four inner columns are a common interval, with relative selection order $(1,3,0,2)$. It is strong. Indeed a partially overlapping common interval would have to contain a proper numerical prefix or suffix of the inner interval and extend outside the block interior on that side. The outside columns are on the same side of the interior in both orders, so this proper prefix or suffix would also have to be a selection prefix or suffix on that side. No such prefix or suffix exists in $(1,3,0,2)$. The four-term permutation is simple: none of the adjacent pairs or numerical triples is a proper common interval of size at least two. Contracting each inner interval to a single child leaves an increasing order. In that order every proper union of two or more consecutive children overlaps another common interval of children, so the root is monotone and the only simple quotients are these inner nodes.

Each inner quotient is $K_4$: the carry path $(0,1,2,3)$ and selection path $(1,3,0,2)$ supply all six distinct edges. Thus $p=4$, and counting uses $O(N)$ arithmetic operations. For this specified family one can read the decomposition directly from the block pattern. But the full graph is nonplanar. For each block, its three carry edges with relative endpoints $(0,1),(2,3),(4,5)$ have pairwise alternating endpoints around the selection cycle: their pairs of relative cycle positions are $(0,3),(1,4),(2,5)$. In any plane embedding the actual simple Hamiltonian cycle is a Jordan curve. The interior of each chord lies on one side, and two chords with alternating endpoints cannot both lie on the same side. Two sides cannot accommodate three mutually alternating chords. This relies on the given order being an actual spanning cycle, not an arbitrary ordering of labels; compare [Bernhart and Kainen](https://doi.org/10.1016/0095-8956(79)90021-2). The family shows a strict extension beyond global planarity, not a result about outputs of the Exact-One compiler or unrestricted P versus NP.

**Finite check.** Paste the following immediately before the final return of the preceding checker, where it shares the function calc. It checks up to ten blocks structurally and compares the six- and twelve-column counts to integer subset enumeration on 132 targets.

~~~js
const localFamily=g=>Array.from({length:g},(_,j)=>
  [0,2,4,1,3,5].map(x=>x+6*j)).flat();
const localAlt=([a,b],[x,y])=>a<x&&x<b&&b<y || x<a&&a<y&&y<b;
for(let g=1;g<=10;g++){
  const c=localFamily(g), n=c.length, pos=[];
  c.forEach((v,i)=>pos[v]=i);
  const I=[];
  for(let a=0;a<n;a++) for(let b=a+1;b<=n;b++){
    const f=pos.slice(a,b);
    if(Math.max(...f)-Math.min(...f)===b-a-1) I.push([a,b]);
  }
  const internal=I.filter(([a,b])=>1<b-a && b-a<n &&
    !I.some(uv=>localAlt([a,b],uv)));
  if(internal.length!==g) throw Error("strong intervals");
  for(let j=0;j<g;j++){
    const a=6*j;
    if(!internal.some(([x,y])=>x===a+1&&y===a+5) ||
       c.slice(a+1,a+5).map(x=>x-a-1).join()!=="1,3,0,2")
      throw Error("unexpected block quotient");
    const chords=[0,2,4].map(x=>[pos[a+x],pos[a+x+1]].sort((u,v)=>u-v));
    if(!chords.every((e,k)=>chords.slice(k+1).every(f=>localAlt(e,f))))
      throw Error("missing obstruction");
  }
}
let localChecks=0;
for(let g=1;g<=2;g++){
  const c=localFamily(g), n=c.length, K=1<<n;
  const w=c.map((v,i)=>(1<<v)+(1<<c[(i+1)%n])), brute=new Int32Array(K);
  for(let m=0;m<K;m++){
    const s=w.reduce((acc,x,i)=>acc+((m>>i)&1)*x,0);
    if(s<K) brute[s]++;
  }
  const targets=g===1 ? Array.from(brute.keys()) : Array.from(new Set([
    0,K-1,1365,2730,...Array.from({length:64},(_,i)=>(i*139+27)%K)
  ]));
  for(const t of targets){
    if(calc(c,t)!==brute[t]) throw Error("count mismatch "+[g,t]);
    localChecks++;
  }
}
if(localChecks!==132) throw Error("incomplete test");
~~~


## Nonplanar simple quotients in the compiled cycles

The local-planarity guarantee is not automatic on the current reductions. The following finite checks use the released compiler implementations, not hand-picked cycle orders: the [alternating path-forest compiler](../verify.py) in its displayed component order, and the [pinned passive layout](../passive_cycle.py) in its default guard order. The selected formulas range from one clause (all three equality patterns represented) to an overlapping ten-clause chain.

**Certificate.** At a simple quotient, keep exactly the carry path, the selection path, and the closing selection edge at the root if it crosses children. Look for three carry edges whose endpoints alternate along a segment of the selection path. To certify nonplanarity of a *proper* quotient as well, require an actual path in the quotient joining the extreme endpoints without touching the interior of that segment. The two paths give a simple cycle, and the three chords connect opposite vertices among its six marked vertices. Suppressing other vertices on the cycle exhibits a subdivision of $K_{3,3}$. Absence of such a certificate does not imply planarity; in particular a crossing triangle drawn relative to an open order, without the closing path, is not a certificate.

| Input clauses | Path-forest width and certified arity at seam before column zero | Pinned passive width | Passive seams with a certificate | Range of largest certified arity |
|---|---:|---:|---:|---:|
| $(0,0,0)$ | 118; 29 | 33 | 30/33 | 13–18 |
| $(0,1,1)$ | 138; 35 | 53 | 53/53 | 20–25 |
| $(0,1,2)$ | 158; 41 | 73 | 73/73 | 27–32 |
| $(0,1,2),(0,1,3)$ | 288; 73 | 99 | 99/99 | 40–45 |
| $(0,1,2),(1,3,4)$ | 308; 79 | 119 | 119/119 | 47–52 |
| $(i,i+1,i+2)$ for $0\le i<10$ | 1328; 329 | 307 | 307/307 | 144–149 |

In the path-forest column only the reference seam was inspected; in the passive column all rotations were inspected without changing guard order. On the ten-clause passive example every seam leaves a nonplanar simple quotient of arity at least 144. The result rules out applying the preceding all-planar quotient theorem directly to these concrete layouts; it neither proves asymptotic growth of this measure nor rules out small vertex deletion sets or a different compiler layout.

<details>
<summary>Reproduce from the repository root with Python</summary>

~~~python
from collections import Counter
from mixed_scan import _simple_nodes
from passive_cycle import passive_cycle
from verify import core, alternating_cycle, assert_cycle

def order_of(e,n):
    adj=[[] for _ in range(n)]
    for a,b in e: adj[a].append(b); adj[b].append(a)
    c=[0]
    while len(c)<n:
        p=c[-2] if len(c)>1 else None
        c.append(next(v for v in adj[c[-1]] if v!=p))
    assert len(set(c))==n and c[0] in adj[c[-1]]
    return c


def quotients(c):
    p={v:i for i,v in enumerate(c)}
    n=len(c)
    for (a,b), parts in _simple_nodes(c).items():
        k=len(parts)
        o=sorted(range(k),key=lambda j:min(p[v] for v in range(*parts[j])))
        G=set(zip(range(k-1),range(1,k)))|set(zip(o,o[1:]))
        if (a,b)==(0,n):
            G.add((o[0],o[-1]))
        yield o,G

def witness(o,G):
  adj={i:[] for i in o}
  for a,b in G: adj[a].append(b);adj[b].append(a)
  p={v:i for i,v in enumerate(o)}
  pairs=[tuple(sorted((p[v],p[v+1]))) for v in range(len(o)-1)]
  def cross(a,b):
    x,y=a; u,v=b
    return x<u<y<v or u<x<v<y
  from collections import deque
  for i in range(len(pairs)):
    for j in range(i):
      if not cross(pairs[i],pairs[j]): continue
      for z in range(j):
        if not (cross(pairs[i],pairs[z]) and cross(pairs[j],pairs[z])):continue
        lo=min(pairs[i][0],pairs[j][0],pairs[z][0])
        hi=max(pairs[i][1],pairs[j][1],pairs[z][1])
        q=deque([o[lo]]); prev={o[lo]:None}
        while q and o[hi] not in prev:
          u=q.popleft()
          for v in adj[u]:
            if lo<p[v]<hi or v in prev:continue
            prev[v]=u;q.append(v)
        if o[hi] in prev:
          v=o[hi]; path=[]
          while v is not None:
            path.append(v);v=prev[v]
          return (z,j,i),o[lo:hi+1],list(reversed(path))
def verify_cert(o,G,cert):
  keys,S,Q=cert
  assert S[0]==Q[0] and S[-1]==Q[-1] and len(S)==len(set(S)) and len(Q)==len(set(Q))
  assert len(set(S)&set(Q))==2
  ex={frozenset(e) for e in G}
  assert all(frozenset(e) in ex for seq in (S,Q) for e in zip(seq,seq[1:]))
  t={v:i for i,v in enumerate(S)}
  chords=sorted(tuple(sorted((t[j],t[j+1]))) for j in keys)
  assert all(frozenset((j,j+1)) in ex for j in keys)
  assert chords[0][0]<chords[1][0]<chords[2][0]<chords[0][1]<chords[1][1]<chords[2][1]

formulas=[
    [(0,0,0)],[(0,1,1)],[(0,1,2)],[(0,1,2),(0,1,3)],
    [(0,1,2),(1,3,4)],[(i,i+1,i+2) for i in range(10)]
]
for mode in ("forest","passive"):
    for F in formulas:
        if mode=="forest":
            b,e=alternating_cycle(*core(F))
            c=order_of(e,len(b))
        else:
            b,c=passive_cycle(F)
            e=list(zip(c,c[1:]+c[:1]))
        if mode=="forest":
            assert_cycle(b,e)
        assert sorted(c)==list(range(len(b)))
        n=len(c)
        certified=[]
        for seam in range(n if mode=="passive" else 1):
            sizes=[]
            for o,G in quotients(c[seam:]+c[:seam]):
                cert=witness(o,G)
                if cert:
                    verify_cert(o,G,cert)
                    sizes.append(len(o))
            if sizes:
                certified.append(max(sizes))
        print(mode,len(F),n,len(certified),min(certified),max(certified))
~~~

</details>


## Recovering the clause graph from a pinned numerical instance

The certified nonplanarity of a physical quotient need not reflect the complexity of the dependencies that remain after forced carries and auxiliary choices are removed. For the seven-column pinned compiler in [passive_cycle.py](../passive_cycle.py), one can recognize its image and recover the exact source clauses from the numerical instance itself, **without** being given the formula, a gadget colouring, a selection seam, or the guard order. The claim covers the implemented layouts, including permutation of whole guards through the supplied option, not arbitrary redesigns of the pin routing or guard interiors.

Decode each two-bit weight into its two column labels and verify that the weights are the distinct edges of one simple cycle on the occupied columns, numbered consecutively from zero. Read the target bits in numerical order, including all columns. Recovering a cycle order then needs only adjacency lists, and may give either orientation. The recognition step below takes linear time in the column representation (for the explicit list of binary integers also charge the cost of reading it).

**Find the numerical blocks.** The carry-one pin has little-endian word $(0,0,1,1,0,1,0)$ and the carry-zero pin has $(1,1,0,0,1,0,1)$. At the start of a variable block, its $k+3$ zero bits followed by the first two bits of the carry-one pin give exactly $k+5$ consecutive zeros. From the first one, the four-bit prefix is $(1,1,0,1)$. At the start of the final flat-zero run, the first one instead belongs to the carry-zero pin, and its prefix is $(1,1,0,0)$. Thus the first one determines which case applies. Check both pin words and the singleton one for each variable, label the $k$ ports after its first two zero columns, and advance to the next block. In the last case the zero run length gives the clause count $h$, followed by the last zero pin and exactly $2(m+h)$ filler ones.

**Recover the graph.** The numerical labels of the pins give the exact traversal order of the contiguous pin chain. Its first two vertices locate and orient the cycle; check the rest of the chain explicitly before cutting it away. The non-pin arc consists of six-column blocks: the $m$ guards, whose anchor labels recover their permutation, and the $h$ clauses, whose three port labels appear in slots 1, 3 and 5 (zero-based). Reading the variable label of each such port recovers each occurrence, including repetitions. This makes a *candidate* formula. Recompile it, with the recovered guard order, and require equality of the entire target and normalized cycle. This exact replay proves soundness even on near-miss inputs. For completeness every compiler output has the checked prefixes and pin arc; variable numbering by first occurrence and the default order of clause segments ensure exact replay. The scans and replay use linear work with direct indexing given dense labels; the Python code uses integer dictionaries for the compiler's ordinary indexing.

**Use after recognition.** The earlier carry-pin and guard argument already gives a bijection: each accepted physical solution projects to exactly one satisfying source assignment, and each satisfying assignment has exactly one physical extension. Therefore the recognized instance can be counted on the reduced dependencies of its recovered clauses. For example, take any clause order having at most $w$ variables occurring on both sides of any cut. Maintain counts by the values of those live variables, choose values for any variables first used by the next clause (at most three), reject rows not satisfying it, then drop variables with no further occurrences and sum identical states. This takes $O(N\,2^{w+3})$ arithmetic operations, with bits for exact counts charged separately. This does not claim that a low-width order exists for all compiled inputs or that the compiler can be inverted on arbitrary single-cycle instances.

The ten-clause example above makes the distinction explicit. Its 307 physical columns have a certified nonplanar simple quotient of arity at least 144 at **every** seam, yet the recovered clauses are $(x_i,x_{i+1},x_{i+2})$ for $0\le i<10$. Consecutive clauses imply $x_{i+3}=x_i$ by subtraction, and any one-hot initial triple extends uniquely. The numerical instance therefore has exactly three solutions. For a chain of any length the live width in that clause order is at most two, and the recognized count is linear in the column representation. No assumption about asymptotic growth of the *physical* quotient is needed for the contrast.

The following reference and check can be pasted together into a script at the repository root. Tests cover 6,330 seam/orientation/guard combinations of six formula cases, compare six physical subset counts with formula enumeration, and validate 250 seeded layouts and three rejected corruptions per layout.

~~~python
from passive_cycle import passive_cycle

def recognize_pinned(bits, cycle):
    """Return canonical clauses and guard order, or None, from columns alone."""
    bits, cycle = list(bits), list(cycle)
    n = len(bits)
    if len(cycle) != n or not n or any(v not in (0, 1) for v in bits):
        return None
    pos = [-1] * n
    for i, v in enumerate(cycle):
        if not isinstance(v, int) or not 0 <= v < n or pos[v] >= 0:
            return None
        pos[v] = i
    p0 = [1, 1, 0, 0, 1, 0, 1]
    p1 = [0, 0, 1, 1, 0, 1, 0]
    visit = (1, 2, 0, 4, 5, 3, 6)
    pin_order, anchor_to_guard = [], {}
    owner = [-1] * n
    i = 0
    while i < n:
        q = i
        while q < n and bits[q] == 0:
            q += 1
        if bits[q:q+7] == p0:
            h = q - i
            pin_order.extend(q + d for d in visit)
            first_filler = q + 7
            break
        k = q - i - 5
        a = q - 2
        if (k < 1 or bits[a:a+7] != p1 or
                bits[a+7:a+15] != [1] + p0):
            return None
        m = len(anchor_to_guard)
        anchor_to_guard[a+7] = m
        owner[i+2:i+2+k] = [m] * k
        pin_order.extend(a + d for d in visit)
        pin_order.extend(a + 8 + d for d in visit)
        i = a + 15
    else:
        return None
    m = len(anchor_to_guard)
    if not m or h < 1 or n-first_filler != 2*(m+h) or not all(bits[first_filler:]):
        return None

    # The contiguous pin chain identifies the traversal seam and orientation.
    s = pos[pin_order[0]]
    start = pos[pin_order[1]]
    step = 1 if start == (s+1) % n else -1
    norm = [cycle[(s+step*j) % n] for j in range(n)]
    if norm[:len(pin_order)] != pin_order:
        return None
    low = norm[len(pin_order):]
    if len(low) != 6*(m+h):
        return None
    order, clauses = [], []
    for j in range(m+h):
        B = low[6*j:6*j+6]
        if j < m:
            if B[0] not in anchor_to_guard:
                return None
            order.append(anchor_to_guard[B[0]])
        else:
            row = tuple(owner[B[t]] for t in (1, 3, 5))
            if min(row) < 0:
                return None
            clauses.append(row)
    if set(order) != set(range(m)) or set(v for row in clauses for v in row) != set(range(m)):
        return None

    # Candidate labels are not a certificate until the actual compiler is replayed.
    expected_bits, expected_cycle = passive_cycle(clauses, guard_order=order)
    return (clauses, order) if expected_bits == bits and expected_cycle == low+pin_order else None

from itertools import permutations
from random import Random
from passive_cycle import passive_cycle
from verify import count_subsets, count_formula, weights, target

def canon(F):
    labels={}
    return [tuple(labels.setdefault(v,len(labels)) for v in row) for row in F]
seams=0
rng=Random(62073)
small=[[(0,0,0)],[(0,1,1)],[(0,0,1)],[(0,1,0)],[(0,1,2)],[(0,1,2),(0,1,3)]]
for F in small:
    F=canon(F)
    names=list(dict.fromkeys(v for row in F for v in row))
    for order in permutations(names):
        b,c=passive_cycle(F,guard_order=order)
        for k in range(len(c)):
            d=c[k:]+c[:k]
            assert recognize_pinned(b,d)==(F,list(order))
            assert recognize_pinned(b,d[::-1])==(F,list(order))
            seams+=2
    assert count_subsets(weights(zip(c,c[1:]+c[:1])),target(b))==count_formula(F)
samples=0
for _ in range(250):
    F=canon([tuple(rng.randrange(16) for _ in range(3)) for _ in range(rng.randint(1,30))])
    order=list(dict.fromkeys(v for row in F for v in row))
    rng.shuffle(order)
    b,c=passive_cycle(F,guard_order=order)
    s=rng.randrange(len(c)); d=c[s:]+c[:s]
    if rng.randrange(2): d.reverse()
    assert recognize_pinned(b,d)==(F,order)
    damaged=b.copy(); damaged[-1]=0
    assert recognize_pinned(damaged,d) is None
    d[0]=d[1]
    assert recognize_pinned(b,d) is None
    d=c.copy()
    d[-1],d[-2]=d[-2],d[-1]
    assert recognize_pinned(b,d) is None
    samples+=1
F=[(i,i+1,i+2) for i in range(10)]
b,c=passive_cycle(F)
assert len(b)==307 and recognize_pinned(b,c)[0]==F and count_formula(F)==3
print(seams,samples,len(small),len(b))
~~~


## Overlapping windows certify forced wires without a compiler template

A different simplification uses only the target bits and cycle, with no recognition of the source formula. For a length cap $L$, take every nonempty numerical interval of length at most $L$ whose vertices also form one path in the selection cycle (include the full cycle if within the cap). For a proper interval this can be tested by counting induced selection edges: it is a path exactly when the count is one less than the number of vertices. The tests take $O(NL)$ time by extending each left endpoint while tracking the two selection neighbours of each inserted vertex.

**Window relation.** Store all locally legal assignments to incident selection and carry wires, including internal wires. For an interval of size $\ell$ there are at most $\ell+1$ incident selection wires. Enumerate these bits and the entering carry, fixing it to zero if at the low end. The column equations give each outgoing carry uniquely or reject and enforce zero at the high end. Thus there are at most $2^{\ell+2}$ rows and each takes $O(\ell)$ work to generate. The conjunction of all these relations is equivalent to the original column equations because it includes the singleton intervals. On each wire maintain a domain initially $\{0,1\}$; delete any value unsupported by some window containing that wire, given the current domains. Revisit affected windows to a fixed point. This is ordinary generalized arc consistency (see [Mackworth's foundational paper](https://www.cs.ubc.ca/~mack/Publications/b2hd-AI77.html)) on additional exact relations particular to this cycle model.

Any full numerical solution survives every deletion: its restriction gives a support row. An empty relation therefore certifies zero solutions; surviving domains need not be globally realizable. For any forced wire, substitute its unique value into the **original** column equations, then count separately in each connected component of the graph of still-unfixed wires and multiply. This preserves the count, since the wire sets of the components are disjoint, and the carries are uniquely determined by the selection. Do not multiply overlapping window relations as if their assignments were independent. A direct queue implementation costs $O(NL^3 2^L)$ time: there are $O(NL)$ initial visits, each wire is in $O(L^2)$ windows, there are $O(N)$ successful bit deletions, and each visit scans $O(L2^L)$ entries. The fixed point is independent of queue order because every update is monotone and deletes only unsupported values.

**Strict overlap example.** Use cycle $(0,1,3,2,4,5)$ and target 49. The non-singleton eligible intervals for $L=3$, written with inclusive endpoints, are $[0,1],[1,3],[2,3],[2,4],[4,5]$. Every pairwise disjoint choice of these intervals, even when supplemented by *all* singleton constraints and iterated to a fixed point, fails to refute. To check this it suffices to test the three maximal disjoint choices: $\{[0,1],[2,4]\}$, $\{[1,3],[4,5]\}$ and $\{[0,1],[2,3],[4,5]\}$. But taking just the overlapping pair $\{[2,4],[4,5]\}$ with the singleton constraints refutes. The displayed weights are $3,10,12,20,48,33$. Choosing 48 would leave 1 unattainable; choosing 33 but not 48 would leave 16 unattainable; choosing neither gives at most 45. Thus 49 indeed has no solution. Maximizing a one-shot disjoint packing cannot replace propagation through overlapping windows in general.

**Checks.** In 8,560 exact integer-enumeration comparisons on three to six labelled columns, the length-three rule never lost a solution. Compared with singleton propagation it refuted 1,254 further instances and narrowed domains in 2,186 further non-refuted instances. For four overlapping-clause chains compiled by the seven-column pinned layout, no wire was fixed by singletons. Without being told where pins were, length-seven propagation fixed both carries of every pin and reduced the largest residual component as follows. These are size measurements, not inferred planarity or a bounded residual width.

| Clauses | Columns | Pins, all certified | Fixed wires | Largest residual component |
|---:|---:|---:|---:|---:|
| 1 | 73 | 7 | 123 | 17 |
| 2 | 99 | 9 | 163 | 26 |
| 10 | 307 | 25 | 483 | 98 |
| 30 | 827 | 65 | 1283 | 278 |

<details>
<summary>Executable JavaScript check</summary>

~~~js
function propagate(c,b,L,allow=()=>true){
 const n=c.length,inc=Array.from({length:n},()=>[]),adj=Array.from({length:n},()=>[]);
 for(let i=0;i<n;i++){let u=c[i],v=c[(i+1)%n];inc[u].push(i);inc[v].push(i);adj[u].push(v);adj[v].push(u);}
 const R=[],by=Array.from({length:2*n-1},()=>[]),D=Array(2*n-1).fill(3);
 for(let a=0;a<n;a++){
  let edges=0;
  for(let z=a;z<n&&z-a<L;z++){
   edges+=adj[z].filter(u=>a<=u&&u<z).length;
   if(edges!==z-a&&!(a===0&&z===n-1))continue;
   if(z>a&&!allow(a,z))continue;
   const S=[...new Set(inc.slice(a,z+1).flat())], W=S.concat(Array.from({length:Math.min(z,n-2)-Math.max(0,a-1)+1},(_,j)=>n+Math.max(0,a-1)+j)), rows=[];
   const I=inc.slice(a,z+1).map(pair=>pair.map(w=>S.indexOf(w)));
   for(let m=0;m<2**S.length;m++)for(let d=0;d<1+(a>0);d++){
    const vals=S.map((_,j)=>(m>>j)&1);if(a>0)vals.push(d);
    let r=d, ok=true;
    for(let i=a;i<=z;i++){
     let [x,y]=I[i-a],v=vals[x]+vals[y]+r-b[i];
     if(v!==0&&v!==2||i===n-1&&v!==0){ok=false;break;}
     r=v>>1;if(i<n-1)vals.push(r);
    }
    if(ok){if(vals.length!==W.length)throw Error("arity"); rows.push(vals);}
   }
   W.forEach(w=>by[w].push(R.length));R.push({a,z,W,rows});
  }
 }
 const Q=R.map((_,i)=>i), queued=new Set(Q),trace=[];
 for(let q=0;q<Q.length;q++){
  const i=Q[q];queued.delete(i);const {a,z,W,rows}=R[i];
  const support=Array(W.length).fill(0);let num=0;
  for(const row of rows)if(row.every((x,j)=>D[W[j]]&(1<<x))){
   num++;row.forEach((x,j)=>support[j]|=1<<x);
  }
  if(!num)return {D,R,fail:true,trace,at:[a,z]};
  W.forEach((w,k)=>{if(D[w]!==support[k]){
   D[w]=support[k];trace.push([w,D[w]===1?0:1,a,z]);
   for(const j of by[w])if(!queued.has(j)){queued.add(j);Q.push(j);}
  }});
 }
 return {D,R,fail:false,trace};
}
function *perm(a){if(!a.length){yield [];return;}for(let i=0;i<a.length;i++)for(let p of perm(a.filter((_,k)=>k!==i)))yield[a[i],...p];}
const bits=(x,n)=>Array.from({length:n},(_,i)=>(x>>i)&1);

function passive(F){
 const O=new Map();F.forEach((f,j)=>f.forEach((x,k)=>{if(!O.has(x))O.set(x,[]);O.get(x).push([j,k]);}));
 const b=[],pin=[],cert=[],g=[],a=[],ports=F.map(()=>[]);
 function add(w){let i=b.length;b.push(...w);return w.map((_,j)=>i+j);}
 function pinAt(d){const w=add(bits(d?44:83,7));pin.push(...[1,2,0,4,5,3,6].map(j=>w[j]));cert.push([w[0],w[0]+7,d]);}
 for(let xs of O.values()){
  let w=add(Array(xs.length+3).fill(0));
  g.push([w[1],w[0],w.at(-1)]);xs.forEach(([j,k],i)=>ports[j][k]=w[i+2]);
  pinAt(1);a.push(...add([1]));pinAt(0);
 }
 a.push(...add(Array(F.length).fill(0)));pinAt(0);
 const c=[], S=g.concat(ports),fill=add(Array(2*S.length).fill(1));
 S.forEach(([x,y,z],i)=>{let [u,v]=fill.slice(2*i,2*i+2);c.push(...(i<g.length?[a[i],x,y,u,z,v]:[a[i],x,u,y,v,z]));});
 return {b,c:c.concat(pin),cert};
}
function comp(c,D){
 let n=c.length,inc=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)if(D[i]===3){let u=c[i],v=c[(i+1)%n];inc[u].push(v);inc[v].push(u);}
 for(let i=0;i<n-1;i++)if(D[n+i]===3){inc[i].push(i+1);inc[i+1].push(i);}
 const gone=new Set();let sizes=[];
 for(let i=0;i<n;i++)if(!gone.has(i)){let q=[i];gone.add(i);for(let u of q)for(let v of inc[u])if(!gone.has(v)){gone.add(v);q.push(v);}sizes.push(q.length);}
 return [sizes.length,Math.max(...sizes)];
}

function* pack(a,i=0,end=-1,p=[]){
 if(i===a.length){yield p; return;}
 yield* pack(a,i+1,end,p);
 if(a[i].a>end)yield* pack(a,i+1,a[i].z,p.concat(a[i]));
}
{
 const c=[0,1,3,2,4,5],b=bits(49,6),g=propagate(c,b,3);
 if(!g.fail)throw Error("overlap separation");
 const w=g.R.filter(x=>x.z>x.a);
 for(const f of pack(w))if(propagate(c,b,3,(a,z)=>f.some(x=>x.a===a&&x.z===z)).fail)
  throw Error("disjoint window refuted");
 if(!propagate(c,b,3,(a,z)=>a===2&&z===4||a===4&&z===5).fail)
  throw Error("overlapping pair did not refute");
}
let cases=0,plus=0,refute=0;
for(let n=3;n<=6;n++)for(const p of perm(Array.from({length:n-1},(_,i)=>i+1))){
 const c=[0,...p],N=1<<n,w=c.map((v,i)=>(1<<v)+(1<<c[(i+1)%n])),s=Array.from({length:N},()=>[]);
 for(let m=0;m<N;m++){let t=w.reduce((j,v,i)=>j+v*((m>>i)&1),0);if(t<N)s[t].push(m);}
 for(let t=0;t<N;t++){
  let b=bits(t,n),p1=propagate(c,b,1),p3=propagate(c,b,3); cases++;
  if(p3.fail&&s[t].length)throw Error("unsound rejection");
  if(!p3.fail)for(let m of s[t]){
   let val=bits(m,n),a=Array(n).fill(0),d=0;
   c.forEach((u,i)=>{a[u]+=val[i];a[c[(i+1)%n]]+=val[i];});
   for(let i=0;i<n-1;i++){d=(a[i]+d-b[i])>>1;val.push(d);}
   if(val.some((v,i)=>!(p3.D[i]&(1<<v))))throw Error("unsound pruning");
  }
  if(!p1.fail&&p3.fail)refute++;
  if(!p1.fail&&!p3.fail&&p3.D.some((x,i)=>x!==p1.D[i]))plus++;
 }
}
if([cases,plus,refute].join()!=="8560,2186,1254")throw Error("unexpected data");
for(const [h,N,pins,fixed,k] of [[1,73,7,123,17],[2,99,9,163,26],[10,307,25,483,98],[30,827,65,1283,278]]){
 const {b,c,cert}=passive(Array.from({length:h},(_,i)=>[i,i+1,i+2]));
 const one=propagate(c,b,1),seven=propagate(c,b,7);
 if(c.length!==N||one.fail||seven.fail||one.D.some(x=>x!==3)||cert.length!==pins||
  !cert.every(([a,z,d])=>seven.D[N+a-1]===(1<<d)&&seven.D[N+z-1]===(1<<d))||
  seven.D.filter(x=>x!==3).length!==fixed||comp(c,seven.D)[1]!==k)throw Error("compiler replay");
}
~~~

</details>


## Parity classes shrink the residual instance without reading the compiler syntax

Unary window propagation can be extended by recording an equality or a complement relation between two still-unfixed wires whenever all surviving rows of some window agree on their XOR. Keep these equations in a disjoint-set structure with parities. Include one distinguished wire fixed to zero, so a unary assignment is the same kind of merge. Reject a contradictory merge or a window with no rows. This is a closure under *pair relations forced by exact local rows*, not an affine approximation of the full solution set.

**Soundness and exact count.** Each new equality holds in every original solution, by restricting that solution to a surviving row of the window. Hence each original solution determines one assignment to the final *unfixed* parity classes. Conversely replace each physical wire by its class bit XOR its recorded offset (or its recorded constant). Impose every **original** column equation after substitution. Each assignment satisfying those factors lifts uniquely to physical wires; the carry equations force the unique carry chain for that selection. Thus the quotient factors preserve the count without multiplying overlapping windows, without giving a weight to a merely admissible affine pattern, and without omitting free classes that cease to occur in any nontrivial factor. Each substituted factor has arity at most four, even if a class occurs in many columns. Standard variable elimination can count those factors; its cost depends on the resulting elimination width and is not bounded by the propagation cost.

**Queue bound.** If the closure changes the representative of a class, requeue every window mentioning a member of that moved class. If a window has no moved wire, neither its internal class equalities nor its unary values can change. Attach smaller free classes to larger ones, except that the distinguished zero class always absorbs the other class. A wire therefore moves $O(\log(N+1))$ times before it is fixed. With $O(L^2)$ windows per wire this gives $O(N L^2\log(N+1))$ visits. Each visit uses $O(L^2 2^L)$ row work and at most $O(L^2)$ parity merges, whose root lookups take $O(\log(N+1))$ even without path compression. The carry-window generation and the small-to-large member-list updates fit within the resulting $O(NL^4(2^L+\log(N+1))\log(N+1))$ bound. This accounts only for preprocessing.

**A strict separation from unary windows.** For selection order $(0,1,2,3,4)$ and target 16, let $x_i$ be the edge bit from $i$ to $i+1$ modulo five. The exact window $[0,2]$ forces $x_2=x_4$ (enumerate its four incident edge bits and the known incoming zero); the exact window $[2,4]$ forces $x_2\ne x_4$ (enumerate its four incident edge bits and the incoming carry, requiring the outgoing zero). Neither unary domain loses a value for these two bits at the length-three fixed point. The parity merges detect the contradiction. Across all 8,560 small cycle/target cases used above, counting the substituted original equations agreed with independent numerical enumeration. Parity propagation refuted 792 further cases beyond unary windows, and on 2,048 cases surviving both preprocessors it left fewer free bits. These figures do not assert completeness of the preprocessor alone.

**Compiled example without identification.** Apply length-seven windows with only the bits and selection order to the overlapping-clause chains from the preceding section. The reference code greedily eliminates the class with the fewest current neighbours and records the maximum number of neighbours at elimination. These are finite checks; the prototype is not an efficient implementation of the greedy choice.

| Clauses | Columns | Windows visited | Free classes | Nontrivial original factors after substitution | Elimination width | Exact count |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 73 | 236 | 3 | 1 | 2 | 3 |
| 2 | 99 | 323 | 4 | 2 | 2 | 3 |
| 10 | 307 | 1034 | 12 | 10 | 2 | 3 |
| 30 | 827 | 2794 | 32 | 30 | 2 | 3 |
| 100 | 2647 | 8954 | 102 | 100 | 2 | 3 |

The ten-clause case previously left a 98-column component after unary propagation. Here it reduces to twelve free bits and ten factors of at most three variables without recognizing the layout as a compiler output. The method is sound on arbitrary single cycles, but no claim is made that arbitrary instances reduce to bounded width.

<details>
<summary>Executable JavaScript check</summary>

Add the following after the preceding check's helper functions (propagate, perm, bits, and passive), or evaluate in the same scope after running its tests.

~~~js
function affine(c,b,L){
 const n=c.length, {R}=propagate(c,b,L), K=2*n-1;
 const P=Array.from({length:K+1},(_,i)=>i), X=P.map(()=>0), M=P.map(i=>[i]);
 const I=P.map(()=>[]), Q=R.map((_,i)=>i), queued=new Set(Q);
 R.forEach(({W},j)=>W.forEach(w=>I[w].push(j)));
 function put(w){for(const j of I[w])if(!queued.has(j)){queued.add(j);Q.push(j);}}
 function root(i){
  if(P[i]===i)return [i,0];
  const [r,d]=root(P[i]);X[i]^=d;P[i]=r;return [r,X[i]];
 }
 function merge(a,b,d){
  let [u,x]=root(a),[v,y]=root(b);
  if(u===v)return (x^y)===d?0:-1;
  if(v===K||u!==K&&M[u].length<M[v].length)[u,v]=[v,u];
  P[v]=u; X[v]=x^y^d;
  for(const w of M[v]){M[u].push(w);put(w);}M[v]=[];return 1;
 }
 let visits=0;
 for(let t=0;t<Q.length;t++){
   const j=Q[t];queued.delete(j);visits++;
   const {W,rows}=R[j];
   const ref=W.concat(K).map(root);
   const live=rows.filter(row=>{
    const A=new Map();
    return ref.every(([r,d],i)=>{
     const q=(i===W.length?0:row[i])^d;
     if(A.has(r))return A.get(r)===q;
     A.set(r,q);return true;
    });
   });
   if(!live.length)return {fail:true,visits};
   for(let i=0;i<ref.length;i++)for(let j=0;j<i;j++){
    const a=live[0][i]??0,b=live[0][j],d=a^b;
    if(live.every(row=>((row[i]??0)^row[j])===d)){
     const ans=merge(i===W.length?K:W[i],W[j],d);
     if(ans<0)return {fail:true,visits};
    }
   }
 }
 const [kr,kx]=root(K), variables=new Set();
 const rep=Array.from({length:K},(_,i)=>{
  let [r,x]=root(i); if(r!==kr)variables.add(r);return r===kr?[-1,x^kx]:[r,x];
 });
 return {fail:false,visits,rep,variables:[...variables],R};
}
function factors(q){
 const F=[];
 for(const {a,z,W,rows} of q.R)if(a===z){
  let V=[...new Set(W.map(w=>q.rep[w][0]).filter(v=>v>=0))].sort((a,b)=>a-b);
  const I=new Map(V.map((v,i)=>[v,i])), A=new Set();
  for(let m=0;m<2**V.length;m++)
   if(rows.some(row=>W.every((w,i)=>{const [r,x]=q.rep[w];return (x^(r<0?0:(m>>I.get(r))&1))===row[i];})))A.add(m);
  if(A.size<2**V.length)F.push({V,A});
 }
 return F;
}
function countAffine(q){
 if(q.fail)return {value:0n,width:0};
 let F=factors(q).map(({V,A})=>({V,T:Array.from({length:2**V.length},(_,i)=>A.has(i)?1n:0n)}));
 const rem=new Set(q.variables);let width=0;
 while(rem.size){
  let x=-1,W=null,L=null;
  for(let r of rem){
   const B=F.filter(f=>f.V.includes(r)), U=[...new Set(B.flatMap(f=>f.V))].filter(v=>v!==r);
   if(x===-1||U.length<W.length){x=r;W=U;L=B;if(!U.length)break;}
  }
  width=Math.max(width,W.length);
  if(width>18)return {width,value:null};
  rem.delete(x); const stay=new Set(L);
  const U=W.concat(x),ix=new Map(U.map((v,i)=>[v,i]));
  const J=L.map(f=>f.V.map(v=>ix.get(v)));
  const T=Array.from({length:2**W.length},(_,m)=>{
   let s=0n;for(let z=0;z<2;z++){
    let p=1n, idx=m|(z<<W.length);
    L.forEach((f,i)=>{let j=J[i].reduce((acc,t,k)=>acc|(((idx>>t)&1)<<k),0);p*=f.T[j];});s+=p;
   }return s;
  });
  F=F.filter(f=>!stay.has(f));F.push({V:W,T});
 }
 return {value:F.reduce((p,f)=>p*f.T[0],1n),width};
}

let cases=0,newRefute=0,newRelations=0, example=null, unfixedExample=null;
for(let n=3;n<=6;n++)for(const p of perm(Array.from({length:n-1},(_,i)=>i+1))){
 const c=[0,...p],N=1<<n,w=c.map((v,i)=>(1<<v)+(1<<c[(i+1)%n])),s=new Int32Array(N);
 for(let m=0;m<N;m++){let t=w.reduce((j,v,i)=>j+v*((m>>i)&1),0);if(t<N)s[t]++;}
 for(let t=0;t<N;t++){
  let b=bits(t,n),q=affine(c,b,3),z=countAffine(q),g=propagate(c,b,3); cases++;
  if(z.value!==BigInt(s[t]))throw Error("wrong count "+[c,t,z.value,s[t]]);
  if(q.fail&&!g.fail){newRefute++;if(!example)example=[c,t,s[t]];}
  if(!q.fail&&!g.fail&&q.variables.length<g.D.filter(x=>x===3).length){newRelations++;if(!unfixedExample&&s[t]>1)unfixedExample=[c,t,s[t]];}
 }
}
console.log({cases,newRefute,newRelations,example,unfixedExample});
for(const [h,N,visits,k,gs] of [[1,73,236,3,1],[2,99,323,4,2],[10,307,1034,12,10],[30,827,2794,32,30],[100,2647,8954,102,100]]){
 const {b,c}=passive(Array.from({length:h},(_,i)=>[i,i+1,i+2]));
 const q=affine(c,b,7),z=countAffine(q);
 if(c.length!==N||q.fail||q.visits!==visits||q.variables.length!==k||factors(q).length!==gs||z.width!==2||z.value!==3n)
   throw Error("chain mismatch "+h);
}
~~~

</details>


## Binary implications eliminate the auxiliary variables of the pinned compiler

Parity closure alone can miss equality enforced by a long chain of one-way implications. From each window's surviving rows, forbid every missing combination of two distinct free class bits. If the combination $u=d,v=e$ is absent, add the implications $[u=d]\Rightarrow[v=1-e]$ and $[v=e]\Rightarrow[u=1-d]$. A strongly connected component makes all its literals equivalent; reject if it contains a literal and its opposite. Add the sound parity merges and repeat window propagation until stable. This is the standard implication-graph check for the extracted binary clauses ([Aspvall, Plass and Tarjan](https://doi.org/10.1016/0020-0190(79)90002-4)). The extracted clauses are consequences, not a substitute for the original column factors. As in the preceding section, for exact counting retain every original factor after substitution. Each nonterminal round merges at least two classes. Binary extraction costs $O(N L^3 2^L)$ row operations per round; the graph pass is linear in its vertices and arcs. This does not claim a constant number of rounds on arbitrary cycles.

**Why length seven is sufficient on the implemented pinned layout.** The proof is about what propagation discovers, not recognition of the input format. The length-seven tables certify every pin's numerical boundary carries and the equality of its two selection terminals. The zero anchors and degree-one fillers are then consequences of singleton tables. A reset singleton with target one and boundary carries one then zero has degree zero. In the flat-zero run start at its fixed outgoing zero, so target zero forces both incoming carry and degree zero, then work backward. In the flat-one run start from entering zero: with at most two incident selections, target one cannot create a carry, so the carry remains zero and the degree remains one. Both selection edges incident to a zero anchor are zero. The first guard anchor forces the end of the pin chain to zero, and equality propagates this bit through the chain, so the last clause also has a zero exit. Every internal pin wire is fixed after this, since the seven-column table has exactly one row for that transmitted bit and its certified carries.

For any variable name its guard vertices as $(F,P,L)$ in numerical order, with the occurrence ports between $P$ and $L$. In selection order the guarded segment after its zero anchor is $(P,F,U,L,V)$, with degree-one fillers $U,V$. Write $a,b,c,d$ for the selection bits on $(P,F),(F,U),(U,L),(L,V)$. Target-zero $F$ with entering carry zero forces $a=b$ and outgoing carry $b$. At $P$ the selection bits are zero and $a$, so its outgoing carry is again $b$. At the other end, $U$ gives $c=1-b$, and $V$ gives $d=1$ from the zero exit. The carry out of $L$ is one, so $c+d+r=2$ forces its entering carry $r=b$. All these steps are elementary unary or parity consequences from singleton tables after the pins. They apply in any whole-guard order allowed by the compiler.

Now the sequence of carries from just after $P$ to just before $L$ has endpoints already equal to $b$. At every intervening zero-target occurrence column the entering carry implies the outgoing carry: if it is one, an outgoing zero would require a negative selection degree. The binary implication graph contains this whole directed chain, closed by the endpoint identification. Its SCC step therefore merges **all** these carries to the variable class regardless of length. On each port the sum of its two selection bits becomes $b$. This is precisely where a long implication cycle can achieve more than merging already-visible XOR relations.

In a clause, enumerate the three variable class bits along its selection order as $b_1,b_2,b_3$. The two paths from the fixed ends to the middle port, through one outer port and one degree-one filler on each side, identify each selection bit with a constant or one class literal. The two middle-port edges are $1-b_1$ and $1-b_3$, so the one remaining factor is $b_1+b_2+b_3=2$, i.e. Exact-One on their complements. All other column factors are tautologies after their forced assignments and identifications. This includes repeated occurrences: their slots use the same class and are still counted with multiplicity in that equation. Additional sound constraints may fix or identify some source variables, but do not require new auxiliary classes. Thus this procedure leaves at most the $m$ variable classes and one factor per source clause (or derives a contradiction) on every output of this pinned compiler. It does not bound the width or difficulty of those arbitrary source clauses, or require recovering their names.

**Separation and finite checks.** In the family $(a_i,x,b_i)$ for $1\le i\le h$ with private outer variables, the exact count is $1+2^h$: when $x=1$ all outer variables are false, otherwise exactly one outer variable per pair is chosen. Putting the common variable specifically in the **middle** slot separates the reference preprocessors empirically. Length-seven parity closure alone leaves 150 classes at $h=50$; adding the implications leaves 101, with measured greedy elimination width two and the exact count $1125899906842625$. The same pattern was checked at $h=2,3,10,20$ including independent exact counts by elimination. In a separate check, 200 seeded compiled formulas including repeated slots agreed with source enumeration, and the 8,560 small arbitrary-cycle cases agreed with independent numerical counts; 66 of those cases are refuted by the binary pass but not by parity alone.

<details>
<summary>Executable JavaScript check</summary>

Use the preceding propagation and parity helpers. In the preceding function affine, add a fourth parameter seed=[] and insert this line just before the queue begins (before let visits=0):

~~~js
for(const [a,b,d] of seed)if(merge(a,b,d)<0)return {fail:true};
~~~

Then append:

~~~js
function scc(G,H){
 const seen=new Uint8Array(G.length), finish=[];
 for(let v=0;v<G.length;v++)if(!seen[v]){
  const st=[[v,0]];seen[v]=1;
  while(st.length){
   const f=st.at(-1), [u,j]=f;
   if(j===G[u].size){finish.push(u);st.pop();continue;}
   if(j===0)f[2]=G[u].values();
   const w=f[2].next().value;f[1]++;
   if(!seen[w]){seen[w]=1;st.push([w,0]);}
  }
 }
 const C=Array(G.length).fill(-1);let k=0;
 for(const v of finish.reverse())if(C[v]===-1){
  const Q=[v];C[v]=k;
  for(const u of Q)for(const w of H[u])if(C[w]===-1){C[w]=k;Q.push(w);}
  k++;
 }
 return C;
}
function binary(c,b,L){
 const seed=[];let rounds=0,q;
 for(;;){
  rounds++;q=affine(c,b,L,seed);if(q.fail)return {...q,rounds};
  const ids=new Map(q.variables.map((v,i)=>[v,i])), n=2*ids.size;
  const G=Array.from({length:n},()=>new Set()),H=Array.from({length:n},()=>new Set());
  function edge(u,v){G[u].add(v);H[v].add(u);}
  for(const {W,rows} of q.R){
   const ref=W.map(w=>q.rep[w]);
   const live=rows.filter(row=>{
    const A=new Map();
    return ref.every(([r,d],i)=>{
     const x=row[i]^d;if(r<0)return x===0;
     if(A.has(r))return A.get(r)===x;
     A.set(r,x);return true;
    });
   });
   if(!live.length)return {fail:true,rounds};
   for(let i=0;i<ref.length;i++)for(let j=0;j<i;j++){
    const [u,x]=ref[i], [v,y]=ref[j];if(u<0||v<0||u===v)continue;
    const a=2*ids.get(u),b=2*ids.get(v);let M=0;
    for(const row of live)M|=1<<(2*(row[i]^x)+(row[j]^y));
    for(let d=0;d<2;d++)for(let e=0;e<2;e++)if(!(M&(1<<(2*d+e)))){
     edge(a+d,b+(1^e));edge(b+e,a+(1^d));
    }
   }
  }
  const C=scc(G,H), first=new Map(),add=[];
  for(let i=0;i<n;i++){
   if(C[i]===C[i^1])return {fail:true,rounds};
   if(!first.has(C[i]))first.set(C[i],i);
   else{
    const j=first.get(C[i]);
    add.push([q.variables[i>>1],q.variables[j>>1],(i^j)&1]);
   }
  }
  if(!add.length)return {...q,rounds};
  seed.push(...add);
 }
}

let cases=0,extra=0,first=null;
for(let n=3;n<=6;n++)for(const p of perm(Array.from({length:n-1},(_,i)=>i+1))){
 const c=[0,...p],N=1<<n,w=c.map((v,i)=>(1<<v)+(1<<c[(i+1)%n])),s=new Int32Array(N);
 for(let m=0;m<N;m++){let t=w.reduce((j,v,i)=>j+v*((m>>i)&1),0);if(t<N)s[t]++;}
 for(let t=0;t<N;t++){
  let b=bits(t,n),q=binary(c,b,3),z=countAffine(q),g=affine(c,b,3); cases++;
  if(z.value!==BigInt(s[t]))throw Error("wrong count "+[c,t,z.value,s[t]]);
  if(q.fail&&!g.fail){extra++;if(!first)first=[c,t,s[t]];}
 }
}
console.log({cases,extra,first});
let rng=32660917;function rand(k){rng=(Math.imul(rng,1664525)+1013904223)|0;return(rng>>>0)%k;}
for(let k=0;k<200;k++){
 const h=1+rand(12), m=3+rand(8), F=Array.from({length:h},()=>[rand(m),rand(m),rand(m)]), names=[...new Set(F.flat())];
 const {b,c}=passive(F),q=binary(c,b,7);let expected=0;
 for(let a=0;a<2**m;a++)if(F.every(row=>row.reduce((p,i)=>p+((a>>i)&1),0)===1))expected++;
 expected/=2**(m-names.length);
 if(!q.fail&&(q.variables.length>names.length||factors(q).some(f=>f.V.length>3)))throw Error("unsimplified example "+JSON.stringify(F));
 if(countAffine(q).value!==BigInt(expected))throw Error("compiled count");
}
for(const [h,N,a0,k,want] of [[2,119,6,5,5],[3,165,9,7,9],[10,487,30,21,1025],[20,947,60,41,1048577],[50,2327,150,101,1125899906842625]]){
 const F=Array.from({length:h},(_,i)=>[2*i+1,0,2*i+2]),{b,c}=passive(F);
 const a=affine(c,b,7),q=binary(c,b,7),z=countAffine(q);
 if(c.length!==N||a.variables.length!==a0||q.variables.length!==k||z.width!==2||z.value!==BigInt(want)||q.rounds!==2)
  throw Error("star discrepancy "+h);
}
~~~

</details>


## Four-column windows reverse the alternating-target compiler's auxiliary wiring

**Theorem.** For the alternating path-forest construction from [Note 01](01-alternating-target.md), using the displayed two identity paths, bridge and closure, the *parity* window procedure alone with $L=4$ either refutes the input or eliminates its auxiliary classes. After substitution the surviving factors are at most the source Exact-One clauses on at most the original number of variable classes, possibly simplified by extra sound identifications. It uses only the target and the actual cycle. It does not need the compiler's metadata, a chosen traversal seam, or the binary implication pass. The statement concerns the construction, not arbitrary instances with alternating target bits.

**Local certificates.** Exposing both selection terminals and both boundary carries, apply the exact window rules only to eligible subintervals inside each path. The following finite tests can be replayed independently of the rest of the cycle. Fixed terminals below have value zero.

| Path and local target | Extra bits initially supplied | Cap | Certified result |
|---|---|---:|---|
| Bridge $(0,3,2,5,1,4)$, 21 | Outgoing carry zero | 4 | All bits fixed, both selection terminals and both carries zero |
| Closing path $(0,2,3,1,5,4,6)$, 85 | None | 4 | All bits fixed, both selection terminals and both carries zero |
| Identity $(0,4,3,1,2)$, 10 | Both selection terminals zero | 3 | One free class, both boundary carries equal to that class up to the same offset |
| Identity $(0,1,3,4,5,6,2)$, 85 | Both selection terminals zero | 3 | One free class, both boundary carries equal to that class up to the same offset |

The actual closing path is highest numerically. Its entering carry supplies the next bridge's outgoing zero, so a backward induction fixes all the high paths; nothing requires the bridge to certify itself with *both* boundary carries unknown at length four. All numerical connectors contribute their fixed terminal selection bits to the low components. In particular each identity path has the two required zero terminals, so its physical bits are now constants or literals of one logical carry; contracting it leaves an ordinary shared carry between its neighbours. Each original separator has two zero selection bits from connectors and target zero, hence both its carries are zero. Eligibility of the local test windows is independent of the order or orientations of the low path components: a subinterval inducing one path inside a consecutive gadget still induces that path in the full selection cycle. The true top carry is fixed to zero, which can only strengthen the closing certificate.

**Remaining factors.** In a variable block, its first zero receives carry zero. The two selection bits and its outgoing carry must all agree. Each other zero has one occurrence bit and a known-zero attachment, so $x+c=2d$ again identifies the occurrence and both carries. At the first one, the one available selection bit must be the complement, with outgoing carry zero; the second one is then tautological. In each clause the first zero receives zero and equates the first occurrence, auxiliary edge and outgoing carry. The next column has target one and zero outgoing carry from its separator, so it leaves exactly the single Exact-One factor. The three-column cap of that auxiliary edge works the same way: its leading zero equates the auxiliary edge, one cap edge and the carry, its next column has only one available selection edge and target one and so forces that edge to the complement and the carry out to zero, and its last one is then tautological. Thus every physical wire has one value given the retained variable classes (or an offset literal of one such class). No auxiliary multiplicities remain. These assertions are unchanged by repeated source occurrences. If two classes are merged by additional sound deductions, retain the resulting substituted clause factors, rather than assuming an unchanged source incidence graph.

**Actual compiler replay.** For the 165 formulas from the [Python checker's](../verify.py) corpus, four-column parity preprocessing and factor counting agree with source enumeration, up to 658 columns. The preprocessor alone refutes 90 inputs. On every survivor the number of free classes is at most the number of source variables and every remaining class is represented by an actual occurrence wire. There are at most as many nontrivial factors as clauses, all of arity at most three. On the satisfiable single clause $(0,1,2)$, caps 1, 2, 3 and 4 leave respectively 313, 265, 250 and 3 free classes. This gives strict separation in window size for this preprocessor on the compiled family, not a lower bound against all algorithms using local windows.

<details>
<summary>Reproduce the local certificates and actual compiler replay</summary>

Use the earlier JS helper definitions (before their test loops). In the parity helper change the signature to affine(c,b,L,allow=()=>true,seed=[]), then set its first line to

~~~js
const n=c.length, {R:all}=propagate(c,b,L,allow), K=2*n-1;
const R=all.filter(({a,z})=>allow(a,z));
~~~

Immediately before its queue loop insert the seed line from the preceding section. The local checker pads each end with a dummy outside column; its relations are filtered to the actual block and no dummy domains are used. Append the following to the helper definitions, write them to check.cjs, then use python fixtures.py | node check.cjs from the repository root.

~~~js
function block(order,target,L,kind){
 let k=order.length,c=[0,...order.map(v=>v+1),k+1],b=[0,...bits(target,k),0],N=c.length,K=2*N-1;
 let seeds=kind==="identity"?[[0,K,0],[k,K,0]]:kind==="out"?[[N+k,K,0]]:kind==="in"?[[N,K,0]]:[];
 let q=affine(c,b,L,(a,z)=>1<=a&&z<=k,seeds);
 if(q.fail)throw Error("bad local block");
 let ws=[...Array(k+1).keys(),...Array.from({length:k+1},(_,i)=>N+i)],rep=ws.map(w=>q.rep[w]);
 return {classes:[...new Set(rep.map(p=>p[0]))].filter(v=>v>=0).length,rep};
}

for(const [kind,o,t,L,classes] of [
 ["out",[0,3,2,5,1,4],21,4,0],["close",[0,2,3,1,5,4,6],85,4,0],
 ["identity",[0,4,3,1,2],10,3,1],["identity",[0,1,3,4,5,6,2],85,3,1]
]){
 const r=block(o,t,L,kind);if(r.classes!==classes)throw Error("local gadget");
 const k=o.length, start=r.rep[k+1],end=r.rep.at(-1);
 if(start.join()!==end.join()||classes===0&&start.join()!=="-1,0")
   throw Error("local carry");
 if(classes===0&&(r.rep[0].join()!=="-1,0"||r.rep[k].join()!=="-1,0"))
   throw Error("terminal edge");
 console.log(kind,t,L,r.classes,r.rep.filter(x=>x[0]===-1).length);
}

const [cases,probes]=JSON.parse(require("fs").readFileSync(0,"utf8"));
let refutations=0, maxN=0, maxLeft=0;
for(const [b,c,F,m,want,clauses] of cases){
 const q=affine(c,b,4),z=countAffine(q);
 if(z.value!==BigInt(want))throw Error("wrong compiler count "+JSON.stringify(F));
 if(q.fail)refutations++;
 else{
  const P=factors(q);
  if(q.variables.length>m||P.length>F.length||P.some(f=>f.V.length>3))
   throw Error("retained auxiliary class/factor "+JSON.stringify(F));
  const representatives=new Set(clauses.flat().map(i=>q.rep[i][0]));
  if(q.variables.some(x=>!representatives.has(x)))throw Error("invisible class");
  maxLeft=Math.max(maxLeft,q.variables.length);
 }
 maxN=Math.max(maxN,b.length);
}
console.log({cases:cases.length,refutations,maxN,maxLeft});
for(const [b,c,F,m,want] of probes){
 let a=[];
 for(let L=1;L<=7;L++){
  const q=affine(c,b,L);if(q.fail)throw Error("unexpected fail");
  a.push(q.variables.length);
 }
 console.log(F.length,b.length,m,a);
}
~~~

Save the following generator as fixtures.py for the second half of the check.

~~~python
import json
from itertools import combinations_with_replacement
from random import Random
from verify import core,cycle_layout,count_formula,assert_cycle
def natural_cycle(e,n):
    adj=[[] for _ in range(n)]
    for a,b in e: adj[a].append(b); adj[b].append(a)
    c=[0]
    while len(c)<n:
        p=c[-2] if len(c)>1 else None
        c.append(next(v for v in adj[c[-1]] if v!=p))
    assert len(set(c))==n and c[0] in adj[c[-1]]
    return c
def example(F):
    names=sorted({v for row in F for v in row})
    m=len(names)
    b,e,trans,_=cycle_layout(*core(F))
    assert_cycle(b,e)
    c=natural_cycle(e,len(b))
    src=core(F)[1]
    wi={tuple(sorted((v,c[(i+1)%len(c)]))):i for i,v in enumerate(c)}
    clauses=[[wi[tuple(sorted((trans[u],trans[v])))] for (u,v) in src[2*m+6*i:2*m+6*i+3]] for i in range(len(F))]
    return [b,c,F,m,count_formula(F),clauses]
atoms=list(combinations_with_replacement(range(3),3))
F=[(a,) for a in atoms]+list(combinations_with_replacement(atoms,2))
r=Random(73501)
F.extend(tuple(tuple(r.randrange(6) for _ in range(3)) for _ in range(r.randint(3,5))) for _ in range(100))
U=[[(0,1,2)],[(0,1,2),(0,1,3)],[(i,i+1,i+2) for i in range(6)]]
print(json.dumps([[example(f) for f in F],[example(f) for f in U]],separators=(',',':')))
~~~

</details>


## A second selection fragment reduces the window cap

A numerical interval need not be connected in selection order to provide an exact local relation. Allow at most $f$ selection components per candidate interval of length at most $L$. For a proper nonempty interval of $\ell$ columns, if $e$ selection edges have both endpoints in it, its induced selection graph is a forest of paths with $\ell-e$ components, isolated vertices included. Exactly $\ell+(\ell-e)$ selection wires meet it, since each component has two crossing wires. Use $\ell$ selection wires for the full cycle. Therefore enumerate at most $2^{\ell+f}$ selection assignments and two entering carries, then propagate in numerical order as before. Eligibility still takes $O(NL)$ time; each wire is in $O(L^2)$ windows, regardless of the component cap. The previous parity-queue bound becomes $O(NL^4(2^{L+f}+\log(N+1))\log(N+1))$ with the same proof. The operations are sound, including on overlapping windows, because these additional relations are exact consequences of the original columns; exact counting still uses the substituted original factors.

**The alternating compiler needs only three numerical columns per window with this extension.** The top closing path with target 85, in numerical ranks $(0,2,3,1,5,4,6)$ along selection order, is not reduced by its connected cap-three windows alone when both carry ports are free: eight free classes remain in the isolated calculation. Add just the numerical triple $[0,2]$, with 0-based inclusive endpoints. Its selection restriction consists of the edge $0\!-\!2$ and the isolated vertex 1, so it was excluded by the connected rule. With this one added relation both carries and both selection terminal bits are forced to zero and all internal wires are fixed. The finite certificate below checks this with both boundary carries initially free. In fact the preceding bridge, given outgoing zero, needs only its connected windows of cap two; both identities still need at most connected cap three once their terminal bits are zero.

Insert that certificate in the same backward induction and low-column proof as above. Every alternating compiled instance therefore reduces to its source factors with $L=3,f=2$. This improves the *maximum numerical length*, not the asymptotic complexity of the method or the maximum total guess count: the added triple has five incident selection wires, as a connected length-four interval does. What changes is which constraints can be applied locally. The earlier compiled single-clause example leaves 250 free classes with $L=3,f=1$ but reduces to the three source classes at $L=3,f=2$.

**Independent strict examples.** For cycle $(0,2,3,5,1,4)$ and target 32, connected windows of cap four do not refute. Admitting the single disconnected interval $[1,4]$ refutes. Its two components are $(2,3)$ and $(1,4)$. Independent integer reasoning gives the same answer: the only eligible weights are $5,12,17,18$ (the other two exceed 32); no pair reaches 32, the smallest triple is $5+12+17=34$, and no singleton has that weight. Thus there are no solutions. For cycle $(0,2,1,5,3,4)$ and target 40, the cap-four two-fragment rule preserves the two solutions and leaves one class, versus four for the connected rule. Across the 8,560 small arbitrary-cycle checks, using $L=\min(4,N-1)$ and $f=2$ refutes 210 additional cases and reduces the number of free classes in 280 further cases where both procedures survive. Counting the substituted factors agrees with direct numerical enumeration on all cases.

<details>
<summary>Code changes and finite tests</summary>

Add the parameter r=1 after allow to propagate. Replace its eligibility check by the following (the full cycle has zero under this expression and is included):

~~~js
if(z-a+1-edges>r)continue;
~~~

Use the local-certificate variant of the parity helper from the preceding section, adding r=1 before allow in its signature, and call propagate(c,b,L,allow,r). In block, add r and add=()=>true after kind. Replace its affine call by

~~~js
let q=affine(c,b,L,r,(a,z)=>1<=a&&z<=k&&add(a,z,c),seeds);
~~~

Then run:

~~~js
const closing=[0,2,3,1,5,4,6],bridge=[0,3,2,5,1,4];
function parts(a,z,c){
 let e=0;
 for(let i=0;i<c.length;i++){
  const u=c[i],v=c[(i+1)%c.length];
  if(a<=u&&u<=z&&a<=v&&v<=z)e++;
 }
 return z-a+1-e;
}
const local=[
 [bridge,21,2,"out",1,0],
 [closing,85,3,"close",2,0,(a,z,c)=>parts(a,z,c)<=1||a===1&&z===3],
 [[0,4,3,1,2],10,3,"identity",1,1],
 [[0,1,3,4,5,6,2],85,3,"identity",1,1]
];
for(const [path,t,L,kind,r,num,allow] of local){
 const z=block(path,t,L,kind,r,allow), k=path.length;
 if(z.classes!==num||z.rep[k+1].join()!==z.rep.at(-1).join())
  throw Error("local equality");
 if(num===0&&[z.rep[0],z.rep[k],z.rep[k+1]].some(a=>a.join()!=="-1,0"))
  throw Error("local zero");
}
if(block(closing,85,3,"close",1).classes!==8)
 throw Error("connected closing test");
const c=[0,2,3,5,1,4], b=bits(32,6);
if(affine(c,b,4,1).fail||
 !affine(c,b,4,2,(a,z)=>parts(a,z,c)<=1||a===1&&z===4).fail)
 throw Error("strict two-fragment witness");

let cases=0,newRefute=0,fewer=0,no=null,red=null,ex2=null;
for(let n=3;n<=6;n++)for(const p of perm(Array.from({length:n-1},(_,i)=>i+1))){
 const c=[0,...p],N=1<<n,w=c.map((v,i)=>(1<<v)+(1<<c[(i+1)%n])),s=new Int32Array(N);
 for(let m=0;m<N;m++){let t=w.reduce((j,v,i)=>j+v*((m>>i)&1),0);if(t<N)s[t]++;}
 for(let t=0;t<N;t++){
  let b=bits(t,n),g=affine(c,b,Math.min(4,n-1),1),q=affine(c,b,Math.min(4,n-1),2); cases++;
  if(countAffine(q).value!==BigInt(s[t]))throw Error("wrong count");
  if(q.fail&&!g.fail){newRefute++;
    if(!no)no={c,t,common:g.R.map(x=>[x.a,x.z]),vars:g.variables.length};
    if(!ex2&&n>=5&&g.R.every(x=>x.z-x.a<2))ex2={c,t,common:g.R.map(x=>[x.a,x.z]),vars:g.variables.length};
  }
  if(!q.fail&&!g.fail&&q.variables.length<g.variables.length){fewer++;if(!red&&s[t]>1)red={c,t,nsol:s[t],old:g.variables.length,new:q.variables.length};}
 }
}
console.log({cases,newRefute,fewer,no,red,ex2});
~~~

</details>


## Modulo three sees contradictions only after disentangling the compiled wires

**Raw equations can be completely blind.** In characteristic three a carry edge has coefficient $-2=1$ at its lower column and $+1$ at its upper one. A selection edge also has coefficient $+1$ at both ends. With the two external carries fixed to zero, the raw coefficient matrix is the unsigned incidence matrix of the connected physical multigraph. If that graph contains an odd cycle, the matrix has full row rank: a left-kernel vector must alternate sign across every edge, but the odd cycle forces its value, hence all values, to be zero. Thus the raw modulo-three relaxation is consistent for **every** target on such a graph; the relaxation allows the field value 2 in place of a Boolean value. This is the usual incidence-rank argument (see [Godsil and Royle, Theorem 8.2.1](https://www.cs.cmu.edu/afs/cs/user/glmiller/public/Scientific-Computing/F-09/RelatedWork/GodsilRoyle163-179.pdf#page=6)). Every instance produced by the seven-column pinned compiler has such a triangle already in a pin: two selection edges $1\!-\!2$ and $2\!-\!0$ and the carry edge $0\!-\!1$, in its local ranks. The alternating compiler has a triangle inside the displayed six-column bridge, on local ranks $1,2,5$.

**A family missed by all the preceding local parity and implication passes.** For $m\ge4$ use the pinned layout on the clauses
\[
  x_i+x_{i+1}+x_{i+2}=1,\qquad i\in\mathbb Z/m\mathbb Z ,
\]
with exactly this order of the three slots in each clause. The centre slot is different in every clause and belongs to a different variable's numerical block. Any numerical window of length at most seven includes at most one centre: variable blocks are separated by the intervening pins and reset. This statement remains true if disconnected selection fragments are allowed.

To see why the local relaxation cannot refute, give arbitrary Boolean values to the $m$ source variables and construct all physical wire values by the substitutions in the preceding pinned-layout proof. They satisfy every column except possibly the centre column of each clause, where exactly the displayed clause must hold. In particular any window has support rows coming from every source assignment satisfying at most its one centre clause. Conditioned on the intended wire identifications, each of the $m$ bits takes both values in these supports. The only possible missing pair across distinct source bits is their both being true, when both are in that centre clause: a one-hot relation on three distinct variables projects onto $00,01,10$. Thus local parity cannot identify two distinct source bits or fix one; projected implications between distinct source bits can only go from a true literal to a false literal. They cannot form a strongly connected component merging different bits or a bit and its complement. Formally, until the intended identifications have been made, the same assigned physical rows give a subset of every current window's surviving rows, so any extracted relation must respect these supports as well. Constant wires only give tautologies on those supports; implication arcs involving constants cannot make any unfixed source literal impossible. Together with the earlier proof that cap seven suffices to discard all auxiliary classes, this gives exactly $m$ unfixed classes and $m$ remaining one-hot factors. Yet the instance is unsatisfiable whenever $3$ does not divide $m$.

**A global check without compiler recognition.** After any sound constant/equality/complement substitutions, turn each retained original equation back into a linear integer row in the unfixed representatives, using $1-u$ for a complemented bit. An inconsistency over $\mathbb F_3$ now certifies zero Boolean solutions. No origin labels or explicit recognition of the source clauses are needed. In the family above the reduced nontrivial rows, after possible individual variable complements, are exactly the displayed $m$ rows. Adding them gives $3\sum_i x_i=m$, impossible modulo three unless $3\mid m$. If $3\mid m$, subtracting neighbouring rows gives $x_i=x_{i+3}$ and the family has exactly three solutions. Over any field of characteristic different from three, the reduced linear relaxation for this family alone always admits all variables equal to $1/3$. It is the **order of passes** that matters here: the blind raw linear relaxation does not expose the obstruction, and neither does the local simplification alone. This is an explicit separation for these procedures, not completeness of the combined test.

The reference check runs standard Gaussian elimination on the raw rows and on the rows after local substitutions, then compares with exact Boolean elimination, for $m=4,5,6,7,10,16,30,31,50$. At $m=50$ the 1,307 raw rows have rank 1,307 and are consistent modulo three; after substitution the rank is 49 on 50 remaining classes and the right-hand side is inconsistent. All nine cases have the stated behaviour.

<details>
<summary>Executable JavaScript check</summary>

Use the earlier helper definitions through binary and countAffine, before their previous test loops. Append the following.

~~~js
function rankCheck(c,b,q=null,p=3){
 const n=c.length;
 const inc=Array.from({length:n},()=>[]);
 c.forEach((v,i)=>{inc[v].push(i);inc[c[(i+1)%n]].push(i);});
 const S=q?q.variables:Array.from({length:2*n-1},(_,i)=>i);
 const loc=new Map(S.map((v,i)=>[v,i])),k=S.length;
 const M=Array.from({length:n},(_,i)=>{
  const a=new Int32Array(k+1);a[k]=b[i];
  const row=inc[i].map(w=>[w,1]);
  if(i)row.push([n+i-1,1]);
  if(i<n-1)row.push([n+i,-2]);
  for(const [w,z] of row){
   const [r,d]=q?q.rep[w]:[w,0];
   if(r>=0)a[loc.get(r)]+=z*(1-2*d);
   a[k]-=z*d;
  }
  return a.map(x=>(x%p+p)%p);
 });
 let rank=0;
 for(let j=0;j<k;j++){
  const i=M.findIndex((a,i)=>i>=rank&&a[j]);
  if(i<0)continue;
  [M[rank],M[i]]=[M[i],M[rank]];const a=M[rank],u=a[j];
  let inv=1;while((inv*u)%p!==1)inv++;
  for(let t=j;t<=k;t++)a[t]=(a[t]*inv)%p;
  for(let r=rank+1;r<n;r++){
   const h=M[r][j];if(!h)continue;
   for(let t=j;t<=k;t++)M[r][t]=(M[r][t]-h*a[t]+p*p)%p;
  }
  rank++;
 }
 return {rank,consistent:M.slice(rank).every(a=>a[k]===0)};
}

for(const m of [4,5,6,7,10,16,30,31,50]){
 const F=Array.from({length:m},(_,i)=>[i,(i+1)%m,(i+2)%m]),{c,b}=passive(F);
 const a=binary(c,b,7);if(a.fail||a.variables.length!==m||factors(a).length!==m)throw Error("unexpected local deduction");
 const raw=rankCheck(c,b), after=rankCheck(c,b,a), after5=rankCheck(c,b,a,5);
 if(!raw.consistent||raw.rank!==c.length||after.consistent!==(m%3===0)||!after5.consistent)throw Error("bad modular result");
 const exact=countAffine(a).value;
 if(exact!==(m%3===0?3n:0n))throw Error("wrong Boolean count");
 console.log(m,c.length,raw.rank,after.rank,after.consistent);
}
~~~

</details>


## An odd-component certificate missed by every modular linear test

**A family.** Take three copies of $K_4$ with one edge subdivided in each copy. Join each new subdivision vertex to a single central vertex by a bridge. The resulting connected graph is cubic on 16 vertices. Introduce a Boolean variable per edge and one Exact-One clause per vertex. A satisfying assignment is precisely a perfect matching. Deleting the central vertex gives three odd components, each with a single bridge to the centre. Each must use that bridge in a perfect matching, which is impossible at a single centre.

The linear equations nevertheless have an **integer** solution. Put signed weights $(1,1,-1)$ on the bridges. In a lobe whose bridge has weight 1, set its two subdivision edges to zero and choose two disjoint remaining edges of the original $K_4$ away from the deleted edge (one from each of its old endpoints to a different remaining vertex); all other weights are zero. In the lobe whose bridge has weight $-1$, set both subdivision edges to 1, put weight 1 on the edge between the two remaining vertices, and zero on the others. Each incident sum is 1. Thus reduction modulo any modulus, not just any prime, is consistent. The box relaxation over the rationals is also feasible, by putting $1/3$ on every edge.

For arbitrarily large versions, replace any edge internal to a lobe by a copy of $K_4$ minus the edge $a b$, attaching the former endpoints to $a$ and $b$. This keeps the graph cubic and adds four vertices to that odd lobe. Any signed weight $t$ on the old edge extends: attach with weight $t$ at both ends, assign $1-t$ to the disjoint edges $a c,b d$, assign $t$ to $c d$, and leave the other two zero. The same three odd components persist after removing the centre.

**Why local simplification alone still survives.** Choose the middle slot of each vertex clause to be a different edge. Such a choice exists for a connected cubic graph, for example use a spanning tree plus one extra edge, direct the resulting unique cycle consistently and choose one outgoing cycle edge per cycle vertex, and choose the parent edge for each vertex outside the cycle. Distinct slots therefore mark different variable blocks in the pinned compiler. As in the preceding cyclic-clause proof, a numerical window of length at most seven sees at most one clause centre; its projected support on arbitrary source assignments comes from a single one-hot expression at worst. Unary, parity and binary-SCC propagation cannot fix a source variable or identify two distinct ones. The full cap-seven pinned-layout theorem then says there is exactly one free class per edge and just the vertex constraints. Substituting these identities in the original integer rows allows either all the signed weights above or the fractional values $1/3$ to be lifted; each physical auxiliary wire is an affine literal or constant. In particular every modular linear test on these substituted equations is blind, even though the simplified graph makes the obstruction elementary.

**Recognition on the remaining factors.** This is an application of the existing [two-occurrence matching reduction](01-alternating-target.md#compressing-the-two-occurrence-part-of-the-decision-core), not a new general matching algorithm. In each remaining truth table of arity $k\le4$, check whether its allowed tuples are exactly the $k$ one-bit flips of some baseline vector (the signs of the literals). If every remaining class appears in exactly two distinct factors of this form, form a graph with one vertex per factor. Same signs make an edge between the two factors, opposite signs make a private vertex adjacent to both instead. The vertex demands are all one. The standard perfect matching algorithm ([Edmonds](https://doi.org/10.4153/CJM-1965-045-4)) decides this recognized structural case in polynomial time; matching feasibility by itself does not count perfect matchings. A more direct rejection certificate here is the central vertex and its three odd components. In the reference check this certificate is found on the recovered factor graph, without reading the compiler syntax or using the source graph to identify the centre.

The four checks with source sizes 16, 20, 28 and 40 vertices produce respectively 583, 727, 1,015 and 1,447 columns. The checker verifies a literal-by-literal lift of the signed integer solution through **every physical column equation**, extracts the odd-component certificate and confirms zero exact Boolean solutions by elimination.

<details>
<summary>Executable JavaScript check</summary>

Use the previous propagation, compiler, binary and counting helper definitions, before their previous test loops, then append:

~~~js
function lobes(expand){
 const E=[];let n=1;
 for(let j=0;j<3;j++){
  const [a,b,c,d,e]=[0,1,2,3,4].map(i=>n+i);n+=5;
  const t=j===2?-1:1;
  E.push([0,e,t],[a,e,t<0?1:0],[b,e,t<0?1:0],
    [a,c,t>0?1:0],[b,d,t>0?1:0],[a,d,0],[b,c,0],[c,d,t<0?1:0]);
 }
 for(let i=0;i<expand;i++){
  const ix=E.findIndex(([u,v])=>u&&v);
  const [u,v,t]=E[ix],[a,b,c,d]=[0,1,2,3].map(i=>n+i);n+=4;
  E.splice(ix,1,[u,a,t],[b,v,t],[a,c,1-t],[b,d,1-t],[a,d,0],[b,c,0],[c,d,t]);
 }
 return {n,E};
}
function exclusiveCentres(n,E){
 const F=Array.from({length:n},()=>[]);
 E.forEach(([u,v],i)=>{F[u].push(i);F[v].push(i);});
 // Bipartite augmenting paths find separate edge labels for the middle slots.
 const owner=new Map(),middle=[];
 function take(u,seen){
  for(const e of F[u])if(!seen.has(e)){
   seen.add(e);const v=owner.get(e);
   if(v===undefined||take(v,seen)){middle[u]=e;owner.set(e,u);return true;}
  }
  return false;
 }
 for(let i=0;i<n;i++)if(!take(i,new Set()))throw Error("no exclusive centre");
 return F.map((r,i)=>{
  if(r.length!==3)throw Error("not cubic");
  const [a,b]=r.filter(x=>x!==middle[i]);
  return [a,middle[i],b];
 });
}
function recoverMatch(Q){
 const F=factors(Q),use=new Map(),E=[];let n=F.length;
 for(let j=0;j<F.length;j++){
  const {V,A}=F[j],k=V.length;
  const m=Array.from({length:2**k},(_,i)=>i).find(i=>A.size===k&&V.every((_,s)=>A.has(i^(1<<s))));
  if(m===undefined)return null;
  V.forEach((v,s)=>{if(!use.has(v))use.set(v,[]);use.get(v).push([j,(m>>s)&1]);});
 }
 if(Q.variables.some(v=>!use.has(v)))return null;
 for(const z of use.values()){
  if(z.length!==2)return null;
  const [[u,a],[v,b]]=z;
  if(a===b)E.push([u,v]);else{E.push([u,n],[v,n]);n++;}
 }
 return {n,E};
}
function oddAfter(n,E,x){
 const L=Array.from({length:n},()=>[]);
 for(const [u,v] of E)if(u!==x&&v!==x){L[u].push(v);L[v].push(u);}
 const S=new Set([x]);let sizes=[];
 for(let i=0;i<n;i++)if(!S.has(i)){
  const Q=[i];S.add(i);
  for(const v of Q)for(const w of L[v])if(!S.has(w)){S.add(w);Q.push(w);}
  if(Q.length%2)sizes.push(Q.length);
 }
 return sizes.sort((a,b)=>a-b);
}
function liftSigned(F,E,c,b,Q){
 const count=new Map();F.flat().forEach(v=>count.set(v,(count.get(v)||0)+1));
 let a=0,M=new Map(),n=c.length;
 for(const [v,k] of count){
  const [r,d]=Q.rep[n+a+1], y=(1-2*d)*(1-E[v][2]-d);a+=k+18;
  if(r<0||M.has(r)&&M.get(r)!==y)throw Error("bad representative");M.set(r,y);
 }
 const w=Q.rep.map(([r,d])=>r<0?d:d+(1-2*d)*M.get(r));
 const s=Array(n).fill(0);
 c.forEach((v,i)=>{s[v]+=w[i];s[c[(i+1)%n]]+=w[i];});
 if(!s.every((v,i)=>v+(i?w[n+i-1]:0)-2*(i<n-1?w[n+i]:0)===b[i]))
  throw Error("not a signed solution");
}
for(const k of [0,1,3,6]){
 const {n,E}=lobes(k),F=exclusiveCentres(n,E);
 if(!F.every(row=>row.reduce((p,i)=>p+E[i][2],0)===1))throw Error("signed source witness");
 const {b,c}=passive(F),Q=binary(c,b,7),G=recoverMatch(Q);
 if(Q.fail||Q.variables.length!==E.length||!G||G.n!==n)throw Error("local/graph mismatch");
 liftSigned(F,E,c,b,Q);
 const T=Array.from({length:n},(_,i)=>oddAfter(n,G.E,i)).find(r=>r.length===3);
 if(!T||T.join()!==[5,5,5+4*k].join())throw Error("missing odd barrier");
 if(countAffine(Q).value!==0n)throw Error("not refuted by exact count");
 console.log(n,E.length,c.length,T);
}
~~~

</details>

## Reusing an odd-component certificate after changing boundary literals

The reduced matching block in [note 01](01-alternating-target.md#compressing-the-two-occurrence-part-of-the-decision-core) is a fixed graph \(G\). A consistent boundary assignment specifies the retained vertex set \(H\), including all mandatory vertices. Picking the wrong boundary setting may leave no perfect matching. A single failure can rule out more settings than the failing assignment or a scalar deficiency bound.

Fix a reference set \(H_0\) and a separator \(X\subseteq H_0\). Retain the component partition \(C_1,\ldots,C_t\) of \(G[H_0\setminus X]\). A Tutte witness for a failed query is a natural source of \(X\), but neither optimality nor even failure is required for soundness. For any new retained set \(H\), put
\[
  Z = H\cap(X\cup (V(G)\setminus H_0)),\qquad C_i'=C_i\cap H.
\]
Use a bipartite graph with one left vertex for each odd \(|C_i'|\), one right vertex per vertex in \(Z\), and an edge when some surviving vertex of \(C_i'\) is adjacent to the right vertex in \(G\). **Reject unless this bipartite graph has a matching covering its left side.** In any perfect matching of \(G[H]\), an odd shore has at least one edge leaving it; distinct original shores have no edges to each other, so these edges meet distinct vertices of \(Z\). This argument still holds if deleting a boundary mark splits a shore. We keep its parity as a whole; recomputing its smaller components can strengthen the test but is not required. The cardinality inequality \(\#\{i:|C_i'|\text{ odd}\}\le |Z|\) is the weakest version of the test. For a fixed collection of odd shores, Hall's inequalities use only their actual available neighbors.

The proof is a specialization of the usual odd-set necessity behind [Tutte's theorem](https://doi.org/10.1112/JLMS/S1-22.2.107), not a new general matching theorem. The point here is to reuse one witness on nearby boundary queries, including when both deletions and restorations occur. In a partially specified boundary query, keep only shores certainly odd, allow all right vertices possibly present, and include every edge that could survive. A failed covering test on that larger neighborhood still rejects all extensions. Signed and coupled boundary literals are safe: every possible complete assignment induces an ordinary set \(H\); independently allowing inconsistent possibilities in the filter weakens it but does not cause a false rejection. The necessary test must not replace exact matching when it passes.

**Separation from scalar slack.** Let \(H_0\) be \(r\) disjoint triangles. Give each triangle two distinct optional leaf vertices, both adjacent to the same vertex of that triangle. Use \(X=\varnothing\). A query chooses which leaves to restore while keeping every triangle vertex. The cardinality/total-parity test merely requires at least \(r\) leaves and their number congruent to \(r\bmod 2\). The neighbor test insists on at least one leaf at each triangle; it detects a gap even if another triangle has two leaves. It yields the \(r\) separate boundary disjunctions without enumerating the \(2^{2r}\) assignments. There are \(3^r\) choices satisfying those disjunctions, before filtering by global parity, whereas precisely \(2^r\) yield a perfect matching: a triangle with both its leaves restored cannot cover both leaves. This is a matching-block example, not a claim that every such graph is the residual of each physical compiler.

**Checks.** An independent exact perfect-matching recursion checked 29,152 retained sets across 120 seeded graphs (9,218 feasible, 24,336 changing both ways relative to the reference). No feasible query was cut. The neighbor test rejected 1,969 that passed the cardinality test alone, and let 17,347 infeasible queries through, so this is deliberately not an exact solver. For five triangles, scalar slack with global parity leaves 382 queries; neighbor coverage with the same parity leaves 122; exact matching leaves 32. The reference code uses small graphs and bit masks only to validate the lemma, not for the general algorithm.

<details><summary>Reproducible small-graph checks (JavaScript)</summary>

~~~js
const pc=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
function exact(n,E){
 const A=Array(n).fill(0);for(const [a,b] of E){A[a]|=1<<b;A[b]|=1<<a;}
 const memo=new Map([[0,true]]);
 return function pm(S){if(memo.has(S))return memo.get(S);
  let u=S&-S,i=31-Math.clz32(u),yes=false;
  for(let M=A[i]&S;M&&!yes;M&=M-1)yes=pm(S^u^(M&-M));
  memo.set(S,yes);return yes;};
}
function cert(n,E,H,X){
 const A=Array(n).fill(0);for(const [a,b] of E){A[a]|=1<<b;A[b]|=1<<a;}
 const C=[];let rem=H&~X;
 while(rem){let m=0,Q=(rem&-rem);while(Q){let u=Q&-Q;Q^=u;
   if(m&u)continue;m|=u;Q|=A[31-Math.clz32(u)]&rem&~m;}
  C.push(m);rem&=~m;
 }
 return function score(S){
  const O=C.map(m=>m&S).filter(m=>pc(m)%2),Z=S&(~H|X);
  const N=O.map(m=>{let w=0;for(;m;m&=m-1)w|=A[31-Math.clz32(m&-m)];return w&Z;});
  let mate=Array(n).fill(-1),seen;
  function aug(j){for(let z=N[j]&~seen;z;z=N[j]&~seen){let u=z&-z, i=31-Math.clz32(u);seen|=u;
    if(mate[i]<0||aug(mate[i])){mate[i]=j;return true;}}
   return false;
  }
  for(let j=0;j<N.length;j++){seen=0;if(!aug(j))return [O.length<=pc(Z),false];}
  return [true,true];
 };
}
let x=2357;
const rnd=n=>{x=(Math.imul(x,1664525)+1013904223)|0;return (x>>>8)%n;};
let cases=0,feasible=0,strict=0,miss=0,changed=0;
for(let g=0;g<120;g++){
 let n=4+rnd(7),h=(1<<n)-1,E=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(rnd(4)<2)E.push([a,b]);
 const pm=exact(n,E);const H=rnd(h+1),X=rnd(h+1)&H, f=cert(n,E,H,X);
 for(let S=0;S<=h;S++){
  let [c,k]=f(S),t=pm(S);
  if(t&&!k||k&&!c)throw Error('not necessary');
  cases++;feasible+=t;strict+=c&&!k;miss+=k&&!t;
  changed+=!!(H&~S)&&!!(S&~H);
 }
}
console.log({cases,feasible,strict,miss,changed});
for(let r=1;r<=5;r++){
 let E=[],H=0,marks=[];
 for(let i=0;i<r;i++){let p=5*i;H|=7<<p;marks.push(p+3,p+4);
    E.push([p,p+1],[p+1,p+2],[p+2,p],[p,p+3],[p,p+4]);}
 let f=cert(5*r,E,H,0),pm=exact(5*r,E),count=[0,0,0,0,0];
 for(let j=0;j<2**(2*r);j++){let S=H;marks.forEach((v,i)=>{if(j&(1<<i))S|=1<<v;});let [c,k]=f(S);
  count[0]+=pc(j)>=r&&pc(j)%2===r%2;
  count[1]+=c;count[2]+=k;count[3]+=pm(S);
  count[4]+=k&&pc(j)%2===r%2;
 }
 if(count[2]!==3**r||count[3]!==2**r)throw Error('family count');
 console.log(r,count);
}
~~~

</details>

### Two-sided crossing obligations as a bounded circulation

Keep the previous notation. The odd-shore filter can overlook a conflict at the other end of the crossing edges: two restored vertices may both need the very same surviving vertex of a shore. We can retain **individual ports on both sides** while also imposing the shore-level lower bounds.

Let \(U_i=C_i\cap H\), let \(Z\) be as above, and let \(Z_0\) be the vertices of \(Z\) having no neighbor in \(G[Z]\). Make a network with nodes \(s,t\), one node per shore, all surviving shore vertices as left ports, and the vertices of \(Z\) as right ports:
- \(s\to i\) has lower bound \(\ell_i\) and upper bound \(|U_i|\). Take either \(\ell_i=|U_i|\bmod2\) or the stronger \(\ell_i=|U_i|-2\nu(G[U_i])\).
- \(i\to u\) for \(u\in U_i\), and \(u\to z\) for each surviving crossing edge, have capacity one and lower bound zero. Parallel crossing edges can be simplified for this test.
- \(z\to t\) has capacity one, with lower bound one for \(z\in Z_0\) and zero otherwise. Close the circulation with \(t\to s\) of capacity \(|H|\).

A perfect matching supplies a feasible integral circulation by sending one unit along the path for each crossing edge. Within shore \(i\), at most \(\nu(G[U_i])\) internal edges can be used, explaining the lower bound. Every \(z\in Z_0\) must use a crossing edge. Conversely, the circulation merely chooses disjoint crossing edges satisfying these displayed bounds; it does not ensure the remaining vertices can be matched internally. In particular \(\ell_i\) does not impose congruence on the *number* of crossing edges once that lower bound has been met. One max-flow calculation with lower bounds decides feasibility (the usual [Hoffman circulation](https://doi.org/10.1090/psapm/010/0114759) framework). The stronger lower bounds can be cached on unchanged \(U_i\); using parity instead does not require any matching computation inside a shore. This is a safe propagation filter, not an asymptotic speedup over exact matching for a single query.

**Strict gains and limitation.** Any integral feasible circulation supplies a distinct neighbor in \(Z\) to each odd shore, so it implies the previous test. For the triangle-and-two-leaves family, all restored leaves are in \(Z_0\), the two candidate leaves of each triangle share one port, and each triangle needs at least one leaf. The circulation therefore requires exactly one restored leaf per triangle, attaining the true answer on all \(2^{2r}\) assignments. On the other hand, use two disjoint two-vertex shores and restore one leaf at each. There are six retained vertices, so total parity passes, and both compulsory crossing edges can be routed. The exact graph is two disjoint three-vertex paths and has no perfect matching. The circulation does not detect this residual shore parity obstruction.

**Checks.** On the same 29,152 retained sets from the preceding section, exact feasibility holds in 9,218 cases. The previous neighbor filter leaves 26,565 candidates, the parity-lower-bound circulation leaves 18,995, and the deficiency-lower-bound version leaves 18,755. Neither circulation removed a feasible query. Independently counted all boundary sets for one to five triangles, obtaining exactly \(2^r\) survivors in both the circulation and exact test. These are soundness checks and filter comparisons, not timings or an end-to-end solver evaluation.

<details><summary>Reproducible small-graph checks (JavaScript)</summary>

Run these definitions and checks with the definitions of pc, exact, and cert from the preceding section.

~~~js
function blockflow(n,E,H0,X){
 const A=Array(n).fill(0);for(const [a,b] of E){A[a]|=1<<b;A[b]|=1<<a;}
 let C=[], left=H0&~X;
 while(left){let block=left&-left,prev;
  do{prev=block;for(let m=prev;m;m&=m-1)block|=A[31-Math.clz32(m&-m)]&left;}
  while(prev!==block);C.push(block);left&=~block;
 }
 const M=new Map([[0,0]]);
 function nu(S){if(M.has(S))return M.get(S);
  let u=S&-S,i=31-Math.clz32(u),R=S^u,v=nu(R);
  for(let m=A[i]&R;m;m&=m-1)v=Math.max(v,1+nu(R^(m&-m)));
  M.set(S,v);return v;
 }
 return function(S,deficiency){
  const k=C.length,s=n+k,t=s+1,p=s+2,q=s+3,d=q+1;
  let R=Array.from({length:d},()=>Array(d).fill(0)),B=Array(d).fill(0);
  function add(i,j,l,u){R[i][j]+=u-l;B[i]-=l;B[j]+=l;}
  const Z=S&(~H0|X);
  for(let j=0;j<k;j++){
   let U=C[j]&S,b=pc(U);add(s,n+j,deficiency?b-2*nu(U):b%2,b);
   for(let m=U;m;m&=m-1){let i=31-Math.clz32(m&-m);add(n+j,i,0,1);
    for(let w=A[i]&Z;w;w&=w-1)add(i,31-Math.clz32(w&-w),0,1);}
  }
  for(let z=Z;z;z&=z-1){let i=31-Math.clz32(z&-z);add(i,t,+(0===(A[i]&Z)),1);}
  add(t,s,0,n);let want=0;
  for(let i=0;i<d;i++)if(B[i]>0){add(p,i,0,B[i]);want+=B[i];}
   else if(B[i]<0)add(i,q,0,-B[i]);
  while(want){
   let P=Array(d).fill(-1),Q=[p];P[p]=p;
   for(let j=0;j<Q.length&&P[q]<0;j++)for(let v=0;v<d;v++)
    if(P[v]<0&&R[Q[j]][v]>0){P[v]=Q[j];Q.push(v);}
   if(P[q]<0)return false;
   let a=want;for(let v=q;v!==p;v=P[v])a=Math.min(a,R[P[v]][v]);
   for(let v=q;v!==p;v=P[v]){R[P[v]][v]-=a;R[v][P[v]]+=a;}
   want-=a;
  }
  return true;
 };
}
let x=2357;
const rnd=n=>{x=(Math.imul(x,1664525)+1013904223)|0;return (x>>>8)%n;};
let cases=0,yes=0,old=0,par=0,def=0;
for(let g=0;g<120;g++){
 let n=4+rnd(7),m=(1<<n)-1,E=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(rnd(4)<2)E.push([a,b]);
 const pm=exact(n,E),H=rnd(m+1),X=rnd(m+1)&H, f=cert(n,E,H,X),b=blockflow(n,E,H,X);
 for(let S=0;S<=m;S++){
   let a=f(S)[1],p=b(S,false),d=b(S,true),y=pm(S);
   if(y&&!d||d&&!p||p&&!a)throw Error('wrong implication');
   cases++;yes+=y;old+=a;par+=p;def+=d;
 }
}
console.log({cases,yes,old,par,def});
for(let r=1;r<=5;r++){
 let E=[],H=0,marks=[];
 for(let i=0;i<r;i++){let p=5*i;H|=7<<p;marks.push(p+3,p+4);
    E.push([p,p+1],[p+1,p+2],[p+2,p],[p,p+3],[p,p+4]);}
 let b=blockflow(5*r,E,H,0),pm=exact(5*r,E),count=0;
 for(let j=0;j<2**(2*r);j++){let S=H;marks.forEach((v,i)=>{if(j&(1<<i))S|=1<<v;});let a=b(S,false);
  if(a!==pm(S))throw Error('family discrepancy');count+=a;}
 console.log(r,count);
}
const e=[[0,1],[0,2],[3,4],[3,5]],h=27;
if(!blockflow(6,e,h,0)(63,true)||exact(6,e)(63))throw Error('missing limitation');
~~~

</details>

### From actual pinned columns to boundary-flow tests

The preceding synthetic graph experiment did not establish that the mixed boundary regimes occur in a physical instance. Here is an end-to-end check using the same pinned compiler and its length-seven binary/parity closure. It uses no source clause metadata in recovering the graph.

Start with a simple subcubic graph, one source variable per edge and one positive ternary Exact-One row per vertex. Fill vacant slots with private singleton boundary variables. Compile using the existing passive construction, with separate middle occurrence names, then recover the residual truth tables from the physical binary target and selection order alone. In a recovered ternary table recognize the baseline bit pattern such that the allowed entries are exactly its three one-bit flips. A representative occurring once supplies a signed boundary slot. A representative occurring twice, with matching baseline bits, gives an ordinary graph edge. Abort this benchmark's recognizer on any other case rather than silently dropping it. For each boundary query set all but one singleton at each chosen marked vertex false; either all its slots are false (the vertex stays), or its one chosen slot is true (the vertex is deleted). This restricted family still permits independent deletion of every designated mark.

**An attainable family.** Use \(r\) copies of the path on three vertices, attaching two optional leaves to the same endpoint of each path. The endpoint now has degree three, so the construction fits the ternary compiler; the previous triangle version would require a vertex of degree four. A separate middle name per row exists: for a tree component root it at a vertex with a vacant slot, choose that root's private slot as its middle, and give every other vertex the unique edge toward its parent. In the recovered graph find the optional pairs as the degree-one vertices sharing a neighbor with another degree-one vertex. Fix the unused singleton slots to false. The graph reference for the filter deletes all optional leaves, leaving \(r\) odd paths. The two-sided flow forces just one retained leaf at each path because a restored leaf cannot be covered anywhere else, and both leaves share one port. That is also sufficient: pair the selected leaf to that port and the other two path vertices to each other. Thus \(2^r\) of the \(2^{2r}\) tested boundary assignments survive. No internal edge bits or source occurrence labels are passed to either filter.

For one to five copies, the compiled instances have 257, 507, 757, 1007, and 1257 columns. With total parity applied to every filter, five copies leave 382 of 1024 boundary settings after the scalar test, 122 after neighbor coverage, and 32 after the circulation, all exactly feasible. An independent enumerator of the recovered physical factors, conditioning the singleton bits rather than deleting graph vertices, agreed with exact graph matching on every query. We also tested six connected paths, trees, and graphs with a cycle, up to 487 columns and 112 boundary settings in total. The flow left 36 settings, versus 56 for neighbor coverage; 30 were exactly feasible. In particular two connected graphs still have false positives; the gap is not limited to disconnected toy graphs. No false rejection and no end-to-end speed claim: for instance a forest already admits a direct linear-time matching decision. The evidence supports using these constraints for pruning interacting boundary settings, not replacing matching by flow on individual easy graphs.

<details><summary>Reproducible compiler-to-boundary comparison (JavaScript)</summary>

Use the prior definitions of passive, bits, propagate, affine (with its optional seeds), binary, factors, pc, exact, cert, and blockflow. Each output row gives vertices, physical columns, number of independent leaf choices, queries, survivors after the scalar/neighbor/flow tests with total parity, and exact survivors.

~~~js
function factorGraph(q){
 const F=factors(q),inc=new Map(), E=[], slots=F.map(()=>[]);
 for(let i=0;i<F.length;i++){
  const {V,A}=F[i],k=V.length;
  const zero=[...Array(2**k).keys()].find(m=>A.size===k&&V.every((v,p)=>A.has(m^(1<<p))));
  if(k!==3||zero===undefined)throw Error('not ternary exact one');
  V.forEach((v,j)=>{if(!inc.has(v))inc.set(v,[]);inc.get(v).push([i,(zero>>j)&1]);});
 }
 for(const [v,a] of inc){
  if(a.length===1){slots[a[0][0]].push([v,a[0][1]]);continue;}
  if(a.length!==2||a[0][1]!==a[1][1])throw Error('not the positive subcase');
  E.push([a[0][0],a[1][0]]);
 }
 if(inc.size!==q.variables.length)throw Error('lost variable');
 return {F,E,slots};
}
function experiment(n,E0,mode){
 const F0=Array.from({length:n},()=>[]);
 E0.forEach(([a,b],i)=>{F0[a].push(i);F0[b].push(i);});
 let next=E0.length;
 for(let a of F0)while(a.length<3)a.push(next++);
 const seen=new Map(), mid=[];
 function take(i,S){for(let v of F0[i])if(!S.has(v)){S.add(v);let k=seen.get(v);
  if(k===undefined||take(k,S)){seen.set(v,i);mid[i]=v;return true;}}
  return false;
 }
 for(let i=0;i<n;i++)if(!take(i,new Set()))throw Error('cannot find centres');
 const F=F0.map((a,i)=>{let [x,y]=a.filter(v=>v!==mid[i]);return [x,mid[i],y];});
 const {b,c}=passive(F),q=binary(c,b,7),{F:R,E,slots}=factorGraph(q);
 if(q.fail||q.variables.length!==next||R.length!==n||E.length!==E0.length)throw Error('compiler recovery');
 const adj=Array.from({length:n},()=>[]);
 for(let [a,b] of E){adj[a].push(b);adj[b].push(a);}
 const leaves=adj.flatMap((a,i)=>a.length===1&&(mode==='all'||adj[a[0]].filter(v=>adj[v].length===1).length>=2)?[i]:[]);
 const full=(1<<n)-1,H=leaves.reduce((p,i)=>p^(1<<i),full);
 const t=cert(n,E,H,0),bnd=blockflow(n,E,H,0),pm=exact(n,E);
 let total=0,slack=0,neigh=0,flow=0,ans=0;
 const known=new Map(slots.flatMap(a=>a.map(([v,d])=>[v,d])));
 const live=q.variables.filter(v=>!known.has(v));
 const P=[],Q=new Set([...Array(n).keys()]);
 while(Q.size){let u=Q.values().next().value,C=[u];Q.delete(u);
  for(let i of C)for(let j of adj[i])if(Q.delete(j))C.push(j);
  P.push(C);
 }
 const per=P.map(C=>[C,live.filter(v=>C.some(i=>R[i].V.includes(v)))]);
 for(let mask=0;mask<2**leaves.length;mask++){
  let S=full, W=new Map(known);
  leaves.forEach((i,j)=>{if(mask&(1<<j)){S^=1<<i;let [v,d]=slots[i][0];W.set(v,d^1);}});
  let y=per.every(([C,U])=>Array.from({length:2**U.length},(_,a)=>a).some(a=>{
   U.forEach((v,j)=>W.set(v,(a>>j)&1));
   return C.every(i=>R[i].A.has(R[i].V.reduce((p,v,j)=>p|(W.get(v)<<j),0)));
  }));
  let [g,h]=t(S),j=bnd(S,true),y2=pm(S);
  if(y!==y2||y&&!j||j&&!h)throw Error('lost physical query');
  total++;slack+=g&&pc(S)%2===0;neigh+=h&&pc(S)%2===0;flow+=j&&pc(S)%2===0;ans+=y;
 }
 return [n,c.length,leaves.length,total,slack,neigh,flow,ans];
}
for(let r=1;r<=5;r++){
 let E=[];for(let i=0;i<r;i++){let p=5*i;E.push([p,p+1],[p+1,p+2],[p,p+3],[p,p+4]);}
 let a=experiment(5*r,E,'twins');if(a[6]!==2**r||a[7]!==2**r)throw Error('path count');console.log(a);
}
const mixed=[
 [[0,1],[1,2],[2,3],[3,4],[4,5]],
 [[0,1],[1,2],[2,3],[3,4],[0,4],[0,5],[2,6]],
 [[0,1],[0,2],[1,3],[1,4],[2,5],[2,6],[3,7],[6,8]],
 [[0,1],[1,2],[0,2],[0,3],[1,4],[2,5]],
 [[0,1],[1,2],[2,3],[3,0],[0,4],[1,5],[2,6],[3,7]],
 [[0,1],[0,2],[0,3],[1,4],[1,5],[2,6],[2,7],[3,8],[3,9]]
];
for(const E of mixed)console.log(experiment(1+Math.max(...E.flat()),E,'all'));
~~~

</details>

### Shared boundary parity can refute a network of individually feasible cyclic blocks

Treat a representative with occurrences in at least three rows as a boundary bit; fold the twice-occurring representatives into the matching graph. If the two occurrences have opposite baseline signs, the edge becomes a two-edge path through a mandatory subdivision vertex, as in note 01. Compute connected components of this graph before any boundary deletion. For a component \(C\), let \(d_v\) indicate deletion of a marked vertex. If two chosen boundary literals demand the same vertex, reject; otherwise \(d_v\) is the sum of its chosen literals. Consequently every feasible joint setting must satisfy the following \(\mathbb F_2\) equation for each component:
\[
    \bigoplus_{\text{boundary occurrences }(j,\sigma)\text{ in }C}
       (x_j\oplus \sigma)
    = |V(C)|\pmod 2 .
\]
This counts subdivision vertices and each occurrence separately; a repeated boundary bit cancels algebraically only if it occurs an even number of times in that component. Use one elimination across all the components, not independent per-block assignments. Then test the resulting forced literals against local vertex capacity, parity, or exact matching when fully specified. This uses the inexpensive vertex-deletion constraints of the matching representation; it is not a new parity theorem or an exact test for arbitrary couplings.

**A family separating isolated feasibility, parity alone, and their combination.** Let \(r\ge3\) and cycle the names \(x_0,\dots,x_{r-1}\). For each pair \((x_i,x_{i+1})\), use two copies of \(K_4-e\), with the two degree-two endpoints of \(e\) marked by the pair. The boundary condition of each block is exactly equality: a single deletion gives odd order, while zero or two deletions each allow a perfect matching. Duplicating the blocks makes every \(x_i\) occur at least four times, so none is accidentally turned into an internal edge. Add one \(K_{2,3}\) block with the three size-three-side vertices marked by \(x_0,x_1,x_2\). It accepts exactly one deletion since the two unmarked vertices require two surviving marks. Both kinds of block separately support both values of every incident bit. Thus a test of isolated feasibility, even a fixed point of singleton-domain propagation with the complete block relations, prunes nothing.

The equality-block equations give \(x_i=x_{i+1}\) and the additional block gives \(x_0\oplus x_1\oplus x_2=1\). Together they force all bits true. **Parity itself is consistent.** The forced deletions then violate the additional block's capacity: it has two mandatory vertices and zero surviving neighbors. This yields a certificate without enumerating the \(2^r\) joint boundary settings, including for large cyclic networks. The control obtained by omitting the extra block has two boundary settings; the all-false setting gives two internal matchings per equality block and the all-true setting gives one, so the exact count is \(2^{2r}+1\). Stronger propagation that explicitly passes binary equality relations between blocks can also solve this family; the separation is from singleton propagation and scalar parity alone, not from all possible decompositions.

**Physical check.** All rows are positive ternary. Middle occurrences can be chosen from distinct internal edges using a connected spanning unicyclic subgraph of each block. The binary/parity windows of length seven preserve all source classes and do not already reject any of the examples. After compilation, the test recovers rows and marks by occurrence multiplicity and uses their signed baseline bits (no source names passed to the test). For \(r=3,4,7,11\) the impossible inputs have 961, 1229, 2033, and 3105 columns. Checks included exhaustive *individual block* supports and an independent physical-factor count for \(r=3,4\), where the controls give 65 and 257 respectively and the versions with the added block give zero. On the full family the displayed parity-plus-capacity proof is deterministic, and the production-size argument does not require either enumeration used here as a check.

<details><summary>Reproducible compiled family and support check (JavaScript)</summary>

Use the prior definitions of passive, bits, propagate, affine (with its optional seeds), binary, factors, and countAffine.

~~~js
function make(r,gate){
 const F=[], labels=(...a)=>a.join(':');
 function block(tag,n,E,marks){
  const A=Array.from({length:n},()=>[]),ED=Array.from({length:n},()=>[]);
  E.forEach(([a,b],i)=>{let v=labels('e',tag,i);A[a].push(v);A[b].push(v);ED[a].push(v);ED[b].push(v);});
  for(let [i,x] of marks)A[i].push(labels('x',x));
  const owner=new Map(),middle=[];
  function take(i,S){for(let v of ED[i])if(!S.has(v)){S.add(v);let j=owner.get(v);
    if(j===undefined||take(j,S)){owner.set(v,i);middle[i]=v;return true;}}
   return false;
  }
  for(let i=0;i<n;i++)if(!take(i,new Set())||A[i].length!==3)throw Error('block recipe');
  A.forEach((v,i)=>{let [a,b]=v.filter(x=>x!==middle[i]);F.push([a,middle[i],b]);});
 }
 for(let i=0;i<r;i++)for(let d=0;d<2;d++)
  block(labels(i,d),4,[[0,2],[0,3],[1,2],[1,3],[2,3]],[[0,i],[1,(i+1)%r]]);
 if(gate)block('gate',5,[[0,2],[0,3],[0,4],[1,2],[1,3],[1,4]],[[2,0],[3,1],[4,2]]);
 return F;
}
function parityCollision(q){
 const F=factors(q),inc=new Map(),G=F.map(()=>[]),ports=F.map(()=>[]);
 F.forEach(({V,A},i)=>{let k=V.length;
  const m=Array.from({length:2**k},(_,j)=>j).find(j=>A.size===k&&V.every((_,s)=>A.has(j^(1<<s))));
  if(k!==3||m===undefined)throw Error('table mismatch');
  V.forEach((v,s)=>{if(!inc.has(v))inc.set(v,[]);inc.get(v).push([i,(m>>s)&1]);});
 });
 const B=[];
 for(const a of inc.values()){
  if(a.length===2){
   const [[i,d],[j,e]]=a;G[i].push([j,d^e]);G[j].push([i,d^e]);
  }else if(a.length>=3){
   let j=B.length;B.push(a);a.forEach(([i,d])=>ports[i].push([j,d]));
  }else throw Error('unexpected singleton');
 }
 const C=[],seen=new Set(),m=B.length,Q=[];
 for(let i=0;i<F.length;i++)if(!seen.has(i)){
  let Z=[i],sub=0,W=[],mask=0n,h=0;seen.add(i);
  for(const u of Z){
   for(const [v,s] of G[u]){sub+=s;if(!seen.has(v)){seen.add(v);Z.push(v);}}
   for(const [v,d] of ports[u]){W.push([u,v,d]);mask^=1n<<BigInt(v);h^=d;}
  }
  const odd=(Z.length+sub/2)%2;Q.push([mask,h^odd]);C.push({Z,W});
 }
 let row=0;
 for(let j=0;j<m;j++){let t=1n<<BigInt(j),z=Q.findIndex(([a],i)=>i>=row&&(a&t)!==0n);
  if(z<0)continue;[Q[row],Q[z]]=[Q[z],Q[row]];const [a,b]=Q[row];
  for(let i=0;i<Q.length;i++)if(i!==row&&(Q[i][0]&t)!==0n){Q[i][0]^=a;Q[i][1]^=b;}
  row++;
 }
 const ix=Q.some(([a,b])=>!a&&b);
 const fixed=new Map(Q.filter(([a])=>a!==0n&&(a&(a-1n))===0n));
 // Pair exclusions are included for two boundary literals in one row; to
 // expose those across an entire block in this example, verify full support.
 const domains=C.map(({Z,W})=>{
  const vars=[...new Set(Z.flatMap(i=>F[i].V))], pos=new Map(vars.map((v,i)=>[v,i]));
  const names=[...new Set(W.map(([,j])=>j))], Av=new Set();
  for(let a=0;a<2**vars.length;a++)if(Z.every(i=>F[i].A.has(F[i].V.reduce((p,v,j)=>p|(((a>>pos.get(v))&1)<<j),0)))){
   let h=0;for(const [u,j,d] of W){const v=[...inc.keys()].find(v=>inc.get(v)===B[j]);h|=(((a>>pos.get(v))&1)<<names.indexOf(j));}Av.add(h);
  }
  return {names,Av,W};
 });
 const cheap=C.filter(({Z,W})=>{
  const marks=new Set(W.map(([u])=>u));
  if(W.some(([,j])=>!fixed.has(1n<<BigInt(j))))return false;
  const gone=new Set(W.filter(([,j,d])=>(fixed.get(1n<<BigInt(j))^d)!==0).map(([v])=>v));
  return Z.filter(u=>!marks.has(u)&&G[u].every(([v])=>marks.has(v))).length>marks.size-gone.size;
 }).length;
 const wrong=domains.filter(({names,Av})=>names.every(j=>fixed.has(1n<<BigInt(j)))&&!Av.has(names.reduce((p,j,k)=>p|(fixed.get(1n<<BigInt(j))<<k),0))).length;
 for(const {names,Av,W} of domains){
  const canon=[...Av].map(y=>W.reduce((n,[,j,d])=>n+(((y>>names.indexOf(j))&1)^d),0));
  const expect=names.length===2?(Av.size===2&&canon.sort().join()==='0,2'):(names.length===3&&Av.size===3&&canon.join()==='1,1,1');
  if(!expect||names.some((_,i)=>!(Array.from(Av).some(a=>(a&(1<<i))===0)&&Array.from(Av).some(a=>(a&(1<<i))!==0))))throw Error('block support');
 }
 if(cheap!==wrong)throw Error('simple capacity witness mismatch');
 return [C.length,m,row,fixed.size,wrong,ix];
}
for(let r of [3,4,7,11])for(let gate of [false,true]){
 let F=make(r,gate),{b,c}=passive(F),q=binary(c,b,7);
 if(q.fail||q.variables.length!==new Set(F.flat()).size)throw Error('physical local check');
 let got=parityCollision(q);
 if(got.join()!==[2*r+Number(gate),r,r-1+Number(gate),gate?r:0,Number(gate),false].join())throw Error('unexpected reasoning '+got);
 if(r<=4&&countAffine(q).value!==(gate?0n:(1n<<BigInt(2*r))+1n))throw Error('full count');
 console.log(r,gate,c.length,got);
}
~~~

</details>

### An integer balance yields new boundary parities even when no bit is forced

A bipartite matching component admits an integer row in addition to its parity row. With the two color classes \(P,Q\), use signs \(\tau_v=+1,-1\), respectively. A perfect matching of the surviving graph requires equal side sizes, so
\[
  \sum_{\text{boundary occurrences }(v,j,\sigma)}\tau_v(x_j\oplus\sigma)
     = |P|-|Q|.
\]
As before, use one term per occurrence; this is sound on assignments that do not choose two literals at the same vertex. Constant and signed terms are ordinary integers since \(x\oplus1=1-x\) on Boolean bits. Any mandatory subdivision vertex belongs to the appropriate side and contributes to the right-hand side. Nonbipartite blocks still contribute their ordinary parity rows. A bipartite balance is just the difference of the vertex degree equations, not a new matching condition.

There is one useful feedback step. Reduce the accumulated parity system, representing each bit as an affine function of the free bits. Bits with the same linear part differ only by a constant: substitute these equalities/complements, and the fixed bits, into each balance **over the integers**. If the resulting coefficients have a positive gcd \(g\), reject if \(g\) does not divide the new right-hand side; otherwise divide the row by \(g\) before reducing modulo two. A constant nonzero row is itself a contradiction. Append the new parity rows and repeat if any were added. Correctness follows by preserving all Boolean solutions through substitution and by reducing only valid integer equations. General multi-bit XOR expressions are not substituted as ordinary integer sums. This is a restricted per-row divisibility procedure, not full integer elimination or an exact solver. Unlike the preceding capacity check on forced bits, it can propagate when not a single bit has been fixed.

**A compiled family with no initially forced bits.** Use paired boundary names \(a_i,b_i\), \(0\le i<r\). Two copies of \(K_4-e\) for each pair impose \(a_i=b_i\); as before, put the boundary slots at the missing-edge endpoints. For each adjacent pair \(i,i+1\), make a square, with \((a_i,b_i)\) on one color class and \((a_{i+1},b_{i+1})\) on the other. The square's parity row is redundant once each pair is equal. Its integer balance becomes \(2a_i-2a_{i+1}=0\) instead. Division by two and reduction give the new parity \(a_i=a_{i+1}\). Put one \(K_{2,3}\) block on \(a_0,a_1,a_2\) as in the previous section. Before the divisions the only additional equation on the \(r\) independent pairs is \(a_0\oplus a_1\oplus a_2=1\); for \(r\ge3\) neither value is excluded at any bit. After the new parity rows, that equation forces all bits true. The bipartite balance of the last block then says \(3=1\). Removing that block leaves \(2^{3r-1}+1\) exact solutions: two internal matchings for each of the \(2r\) equality blocks and \(r-1\) squares when all boundary bits are false, one each when all are true. This proves a gap between plain parity and the feedback rule, not a gap between that rule and full integer linear algebra.

**Physical check.** Every clause is ternary, each boundary name is used at least three times, and middle names can be chosen from distinct internal edges by the same unicyclic argument. The length-seven binary/parity windows preserve the source bits. Recovery, bipartition, affine identification and integer row normalization then read only the factors recovered from compiled columns, with their signed literal baseline. For \(r=3,4,7,10\), the rejected instances have 1229, 1621, 2797, and 3973 columns. Initial ranks \(r+1\) have no fixed bits. Exactly \(r-1\) new row equations are added; after reduction the rank is \(2r\), and the last balance is violated. Independent global exact counts for \(r=3,4\) agree (zero versus controls 257 and 2049). No general speedup or hardness result follows.

<details><summary>Reproducible compiled family and integer checks (JavaScript)</summary>

Use the prior definitions of passive, bits, propagate, affine (with its optional seeds), binary, factors, and countAffine.

~~~js
function make(r,gate){
 const F=[], labels=(...a)=>a.join(':');
 function block(tag,n,E,marks){
  const A=Array.from({length:n},()=>[]),ED=Array.from({length:n},()=>[]);
  E.forEach(([a,b],i)=>{let v=labels('e',tag,i);A[a].push(v);A[b].push(v);ED[a].push(v);ED[b].push(v);});
  for(let [i,x] of marks)A[i].push(labels('x',x));
  const owner=new Map(),middle=[];
  function take(i,S){for(let v of ED[i])if(!S.has(v)){S.add(v);let j=owner.get(v);
    if(j===undefined||take(j,S)){owner.set(v,i);middle[i]=v;return true;}}
   return false;
  }
  for(let i=0;i<n;i++)if(!take(i,new Set())||A[i].length!==3)throw Error('block recipe');
  A.forEach((v,i)=>{let [a,b]=v.filter(x=>x!==middle[i]);F.push([a,middle[i],b]);});
 }
 for(let i=0;i<r;i++)for(let d=0;d<2;d++)
  block(labels(i,d),4,[[0,2],[0,3],[1,2],[1,3],[2,3]],[[0,2*i],[1,2*i+1]]);
 for(let i=0;i<r-1;i++)
  block(labels('square',i),4,[[0,1],[1,2],[2,3],[3,0]],[[0,2*i],[2,2*i+1],[1,2*i+2],[3,2*i+3]]);
 if(gate)block('gate',5,[[0,2],[0,3],[0,4],[1,2],[1,3],[1,4]],[[2,0],[3,2],[4,4]]);
 return F;
}
function modularBridge(q){
 const F=factors(q),inc=new Map(),G=F.map(()=>[]),ports=F.map(()=>[]);
 F.forEach(({V,A},i)=>{let k=V.length;
  const m=Array.from({length:2**k},(_,j)=>j).find(j=>A.size===k&&V.every((_,s)=>A.has(j^(1<<s))));
  if(k!==3||m===undefined)throw Error('table mismatch');
  V.forEach((v,s)=>{if(!inc.has(v))inc.set(v,[]);inc.get(v).push([i,(m>>s)&1]);});
 });
 const B=[];
 for(const a of inc.values()){
  if(a.length===2){
   const [[i,d],[j,e]]=a;
   if(d===e){G[i].push(j);G[j].push(i);}
   else{let k=G.length;G.push([i,j]);ports.push([]);G[i].push(k);G[j].push(k);}
  }else if(a.length>=3){
   let j=B.length;B.push(a);a.forEach(([i,d])=>ports[i].push([j,d]));
  }else throw Error('unexpected singleton');
 }
 const m=B.length, eqs=[],int=[],cc=Array(G.length).fill(-1),bit=i=>1n<<BigInt(i);
 const mod2=(a,b)=>[a.reduce((p,k,i)=>p^(k%2?bit(i):0n),0n), Number(Boolean(b%2))];
 for(let i=0;i<G.length;i++)if(cc[i]===-1){
  let Q=[i],bip=true,sum=0,A=Array(m).fill(0),T=Array(m).fill(0),p=0;cc[i]=0;
  for(let u of Q){
   const z=cc[u]===0?1:-1;sum+=z;p++;
   for(let v of G[u])if(cc[v]===-1){cc[v]=cc[u]^1;Q.push(v);}else if(cc[v]===cc[u])bip=false;
   for(const [j,d] of ports[u]){T[j]++;p+=d;sum-=z*d;A[j]+=z*(d?-1:1);}
  }
  eqs.push(mod2(T,p));if(bip)int.push([A,sum]);
 }
 function affineRows(){
  const R=eqs.map(a=>[...a]);let piv=[],k=0;
  for(let j=0;j<m;j++){let t=bit(j),i=R.findIndex(([a],i)=>i>=k&&(a&t)!==0n);
   if(i<0)continue;[R[k],R[i]]=[R[i],R[k]];
   const [a,b]=R[k];for(let z=0;z<R.length;z++)if(z!==k&&(R[z][0]&t)!==0n){R[z][0]^=a;R[z][1]^=b;}
   piv.push(j);k++;
  }
  if(R.some(([a,b])=>!a&&b))return null;
  let sig=Array.from({length:m},(_,i)=>[bit(i),0]);
  piv.forEach((v,i)=>{sig[v]=[R[i][0]^bit(v),R[i][1]];});
  return {sig,k};
 }
 function gcd(a,b){return b?gcd(b,a%b):a;}
 const seen=new Set(eqs.map(a=>a.join())),steps=[];
 for(;;){
  const A=affineRows();if(!A)return {steps,reason:'parity'};
  const {sig,k}=A,U=new Map(),subst=[];
  sig.forEach(([a,b],i)=>{
   if(!a){subst.push([-1,b]);return;}
   if(!U.has(a))U.set(a,[i,b]);const [j,d]=U.get(a);subst.push([j,b^d]);
  });
  let extra=0,bad=null;
  for(let [row,rhs] of int){
   let a=Array(m).fill(0),b=rhs;
   row.forEach((c,i)=>{let [j,d]=subst[i];b-=c*d;if(j>=0)a[j]+=c*(d?-1:1);});
   const g=a.reduce((p,c)=>gcd(p,Math.abs(c)),0);
   if((!g&&b)||(g&&b%g)){bad=[g,b];break;}
   if(!g)continue;
   const e=mod2(a.map(c=>c/g),b/g), key=e.join();
   if(!seen.has(key)){seen.add(key);eqs.push(e);extra++;}
  }
  steps.push([k,sig.filter(([a])=>a===0n).length,extra]);
  if(bad)return {steps,reason:'divisibility',bad};
  if(!extra)return {steps,reason:'stable'};
 }
}
for(let r of [3,4,7,10])for(let gate of [false,true]){
 let F=make(r,gate),{b,c}=passive(F),q=binary(c,b,7);
 if(q.fail||q.variables.length!==new Set(F.flat()).size)throw Error('wrong physical reduction');
 let g=modularBridge(q);
 if(g.steps[0][1]!==0||g.steps[0][0]!==r+Number(gate)||g.steps[0][2]!==r-1||
  (gate?g.reason!=='divisibility'||g.bad[0]!==0||Math.abs(g.bad[1])!==2:g.reason!=='stable'))throw Error(JSON.stringify(g));
 let count=r<=4?String(countAffine(q).value):null;
 if(count!==null&&(gate?count!=='0':BigInt(count)!==(1n<<BigInt(3*r-1))+1n))throw Error('physical exact count');
 console.log(r,gate,c.length,g,count);
}
~~~

</details>

### Odd wheels survive all the current single-block and linear boundary tests

The previous feedback rule uses equality or complement relations extracted from parity. Here is a different obstruction: **all** the one-bit marginal domains stay full, no boundary bits are fixed or identified by the joint parity system, there is an exact signed-integer solution, and there is a simultaneous point in every local matching polytope projected onto boundary bits. The Boolean problem is still infeasible.

Start from a simple graph \(J\). Introduce \(p_{v,1},p_{v,2},p_{v,3}\) for each vertex \(v\), and one private \(s_{uv,i}\) for each edge and color. The positive Exact-One rows are
\[
  p_{v,1}+p_{v,2}+p_{v,3}=1,\qquad
  p_{u,i}+p_{v,i}+s_{uv,i}=1.
\]
Boolean solutions correspond bijectively to three-colorings: the slack bits cannot be chosen freely once the colors are fixed. To put the test in the actual matching-block setting, replace each row with three copies of the known \(K_{2,3}\) block (the three marks on the larger side, private internal edge variables). Every boundary name then occurs at least three times, while all internal names occur twice. Thus the extracted matching components really are separate cyclic blocks with shared bits, not one ordinary matching problem. The gadget equivalence here implements the standard three-coloring constraint; see [Garey, Johnson and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1) for the classical complexity result. We do not need a hardness assumption for the separation below.

**Why the filters pass.**
1. Each block accepts exactly the three choices that delete one distinct mark. Both bit values occur at each mark, so singleton-domain propagation has no first move. The all-\(1/3\) boundary vector belongs to the convex hull of each exact block relation. Even adding *all* inequalities valid on a single projected block leaves that common fractional point. This does not claim that cross-block inequalities or conditioning cannot help.
2. There is also a signed-integer solution: give every vertex color 1, set its other color variables to zero, and set each color-1 edge slack to \(-1\) and its other edge slacks to \(1\). These satisfy every displayed equality. Inside a \(K_{2,3}\) block with deletion values \((a,b,c)\), give the first unmarked vertex edge weights \((1,0,0)\), and the second weights \((-a,1-b,1-c)\). All five rows then sum to one. Hence every linear congruence of the physical equations survives after lifting through the recovered signed equalities.
3. The joint parity system has exactly \(2|V(J)|\) free bits: use the first two color bits of each vertex independently, then derive its third bit and all edge slacks by XOR. The linear part of a vertex bit is one of the three distinct nonzero forms on that vertex; the linear part of a slack is the sum of the same form at two different vertices. These parts are all distinct for a simple graph, and none is zero. No bit is therefore fixed, equal, or complementary to another by this parity system. Each bipartite \(K_{2,3}\) balance is just one of the displayed Exact-One equations with unit coefficients, up to sign and baseline translation. With no substitutions or gcd greater than one there is no new parity row. Capacity or circulation checks on independent blocks do not couple their choices: even with no forced bits, each block has exact feasible completions.

**Family and physical checks.** Take a wheel with rim length \(r\ge5\). Once the hub's color is chosen, the rim has only two available colors. Odd rims are therefore impossible; even rims have six colorings. These are counts of *boundary settings*, not physical matching counts; an accepted deletion in each \(K_{2,3}\) has two internal matchings. The construction uses only distinct ternary literals and internal middle occurrence names, so the pinned physical compiler and length-seven closure apply. For rim lengths \(5,6,7,8,11\) we recovered 108–234 blocks from 17,167–37,147 columns, checked parity ranks and absence of fixed/equal signatures from the recovered physical tables, verified the signed lift in every physical row, and independently counted 0/6 colorings for odd/even rims via the source constraints. No need to guess whether an original modulus or a better linear cut on a single block fixes this family: there are explicit integer and fractional witnesses. What is missing is genuinely joint structure, such as the two-color constraint around the rim after conditioning on the hub.

<details><summary>Reproducible physical benchmark (JavaScript)</summary>

Use the prior definitions of passive, bits, propagate, affine (with its optional seeds), binary, and factors.

~~~js
function wheel(r){
 const x=(v,c)=>3*v+c,S=3*(r+1),E=[];
 for(let i=1;i<=r;i++){E.push([0,i],[i,i===r?1:i+1]);}
 let F=Array.from({length:r+1},(_,v)=>[x(v,0),x(v,1),x(v,2)]);
 E.forEach(([u,v],j)=>{for(let c=0;c<3;c++)F.push([x(u,c),x(v,c),S+3*j+c]);});
 const z=Array.from({length:S+3*E.length},(_,v)=>v<S?(v%3===0?1:0):(v%3===0?-1:1));
 return {F,z};
}
function encode(A,z0){
 // K2,3 edges chosen so every clause middle is a distinct internal name.
 let N=Math.max(...A.flat())+1,F=[],z1=z0.slice();
 for(const a of A)for(let k=0;k<3;k++){
  const [u,v,w,x,y,z]=Array.from({length:6},()=>N++);
  F.push([w,u,v],[x,y,z],[a[0],x,u],[a[1],v,y],[a[2],z,w]);
  z1.push(1,0,0,-z0[a[0]],1-z0[a[1]],1-z0[a[2]]);
 }
 return [F,z1];
}
function parity(F,m){
 const R=F.map(row=>[row.reduce((p,[v])=>p^(1n<<BigInt(v)),0n),row.reduce((p,[,s])=>p^s,1)]);
 let J=[],k=0;
 for(let j=0;j<m;j++){let t=1n<<BigInt(j),i=R.findIndex(([a],i)=>i>=k&&(a&t)!==0n);
  if(i<0)continue;[R[k],R[i]]=[R[i],R[k]];
  for(let i=0;i<R.length;i++)if(i!==k&&(R[i][0]&t)!==0n){R[i][0]^=R[k][0];R[i][1]^=R[k][1];}
  J.push(j);k++;
 }
 const U=Array.from({length:m},(_,i)=>1n<<BigInt(i));J.forEach((v,i)=>U[v]=R[i][0]^(1n<<BigInt(v)));
 if(R.some(([a,b])=>!a&&b)||U.includes(0n)||new Set(U).size!==m)throw Error('spurious boundary parity restriction');
 return k;
}
function recover(q){
 const F=factors(q),inc=new Map(),G=F.map(()=>[]),ports=F.map(()=>[]);
 F.forEach(({V,A},i)=>{const a=Array.from({length:2**V.length},(_,j)=>j).find(m=>A.size===V.length&&V.every((_,j)=>A.has(m^(1<<j))));
  if(V.length!==3||a===undefined)throw Error('unexpected residual');
  V.forEach((v,j)=>{if(!inc.has(v))inc.set(v,[]);inc.get(v).push([i,(a>>j)&1]);});
 });
 let boundary=0;
 for(const a of inc.values()){
  if(a.length===2){
    const [[i,d],[j,e]]=a;if(d!==e)throw Error('unexpected subdivision');G[i].push(j);G[j].push(i);
  }else if(a.length>=3){a.forEach(([i,d])=>ports[i].push([boundary,d]));boundary++;}
  else throw Error('unexpected private slot');
 }
 let R=[],seen=new Set();
 for(let i=0;i<F.length;i++)if(!seen.has(i)){
  let Z=[i];seen.add(i);for(let u of Z)for(let v of G[u])if(!seen.has(v)){seen.add(v);Z.push(v);}
  const A=Z.filter(v=>!ports[v].length),B=Z.filter(v=>ports[v].length===1);
  if(Z.length!==5||A.length!==2||B.length!==3||!A.every(v=>G[v].length===3&&G[v].every(w=>B.includes(w)))||
   !B.every(v=>G[v].length===2&&G[v].every(w=>A.includes(w))))throw Error('not K2,3');
  let row=B.map(v=>ports[v][0]);if(new Set(row.map(([x])=>x)).size!==3)throw Error('repeated boundary');
  R.push(row);
 }
 return [R,boundary];
}
function sourceCount(F,n){
 const R=F.map(row=>row.reduce((p,v)=>p|(1n<<BigInt(v)),0n));
 function walk(A,B){
  let next=0n,k=4;
  for(let r of R){let h=r&A;if(h){if(h&(h-1n))return 0;continue;}
   let U=r&~B;if(!U)return 0;let j=0;
   for(let p=U;p;p&=p-1n)j++;
   if(j<k){k=j;next=U;}
  }
  if(!next)return 1;
  let m=0;for(let u=next;u;u&=u-1n){const v=u&-u;m+=walk(A|v,B|(next^v));}
  return m;
 }
 return walk(0n,0n);
}
for(let r of [5,6,7,8,11]){
 let {F,z}=wheel(r),[H,Z]=encode(F,z);
 if(!H.every(row=>row.reduce((p,v)=>p+Z[v],0)===1)||new Set(H.map(a=>a[1])).size!==H.length)throw Error('source witness');
 const {b,c}=passive(H),q=binary(c,b,7);
 if(q.fail||q.variables.length!==new Set(H.flat()).size)throw Error('compiler mismatch');
 const counts=new Map();H.flat().forEach(v=>counts.set(v,(counts.get(v)||0)+1));
 let off=0,memo=new Map(),n=c.length;
 for(const [v,k] of counts){let [a,d]=q.rep[n+off+1];off+=k+18;
  if(a<0||memo.has(a))throw Error('repeated or expired class');
  memo.set(a,(1-2*d)*(1-Z[v]-d));
 }
 const W=q.rep.map(([a,d])=>a<0?d:d+(1-2*d)*memo.get(a));
 const sums=Array(n).fill(0);c.forEach((v,i)=>{sums[v]+=W[i];sums[c[(i+1)%n]]+=W[i];});
 if(!sums.every((v,i)=>v+(i?W[n+i-1]:0)-2*(i<n-1?W[n+i]:0)===b[i]))throw Error('physical signed lift');
 let [R,m]=recover(q),rank=parity(R,m),sol=sourceCount(F,z.length);
 if(R.length!==3*F.length||m!==z.length||rank!==m-2*(r+1)||sol!==(r%2?0:6))throw Error('family mismatch');
 console.log(r,c.length,R.length,m,rank,m-rank,sol);
}
~~~

</details>

### Three probes and private-slot elimination recover the odd-wheel obstruction

The previous obstruction called for a joint test. In the special case where the recovered matching components are \(K_{2,3}\) blocks, project each one to its ternary Exact-One relation on the shared boundary literals. Remove identical rows for **decision**: duplication was used to keep the boundary names out of the internal matching graph, but has no effect on boundary satisfiability. It can affect the count of full physical assignments, so we do not discard its multiplicities in a counting claim.

From any one ternary row, branch on which of its three literals is true. Propagate true and false literals in the usual Exact-One way to a fixed point. Now test the following sufficient structural condition for the remainder of a branch: every unreduced ternary row has a bit that occurs in only that row among the remaining distinct rows. A two-literal row becomes the two binary clauses for Exact-One. For a ternary row with a private literal \(c\), remove \(c\) and keep \(\neg a\lor\neg b\) on its other two literals. This is an exact existential projection, because \(c=1-a-b\) has a unique Boolean value for every allowed pair. The sign of \(c\) just determines how to translate that literal value back to its representative bit. The private bits chosen for different rows are distinct and never occur in another row, so simultaneous projection is valid. The residual is decided by [the ordinary 2-SAT implication-graph test](https://doi.org/10.1016/0020-0190(79)90002-4), with a witness lifted by the same private-slot rule. If a surviving row lacks a private slot, report the branch as unresolved unless some other method decides it. For a supplied set of \(k\) rows one can condition on their chosen literals at a cost of at most \(3^k\) polynomial branches; no guarantee is made about finding such a set in general. Once the factors are recovered, testing a specified branch uses polynomial propagation and a linear-time SCC test on its resulting implication graph.

**Why this works on the actual compiled family.** After identifying unique signed boundary rows from the physical tables, choose the row with the greatest sum of its bits' incidence frequencies among distinct rows. On the wheels with rim length \(r\ge5\), all three hub color bits have frequency \(r+1\), rim color bits have frequency four, and edge slack bits have frequency one. The chosen row is therefore the hub's three-color row, without being given the coloring source. Picking one of its literals forces the same color false at every rim vertex. Each remaining rim vertex has a paired binary Exact-One row. Edge constraints on the other two colors still have private slack slots after duplicates are removed; their projection supplies the binary prohibitions against both endpoints choosing the same color. These yield an ordinary two-coloring of the rim, so the SCC conflict in each odd-wheel branch is the original odd-cycle obstruction. Even-wheel branches lift to genuine satisfying boundary choices. Unlike independent linear and block tests, this reasons jointly, but only after conditioning on a bounded group of bits. Neither the general existence of such a group nor a counting algorithm for generic 2-SAT follows.

**Checks.** All three probes reach the binary test for each of the five compiled instances from the preceding section, up to 37,147 columns. The three odd rims were rejected in all three branches; the two even rims admitted a reconstructed boundary witness in each branch, checked against every projected row. Each probe eliminated exactly \(2r\) signed private slots. Separately, exhaustive comparison on the 5,984 multisets of three signed ternary rows on four variables agreed with direct enumeration for all of them. These checks do not claim a wall-clock benefit for the large physical compiler.

<details><summary>Reproducible branch tests (JavaScript)</summary>

Use the prior definitions of passive, bits, propagate, affine (with its optional seeds), binary, factors, scc, wheel, encode, and recover.

~~~js
function exactCoreProbe(R,m){
 const seen=new Set(),F=R.filter(row=>{
  const k=row.map(([v,d])=>2*v+d).sort((a,b)=>a-b).join();
  if(seen.has(k))return false;seen.add(k);return true;
 });
 const freq=Array(m).fill(0);F.forEach(row=>row.forEach(([v])=>freq[v]++));
 let top=F.reduce((a,b)=>a.reduce((s,[v])=>s+freq[v],0)>=b.reduce((s,[v])=>s+freq[v],0)?a:b);
 function branch([v,d]){
  const X=Array(m).fill(-1);X[v]=1^d;let changed=true;
  const set=(v,d)=>{if(X[v]===d)return true;if(X[v]!==-1)return false;X[v]=d;changed=true;return true;};
  let A;
  while(changed){changed=false;A=[];
   for(let row of F){
    let h=0,live=[];
    for(const [v,d] of row){if(X[v]<0)live.push([v,d]);else h+=X[v]^d;}
    if(h>1||(!h&&!live.length))return {status:'no',stage:'propagation'};
    if(h){for(const [v,d] of live)if(!set(v,d))return {status:'no',stage:'propagation'};}
    else if(live.length===1){const [v,d]=live[0];if(!set(v,1^d))return {status:'no',stage:'propagation'};}
    else A.push(live);
   }
  }
  let occurrences=Array(m).fill(0);A.forEach(row=>row.forEach(([v])=>occurrences[v]++));
  const G=Array.from({length:2*m},()=>new Set()),H=G.map(()=>new Set()),record=[];
  const edge=(u,v)=>{G[u].add(v);H[v].add(u);};
  function disj(a,b){edge(a^1,b);edge(b^1,a);}
  const pos=([u,s])=>2*u+(1^s);
  for(const row of A){
   if(row.length===2){let [a,b]=row.map(pos);disj(a,b);disj(a^1,b^1);continue;}
   const t=row.findIndex(([v])=>occurrences[v]===1);
   if(row.length!==3||t<0)return {status:'unknown',stage:'structural'};
   let [a,b]=row.filter((_,i)=>i!==t);disj(pos(a)^1,pos(b)^1);record.push([row[t],a,b]);
  }
  const C=scc(G,H);
  if(X.some((p,v)=>p<0&&C[2*v]===C[2*v+1]))return {status:'no',stage:'binary',slacks:record.length};
  for(let v=0;v<m;v++)if(X[v]<0)X[v]=+(C[2*v+1]>C[2*v]);
  for(const [[v,s],[a,b],[c,d]] of record)X[v]=(1-(X[a]^b)-(X[c]^d))^s;
  if(!F.every(row=>row.reduce((p,[v,d])=>p+(X[v]^d),0)===1))throw Error('wrong SAT witness');
  return {status:'yes',stage:'binary',slacks:record.length,X};
 }
 return {frequency:top.map(([v])=>freq[v]).sort((a,b)=>a-b),branches:top.map(branch)};
}
for(let r of [5,6,7,8,11]){
 const {F,z}=wheel(r),[H]=encode(F,z),{b,c}=passive(H),q=binary(c,b,7),[R,m]=recover(q);
 const T=exactCoreProbe(R,m);
 if(T.frequency.join()!==[r+1,r+1,r+1].join()||T.branches.some(a=>a.stage!=='binary'||a.slacks!==2*r||a.status!==(r%2?'no':'yes')))
  throw Error('wheel result '+JSON.stringify(T));
 console.log(r,c.length,T.frequency,T.branches.map(a=>[a.status,a.slacks]));
}
// Exhaust all signed three-row systems on four variables to validate the
// binary path, including complemented private slack literals and duplicates.
let base=[];
for(let miss=0;miss<4;miss++)for(let d=0;d<8;d++)
 base.push([0,1,2,3].filter(v=>v!==miss).map((v,i)=>[v,(d>>i)&1]));
let all=0,unknown=0;
for(let i=0;i<base.length;i++)for(let j=i;j<base.length;j++)for(let k=j;k<base.length;k++){
 let F=[base[i],base[j],base[k]],T=exactCoreProbe(F,4);
 let exact=false;for(let x=0;x<16;x++)
  if(F.every(row=>row.reduce((p,[v,d])=>p+(((x>>v)&1)^d),0)===1))exact=true;
 let y=T.branches.some(a=>a.status==='yes'),u=T.branches.some(a=>a.status==='unknown');
 if(y&&!exact||!y&&!u&&exact)throw Error('small signed discrepancy');
 all++;unknown+=u;
}
console.log({all,unknown});
~~~

</details>

### Choosing probe rows by guaranteed coverage instead of variable frequency

A degree score can choose the wrong row for the preceding private-slot strategy. Here is a polynomially checkable sufficient certificate for choosing a small family of rows. The framework is that of [strong backdoors](https://ijcai.org/proceedings/2003/167), specialized to these recovered Exact-One factors and to conditioning entire ternary rows. Its small-cover discovery step is a standard set-cover heuristic, not a way to find all minimal backdoors.

Work on the distinct signed ternary rows. Put in the universe \(U\) every row that initially has **no** private variable. For each candidate probe row \(P\), propagate independently under each of its three possible true literals. Ignore branches that propagation already refutes. Cover a row \(R\in U\) with \(P\) if every surviving probe branch fixes **some** variable of \(R\). It may fix a *different* variable in different branches. In symbols, intersect the sets of rows touched by each outcome, not the sets of variables fixed by each outcome. If all three outcomes fail, the whole formula is infeasible.

Suppose a set of \(k\) probe rows covers \(U\). Condition jointly on their true literals, discarding contradictory settings, and run the same propagation. Every surviving joint outcome extends each corresponding single-probe outcome. Exact-One propagation is monotone under a consistent extension: a forced false literal from another true literal stays forced, and a forced true literal from all other literals being false also stays forced. Replaying a single-branch deduction under additional assumptions thus either produces a contradiction or fixes the same variables. Every covered row has shrunk or been discharged. Any initially private variable in a remaining ternary row is still private, since simplification removes occurrences rather than adding them. Hence every surviving ternary row admits the earlier private-slot elimination, and at most \(3^k\) polynomial branches suffice for a decision. A cover always exists since each row covers itself. With queue-based linear-time propagation per fixed probe, generating the cover sets takes polynomial time (quadratic in the number of bounded-arity rows, plus the time to list variables); [greedy set cover](https://doi.org/10.1287/moor.4.3.233) gets the usual harmonic approximation for this particular proxy, not for the smallest true backdoor. It can miss combinations whose effects appear only under joint assumptions.

**The distinction matters on the physical examples.** On a wheel the hub probe fixes one bit in every rim-vertex row, but which rim color bit is fixed depends on the hub choice. For a five-rim wheel the intersection of its fixed-variable sets covers only the hub row, whereas the intersection of its affected-row sets covers all six initially nonprivate rows. Add a disjoint distractor with 25 Exact-One rows \((h,p_i,q_i)\), with \(p_i,q_i\) distinct and private. Every distractor row has syntactic score 27 and is already reducible by private-slot elimination. Its probe covers zero relevant rows. In the compiled union of a five-rim wheel, a six-rim wheel and the distractor (49,927 columns), the frequency score picks a distractor. Guaranteed coverage chooses a row in each wheel and covers all 13 relevant rows with two probes. Two are necessary for this certificate since neither disjoint wheel can affect the other. The actual tests checked all nine joint outcomes for reducibility, and exercised the guarantee on a further 800 small random signed instances. No optimality claim is made for end-to-end search or counting.

<details><summary>Reproducible coverage checks (JavaScript)</summary>

Use the prior definitions of passive, bits, propagate, affine (with its optional seeds), binary, factors, scc, wheel, encode, and recover.

~~~js
function machinery(R,m){
 const seen=new Set(),F=R.filter(row=>{
  const k=row.map(([v,d])=>2*v+d).sort((a,b)=>a-b).join();
  if(seen.has(k))return false;seen.add(k);return true;
 });
 const freq=Array(m).fill(0);F.forEach(row=>row.forEach(([v])=>freq[v]++));
 function close(assumptions){
  const A=Array(m).fill(-1);let changed=false;
  const set=(v,d)=>{if(A[v]===d)return true;if(A[v]!==-1)return false;A[v]=d;changed=true;return true;};
  for(let [v,d] of assumptions)if(!set(v,1^d))return null;
  do{changed=false;
   for(let row of F){
    let h=0,live=[];for(let [v,d] of row)if(A[v]<0)live.push([v,d]);else h+=A[v]^d;
    if(h>1||(!h&&!live.length))return null;
    if(h){for(let [v,d] of live)if(!set(v,d))return null;}
    else if(live.length===1){const [v,d]=live[0];if(!set(v,1^d))return null;}
   }
  }while(changed);
  return A;
 }
 const U=F.flatMap((row,i)=>row.every(([v])=>freq[v]>1)?[i]:[]);
 const C=F.map(row=>{
  const viable=row.map(s=>close([s])).filter(a=>a!==null);
  return U.filter(i=>viable.every(a=>F[i].some(([v])=>a[v]>=0)));
 });
 function score(row){return row.reduce((p,[v])=>p+freq[v],0);}
 let remaining=new Set(U),plan=[];
 while(remaining.size){
  let j=-1,best=0;
  C.forEach((v,i)=>{const a=v.filter(k=>remaining.has(k)).length;if(a>best){best=a;j=i;}});
  if(j<0)throw Error('every row can cover itself');
  C[j].forEach(k=>remaining.delete(k));plan.push(j);
 }
 const top=F.reduce((a,b)=>score(a)>=score(b)?a:b);
 const S=F.flatMap((r,i)=>{
  let A=r.map(x=>close([x])).filter(x=>x!==null);
  if(!A.length)return [U.length];
  let fixed=Array.from({length:m},(_,j)=>A.every(x=>x[j]>=0));
  return [U.filter(v=>F[v].some(([j])=>fixed[j])).length];
 });
 let leaves=0;
 function check(i,A){
  const X=close(A);if(!X){leaves++;return;}
  if(i<plan.length){F[plan[i]].forEach(x=>check(i+1,A.concat([x])));return;}
  const L=F.map(row=>row.filter(([v])=>X[v]<0));
  const f=Array(m).fill(0);L.forEach(row=>row.forEach(([v])=>f[v]++));
  if(L.some(row=>row.length===3&&row.every(([v])=>f[v]>1)))throw Error('not a backdoor');
  leaves++;
 }
 check(0,[]);
 return {bad:U.length,plan:plan.map(i=>score(F[i])),coverage:plan.map(i=>C[i].length),top:score(top),topCoverage:C[F.indexOf(top)].length,topFixedIntersection:S[F.indexOf(top)],maxFixedIntersection:Math.max(...S),leaves};
}
for(const [rims,d] of [[[5],0],[[6],25],[[5],25],[[5,6],25]]){
 let F=[],Z=[];
 for(let r of rims){
  const {F:G,z}=wheel(r),o=Z.length;
  F.push(...G.map(row=>row.map(v=>v+o)));Z.push(...z);
 }
 if(d){let h=Z.length;Z.push(1);
  for(let i=0;i<d;i++){let p=Z.length;Z.push(0,0);F.push([h,p,p+1]);}
 }
 const [H]=encode(F,Z),{b,c}=passive(H),q=binary(c,b,7),[R,m]=recover(q),o=machinery(R,m);
 const w=rims.reduce((s,r)=>s+r+1,0);
 if(o.bad!==w||o.plan.length!==rims.length||o.leaves!==3**rims.length||d&&o.topCoverage!==0)
  throw Error('failed recovery '+JSON.stringify(o));
 console.log(rims,d,c.length,o);
}
let n=6,seed=991;const rng=b=>((seed=(Math.imul(seed,1664525)+1013904223)|0)>>>8)%b;
for(let i=0;i<800;i++){
 const F=[],k=1+rng(10);for(let j=0;j<k;j++){
  const S=new Set();while(S.size<3)S.add(rng(n));
  F.push([...S].map(v=>[v,rng(2)]));
 }
 machinery(F,n);
}
console.log('800 signed cross-checks');
~~~

</details>

### Counting signed binary residuals by shared interfaces

The previous backdoor is a decision criterion. A count needs to retain
the multiplicity of valid completions, but it does not always need the
individual values of all the live variables. Here is a sufficient
compression criterion for the branch in which all remaining ternary rows
have a private slot. It applies to the signed binary vetoes that result
from eliminating those slots; it does not assert anything about a
general residual or the cost of finding a good backdoor.

Write a veto as the unordered pair of assignments it forbids together,
\(((u,p),(v,q))\), on distinct Boolean variables. Deduplicate identical
vetoes. For variable \(u\) form the exact set of triples
\((v,p,q)\) from all vetoes incident to \(u\). Group equal sets, treating
the neighbor's identity and **both forbidden values** as part of the key.
Equal keys are a stronger condition than equal degrees or even equal
unsigned neighborhoods.

A class has no internal veto: two adjacent variables could not have
equal sets, since the incident veto would put the other variable in each
key, but never itself. Across two distinct classes every particular
forbidden value pair is either absent or present between every pair of
members. To see the latter, replace its endpoint in the first class
using equality of keys and then replace its endpoint in the second.
Consequently a class can send the set of values realized among its
members: \(\{0\},\{1\},\{0,1\}\). A veto of type \((p,q)\) between
classes fails exactly when their realized sets contain \(p\) and \(q\)
respectively. For \(r\) members the three states have weights
\(1,1,2^r-2\). Multiplying these weights and summing over class states
counts the original satisfying Boolean assignments exactly. Forced
constants or unary conditions must already be propagated; a
nonconstant completion factor cannot simply be discarded. In a monotone
veto system the two states containing the forbidden value can be merged,
giving the familiar empty/nonempty independent-set weights.

**Three states can matter even for a path of classes.** Let \(B\) have
\(r\ge2\) members and let \(a,c\) be singletons. For every \(b\in B\)
forbid \((a=1,b=1)\) and \((b=0,c=1)\). With \((a,c)=(1,0)\), exactly
the all-zero \(B\) survives; with \((0,1)\), exactly the all-one \(B\)
survives; with \((0,0)\), all \(2^r\) choices survive. A mixed \(B\) is
distinguished from each constant state by one of those two one-sided
queries, so even unweighted compatibility under arbitrary external
assignments has three different profiles. The full count is \(2^r+2\).

An exact enumeration over the classes costs at most \(3^k\) trials for
\(k\) classes. Alternatively, the same small-domain weighted factors
can be summed along an elimination order of width \(w\) in
\(\operatorname{poly}(\text{input})\,3^{w+1}\) elementary arithmetic
operations, by ordinary [bucket elimination](https://doi.org/10.1016/S0004-3702(99)00059-4).
No novelty is claimed for graph twin reduction in the unsigned case or
variable elimination. The specialization here is the signed
three-state interface and the checks on physical recovery.

**Physical test, preserving multiplicity.** Start with distinct
positive Exact-One rows \((x_i,y_j,s_{ij})\) for the edges of
\(K_{a,b}\), with \(a,b\ge2\) and private \(s_{ij}\), and use the earlier
triplicated \(K_{2,3}\) encoding and pinned compiler. After recovering
the blocks from physical factors, each valid boundary pattern deletes
one of the three marked vertices of its \(K_{2,3}\). What remains is
\(K_{2,2}\), with exactly **two** internal matchings. The resulting
support constraint on the three boundary bits is still Exact-One,
but each of the \(3ab\) disjoint internal blocks contributes a factor
of two to the physical count, including the duplicate supports.
Deduplicating support and eliminating each private slack gives
\(x_i+y_j\le1\) everywhere. Thus there are \(2^a+2^b-1\) feasible
boundary assignments and
\[
  2^{3ab}\,(2^a+2^b-1)
\]
selections in the compiled family. The factor \(2^{3ab}\) is not
inferred from a generic support table; it is proved using the recovered
matching structure. With the opposite signed representation of all
occurrences of a particular bit, the numerical count is unchanged.

Before grouping, the projected binary interaction graph \(K_{a,b}\)
has elimination width \(\min(a,b)\): any first vertex has at least that
many neighbors, and eliminating all vertices of the larger side first
attains the bound. After grouping, it is a single edge. The extractor
is given only the physical columns and target; it finds the two shores
by matching signed incidence keys, not using the construction's vertex
names. This is a separation between unsimplified binary width and
quotient width, not a way to count every 2-SAT instance or to compress
every cut.

**Checks.** Recovery and weighted counting passed on the four instances
of 1,967, 2,927, 5,787 and 16,697 physical columns. The respective
boundary counts were 7, 11, 23 and 159. Independent elimination on
the physical factors checked the full counts on the first three:
28,672, 2,883,584 and 1,580,547,964,928. The signed quotient agreed
with enumeration on 500 small signed systems and 400 additional
signed blow-ups, and matched the closed form on 12 signed paths.
These tests do not compare running times.

<details><summary>Reproducible counting checks (JavaScript)</summary>

Reuse the earlier definitions of passive, bits, propagate, affine (with
seeds), binary, factors, scc, countAffine, encode, and recover.
The reference checker enumerates quotient states, rather than
implementing treewidth-based elimination here.

~~~js
function quotient(E,n){
 const S=Array.from({length:n},()=>new Set());
 for(const [[a,x],[b,y]] of E){S[a].add([b,x,y].join(':'));S[b].add([a,y,x].join(':'));}
 const ids=new Map(),g=[],M=S.map(s=>{const key=[...s].sort().join(',');if(!ids.has(key)){ids.set(key,g.length);g.push(0);}const j=ids.get(key);g[j]++;return j;});
 const P=E.map(([[a,x],[b,y]])=>[M[a],x,M[b],y]), A=Array(g.length).fill(0);
 if(P.some(([a,,b])=>a===b))throw Error('internal pair');
 let ans=0n;
 function walk(i,p){if(i===g.length){if(P.every(([a,x,b,y])=>!(A[a]>>x&1)||!(A[b]>>y&1)))ans+=p;return;}
   const W=[0n,1n,1n,(1n<<BigInt(g[i]))-2n];
   for(let j=1;j<=3;j++)if(W[j]){A[i]=j;walk(i+1,p*W[j]);}
 }
 walk(0,1n);return [ans,g.sort((a,b)=>a-b)];
}
function privateVetoes(R,m){
 const D=new Map();
 for(const row of R)D.set(row.map(([v,d])=>2*v+d).sort((a,b)=>a-b).join(','),row);
 const F=[...D.values()], f=Array(m).fill(0), idx=new Map();F.flat().forEach(([v])=>f[v]++);
 const E=F.map(row=>{const p=row.findIndex(([v])=>f[v]===1);
   if(row.length!==3||p<0)throw Error('not private ternary');
   return row.filter((_,k)=>k!==p).map(([v,d])=>{if(!idx.has(v))idx.set(v,idx.size);return [idx.get(v),1^d];});
 });
 if(idx.size+F.length!==m||f.includes(0))throw Error('missing variable');
 return [E,idx.size];
}
for(const [a,b] of [[2,2],[2,3],[3,4],[5,7]]){
 let F=[],n=a+b;
 for(let i=0;i<a;i++)for(let j=0;j<b;j++)F.push([i,a+j,n+F.length]);
 let [H]=encode(F,Array.from({length:n+F.length},(_,i)=>+(i>=n)));
 let {c,b:bits}=passive(H),q=binary(c,bits,7);if(q.fail)throw Error('compiler');
 const [R,m]=recover(q), [E,v]=privateVetoes(R,m), [count,G]=quotient(E,v);
 const want=(1n<<BigInt(a))+(1n<<BigInt(b))-1n, full=count<<BigInt(R.length);
 if(count!==want||v!==n||G.join()!==[a,b].join()||R.length!==3*F.length)throw Error('quotient count');
 if(a<=3&&countAffine(q).value!==full)throw Error('physical weighted count');
 console.log(a,b,c.length,R.length,String(count),String(full));
}
function direct(E,n){
 let p=0n;for(let i=0;i<(1<<n);i++)if(E.every(([[a,x],[b,y]])=>((i>>a)&1)!==x||((i>>b)&1)!==y))p++;return p;
}
for(let r=1;r<=12;r++){
 let E=[];for(let i=1;i<=r;i++)E.push([[0,1],[i,1]],[[i,0],[r+1,1]]);
 let [ans,G]=quotient(E,r+2);
 if(ans!==(1n<<BigInt(r))+2n||G.join()!==[1,1,r].join())throw Error('signed path');
}
let seed=487;
const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)|0)>>>8)%n;
for(let t=0;t<500;t++){
 let n=2+rand(8), E=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let mask=0;mask<4;mask++)
 if(!rand(8))E.push([[a,mask>>1],[b,mask&1]]);
 if(quotient(E,n)[0]!==direct(E,n))throw Error('signed check');
}
for(let t=0;t<400;t++){
 let g=2+rand(4),G=Array.from({length:g},()=>1+rand(2)),N=0,V=G.map(h=>Array.from({length:h},()=>N++)),E=[];
 for(let a=0;a<g;a++)for(let b=a+1;b<g;b++)for(let i=0;i<4;i++)if(!rand(5))
 for(const u of V[a])for(const v of V[b])E.push([[u,i>>1],[v,i&1]]);
 const [ans,Q]=quotient(E,N);
 if(ans!==direct(E,N)||Q.length>g)throw Error('blowup check');
}
console.log('500 signed checks, 400 signed blowups and 12 signed paths');
~~~

</details>

## A four-terminal ladder defeats support-only and per-port weighting

The constant multiplicity of the preceding K2,3 blocks is special. Let L_n be the unweighted 2-by-n ladder (n >= 3), and C_n its perimeter cycle on the same vertices, with no interior rungs. Take the four terminals in columns 0 and 1; let A denote the two terminals in column 0 and B the two in column 1. Both graphs are bipartite, planar, and subcubic; all four terminals are on the outer face. For either graph write W(S) for the number of perfect matchings after deleting S. This is the usual external-vertex deletion convention of [Cai and Gorenstein, *Matchgates Revisited*, §2](https://www.theoryofcomputing.org/articles/v010a007/v010a007.pdf); the distinction between support and signature is not new.

**Same feasibility table.** Deletions must be color-balanced. The cycle realizes every balanced deletion of these four terminals: deleting one vertex of each color leaves only even paths, and deleting all four leaves the perimeter after removal of two adjacent end columns, which is an even path. The empty deletion is feasible. Since L_n contains C_n, it has exactly the same support.

**Different weights, not just a normalization or a port bias.** Write F_0=0, F_1=1. An intact ladder of m columns has F_(m+1) perfect matchings: its first column is either matched by one rung or by the two horizontal edges into the next column. The cycle has two matchings before deletion; each listed nonempty deletion leaves even paths with unique matching. Thus:

| Deletions | none | A | B | A ∪ B |
|---|---:|---:|---:|---:|
| C_n | 2 | 1 | 1 | 1 |
| L_n | F_(n+1) | F_n | F_(n-1) | F_(n-1) |

In particular two equally large deletions of the ladder give different counts. Even a global factor times an arbitrary product of unary weights on the four boundary bits cannot convert the cycle signature into the ladder signature: the ratio W(empty) W(A ∪ B) / (W(A) W(B)) cancels every such factor and is 2 for the cycle but F_(n+1)/F_n < 2 for the ladder. For fixed boundary size, the count at deletion A already differs by the unbounded factor F_n. This is a local example for matching-factor compression, not a claim about a new matchgate identity, an end-to-end physical compilation of the example, or a lower bound against all weighted representations.

<details>
<summary>Independent exact deletion checker (n=3,…,64; all 1,984 entries checked for support)</summary>

~~~js
function sig(n,ladder) {
 const N=2*n, A=Array(N).fill(0n), bit=i=>1n<<BigInt(i);
 const edge=(a,b)=>{A[a]|=bit(b);A[b]|=bit(a)};
 for(let i=0;i<n-1;i++){edge(2*i,2*i+2);edge(2*i+1,2*i+3);}
 for(let i=0;i<n;i++)if(ladder||i===0||i===n-1)edge(2*i,2*i+1);
 const memo=new Map([[0n,1n]]);
 function count(m) {
  if(memo.has(m))return memo.get(m);
  let u=0;while(!(m&bit(u)))u++;
  let p=m^bit(u), sum=0n;
  for(let v=u+1;v<N;v++)if(p&A[u]&bit(v))sum+=count(p^bit(v));
  memo.set(m,sum);return sum;
 }
 return Array.from({length:16},(_,s)=>count(((1n<<BigInt(N))-1n)^BigInt(s)));
}
let f=[0n,1n]; for(let i=2;i<=65;i++)f[i]=f[i-1]+f[i-2];
for(let n=3;n<=64;n++){
 const c=sig(n,false),l=sig(n,true);
 for(let s=0;s<16;s++)if((c[s]>0n)!==(l[s]>0n))throw Error('support');
 if(c[0]!==2n || c[3]!==1n || c[12]!==1n || c[15]!==1n)throw Error('cycle');
 if(l[0]!==f[n+1] || l[3]!==f[n] || l[12]!==f[n-1] || l[15]!==f[n-1])throw Error('ladder');
 if(l[3]===l[12] || l[0]*l[15]===2n*l[3]*l[12])throw Error('separation');
}
console.log('1984 entries in 124 signatures');
~~~

</details>

## When nonconstant matching weights do not break the three-state quotient

The previous ladder example rules out absorbing arbitrary local counting signatures into unary factors. There is a useful exact exception at the stage where private slots have already been projected and the residual factors forbid exactly one binary pair.

Let a binary factor M have three positive integer entries and one zero at the forbidden pair. Call the two *nonforbidden individual values* x and y, so the forbidden pair is (1−x,1−y). Put b=M(x,y), r=M(1−x,y), c=M(x,1−y). On all four assignments, its value is
`(1/b) U(u)V(v) 1[(u,v) is allowed]`,
where U(x)=V(y)=b, U(1−x)=r, V(1−y)=c. This holds simply by evaluating the three allowed entries. Multiplying unary factors at each vertex and retaining a common denominator removes all pairwise weights without changing any veto. When multiple physical factors yield the same veto, absorb **every** factor's weights before deduplicating the veto list.

The classes of equal signed incidence still have the same three states. With unary integer weights U_i on the vertices of a class, their weights now become
`all zero = product_i U_i(0)`,
`all one = product_i U_i(1)`, and
`mixed = product_i (U_i(0)+U_i(1)) − all zero − all one`.
The last identity expands the independent product and removes precisely the two constant assignments. No two variables in the same class interact; between classes only the realized value sets matter. The previous quotient algorithm therefore counts exactly with the same three states and the same induced-width bound in arithmetic operations, even when **none** of the edge multiplicities are assumed uniform. Divide by the common denominator after summing. The argument applies when a private projection actually produces such factors; it neither claims that all matching signatures have this support nor removes the need to recover it.

A sharp limitation for unrestricted positive pair factors: take a complete bipartite graph with two classes of r vertices and put weights `(1,1,1,2)` on every edge (11 has weight 2). The joint weight of assignments having i and j ones is 2^(ij). Thus all r+1 populations have independent response vectors to exterior assignments of the other class: the matrix with entries 2^(ij) for 0 <= i,j <= r is Vandermonde on the distinct numbers 2^i. No linear summary with fewer than r+1 states can reproduce these exact responses for all pinned exterior populations. At fixed r this is not a hardness claim; it distinguishes the single-veto support case from the unrestricted weighted case.

<details>
<summary>Exact integer checker: 400 signed systems and 400 nonuniform complete bipartite systems</summary>

~~~js
function direct(n,E) {
 let z=0n;
 for(let a=0;a<2**n;a++){
  let p=1n;for(let [u,v,M] of E)p*=M[2*((a>>u)&1)+((a>>v)&1)];
  z+=p;
 } return z;
}
function compressed(n,E) {
 const W=Array.from({length:n},()=>[1n,1n]),I=Array.from({length:n},()=>new Set());
 let den=1n;
 for(const [u,v,M] of E) {
  const z=M.indexOf(0n), x=(z>>1)^1, y=(z&1)^1;
  if(u===v || z<0 || M.filter(t=>!t).length!==1)throw Error('not a veto');
  const b=M[2*x+y];
  den*=b;W[u][x]*=b;W[u][x^1]*=M[2*(x^1)+y];W[v][y]*=b;W[v][y^1]*=M[2*x+(y^1)];
  I[u].add([v,x^1,y^1].join(':'));I[v].add([u,y^1,x^1].join(':'));
 }
 const D=new Map(), cls=[];
 for(let u=0;u<n;u++){
  let k=[...I[u]].sort().join(';');
  if(!D.has(k))D.set(k,[D.size,1n,1n,1n]);
  const a=D.get(k);cls.push(a[0]);a[1]*=W[u][0];a[2]*=W[u][1];a[3]*=W[u][0]+W[u][1];
 }
 const G=[...D.values()].map(([,p,q,t])=>[0n,p,q,t-p-q]), S=[];
 let z=0n;
 function walk(i,p) {
  if(i===G.length) {
   for(const [u,v,M] of E){const k=M.indexOf(0n);if((S[cls[u]]&(1<<(k>>1)))&&(S[cls[v]]&(1<<(k&1))))return;}
   z+=p;return;
  } for(let j=1;j<=3;j++)if(G[i][j]){S[i]=j;walk(i+1,p*G[i][j]);}
 }
 walk(0,1n);if(z%den)throw Error('denominator');return [z/den,G.length];
}
let seed=1977;
const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)|0)>>>8)%n;
const mat=k=>Array.from({length:4},(_,i)=>i===k?0n:BigInt(1+rand(31)));
for(let t=0;t<400;t++){
 const n=2+rand(7),E=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
  for(let k=0;k<4;k++)if(!rand(5)){E.push([i,j,mat(k)]);if(!rand(4))E.push([i,j,mat(k)]);}
 if(compressed(n,E)[0]!==direct(n,E))throw Error('signed test');
}
for(let t=0;t<400;t++){
 const r=2+rand(4),s=2+rand(4),k=rand(4),E=[];
 for(let i=0;i<r;i++)for(let j=0;j<s;j++)E.push([i,r+j,mat(k)]);
 const [z,g]=compressed(r+s,E);
 if(z!==direct(r+s,E)||g!==2)throw Error('nonuniform twin test');
}
console.log('800 exact weighted checks');
~~~

</details>

## A nonuniform single-veto factor recovered from physical columns

The weighted-veto condition above is attained with unit-weight physical selections. Take K2,3 with terminal side a0,a1,a2 and opposite side b0,b1. Delete edge a0–b1. At each terminal leave one deletion port, fixing any unused singleton slots to their inactive values. There is also an unused singleton at b1, fixed inactive. Part sizes force exactly one terminal deletion. Deleting a0 leaves K2,2 and gives two matchings. After deleting a1 or a2, the sole remaining neighbor of a0 forces its edge, and the other edge is unique. The signature on single deletions is therefore (2,1,1).

Taking the port at a0 private and projecting it gives the binary table (2,1,1,0) on a1,a2: one veto and genuinely unequal weights. The support is indistinguishable from that of the corresponding K2,3 factor. In particular with two external bits all gates prefer (0,0), but counting them by assigning every allowed row the same multiplicity will be wrong. The preceding unary rescaling applies directly.

For the physical test use one positive ternary Exact-One row per degree-at-most-three vertex, padded with singleton slots, and run the pinned passive compiler. Recover positive edges and slots with length-seven closure from the cycle and target bits only. In each five-vertex component the only degree-one vertex identifies a0, its bipartition identifies the other two terminals, and the two boundary slots at a0 are symmetric when one is fixed inactive. The checker conditions the recovered factors and enumerates each component's internal bits independently, not using inferred matching counts. On 1, 2, 4, 8, 16, and 32 blocks it verifies all eight boundary patterns per block, 504 comparisons total, up to 7,367 physical columns. The benchmark concerns this family with independent blocks and permitted boundary pins, not arbitrary graph recognition or an end-to-end speed comparison.

<details>
<summary>Reproducible physical check</summary>

Use the earlier definitions of bits, passive, propagate, affine (with its optional seeds), scc, binary, factors, and factorGraph. Outputs are blocks, columns, and tested boundary patterns.

~~~js
function trial(r) {
 const N=5*r, F=Array.from({length:N},()=>[]);let next=0;
 for(let t=0;t<r;t++)for(let i=0;i<3;i++)for(let j=3;j<5;j++)if(i!==0||j!==4){F[5*t+i].push(next);F[5*t+j].push(next++);}
 for(const a of F)while(a.length<3)a.push(next++);
 const used=new Map(),mid=[];
 function take(i,S){for(const v of F[i])if(!S.has(v)){S.add(v);const k=used.get(v);
  if(k===undefined||take(k,S)){used.set(v,i);mid[i]=v;return true;}
 }return false;}
 F.forEach((a,i)=>{if(!take(i,new Set()))throw Error('centres');});
 const {b,c}=passive(F.map((a,i)=>{const [x,y]=a.filter(v=>v!==mid[i]);return [x,mid[i],y]}));
 const q=binary(c,b,7);if(q.fail)throw Error('unexpected contradiction');
 const {F:R,E,slots}=factorGraph(q);
 if(R.length!==N||E.length!==5*r)throw Error('recovery');
 const adj=R.map(()=>[]);for(const [a,b] of E){adj[a].push(b);adj[b].push(a);}
 const rem=new Set(R.map((_,i)=>i));let blocks=0;
 while(rem.size){
   const u=rem.values().next().value,C=[u],color=new Map([[u,0]]);rem.delete(u);
   for(const a of C)for(const d of adj[a])if(rem.delete(d)){C.push(d);color.set(d,1^color.get(a));}
   if(C.length!==5 || C.filter(a=>adj[a].length===1).length!==1)throw Error('block shape');
   const u0=C.find(a=>adj[a].length===1), marks=[u0,...C.filter(a=>a!==u0&&color.get(a)===color.get(u0))];
   if(marks.length!==3||marks.some(a=>!slots[a].length))throw Error('ports');
   const P=new Map(C.flatMap(a=>slots[a])), free=[...new Set(C.flatMap(a=>R[a].V).filter(v=>!P.has(v)))];
   for(let p=0;p<8;p++) {
    const W=new Map(P);
    marks.forEach((a,k)=>{if((p>>k)&1){const [v,d]=slots[a][0];W.set(v,1^d);}});
    let cnt=0;
    for(let s=0;s<2**free.length;s++){
     free.forEach((v,j)=>W.set(v,(s>>j)&1));
     if(C.every(a=>R[a].A.has(R[a].V.reduce((m,v,j)=>m|(W.get(v)<<j),0))))cnt++;
    }
    if(cnt!==[0,2,1,0,1,0,0,0][p])throw Error('physical conditional count '+p+' '+cnt);
   }
   blocks++;
 }
 if(blocks!==r)throw Error('components');
 return [r,c.length,8*blocks];
}
for(const r of [1,2,4,8,16,32])console.log(trial(r));
~~~

</details>

## Shared weighted-veto blocks on a physical complete bipartite network

Assign one bit to each vertex of a graph. On every edge put a copy of the preceding weighted-veto block, sharing the two exterior ports with its endpoints and keeping the private ports independent. For a pinned set S of vertices with bit one, an edge inside S makes the count zero. Otherwise exactly ∑_{v in S} deg(v) distinct edges meet S, each with one extension; each edge disjoint from S has two. Thus the count equals the weighted independence sum with a multiplier of 2^m and per-vertex activity 2^(-deg(v)), where m is the edge count. This is the consequence for this block of the preceding unary rescaling, not a new identity for independence polynomials.

For K(r,s), any allowed assignment has at least one all-zero side. Summing over the other side gives (1+2^s)^r and (1+2^r)^s, respectively. Their common all-zero assignment has weight 2^(rs). The total is the sum of the first two quantities minus the third.

For r,s at least three, the shared ports are recognizable as variables incident with more than two recovered ternaries, after passive compilation and length-seven closure. Remove these incidences temporarily. Edges between pairs of remaining rows are precisely the internal matching edges; their connected components recover the five-row blocks. The degree-one row locates the private port. Keep one of its two singleton pins free and constrain every other singleton to the inactive polarity. Recovered shared incidences reconstruct a simple complete bipartite graph. This identification relies on the stated incidence separation, and does not apply when external ports also occur exactly twice.

The exact check below compares the closed form against direct contraction of the **original recovered ternary factors plus their unary pins**, without substituting the inferred pair weights. It checks all four weights separately in 87 recovered blocks (348 conditioned comparisons). Smallest and largest instances have 1,837 and 5,927 physical columns; total counts are 946 and 1,378,016,770. The count is conditional on the specified singleton pins, not the unrestricted target count.

<details>
<summary>Shared-port compilation and exact count checker</summary>

Use the earlier bits, passive, propagate, affine with optional seeds, factors, scc, and binary definitions. In the earlier countAffine, add a second parameter pins (a map from representative to raw bit). After constructing its initial factor list, append one unary factor per entry, with `V:[v]` and `T:[x===0?1n:0n,x===1?1n:0n]` for entry `[v,x]`. Each output gives the two side sizes, physical columns, number of conditioned block comparisons, contraction width, and count.

~~~js
function sharedVeto(r,s) {
 const N=5*r*s,F=Array.from({length:N},()=>[]);let nv=r+s;
 for(let i=0;i<r;i++)for(let j=0;j<s;j++){
   const k=5*(i*s+j);
   for(let a=0;a<3;a++)for(let b=3;b<5;b++)if(a!==0||b!==4) {
     F[k+a].push(nv);F[k+b].push(nv++);
   }
   F[k+1].push(i);F[k+2].push(r+j);
 }
 for(const a of F)while(a.length<3)a.push(nv++);
 const used=new Map(),mid=[];
 function take(i,S){for(const v of F[i])if(!S.has(v)){S.add(v);const k=used.get(v);
  if(k===undefined||take(k,S)){used.set(v,i);mid[i]=v;return true;}
 }return false;}
 F.forEach((a,i)=>{if(!take(i,new Set()))throw Error('centres');});
 const {b,c}=passive(F.map((a,i)=>{const [x,y]=a.filter(v=>v!==mid[i]);return [x,mid[i],y]}));
 const q=binary(c,b,7);if(q.fail)throw Error('unexpected contradiction');
 const R=factors(q),inc=new Map(),adj=R.map(()=>[]),slots=R.map(()=>[]),shared=R.map(()=>[]);
 for(const [a,{V,A}] of R.entries()) {
  const d=[...Array(8).keys()].find(m=>A.size===3&&V.every((v,p)=>A.has(m^(1<<p))));
  if(V.length!==3||d===undefined)throw Error('not Exact-One');
  V.forEach((v,p)=>{if(!inc.has(v))inc.set(v,[]);inc.get(v).push([a,(d>>p)&1]);});
 }
 if(R.length!==N||inc.size!==q.variables.length)throw Error('factor recovery');
 for(const [v,I] of inc) {
   if(I.some(([,d])=>d!==I[0][1]))throw Error('inconsistent polarity');
   if(I.length===1)slots[I[0][0]].push([v,I[0][1]]);
   else if(I.length===2){const [a,b]=I.map(([i])=>i);adj[a].push(b);adj[b].push(a);}
   else for(const [a,d] of I)shared[a].push([v,d]);
 }
 const rem=new Set(R.keys()),pins=new Map(),edges=[];
 while(rem.size) {
   const u=rem.values().next().value,C=[u];rem.delete(u);
   for(const a of C)for(const d of adj[a])if(rem.delete(d))C.push(d);
   const privatePort=C.filter(a=>adj[a].length===1),ports=C.flatMap(a=>shared[a]);
   if(C.length!==5||privatePort.length!==1||ports.length!==2||slots[privatePort[0]].length!==2)throw Error('block shape');
   const free=slots[privatePort[0]][0][0], P=C.flatMap(a=>slots[a]).filter(([v])=>v!==free);
   P.forEach(([v,d])=>pins.set(v,d));
   const V=[...new Set(C.flatMap(a=>R[a].V).filter(v=>!pins.has(v)&&!ports.some(([x])=>x===v)))];
   for(let t=0;t<4;t++) {
     const W=new Map(P);ports.forEach(([v,d],j)=>W.set(v,d^((t>>j)&1)));
     let n=0;
     for(let p=0;p<2**V.length;p++){
       V.forEach((v,j)=>W.set(v,(p>>j)&1));
       if(C.every(a=>R[a].A.has(R[a].V.reduce((m,v,j)=>m|(W.get(v)<<j),0))))n++;
     }
     if(n!==[2,1,1,0][t])throw Error('block weight');
   }
   edges.push(ports.map(([v])=>v));
 }
 const endpoints=new Set(edges.flat()), test=edges[0][0], other=new Set(), uniq=new Set();
 for(const [a,b] of edges){if(a===test)other.add(b);if(b===test)other.add(a);uniq.add([a,b].sort((a,b)=>a-b).join(':'));}
 const rs=[other.size,endpoints.size-other.size].sort((a,b)=>a-b);
 if(String(rs)!==String([r,s].sort((a,b)=>a-b))||uniq.size!==r*s||
    edges.some(([a,b])=>other.has(a)===other.has(b)))throw Error('not complete bipartite');
 const pow=(a,b)=>BigInt(a)**BigInt(b);
 const expect=pow(1n+pow(2,s),r)+pow(1n+pow(2,r),s)-pow(2,r*s);
 const got=countAffine(q,pins);
 if(got.value!==expect)throw Error('physical total '+got.value+' != '+expect);
 return [r,s,c.length,4*edges.length,got.width,String(got.value)];
}
for(const [r,s] of [[3,3],[3,4],[4,4],[4,5],[5,6]]) console.log(sharedVeto(r,s));
~~~

</details>

## Recovering the same blocks when exterior ports have degree two

The incidence cutoff above is sufficient but not necessary for this particular block. After affine closure, form the graph on ternary rows with an edge for each variable of incidence exactly two. Each promised block has a four-cycle on a1,b0,a2,b1 and a pendant row a0 attached to b0. Ignore incidences of size at least three while finding these cores; retain the variables themselves for reconstructing the projected graph.

Every exterior edge remaining in the row graph joins two distinct blocks at rows of type a1 or a2. Such edges form a matching on the rows, since each of these rows has only one exterior slot. A four-cycle crossing block boundaries cannot use just one exterior edge, because it could not return to its starting block. It cannot use three or more, since the exterior edges form a matching. With two, the cycle must alternate exterior and internal edges, but no internal edge joins two a-type rows. Hence every four-cycle is exactly the core of one block.

Of the four core rows, only b0 has an outside neighbor with two singleton variables: its pendant a0. The b1 row opposite it contributes its singleton pin. Keep one of a0's two slots free and pin the other, together with the b1 slot, inactive. Each neighbor of b0 on the cycle contributes its one non-core variable as an exterior port, even when that variable appears once or twice. This is a geometric recovery guarantee for loop-free promised compositions, not a recognizer theorem for arbitrary recovered formulas.

As a separate counting check, the projected two-bit weight matrix is M = [[2,1],[1,0]]. On an n-vertex path the count is the sum of the entries of M^(n-1); on an n-cycle it is tr(M^n), by expanding the matrix products over all bits. Since M² = 2M+I, both sequences obey the corresponding second-order recurrence. This counts assignments with the recovered pins in place, not the unrestricted target.

The checker reverses compiler input rows, then recovers the cores from the physical binary instance without a row map. It compares nine exact contractions of the original ternary factors plus pins against independent enumeration on the input network and recovered network. The path cases have degree-one and degree-two ports, the cycles only degree-two ports, and the final example also includes degree-three and degree-four ports. At twelve vertices the path has 27,720 and the cycle 39,202 extensions, with 2,337 and 2,527 physical columns respectively.

<details>
<summary>Exact physical checks with degree-two ports</summary>

Reuse the preceding bits, propagate, passive, affine, factors, scc, binary and pinned countAffine definitions.

~~~js
function compileVeto(n,edges) {
 const N=5*edges.length,F=Array.from({length:N},()=>[]);let nv=n;
 for(const [h,[i,j]] of edges.entries()){
   const k=5*h;
   for(let a=0;a<3;a++)for(let b=3;b<5;b++)if(a!==0||b!==4) {
     F[k+a].push(nv);F[k+b].push(nv++);
   }
   F[k+1].push(i);F[k+2].push(j);
 }
 for(const a of F)while(a.length<3)a.push(nv++);
 const used=new Map(),mid=[];
 function take(i,S){for(const v of F[i])if(!S.has(v)){S.add(v);const k=used.get(v);
  if(k===undefined||take(k,S)){used.set(v,i);mid[i]=v;return true;}
 }return false;}
 F.reverse();
 F.forEach((a,i)=>{if(!take(i,new Set()))throw Error('centres');});
 const {b,c}=passive(F.map((a,i)=>{const [x,y]=a.filter(v=>v!==mid[i]);return [x,mid[i],y]}));
 const q=binary(c,b,7);if(q.fail)throw Error('unexpected contradiction');
 return {q,columns:c.length};
}

function locateVeto(q) {
 const R=factors(q),inc=new Map(),adj=R.map(()=>new Map()),pol=R.map(()=>new Map());
 R.forEach(({V,A},i)=>{
  const d=[...Array(8).keys()].find(m=>A.size===3&&V.every((v,p)=>A.has(m^(1<<p))));
  if(V.length!==3||d===undefined)throw Error('not Exact-One');
  V.forEach((v,p)=>{const x=(d>>p)&1;
   if(!inc.has(v))inc.set(v,[]);
   if(inc.get(v).some(([j,y])=>y!==x))throw Error('polarity');
   inc.get(v).push([i,x]);pol[i].set(v,x);
  });
 });
 for(const [v,I] of inc)if(I.length===2){
  const [[a],[b]]=I;if(adj[a].has(b))throw Error('parallel row edges');
  adj[a].set(b,v);adj[b].set(a,v);
 }
 const cores=new Map();
 for(let a=0;a<R.length;a++)for(const b of adj[a].keys())for(const c of adj[b].keys())
  if(c!==a)for(const d of adj[c].keys())if(d!==b&&adj[d].has(a)){
   const key=[a,b,c,d].sort((x,y)=>x-y).join(':');cores.set(key,[a,b,c,d]);
  }
 const cover=new Set(),pins=new Map(),edges=[];
 for(const C of cores.values()){
  const S=new Set(C),out=i=>R[i].V.filter(v=>!inc.get(v).some(([j])=>j!==i&&S.has(j)));
  const anchor=C.flatMap(i=>[...adj[i]].filter(([j])=>!S.has(j)&&R[j].V.filter(v=>inc.get(v).length===1).length===2).map(([j,v])=>[i,j,v]));
  if(anchor.length!==1)throw Error('anchor');
  const [[b,a,join]]=anchor,k=C.indexOf(b);
  for(const i of C.concat(a)){if(cover.has(i))throw Error('overlap');cover.add(i);}
  const one=L=>{if(L.length!==1)throw Error('expected single port');return L[0];};
  const b1=C[(k+2)%4],side=[C[(k+1)%4],C[(k+3)%4]];
  const e=side.map(i=>one(out(i)));
  if(one(out(b))!==join||e[0]===e[1])throw Error('port layout');
  const p=one(out(b1)),[free,inactive]=R[a].V.filter(v=>v!==join);
  if([p,free,inactive].some(v=>inc.get(v).length!==1))throw Error('non-private slot');
  pins.set(p,pol[b1].get(p));pins.set(inactive,pol[a].get(inactive));edges.push(e);
 }
 if(cover.size!==R.length||inc.size!==q.variables.length)throw Error('not fully recognized');
 return {edges,pins};
}
function bruteVeto(edges){
 const V=[...new Set(edges.flat())],ix=new Map(V.map((v,i)=>[v,i]));let count=0n;
 for(let s=0;s<2**V.length;s++){
  let w=1n;
  for(const [u,v] of edges){const a=(s>>ix.get(u))&1,b=(s>>ix.get(v))&1;
   if(a&&b){w=0n;break;}if(!a&&!b)w*=2n;
  }
  count+=w;
 }
 return count;
}
function testDegreeTwo(n,E){
 const {q,columns}=compileVeto(n,E),{edges,pins}=locateVeto(q),got=countAffine(q,pins);
 const want=bruteVeto(E);
 if(got.value!==want||bruteVeto(edges)!==want||edges.length!==E.length)throw Error('count');
 const deg=E=>{const D=new Map();for(const v of E.flat())D.set(v,(D.get(v)??0)+1);return [...D.values()].sort((a,b)=>a-b).join(':');};
 if(deg(edges)!==deg(E))throw Error('degrees');
 return [n,E.length,columns,got.width,String(want)];
}
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i));
for(const n of [3,4,8,12]){
 console.log('path',testDegreeTwo(n,seq(n-1,i=>[i,i+1])));
 console.log('cycle',testDegreeTwo(n,seq(n,i=>[i,(i+1)%n])));
}
console.log('mixed',testDegreeTwo(10,[[0,1],[1,2],[2,0],[0,3],[0,4],[2,5],[5,6],[6,7],[7,2],[8,9]]));
~~~

</details>

## Hardness of exact counts in an always-feasible, unconditioned subfamily

Leave **all three singleton variables** of the same five-row block free. With exterior bits fixed, selected internal edges form a matching. A row selected by an exterior bit is deleted. Every unmatched surviving row must have a singleton selected: a0 has two choices and b1 has one; all other rows must be matched. The four counts are 4, 3, 3, 1, giving the symmetric matrix M = [[4,3],[3,1]]. The short exhaustive check below also verifies the entries.

Use one such block for each edge of a loop-free simple graph, sharing the exterior variables at each vertex. By the existing parsimonious passive compiler, the **unconditioned** physical target count is the sum over vertex assignments of the product of the M entries at the edges. This is a unit-weight count of physical selections for the actual target; there is no query fixing any recovered singleton. Omit isolated vertices from the compiler and restore their independent factor of two. Since all four entries of M are positive, feasibility on this family is trivial. Nevertheless the rank is two, so hardness for the projected partition function agrees with the [Bulatov–Grohe classification](https://www.cs.ox.ac.uk/publications/publication27-abstract.html).

Here an explicit reduction only needs positive-length paths and rational interpolation. Let G have m edges. Replacing each edge by a k-edge path with private internal vertices realizes M^k, by summing those path bits. Write M^k = a_k M + b_k I, starting with (a_1,b_1)=(1,0) and using (a_(k+1),b_(k+1))=(5 a_k+b_k,5 a_k), since M²=5M+5I. All a_k are positive. The ratios b_k/a_k for k=1,...,m+1 are distinct: a repeat would make two different powers proportional, forcing (λ_-/λ_+)^(l-k)=1 for the eigenvalues λ_±=(5±3√5)/2; their ratio has absolute value strictly below one.

Let P(x) be the partition function on G with edge matrix M+xI. It is a polynomial of degree at most m. The physical query at length k gives a_k^m P(b_k/a_k), with a separate factor for original isolated vertices if present. Recover P(-1) by exact interpolation. Crucially, M-I = 3[[1,1],[1,0]], so P(-1)/3^m is exactly the number of independent sets of G without those isolates. Query size uses O(m²) blocks at the largest k. The interpolation and integer bit sizes are polynomial. Thus exact unconditioned physical counting is #P-hard under polynomial-time Turing reductions even on this promised, always-feasible family; this says nothing about decision hardness or P versus NP. The contribution here is the explicit realization by these physical targets, not a new interpolation method or partition-function dichotomy.

The checker evaluates 23 unconditioned physical targets across paths, a triangle, a star, a cycle with a leaf, and a disconnected graph with an isolated vertex. All five interpolated counts agree with independent-set enumeration. The largest query has 6,307 physical columns. The checker uses affine, with the optional seed list as in binary closure, and the original countAffine with no extra pins.

<details>
<summary>Exact interpolation from physical counts</summary>

Reuse compileVeto from the preceding section, and bits, propagate, passive, affine, factors, scc, binary and countAffine.

~~~js
function freeSignature(){
 const E=[[0,3],[1,3],[1,4],[2,3],[2,4],[0],[0],[4]];
 return Array.from({length:4},(_,t)=>{
  let w=0;
  for(let m=0;m<2**E.length;m++){
   const d=[0,t&1,t>>1,0,0];
   E.forEach((I,i)=>{if((m>>i)&1)for(const v of I)d[v]++;});
   if(d.every(x=>x===1))w++;
  }
  return w;
 });
}
function stretch(n,E,k){
 const T=[];
 for(const [u,v] of E){
  let a=u;
  for(let j=1;j<k;j++){T.push([a,n]);a=n++;}
  T.push([a,v]);
 }
 return {n,T};
}
function fromPhysical(n,E){
 const m=E.length,S=[];let a=1n,b=0n,cols=0;
 for(let k=1;k<=m+1;k++){
  const G=stretch(n,E,k),p=compileVeto(G.n,G.T),out=countAffine(p.q);
  if(out.value===null)throw Error('width exceeds checker budget');
  cols=Math.max(cols,p.columns);S.push({a,b,z:out.value});
  [a,b]=[5n*a+b,5n*a];
 }
 const abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;};
 let N=0n,D=1n;
 for(const x of S){
  let p=x.z,q=1n;
  for(const y of S)if(y!==x){p*=-(y.a+y.b);q*=x.b*y.a-y.b*x.a;}
  if(q===0n)throw Error('duplicate abscissa');
  [N,D]=[N*q+D*p,D*q];const g=gcd(N,D);N/=g;D/=g;
 }
 D*=3n**BigInt(m);
 if(N%D!==0n)throw Error('nonintegral interpolation');
 const isolated=n-new Set(E.flat()).size;
 return {value:(N/D)<<BigInt(isolated),queries:S.length,cols};
}
function bruteIndependent(n,E){
 let count=0n;
 for(let s=0;s<2**n;s++)if(E.every(([a,b])=>!((s>>a)&1)||!((s>>b)&1)))count++;
 return count;
}
if(String(freeSignature())!=='4,3,3,1')throw Error('local signature');
const cases=[
 [3,[[0,1],[1,2]]],
 [3,[[0,1],[1,2],[0,2]]],
 [5,[[0,1],[0,2],[0,3],[0,4]]],
 [5,[[0,1],[1,2],[2,3],[3,0],[3,4]]],
 [6,[[0,1],[1,2],[0,2],[3,4]]]
];
for(const [n,E] of cases){
 const result=fromPhysical(n,E),want=bruteIndependent(n,E);
 if(result.value!==want)throw Error('independent sets');
 console.log(n,E.length,result.queries,result.cols,String(result.value));
}
~~~

</details>

## Exact hardness does not rule out efficient approximation on that family

For the unconditioned block network above, the vertex-bit distribution has edge matrix M = [[4,3],[3,1]]. Even on simple graphs of unbounded degree, the heat-bath sampler contracts uniformly, including after any subset of the vertex bits has been fixed. This is a model-specific verification of the standard [Dobrushin influence condition](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/dobrushin-conditions-and-systematic-scan/01B3E931E0C9DDE75DA9D77F1CA74FF5).

At a vertex of degree d, changing a single neighbor from zero to one replaces the conditional odds of one from 3t/4 to t/3, where t is the product of the other d−1 neighbor factors and t ≤ (3/4)^(d−1). The difference of conditional probabilities is
`(5t/12)/((1+3t/4)(1+t/3))`, at most 5t/12. The sum of the influences at the vertex is therefore at most
`(5/12) d (3/4)^(d−1) ≤ 45/64`: the maximum of the sequence without the factor 5/12 is 27/16 at d=3,4, as follows from the ratio of successive terms. An isolated vertex has zero influence. Boundary pins merely fix some neighbors, and do not increase the same bound computed with the original degree. The simple-graph hypothesis ensures each changed neighbor changes only one edge factor.

For clarity, couple two systematic scans with the same uniform random choice on each update, one chain starting in equilibrium. If the maximum coordinate disagreement probability at the beginning of a sweep is p, each updated coordinate has disagreement probability at most (45/64)p. During the sweep no coordinate exceeds p, so by its end all coordinates satisfy the stronger bound. After s sweeps the total variation error is at most `n (45/64)^s`, by a union bound. Positive entries give full support on the unfixed coordinates. Each single-site update preserves the conditional equilibrium, so the deterministic scan also preserves it.

To estimate the partition function Z, let p_i be the probability that vertex i is zero conditioned on all previous vertices being zero. The odds of one are at most one for every neighbor assignment, so p_i ≥ 1/2, even after averaging. The all-zero configuration has weight 4^m, giving `Z = 4^m / product_i p_i`. Estimate each p_i with independent runs of the pinned sampler whose total variation error is O(ε/n), and take O(n² ε^(-2) log(n/δ)) runs per vertex to bound all sampling errors at once by O(ε/n) with probability 1−δ (Hoeffding and a union bound). For example, taking final errors at most ε/(16n) makes the accumulated error in log Z at most ε/4 for 0<ε<1. Rational transition probabilities use powers of small integers with O(d) bits; they can be sampled to polynomial precision, with the cumulative rounding error included in the total variation budget. This is a fully polynomial randomized approximation scheme on the same promised physical family: recover the underlying graph as above, or use its supplied construction; isolated vertices omitted by the compiler contribute only if estimating the original augmented graph. It does not approximate general physical targets or compute exact counts. No contradiction with the preceding reduction: interpolation requires exact values and uses signed coefficients.

The following exact arithmetic checks the influence formula up to degree 96 and the telescoping identity and nonrare conditionals for all 1,024 labeled simple graphs on five vertices. The approximation guarantee is analytic; these are not mixing-time simulations.

<details>
<summary>Exact checks of local influences and normalization</summary>

~~~js
function exactInfluence(deg,j){
 const a=3n**BigInt(deg-1-j),b=4n**BigInt(deg-1-j)*3n**BigInt(j);
 return [5n*a*b,(4n*b+3n*a)*(3n*b+a)];
}
let checks=0;
for(let d=1;d<=96;d++){
 const [top,bottom]=exactInfluence(d,0);
 if(64n*BigInt(d)*top>45n*bottom)throw Error('row sum');
 for(let j=0;j<d;j++){
  const [a,b]=exactInfluence(d,j);
  if(a*bottom>top*b)throw Error('not monotone');
  checks++;
 }
}
function testTelescoping(n,E){
 const W=Array(n+1).fill(0n);
 for(let t=0;t<2**n;t++){
  let z=1n;
  for(const [a,b] of E)z*=BigInt([4,3,3,1][((t>>a)&1)+2*((t>>b)&1)]);
  for(let k=0;k<=n;k++){if(t&((1<<k)-1))break;W[k]+=z;}
 }
 let A=1n,B=1n;
 for(let k=0;k<n;k++){
  if(2n*W[k+1]<W[k])throw Error('rare zero');
  A*=W[k+1];B*=W[k];
 }
 if(W[0]*A!==4n**BigInt(E.length)*B)throw Error('telescoping');
 return W[0];
}
let graphs=0;const pairs=[];
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)pairs.push([i,j]);
for(let t=0;t<2**pairs.length;t++){
 const G=pairs.filter((_,i)=>(t>>i)&1);
 if(testTelescoping(5,G)<=0n)throw Error('support');
 graphs++;
}
console.log({checks,graphs});
~~~

</details>

## Deterministic approximation by charging for branching

For the unconditioned M-network one can remove randomization, without a maximum-degree bound. The recursion and logarithmic degree charge are instances of [correlation-decay methods for two-spin systems](https://arxiv.org/abs/1109.0604). Here a direct absolute-error bound suffices for the particular matrix, including all unary factors introduced by the recursion.

Represent each unary weight by the ratio w_v of its weights at one and zero. Initially it is one, and fixing a vertex multiplies the ratios of its remaining neighbors by 3/4 or 1/3, so every ratio stays in (0,1]. For the marginal odds R_v, delete v and order its current neighbors. The ratio of the two partition functions for v=1 and v=0 telescopes by switching the incident weight at one neighbor at a time. At the step for u, earlier neighbors carry the factors corresponding to v=1, later ones carry those for v=0, and u has not had either installed. Writing x_i for u's odds in that subproblem gives exactly
`R_v = w_v product_i g(x_i)`, with `g(x)=(3+x)/(4+3x)`.
This follows by summing the switched neighbor over zero and one in the two versions of that step. The subproblems may differ even when their graphs coincide; the unaries must be kept distinct.

The map sends [0,1]^d into [0,(3/4)^d]. Its partial derivatives have absolute values at most `(3/4)^d · 5/12`, since `|g'(x)/g(x)|=5/((3+x)(4+3x))≤5/12` on this interval. At a node with d>0 branches charge `ell=max(1,ceil(log2 d))` units of budget. For every integer d≥1,
`d (5/12) (3/4)^d · 2^(ell/4) ≤ 1`.
To see this, replace `2^ell` by its upper bound `2d`. Check d=1,...,4 by raising to the fourth power. The resulting upper bound before taking its fourth power decreases for d≥4, since its successive ratio is at most `(3/4)(5/4)^(5/4)<1`.

At a nonpositive budget return zero; otherwise recurse with budget L−ell, returning the unary ratio exactly if there are no children. The preceding derivative bound and induction give absolute error at most `2^(-L/4)` for the odds; the base is valid because the true odds are at most one. A node at spent budget s has mass `2^(-s)`, and its children's total mass does not exceed its own since d≤2^ell. At each depth there are at most `2^L` nodes with positive remaining budget, each depth consumes at least one unit, and frontier leaves contribute at most an additional factor n. Thus using high degree does not turn the depth cutoff into quasipolynomial work. Ratios and truncated evaluations can use exact rational arithmetic: numerator and denominator bit lengths grow additively over the polynomial-sized recursion tree, up to a polynomial overhead for the unary factors.

Still conditioning successively on zero, write the normalization as `Z=4^m product_i (1+R_i)`; these R_i are the successive conditional odds of one. On nonnegative inputs log(1+x) is 1-Lipschitz, so choosing `L=ceil(4 log2(2n/epsilon))` gives error at most epsilon/2 in log Z, hence a relative epsilon approximation for 0<epsilon<1. This gives a deterministic FPTAS on the same promised physical family that is #P-hard to count exactly. It does not apply to arbitrary block signatures or general physical targets.

The checker compares 5,120 fully expanded odds from the recursion with direct enumeration and 40,960 truncations with the analytic error bound, across every labeled simple graph on five vertices and a fixed pattern of nonuniform unary weights for each graph. The finite degree inequality is checked with exact integers; ratio checks use floating point with a tolerance.

<details>
<summary>Verification of the degree charge and the truncated marginal recursion</summary>

~~~js
for(let d=1n;d<=4n;d++){
 const num=5n*d*3n**d,den=12n*4n**d;
 if(2n*d*num**4n>den**4n)throw Error('finite contraction');
}
if(3n**4n*5n**5n>=4n**9n)throw Error('tail ratio');
function recursion(V,E,W,v,L){
 if(L<=0)return 0;
 let U=E.filter(e=>e.includes(v)).map(e=>e[0]===v?e[1]:e[0]);
 let rest=V.filter(u=>u!==v),G=E.filter(e=>!e.includes(v));
 let A=W.slice(),R=W[v], cost=Math.max(1,Math.ceil(Math.log2(U.length)));
 U.forEach(u=>{A[u]*=3/4;});
 for(const u of U){
  A[u]=W[u];const x=recursion(rest,G,A,u,L-cost);
  R*=(3+x)/(4+3*x);A[u]=W[u]/3;
 }
 return R;
}
function direct(n,E,W,v){
 let a=0,b=0;
 for(let t=0;t<2**n;t++){
  let z=1;
  for(let i=0;i<n;i++)if(t&(1<<i))z*=W[i];
  for(const [x,y] of E)z*=[4,3,3,1][((t>>x)&1)+2*((t>>y)&1)];
  if(t&(1<<v))a+=z;else b+=z;
 }
 return a/b;
}
const edges=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)edges.push([i,j]);
let exact=0,stopped=0,poly=0;
for(let t=0;t<2**edges.length;t++){
 const V=[0,1,2,3,4], E=edges.filter((_,k)=>(t>>k)&1);
 const W=V.map(i=>[1,3/4,1/3][(t+i)%3]);
 for(const v of V){
  const want=direct(5,E,W,v);
  if(Math.abs(recursion(V,E,W,v,20)-want)>1e-12)throw Error('ratio');
  exact++;
  for(let L=1;L<=8;L++){
   const err=Math.abs(recursion(V,E,W,v,L)-want);
   if(err>2**(-L/4)+1e-12)throw Error('budget bound');
   stopped++;
  }
 }
}
console.log({exact,stopped});
~~~

</details>

## Decision hardness even when three-use variables are far apart

The preceding always-feasible family does not probe decision hardness. A different construction tests a tempting criterion: can merely separating the branching variables make the decision problem easy? In a positive Exact-One system with every variable used in at most three rows, call a variable three-use if it occurs in three rows. Measure distance by a hop between two variables in the same row (half their distance in the incidence graph).

The equality cell uses four Exact-One rows
`(x,a,b), (y,c,d), (a,c,e), (b,d,e)`.
Its five private variables are the edges of K4 minus the edge between the rows holding x and y. With endpoint bits zero the internal graph has two perfect matchings. With both bits one the two endpoint rows are deleted and the e-edge is the only matching. With differing bits three rows remain, which cannot be matched. Thus its signature is (2,0,0,1), and it transmits either Boolean value with no external pins. The distance from x to y is three hops. Concatenating L cells transmits equality over distance 3L, using fresh internal variables throughout.

Start from positive One-in-Three SAT ([Schaefer's original paper](https://doi.org/10.1145/800133.804350)). Give each occurrence its own leaf variable. For an original variable with k≥2 occurrences make a separate k-vertex backbone path. Connect each occurrence leaf to its corresponding backbone vertex. Replace every backbone edge and every leaf attachment by a chain of L equality cells. For k=1 no wire is needed. Original rows refer only to their own leaf copies. The only three-use variables are internal backbone vertices, and any walk from one to a distinct three-use variable must first traverse a whole wire, since wires have no side exits. Their distance is therefore at least 3L, even if an original row connects two leaves. All other variables occur at most twice. No two distinct rows share more than one variable, and every row still has three distinct variables.

The transformed system is satisfiable exactly when the original system is, by forward extension and backward equality. Distinct middle variables for passive compilation exist by Hall's condition: any t rows have 3t incidences, and each incident variable accounts for at most three, giving at least t neighbors. The earlier passive compiler therefore turns these systems into physical targets preserving feasibility, without extra conditioning queries. Construction size is linear in the original occurrence count times L. In particular any fixed spacing, or even L equal to the original occurrence count, preserves a polynomial reduction. This is a hardness statement for that spacing promise on the compiled Exact-One incidence structure, not for spacing in an arbitrary numerical/scan representation, and not a lower bound against all algorithms that use locality.

In nine checks, both the overlap property and spacing were checked again on the positive Exact-One rows recovered from actual physical instances after length-seven closure. Full contraction of the physical factors agreed with brute-force decision on the small source systems, including one unsatisfiable source at each length. At L=4 the tests reached 12,273 physical columns and minimum three-use distances of 12 or 25 hops. Exact counts vary with wire length because equality has two extensions at zero and one at one; only decision is preserved by the extension step.

<details>
<summary>Equality, source transformation, and physical recovery checks</summary>

Reuse bits, propagate, passive, affine with optional seeds, factors, scc, binary and countAffine.

~~~js
function separate(F,L){
 let n=0,Y=new Map(),W=F.map(row=>row.map(v=>{
  if(!Y.has(v))Y.set(v,[]);const x=n++;Y.get(v).push(x);return x;
 }));
 function link(x,y){
  for(let k=0;k<L;k++){
   const j=k+1===L?y:n++;
   const a=n++,b=n++,c=n++,d=n++,e=n++;
   W.push([x,a,b],[j,c,d],[a,c,e],[b,d,e]);
   x=j;
  }
 }
 for(const V of Y.values())if(V.length>1){
  const A=V.map(()=>n++);
  A.forEach((v,i)=>{link(v,V[i]);if(i)link(v,A[i-1]);});
 }
 return W;
}
function portDistance(F){
 const occ=new Map(), pairs=new Set();
 F.forEach((row,i)=>row.forEach(v=>{if(!occ.has(v))occ.set(v,[]);occ.get(v).push(i);}));
 const hi=[...occ].filter(([,a])=>a.length===3).map(([v])=>v);
 for(const [,a] of occ){
  if(a.length>3)throw Error('occurrence');
  for(let j=0;j<a.length;j++)for(let k=0;k<j;k++){
   const p=a[k]+':'+a[j];if(pairs.has(p))throw Error('row overlap');pairs.add(p);
  }
 }
 let distance=Infinity;
 for(const v of hi){
  const D=new Map([[v,0]]), Q=[v];
  for(const w of Q)for(const i of occ.get(w))for(const x of F[i])if(!D.has(x)){
   D.set(x,D.get(w)+1);Q.push(x);
  }
  for(const w of hi)if(v!==w&&D.has(w))distance=Math.min(distance,D.get(w));
 }
 return {distance,hi:hi.length};
}
function compileRows(F){
 const used=new Map(),mid=[];
 function take(i,S){for(const v of F[i])if(!S.has(v)){S.add(v);const k=used.get(v);
  if(k===undefined||take(k,S)){used.set(v,i);mid[i]=v;return true;}
 }return false;}
 F.forEach((a,i)=>{if(!take(i,new Set()))throw Error('centres');});
 return passive(F.map((a,i)=>{const [x,y]=a.filter(v=>v!==mid[i]);return [x,mid[i],y]}));
}
function directEO(F){
 const n=1+Math.max(...F.flat());
 for(let a=0;a<2**n;a++)if(F.every(V=>V.reduce((z,x)=>z+((a>>x)&1),0)===1))return true;
 return false;
}
function testEquality(){
 const T=[[0,2,3],[1,4,5],[2,4,6],[3,5,6]],A=[0,0,0,0];
 for(let s=0;s<128;s++)if(T.every(V=>V.reduce((w,x)=>w+((s>>x)&1),0)===1))A[s&3]++;
 if(String(A)!=='2,0,0,1')throw Error('equality signature');
}
testEquality();
const examples=[
 [[0,1,2],[0,2,3],[0,3,4],[0,4,5]],
 [[0,1,2],[0,1,3],[0,2,3],[1,2,3]],
 [[0,1,2],[0,2,3],[0,3,4],[0,4,5],[0,5,6]]
];
for(const F of examples)for(const L of [1,2,4]){
 const G=separate(F,L),P=portDistance(G);
 if(P.distance<3*L)throw Error('not separated');
 const {b,c}=compileRows(G),q=binary(c,b,7);
 if(q.fail)throw Error('unexpected closure refutation');
 const A=factors(q),inc=new Map(),H=A.map(({V,A})=>{
  const x=[...Array(8).keys()].find(m=>A.size===3&&V.every((v,p)=>A.has(m^(1<<p))));
  if(V.length!==3||x===undefined)throw Error('nonternary');
  V.forEach((v,p)=>{const d=(x>>p)&1;
   if(inc.has(v)&&inc.get(v)!==d)throw Error('sign');inc.set(v,d);
  });return V;
 });
 const Q=portDistance(H);
 if(H.length!==G.length||Q.distance!==P.distance||Q.hi!==P.hi)throw Error('recovery');
 const full=countAffine(q);
 if(full.value===null||(full.value>0n)!==directEO(F))throw Error('sat');
 console.log(F.length,L,G.length,c.length,P.hi,P.distance, String(full.value));
}
~~~

</details>

## A tractable boundary criterion: at most two shared bits per component

Distance between branching variables is not the useful parameter by itself. Here is a different criterion for the Exact-One residual, allowing either polarity per literal. Assume each row uses distinct variables. Remove all variables occurring three or more times from the row incidence graph. Form components from the remaining incidences of size at most two. A component's boundary is the set of removed variables present in its rows, counting a shared variable only once even if it occurs in several of those rows. If **every component has at most two distinct boundary variables**, feasibility is polynomial in the residual size, with no bound on the number, distance, or degrees of shared variables.

For each component and each assignment to its boundary, evaluate the shared literals. Reject immediately if any row already has two true literals. A row with exactly one true boundary literal is closed: every remaining literal there must be false. A row with none is open and needs exactly one true internal literal. Construct the following covering matching instance.

- For an internal variable occurring once, attach an optional leaf to its row if open. The leaf edge is used exactly when its literal is true.
- For a variable occurring twice with equal polarity, join the two rows if both are open. Using the edge makes both literals true; if either row is closed then both must be false.
- For opposite polarities, introduce a required vertex for the variable, adjacent to each of its open rows. Matching it to a row chooses which of the two literals is true. If neither row is open, it cannot be covered.

Require every open row and every opposite-polarity vertex to be covered. Every satisfying assignment induces such a matching, and conversely each matching specifies compatible internal truth values. Parallel edges cause no issue for decision. A covering matching is an ordinary perfect-matching query after making all optional leaves a clique and, if the total vertex count is odd, adding one more optional clique vertex. Indeed, unmatched vertices of a covering matching are all optional and even in number after the parity adjustment, so they can be paired. Conversely, delete the optional clique edges from a perfect matching. Use a standard polynomial matching algorithm, for example [Edmonds's maximum matching](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/paths-trees-and-flowers/08B492B72322C4130AE800C0610E0E21).

Each unsupported boundary assignment produces a clause of at most two literals: require at least one boundary bit to differ from that assignment. Reject an unsupported empty boundary outright. Solve the resulting 2-CNF; internal witnesses then glue because different components share only the boundary variables. This does not imply polynomial counting, nor does it rely on bipartiteness, uniform polarity, or physical distances. With three boundary variables the clause size need not be two: a single positive Exact-One row on three shared bits gives a relation that cannot be expressed as 2-CNF on those bits, since its three satisfying patterns have coordinatewise majority 000. In fact to force every variable in a source positive Exact-One formula to be shared, add copies of (x,a,b) with fresh a,b until its occurrence count reaches three. Each new row imposes no restriction on x. Now every original row is a separate three-boundary component, so the criterion with an unrestricted three variables per component would include the original NP-hard decision problem.

The checker compares 650 signed systems against direct truth assignment search (15,600 conditioned component queries, including 44 globally unsatisfiable systems). It also recovers the factors from six actual physical instances and invokes the matching reduction followed by 2-SAT; the largest has 1,655 physical columns. Its tiny matching oracle uses search for reproducibility, not as the polynomial matching algorithm in the proof.

<details>
<summary>Signed component and physical checks</summary>

Reuse bits, propagate, passive, affine with optional seeds, factors, scc, binary and countAffine. For physical tests also reuse compileRows from the previous section.

~~~js
// Literal [v,p] is active when raw bit v equals p.
function boundarySystem(F){
 const O=new Map();
 F.forEach((L,i)=>L.forEach(([v,p])=>{if(!O.has(v))O.set(v,[]);O.get(v).push([i,p]);}));
 const A=F.map(()=>[]),C=F.map(()=>[]),H=F.map(()=>[]);
 for(const [v,I] of O)if(I.length>=3)I.forEach(([i])=>H[i].push(v));
 else if(I.length===1)C[I[0][0]].push(I);
 else {const [[a],[b]]=I;A[a].push(b);A[b].push(a);C[a].push(I);}
 const V=[...O].filter(([,I])=>I.length>=3).map(([v])=>v), ids=new Map(V.map((v,i)=>[v,i]));
 const G=Array.from({length:2*V.length},()=>new Set()),T=G.map(()=>new Set()),seen=new Set();let trials=0,all=true;
 function imp(a,b){G[a].add(b);T[b].add(a);}
 for(const i of F.keys())if(!seen.has(i)){
  const L=[i];seen.add(i);
  for(const a of L)for(const b of A[a])if(!seen.has(b)){seen.add(b);L.push(b);}
  const B=[...new Set(L.flatMap(i=>H[i]))];
  if(B.length>2)throw Error('not promised');
  for(let m=0;m<2**B.length;m++){
   trials++;
   const S=new Map(B.map((v,k)=>[v,(m>>k)&1]));
   if(blockMatch(F,L,L.flatMap(i=>C[i]),S))continue;
   if(!B.length)all=false;
   const D=B.map((v,k)=>2*ids.get(v)+((m>>k)&1));
   if(D.length===1)imp(D[0],D[0]^1);
   if(D.length===2){imp(D[0],D[1]^1);imp(D[1],D[0]^1);}
  }
 }
 const K=scc(G,T);
 return [all&&V.every((v,i)=>K[2*i]!==K[2*i+1]),trials];
}
function blockMatch(F,L,I,S){
 const allowed=[],O=new Set();
 const E=(a,b)=>allowed.push([a,b]);
 for(const r of L){
  const c=F[r].filter(([v,p])=>S.get(v)===p).length;
  if(c>1)return false;
  if(c===1)O.add(r);
 }
 let nv=F.length;
 const W=new Set(L.filter(i=>!O.has(i)));
 for(const A of I){
  const [[r,p],[s,q]=[]]=A;
  if(A.length===1){if(W.has(r)){const i=nv++;E(r,i);}continue;}
  if(p===q){if(W.has(r)&&W.has(s))E(r,s);continue;}
  const i=nv++;W.add(i);
  if(W.has(r))E(r,i);if(W.has(s))E(s,i);
 }
 const adj=new Map([...W].map(v=>[v,[]]));
 for(const [a,b] of allowed){adj.get(a)?.push(b);adj.get(b)?.push(a);}
 // Only for the regression checker. Use general polynomial matching in production.
 function search(){
  if(!W.size)return true;
  const alive=b=>W.has(b)||!adj.has(b);
  let u=null,B=null;
  for(const a of W){const J=adj.get(a).filter(alive);if(!J.length)return false;
   if(B===null||J.length<B.length){u=a;B=J;if(B.length===1)break;}}
  W.delete(u);
  for(const b of B){const req=W.delete(b);if(search()){if(req)W.add(b);W.add(u);return true;}
   if(req)W.add(b);}
  W.add(u);return false;
 }
 return search();
}
function direct(F){
 const V=[...new Set(F.flatMap(R=>R.map(([v])=>v)))],I=new Map(V.map((v,i)=>[v,i]));
 const A=Array(V.length).fill(-1);
 function visit(k){
  if(F.some(R=>{const val=R.map(([v,p])=>A[I.get(v)]<0?-1:+(A[I.get(v)]===p));
   const hits=val.filter(x=>x===1).length;return hits>1||hits===0&&!val.includes(-1);}))return false;
  if(k===V.length)return true;
  A[k]=0;if(visit(k+1))return true;A[k]=1;if(visit(k+1))return true;A[k]=-1;return false;
 }
 return visit(0);
}
let seed=96153;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)|0;return ((seed>>>8)>>>0)%n;}
let tested=0,checks=0,no=0;
for(let t=0;t<650;t++){
 const choices=[[0,1],[1,2],[0,2],[0,1],[1,2],[0,2]],F=[];
 for(let h=0;h<6;h++){
  let a=3+3*h,b=a+1,c=a+2,[x,y]=choices[h];
  if(t&1)F.push([[x,rng(2)],[a,rng(2)],[b,rng(2)]],[[y,rng(2)],[a,rng(2)],[c,rng(2)]]);
  else F.push([[x,rng(2)],[y,rng(2)],[a,rng(2)]]);
 }
 const [got,k]=boundarySystem(F);
 if(got!==direct(F))throw Error('signed comparison');
 tested++;checks+=k;if(!got)no++;
}
console.log({tested,checks,no});
function physicalRows(h,contradict){
 const F=[];let nv=h;
 const fresh=()=>nv++;
 for(let i=0;i<h;i++){
  const j=(i+1)%h,a=fresh(),b=fresh(),c=fresh(),d=fresh(),e=fresh();
  F.push([i,a,b],[j,c,d],[a,c,e],[b,d,e]);
 }
 for(let i=0;i<h;i++){
  if(i===0||contradict&&i===1){
   const R=Array.from({length:5},()=>[]);
   for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)if(a!==0||b!==1){const v=fresh();R[a].push(v);R[b].push(v);}
   for(const a of [0,1]){const v=fresh();R[a].push(v);R[4].push(v);}
   R[4].push(i);F.push(...R);
  } else F.push([i,(i+1)%h,fresh()]);
 }
 return F;
}
for(const h of [3,5,8])for(const x of [false,true]){
 // Replace vetoes by unconstraining unary components for the satisfiable control.
 let F=physicalRows(h,x);
 if(x===false){
  F=F.filter(R=>!R.slice(0,2).every(v=>v<h));
  for(let i=1;i<h;i++)F.push([i,Math.max(...F.flat())+1,Math.max(...F.flat())+2]);
 }
 const {b,c}=compileRows(F),q=binary(c,b,7);
 if(q.fail)throw Error('refuted before matching');
 const R=factors(q).map(({V,A})=>{
  const d=[...Array(8).keys()].find(m=>A.size===3&&V.every((v,p)=>A.has(m^(1<<p))));
  if(V.length!==3||d===undefined)throw Error('nonternary');
  return V.map((v,p)=>[v,1^((d>>p)&1)]);
 });
 const [sat,tests]=boundarySystem(R);
 if(sat!==!x||(h<=5&&(countAffine(q).value>0n)!==sat))throw Error('physical');
 console.log(h,x,c.length,tests,sat);
}
~~~

</details>

## Recognizing when a matching interface of arbitrary arity reduces to 2-CNF

Consider a graph H with distinct designated terminal vertices T. A boundary assignment deletes some D ⊆ T; it is supported precisely when H-D has a perfect matching. This includes the previous Exact-One translation with no private single-occurrence variables, and with each boundary variable appearing once in the component on its own row. Opposite-polarity internal variables still give required subdivision vertices, not optional leaves. The local polarity merely determines which raw bit deletes the corresponding row. Without the assumptions on singleton variables and distinct terminals, the following characterization is not claimed.

The support, if nonempty, is a 2-CNF relation **if and only if** it is a cube of independent disjoint terminal pairs, with all remaining terminal bits fixed. For a feasible reference D, test each pair {u,v}⊆T for feasibility of D symmetric-difference {u,v}. The 2-CNF condition holds exactly when no terminal belongs to two of the feasible pairs. This takes at most one covering-matching query for D (require all nonterminals, make terminals optional), and one perfect-matching query per pair. If no reference exists use the constantly false relation. Allow parallel marked edges when adding the optional clique, so its artificial edges can be distinguished from original edges.

Two overlapping feasible pairs give an explicit obstruction: the coordinatewise majority of D and its two pair toggles differs from D only at their shared terminal. This has the wrong parity for a perfect matching. In contrast, the satisfying assignments of every 2-CNF are majority-closed: a clause of width at most two cannot be false in the majority unless some input falsified it.

For the converse, use the alternating-path argument for [matching delta-matroids](https://www.sciencedirect.com/science/article/pii/0166218X9290272C). Take a matching on H-D and one on H-E for another supported E. Their symmetric difference decomposes into alternating cycles and alternating paths, with the path endpoints exactly the terminals in D symmetric-difference E. Switching a single path therefore toggles its two terminals from D and gives another matching witness. If the feasible pairs from D are disjoint, this shows that **every** supported E differs from D by a union of those pairs. To see that **every union** occurs, inductively start from a feasible union A and compare its matching to that of D with just the next pair toggled. The two endpoints of the next pair are in the symmetric difference. Switching the path at either endpoint gives a supported setting, which was just proved to differ from D by a union of the prescribed pairs. The other endpoint of this path must therefore be the mate in the same pair. This adds exactly the desired pair to A. This proof works for any feasible reference, so the test is not a heuristic depending on the starting matching.

A fixed bit is a unary clause, and a pair contributes just equality or disequality relative to D. Thus such components can be glued by 2-SAT even when their interfaces contain arbitrarily many shared variables. They can also be mixed with the preceding two-boundary components that have private singleton variables. The weights need not be constant, but in this case they do factor. Give each edge a fixed positive weight and let W(D) sum the products of edge weights over matchings on H-D. For a cube union A not containing the pair p, compare a matching at D toggled by A with a matching at D toggled by just p. Switch the alternating path at one endpoint of p **between the two matchings**. The second endpoint must be its mate by the support theorem. The new pair of matchings belongs to the setting D toggled by A and p, and to D itself. This is a bijection: the union and symmetric difference of the two matchings are unchanged, so the same path switching is its inverse. Each edge occurs with unchanged total multiplicity, so the weight product is also unchanged. Hence
`W(D xor A) W(D xor p)=W(D xor A xor p) W(D)`.
Induction gives one scalar W(D) and one ratio W(D xor p)/W(D) per pair for the entire table. This is a structural factorization, not a way to compute those exact weights in polynomial time on arbitrary graphs.

The verification enumerates every labeled graph and every terminal set on five vertices (32,768 graph/terminal cases), compares the test from all 68,864 feasible references against full majority closure and exact support reconstruction, and checks a connected eight-terminal example. It also checks 14,055 weighted identities by exact integer arithmetic with nonuniform edge weights. The subset matching oracle in the small checker is exponential; in the algorithm above it is replaced by polynomial matching.

<details>
<summary>Exhaustive characterization check</summary>

~~~js
function weights(n,E){
 const A=Array.from({length:n},()=>[]);
 for(const [a,b] of E){const w=1n+BigInt((a+2)*(b+3)%7);A[a].push([b,w]);A[b].push([a,w]);}
 const C=new Map([[0,1n]]);
 function count(S){
  if(C.has(S))return C.get(S);
  const a=S&-S,i=31-Math.clz32(a),R=S^a;
  let z=0n;for(const [v,w] of A[i])if(R&(1<<v))z+=w*count(R^(1<<v));
  C.set(S,z);return z;
 }
 return D=>count(((1<<n)-1)^D);
}
function weightCube(D,P,count){
 let checks=0;
 for(let s=1;s<2**P.length;s++){
  let X=D,prod=1n,k=0n;
  for(let i=0;i<P.length;i++)if((s>>i)&1){X^=P[i];prod*=count(D^P[i]);k++;}
  if(count(X)*count(D)**(k-1n)!==prod)throw Error('weight factorization');
  checks++;
 }
 return checks;
}
function oracle(n,E) {
 const N=Array(n).fill(0);
 for(const [a,b] of E){N[a]|=1<<b;N[b]|=1<<a;}
 const memo=new Map([[0,true]]);
 function pm(S){
  if(memo.has(S))return memo.get(S);
  const a=S&-S,i=31-Math.clz32(a),R=S^a;
  let ok=false;
  for(let B=R&N[i];B&&!ok;B&=B-1)ok=pm(R^(B&-B));
  memo.set(S,ok);return ok;
 }
 const U=(1<<n)-1;
 return D=>pm(U^D);
}
function analyze(T,D,allowed){
 const ends=T.map(i=>1<<i),P=[];let used=0;
 for(let a=0;a<ends.length;a++)for(let b=0;b<a;b++){
  const p=ends[a]|ends[b];
  if(!allowed(D^p))continue;
  if(used&p)return {isPairCube:false};
  P.push(p);used|=p;
 }
 return {isPairCube:true,P};
}
function options(T,allowed){
 const V=[];
 for(let m=0;m<2**T.length;m++){
  const D=T.reduce((p,i,k)=>p|(((m>>k)&1)<<i),0);
  if(allowed(D))V.push(D);
 }
 return V;
}
let tests=0,fromBaseline=0,nonCube=0,weighted=0;
const n=5,all=[];
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)all.push([i,j]);
for(let g=0;g<2**all.length;g++){
 const E=all.filter((_,k)=>(g>>k)&1),allowed=oracle(n,E),count=weights(n,E);
 for(let b=0;b<2**n;b++){
  tests++;
  const T=Array.from({length:n},(_,i)=>i).filter(i=>(b>>i)&1);
  const V=options(T,allowed),W=new Set(V);
  const majority=V.every(x=>V.every(y=>V.every(z=>W.has((x&y)|(x&z)|(y&z)))));
  if(!V.length)continue;
  if(!majority)nonCube++;
  for(const D of V){
   fromBaseline++;
   const ans=analyze(T,D,allowed);
   if(ans.isPairCube!==majority)throw Error('characterization');
   if(!majority)continue;
   weighted+=weightCube(D,ans.P,count);
   let predicted=[D];for(const p of ans.P)predicted=predicted.concat(predicted.map(q=>q^p));
   if(predicted.length!==V.length||!predicted.every(x=>W.has(x)))throw Error('cube');
  }
 }
}
const k=4,T=Array.from({length:2*k},(_,i)=>i),E=[];
for(let h=0;h<k;h++)E.push([2*h,2*h+1],[2*h,2*k],[2*h+1,2*k]);
E.push([2*k,2*k+1]);
const allowed=oracle(2*k+2,E),P=analyze(T,0,allowed);
if(!P.isPairCube||P.P.length!==k||options(T,allowed).length!==2**k)throw Error('connected');
weighted+=weightCube(0,P.P,weights(2*k+2,E));
console.log({tests,fromBaseline,nonCube,weighted,connectedTerminals:T.length});
~~~

</details>

## Splitting a general matching interface into independent weighted components

The pair test gives a stronger decomposition even when feasible pair toggles overlap. For fixed feasible D, form a graph on the terminals with edge uv exactly when toggling {u,v} from D is feasible. Let its connected components be C_1,...,C_h. They are the finest parts on which the matching signature factors, including both its support and its weights. This is a matching-specific proof with a weighted lift of the fundamental-graph decomposition from even delta-matroids (see [Geelen's thesis, Theorem 3.10, attributed there to Bouchet](https://www.math.uwaterloo.ca/~jfgeelen/Publications/th.pdf)).

1. For any feasible setting E, compare witnesses at D and E. Every alternating path between them toggles a feasible pair at D. The two endpoints are in the same C_i. Therefore each C_i meets D symmetric-difference E in an even number of terminals.
2. Now compare witnesses at any two feasible settings E,F. Any alternating path still has its endpoints in one component: if it crossed components, switching it in just the witness at E would give a feasible setting violating the even-parity condition from step 1 on two components. Consequently we can swap the whole projection on a chosen C_i between E and F by exchanging all matching paths with endpoints there. Starting at D, this combines arbitrary feasible component projections. No choice of matched cycles is needed.
3. Swapping the paths between the two witnesses is an involution that preserves the product of their edge weights. For a setting D xor S with disjoint component changes S_i, compare a witness with changes already installed outside C_i against one with only S_i installed. By step 2 the operation gives a witness with all those changes and one at D. It is reversible on every pair of witnesses at the new settings. Thus for arbitrary fixed positive edge weights the exact signature is
`W(D xor S) = W(D) product_i [ W(D xor S_i) / W(D) ]`.
If a local factor vanishes, a global witness is impossible by step 2; if none vanishes, the combination is feasible.
4. Any product partition with a feasible pair edge crossing it would allow combining one flipped terminal with the other projection left at D, violating global parity. Thus every product partition keeps every connected component intact. Since the components themselves factor, their partition is canonical and independent of the feasible reference.

Only one covering-matching query for D and O(|T|²) perfect-matching queries are needed to identify the partition, not to tabulate arbitrary local weights. Each separate support table then needs at most 2^(|C_i|−1) matching calls, because odd perturbations are excluded. This is useful when the largest exchange component is small even if the original row component has many terminals. If all exchange components have size at most two, the previous 2-CNF criterion follows. If larger components occur, no general efficient gluing or exact weighted counting is asserted.

The check below uses the previous exact weighted oracle. Across all graph/terminal choices on five vertices and 200 additional graphs on eight or nine vertices, it compares 1,936,800 values of the product formula (including unsupported assignments) and checks that all 74,466 feasible references give the same partition. The checker enumerates references and settings to validate the formula; the recognition algorithm itself does not.

<details>
<summary>Exact weighted decomposition and reference-independence check</summary>

Reuse weights from the preceding section.

~~~js
function factorCheck(T,W){
 const D=T.reduce((m,t)=>m|(1<<t),0),sub=[];
 for(let s=D;;s=(s-1)&D){sub.push(s);if(!s)break;}
 const V=sub.filter(x=>W(x)>0n);
 if(!V.length)return [0,0];
 let checked=0;const keys=new Set();
 for(const B of V){
  const adj=T.map(()=>[]);
  for(let i=0;i<T.length;i++)for(let j=0;j<i;j++)
   if(W(B^(1<<T[i])^(1<<T[j]))){adj[i].push(j);adj[j].push(i);}
  const rem=new Set(T.keys()),parts=[];
  for(const a of T.keys())if(rem.delete(a)){
   let L=[a],m=0;
   for(const v of L){m|=1<<T[v];for(const u of adj[v])if(rem.delete(u))L.push(u);}
   parts.push(m);
  }
  keys.add(parts.join(','));
  for(const x of sub){
   let rhs=1n;for(const m of parts)rhs*=W(B^((B^x)&m));
   const lhs=W(x)*(parts.length?W(B)**BigInt(parts.length-1):1n);
   if(parts.length&&lhs!==rhs)throw Error('weighted split');
   checked++;
  }
 }
 if(keys.size!==1)throw Error('reference dependence');
 return [V.length,checked];
}
let cases=0,refs=0,identities=0,seed=3771;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)|0;return ((seed>>>8)>>>0)%n;}
function run(n,T,E) {
 const [r,k]=factorCheck(T,weights(n,E));cases++;refs+=r;identities+=k;
}
const E=[];
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)E.push([i,j]);
for(let g=0;g<2**E.length;g++)for(let b=0;b<32;b++)
 run(5,[0,1,2,3,4].filter(i=>(b>>i)&1),E.filter((_,k)=>(g>>k)&1));
for(let t=0;t<200;t++){
 const n=8+rand(2),T=Array.from({length:n},(_,i)=>i).filter(()=>rand(4)>0),E=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(rand(5)<2)E.push([a,b]);
 run(n,T,E);
}
console.log({cases,refs,identities});
~~~

</details>

## Two ways projected signatures can hide a genuinely higher-order interaction

Summing out private optional deletions preserves a product over the exchange components found **before** projection, since the sums distribute. However, the visible support and the visible weights can then have different finest partitions. Nor can one generally certify that the weights split by looking only at small changes around one feasible reference.

**Hidden optional terminal, three observed bits.** Take K4 on visible vertices 0,1,2 and hidden optional vertex 3. Give visible-visible edges weight 3, and edges to 3 weight 1. Add a disjoint required edge of weight 3 to fix the normalization. Sum over whether 3 is deleted. For each visible setting, parity determines which choice of the hidden bit can contribute. With no visible deletion the three perfect matchings each weigh 3 before the disjoint factor. With one visible deletion the surviving two visible vertices are matched by an edge of weight 3. With two deletions only the edge from the remaining visible vertex to 3 survives, of weight 1. With three deletions only the disjoint edge remains. The projected weight per particular setting of Hamming weight 0,1,2,3 is therefore (27,9,3,3).

For comparison take three disjoint weight-3 edges, each with a visible terminal and its optional hidden mate. Summing out the three mates gives the factorized signature (27,9,3,1) by Hamming weight. The two examples have identical, full visible support and agree on every query at Hamming distance at most two from the all-kept setting. Nevertheless the first does not factor across *any* nontrivial partition of the three visible bits: such a partition would impose the already determined product weight 1 at the all-deleted setting. Integer edge weights here can also be interpreted as parallel unit edges. This is a counterexample to a local test that uses only the visible weights; it does not refute exchange-graph recognition with the hidden vertices present.

**One bit controlling two terminal deletions, arbitrary observed arity.** Let the graph be a cycle on 2k vertices, k≥2, with each successive disjoint pair (2i,2i+1) controlled by one observed bit. Either both rows are kept or both are deleted. Compare the path obtained by removing the wraparound edge. If at least one pair is deleted, either graph reduces to an even collection of paths (possibly empty), each with exactly one perfect matching. If no pair is deleted, the path has one perfect matching and the cycle has two. Both signatures have full support. Relative to the all-deleted reference, the tables agree at *every* setting other than the one flipping all k bits. Thus no fixed Hamming radius around a single reference can certify a weighted product in this repeated-port class. This is not a query lower bound for algorithms free to choose distant references. It also explains why distinct terminal vertices with one occurrence per observed bit were required in the earlier pair proof.

The cycle example is already a positive Exact-One system with all literals of degree two: at every row use the two incident cycle edges and that row's pair bit. Distinct middle variables exist (use the outgoing edge of every row as its middle), and the passive compiler gives a unit-weight physical instance with total 2^k+1. The checker verifies full projected tables for five cycle sizes and compares those totals with unconditioned physical contraction, up to 727 columns. It separately verifies both hidden-terminal tables by exact weighted matching.

<details>
<summary>Exact table and physical checks</summary>

Reuse bits, propagate, passive, affine with optional seeds, factors, scc, binary, countAffine and compileRows.

~~~js
function projectedCount(n,E,deleteSets,H){
 const A=Array.from({length:n},()=>[]);
 for(const [a,b,w] of E){A[a].push([b,BigInt(w)]);A[b].push([a,BigInt(w)]);}
 const memo=new Map([[0,1n]]);
 function C(S){
  if(memo.has(S))return memo.get(S);
  const a=S&-S,i=31-Math.clz32(a),R=S^a;
  let v=0n;for(const [b,w] of A[i])if(R&(1<<b))v+=w*C(R^(1<<b));
  memo.set(S,v);return v;
 }
 return Array.from({length:2**deleteSets.length},(_,s)=>{
  const P=deleteSets.reduce((mask,list,i)=>((s>>i)&1)?list.reduce((d,j)=>d|(1<<j),mask):mask,0);
  let count=0n;
  for(let t=0;t<2**H.length;t++){
   const D=H.reduce((d,i,k)=>d|(((t>>k)&1)<<i),P);
   count+=C(((1<<n)-1)^D);
  }
  return count;
 });
}
const k4=[[0,1,3],[0,2,3],[1,2,3],[0,3,1],[1,3,1],[2,3,1],[4,5,3]];
const pairs=[[0,3,3],[1,4,3],[2,5,3]];
const A=projectedCount(6,k4,[[0],[1],[2]],[3]);
const B=projectedCount(6,pairs,[[0],[1],[2]],[3,4,5]);
if(String(A)!=='27,9,9,3,9,3,3,3'||String(B)!=='27,9,9,3,9,3,3,1')throw Error('hidden comparison');
function cycleRows(k){
 const F=Array.from({length:2*k},()=>[]);
 for(let i=0;i<2*k;i++){
  F[i].push(k+i);F[(i+1)%(2*k)].push(k+i);
 }
 for(let i=0;i<2*k;i++)F[i].push(i>>1);
 return F;
}
for(const k of [3,4,5,8,10]){
 const n=2*k,E=Array.from({length:n},(_,i)=>[i,(i+1)%n,1]);
 const P=Array.from({length:k},(_,i)=>[2*i,2*i+1]);
 const X=projectedCount(n,E,P,[]),Y=projectedCount(n,E.slice(0,-1),P,[]);
 if(X[0]!==2n||Y[0]!==1n||X.slice(1).some((z,i)=>z!==1n||Y[i+1]!==1n))throw Error('cycle table');
 const F=cycleRows(k),{b,c}=compileRows(F),q=binary(c,b,7),res=countAffine(q);
 if(res.value!==1n+(1n<<BigInt(k)))throw Error('physical multiplicity');
 console.log(k,X.length,c.length,String(res.value));
}
console.log(String(A),String(B));
~~~

</details>

## When low-order probes do recover the whole hidden interface

There is a positive reconstruction result in a restricted projected model. Let H be a simple unweighted bipartite graph. All left vertices are observed terminals; all right vertices are optional hidden terminals. For S on the left, **keep** the vertices in S, delete the other left vertices, and sum over all right deletions. The weight Q(S) is exactly the number of injective maps from S to its allowed right neighbors: the image specifies the undeleted right set uniquely. Isolated right vertices can be discarded.

Let J(B) be the number of right vertices adjacent to every vertex in a nonempty left subset B. Then
`Q(S) = sum over partitions π of S: product over B in π of [(-1)^(|B|-1) (|B|-1)! J(B)]`.
For a direct proof, assign each u in S any neighbor and sum the signs of permutations of S that preserve the assignment. A fiber of size at least two makes its group sign sum zero; an injective assignment contributes one. Group the permutations by their cycle supports and then sum the choices of common neighbor along every cycle. This is the partition-lattice [Möbius inversion](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/rota1.pdf) formula in this setting.

If the maximum hidden degree is at most r, J(B) is zero for |B|>r. Query Q(S) for |S|≤r. In increasing order of size, subtract the contributions of proper partitions, and divide by the nonzero coefficient (-1)^(|S|-1)(|S|-1)! to recover J(S). In decreasing order of size, subtract the multiplicities of strict supersets from each J(S). This gives the number of right vertices with each exact nonempty neighborhood, determining H up to hidden relabeling and thus determining every Q(S). The query bound is the number of subsets of sizes 1 through r. For fixed r, recovery from the oracle is polynomial; this does not assert polynomial exact counting for unrestricted queries.

There is also a weaker guarantee with **no** hidden-degree bound: two probes per pair are not needed, because the single and pair values already reveal the overlap graph via J({i,j})=Q({i})Q({j})-Q({i,j}). Its connected components are the finest product partition of the visible signature. Disjoint neighbor pools multiply, while cutting an overlap would contradict a single-pair product identity. This rule determines the partition, not the table within a component.

The radius r for reconstructing the whole table is sharp as a uniform guarantee around the empty kept set. On r visible vertices, make one hidden vertex for each nonempty even neighborhood in one graph and each odd neighborhood in the other. Any proper nonempty B has equal numbers of even and odd supersets, by toggling a vertex outside B. The two tables agree at every proper S. But J at the full set differs by (-1)^r, and only the single-block term can detect it; the full-set counts differ by -(r-1)!. For r=3 this is the unweighted triangle of pair-neighborhoods versus a common hidden hub plus three private neighbors. Their single values are 2, pair values 3, and full values 2 versus 4.

The regression recovers 100 random bounded-degree graphs using 1,755 exact probes, checks 3,216 settings independently, and tests the sharpness construction for r=2 through 6. This result is for the stated bipartite model, not for arbitrary signed factors or the nonbipartite projection counterexample above.

<details>
<summary>Exact oracle, recovery, and sharpness checks</summary>

~~~js
const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
const fact=n=>{let m=1n;for(let i=2;i<=n;i++)m*=BigInt(i);return m;};
function exactInjective(S,N){
 const list=[];for(let a=S;a;a&=a-1)list.push(a&-a);
 const memo=new Map();
 function visit(i,used){
  if(i===list.length)return 1n;
  const key=i+':'+used;
  if(memo.has(key))return memo.get(key);
  let z=0n;N.forEach((B,j)=>{
   const bit=1n<<BigInt(j);
   if((B&list[i])&&!(bit&used))z+=visit(i+1,used|bit);
  });
  memo.set(key,z);return z;
 }
 return visit(0,0n);
}
function decode(n,r,query) {
 const L=Array.from({length:1<<n},(_,i)=>i).filter(s=>s&&pop(s)<=r).sort((a,b)=>pop(a)-pop(b));
 const J=new Map();let calls=0;
 const mu=S=>BigInt(pop(S)%2?1:-1)*fact(pop(S)-1);
 function part(S){
  if(!S)return 1n;
  const a=S&-S;
  let z=0n;for(let B=S;B;B=(B-1)&S)if((B&a)&&J.has(B))z+=mu(B)*J.get(B)*part(S^B);
  return z;
 }
 for(const S of L){
  const z=query(S)-part(S),c=mu(S);calls++;
  if(z%c!==0n||z/c<0n)throw Error('invalid intersection');
  J.set(S,z/c);
 }
 const N=new Map();
 for(const S of L.slice().reverse()){
  let x=J.get(S);
  for(const [B,c] of N)if((B&S)===S)x-=c;
  if(x<0n)throw Error('negative multiplicity');
  if(x)N.set(S,x);
 }
 return {N,calls};
}
let seed=98743;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)|0;return ((seed>>>8)>>>0)%n;}
let instances=0,queries=0,compared=0;
for(let t=0;t<100;t++){
 const n=3+rng(4),r=1+rng(Math.min(n,4)),H=[];
 for(let j=0;j<4+rng(5);j++){
  let bits=0;for(let i=0;i<1+rng(r);i++)bits|=1<<rng(n);H.push(bits);
 }
 const {N,calls}=decode(n,r,S=>exactInjective(S,H)),V=[];
 for(const [m,c] of N)for(let k=0n;k<c;k++)V.push(m);
 if(String(V.sort((a,b)=>a-b))!==String(H.sort((a,b)=>a-b)))throw Error('neighborhoods');
 for(let s=0;s<1<<n;s++){
  if(exactInjective(s,H)!==exactInjective(s,V))throw Error('signature');
  compared++;
 }
 instances++;queries+=calls;
}
const lower=[];
for(let r=2;r<=6;r++){
 const F=(1<<r)-1,E=[],O=[];
 for(let s=1;s<=F;s++)(pop(s)%2?O:E).push(s);
 for(let s=1;s<F;s++)if(exactInjective(s,E)!==exactInjective(s,O))throw Error('lower radius');
 const gap=exactInjective(F,E)-exactInjective(F,O);
 if(gap!==-fact(r-1))throw Error('top coefficient');
 lower.push([r,String(gap)]);
}
console.log({instances,queries,compared,lower});
~~~

</details>

## Two-use variables: easy feasibility and hard unconditioned exact counts

The preceding bounded-hidden-degree reconstruction is not an efficient evaluator. In fact exact evaluation at the full observed set is #P-hard already when every hidden degree is at most two, and this hardness lifts to physical unit-weight targets whose underlying positive Exact-One system uses **every variable at most twice**. Those residual systems have polynomial-time feasibility by covering matching, unlike the three-use hardness result above. The hard subfamily below is always feasible.

Start with an even-order simple bipartite graph G with n vertices. Make one observed vertex per vertex, one hidden vertex adjacent to both endpoints of each edge, and enough private degree-one hidden neighbors to give each observed vertex the same degree d, with d larger than the maximum degree of G. In the partition formula, only singletons and pairs can contribute. A pair contributes minus one if it is an edge of G, otherwise zero. Therefore the full injection count Q(V) is precisely
`μ_G(d) = sum over matchings M of G: (-1)^|M| d^(n-2|M|)`.
Since n is even, evaluate at n/2+1 distinct positive d values, interpolate as a polynomial of degree at most n/2 in d², then take the constant coefficient. This is (-1)^(n/2) times the number of perfect matchings of G, which is #P-hard by [Valiant's permanent theorem](https://www.math.cmu.edu/users/af1p/Teaching/MCC17/Papers/permanent.pdf). Padding and query bit lengths are polynomial. The all-private injection exists at every d used here, so the exact difficulty does not arise from detecting infeasibility.

To convert these queries to unconditioned physical counts, use one Exact-One row for each observed vertex, with its possible incident choices, and one row for each hidden vertex, with its incident choices plus a fresh private slack. Each edge variable is used exactly twice, and a slack is used once. Choosing the only true literal in each observed row chooses an injection; the hidden slack is uniquely determined. The variable-length rows can be made ternary as follows.

- Replace a long row of length h by a path of 2h−1 rows, putting one original literal at each odd-numbered row, and using a fresh variable for each path edge. With the original bits fixed, selected path edges form a matching after deleting the rows with a selected original literal. With zero deletions the path has odd order. With at least two deletions the segment between consecutive deletions has odd order. With exactly one deletion both remaining paths have even order and unique matchings. Thus this implements the row parsimoniously.
- Pad any row with fewer than three slots with independently forced-zero variables. A forced-one bit t is obtained by subdividing an edge of K4 with a new row bearing t; the odd graph is impossible with t=0, while t=1 leaves K4 minus that edge, with two matchings. Add the row (t,e,f), where f is private and e is the slot to pad elsewhere. It forces e=f=0 and contributes exactly two completions, independent of the original choices. All rows in the padding gadget are ternary. After p pads, divide the raw count by 2^p.
- All variables still occur at most twice. By Hall's condition the ternary rows can choose distinct middle variables, so the passive physical compiler applies. Its count, with no external bit fixed, equals the padded count above.

An independent injection DP, a direct perfect-matching counter on G, and exact interpolation were compared with 16 unconditioned physical contractions across five graphs, including a zero perfect-matching case and K3,3. The largest query has 20,605 physical columns. The reduction establishes #P-hardness for exact counts only, and the interpolation uses polynomially many queries, not a single parsimonious query.

For completeness, arbitrary positive edge weights change neighborhood reconstruction in the preceding section: replace each intersection cardinality J(B) by the mixed moment summing the product of the edge weights from B to a single right vertex (using zero for absent edges). The same inversion recovers these moments, sufficient for every Q(S) under the hidden-degree bound, not the underlying weighted graph. For example, two observed rows of weight vectors (2,2) and (4,0) give Q=(1,4,4,8), as do (2,2) and (1,3); even the underlying support graphs differ.

<details>
<summary>Physical lift, exact interpolation, and independent checks</summary>

Reuse bits, propagate, passive, affine with optional seeds, factors, scc, binary, countAffine and compileRows.

~~~js
function lift(n,E,d){
 let v=0,pads=0;const fresh=()=>v++;
 const L=Array.from({length:n},()=>[]),R=[],F=[];
 for(const [a,b] of E){const x=fresh(),y=fresh(),s=fresh();L[a].push(x);L[b].push(y);R.push([x,y,s]);}
 for(const T of L)while(T.length<d){const x=fresh(),y=fresh();T.push(x);R.push([x,y]);}
 function zero(){
  const X=Array.from({length:5},()=>[]);
  for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)if(a!==0||b!==1){
   const z=fresh();X[a].push(z);X[b].push(z);
  }
  for(const a of [0,1]){const z=fresh();X[a].push(z);X[4].push(z);}
  const t=fresh(),e=fresh(),f=fresh();X[4].push(t);F.push(...X,[t,e,f]);pads++;
  return e;
 }
 function row(T){
  if(T.length<=3){while(T.length<3)T.push(zero());F.push(T);return;}
  const P=Array.from({length:2*T.length-1},()=>[]);
  T.forEach((v,i)=>P[2*i].push(v));
  for(let i=1;i<P.length;i++){const x=fresh();P[i-1].push(x);P[i].push(x);}
  P.forEach(row);
 }
 const H=R.map(T=>T.slice(0,-1).map(x=>L.findIndex(S=>S.includes(x))));
 L.forEach(row);R.forEach(row);
 return {F,H,pads};
}
function atZero(S){
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;};
 let a=0n,b=1n;
 for(const [x,z] of S){
  let p=z,q=1n;
  for(const [y] of S)if(y!==x){p*=-y;q*=x-y;}
  [a,b]=[a*q+p*b,b*q];const d=gcd(a,b);a/=d;b/=d;
 }
 if(a%b)throw Error('interpolation');
 return a/b;
}
function directMatching(n,E){
 function walk(S){
  if(!S)return 1n;
  const a=S&-S,i=31-Math.clz32(a),R=S^a;
  let m=0n;
  for(const [u,v] of E){const j=u===i?v:v===i?u:-1;if(j>=0&&(R&(1<<j)))m+=walk(R^(1<<j));}
  return m;
 }
 return walk((1<<n)-1);
}
function inject(n,H){
 let W=new Map([[0,1n]]);
 for(const B of H){
  const U=new Map(W);
  for(const [S,z] of W)for(const v of B)if(!((S>>v)&1)){
   const T=S|(1<<v);U.set(T,(U.get(T)??0n)+z);
  }
  W=U;
 }
 return W.get((1<<n)-1)??0n;
}
const tests=[
 [2,[[0,1]]],
 [4,[[0,2],[0,3],[1,2],[1,3]]],
 [4,[[0,2],[1,2]]],
 [6,[[0,3],[0,4],[1,3],[1,5],[2,4],[2,5]]],
 [6,[[0,3],[0,4],[0,5],[1,3],[1,4],[1,5],[2,3],[2,4],[2,5]]]
];
for(const [n,E] of tests){
 const S=[];let maxCols=0;
 const D=Math.max(...Array.from({length:n},(_,i)=>E.filter(e=>e.includes(i)).length));
 for(let d=D+1;d<=D+1+n/2;d++){
  const {F,H,pads}=lift(n,E,d),{b,c}=compileRows(F),q=binary(c,b,7),w=countAffine(q);
  const z=inject(n,H);
  if(w.value!==z*(1n<<BigInt(pads)))throw Error('lift count');
  S.push([BigInt(d*d),z]);maxCols=Math.max(maxCols,c.length);
 }
 const p=atZero(S)*(-1n)**BigInt(n/2);
 if(p!==directMatching(n,E))throw Error('perfect matchings');
 console.log(n,E.length,S.length,maxCols,String(p));
}
~~~

</details>

## Splitting nonaffine boundary tests after global parity elimination

A matching component with at most three distinct terminals, each on one row, and no free private deletions has support contained in a single parity class. An empty table is impossible; a table of size one, two or four is affine. The remaining case, a three-element subset of a four-element parity class, is its parity equation plus one forbidden pattern on any two coordinates. This works in the raw bits as well, by adjusting the parity and forbidden values for the literal signs. Compute the local tables by matching. Retain the affine equations from all the tables, including the affine parts of the nonaffine ones.

Solve the affine system over GF(2). When it is consistent, each forbidden pattern asks for two affine linear forms on the free bits to take specified values simultaneously. Move the constants into the required values. A conflicting constant or contradictory equal forms make a test unreachable, and a test true on all assignments refutes the instance. Merge duplicate forms within each remaining test. The tests now have one or two distinct nonzero normals.

Let r be the rank of the union of all test normals and d the number of free bits of the original affine system. Choose a basis of this span from the normals and represent each normal in that basis. Make a graph on the basis positions: for each test, connect all positions present in the union of the supports of its one or two represented normals. Every test depends on just one connected component. Every pattern on the r basis evaluations is realized by exactly 2^(d−r) original free assignments, so the exact **boundary assignment** count is that factor times the product of the local test counts. In particular decision and witness recovery take polynomial work plus enumeration of the basis components separately, at worst a polynomial factor times the sum of 2^k over their dimensions k. Weighted counts of internal matching witnesses are not implied by this statement.

The partition of tests is independent of basis choice in the following precise sense. It is the finest partition into test groups whose normal spans form a direct sum. The graph produces such a partition by disjoint basis coordinates. Conversely, for any direct-sum partition of the tests, each chosen basis normal belongs to one span. The subset of basis normals in each span must itself span that part, by uniqueness of the decomposition. Thus every normal's representation stays entirely within the basis positions of its own group, and graph connectivity cannot cross those groups. This does not claim the finest possible semantic factorization after removing arbitrary logically redundant tests.

For a linked example, for each i use an exact-one triple (x_i,y_i,z_i) and a full parity triple x_i xor t xor w_i=1, with the same t everywhere. The raw component network is connected. After elimination, the nonaffine part is just one veto per disjoint pair (x_i,y_i). Rank 2h separates into h components of dimension two, giving 2·3^h boundary assignments for h triples of each type. Physically, a K2,3 gadget with its three ports on the larger side realizes exact-one with two completions, and a triangle with one port per row realizes the full odd parity relation with one completion. These yield actual compiled targets with physical counts 2^h times the computed boundary counts.

The checker compares 700 random affine/veto systems against full enumeration, verifies four physical counts through 2,491 columns, and checks the linked family up to residual rank 160. It extracts the component width without enumerating the full 160-bit span.

<details>
<summary>Quotient decomposition and physical regression</summary>

Reuse bits, propagate, passive, affine with optional seeds, factors, scc, binary, countAffine and compileRows.

~~~js
const low=x=>x&-x;
function parity(x){let j=0;for(;x;x&=x-1n)j^=1;return j;}
function solveVeto(n,eq,B){
 const R=new Map();
 for(let [a,b] of eq){
  while(a&&R.has(low(a))){const [x,y]=R.get(low(a));a^=x;b^=y;}
  if(!a){if(b)return {count:0n};}
  else R.set(low(a),[a,b]);
 }
 const piv=[...R.keys()].sort((a,b)=>a<b?-1:1);
 function normal(a,b){for(const p of piv)if(a&p){const [x,y]=R.get(p);a^=x;b^=y;}return [a,b];}
 const N=[];
 for(const T of B){
  const O=new Map();let impossible=false;
  for(let [a,b] of T){
   [a,b]=normal(a,b);
   if(!a){if(b)impossible=true;continue;}
   if(O.has(a)&&O.get(a)!==b)impossible=true;
   O.set(a,b);
  }
  if(impossible)continue;
  if(!O.size)return {count:0n};
  N.push([...O]);
 }
 const J=new Map();let rank=0;
 function reduce(a){
  let p=0n;
  while(a&&J.has(low(a))){const [x,q]=J.get(low(a));a^=x;p^=q;}
  return [a,p];
 }
 for(const T of N)for(const [a] of T){
  const [x,p]=reduce(a);
  if(x)J.set(low(x),[x,p^(1n<<BigInt(rank++))]);
 }
 const parts=Array.from({length:rank},(_,i)=>i),ids=new Map(parts.map(i=>[1n<<BigInt(i),i]));
 function root(i){return parts[i]===i?i:(parts[i]=root(parts[i]));}
 const C=N.map(T=>{
  const W=T.map(([a,b])=>{const [x,p]=reduce(a);if(x||!p)throw Error('span');return [p,b];});
  let M=W.reduce((m,[v])=>m|v,0n);
  const a=ids.get(low(M));
  for(let P=M;P;P&=P-1n){const b=ids.get(low(P));parts[root(b)]=root(a);}
  return W;
 });
 const E=new Map();
 for(const arr of C){
  const i=root(ids.get(low(arr[0][0])));
  if(!E.has(i))E.set(i,{C:[],V:[]});
  E.get(i).C.push(arr);
 }
 for(const i of ids.values())E.get(root(i)).V.push(1n<<BigInt(i));
 let count=1n<<BigInt(n-R.size-rank),width=0;
 for(const {C,V} of E.values()){
  width=Math.max(width,V.length);
  let c=0n;
  for(let t=0n;t<1n<<BigInt(V.length);t++){
   const x=V.reduce((m,v,i)=>t&(1n<<BigInt(i))?m|v:m,0n);
   if(C.every(W=>W.some(([v,b])=>parity(x&v)!==b)))c++;
  }
  count*=c;
 }
 return {count,rank,width};
}
function brute(n,E,B){
 let z=0n;
 for(let x=0n;x<1n<<BigInt(n);x++)
 if(E.every(([p,b])=>parity(p&x)===b)&&B.every(W=>W.some(([v,b])=>parity(x&v)!==b)))z++;
 return z;
}
let seed=687022;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)|0;return ((seed>>>8)>>>0)%n;}
for(let k=0;k<700;k++){
 const n=2+rng(8),r=()=>BigInt(rng(1<<n)),b=()=>rng(2);
 const E=Array.from({length:rng(7)},()=>[r(),b()]);
 const V=Array.from({length:rng(11)},()=>[[r(),b()],[r(),b()]]);
 if(solveVeto(n,E,V).count!==brute(n,E,V))throw Error('brute');
}
const bit=i=>1n<<BigInt(i);
function linked(h){
 let p=4*h+1;const F=[],E=[],B=[];
 function tri(x,y,z,defect){
  E.push([bit(x)^bit(y)^bit(z),1]);
  if(defect){
   const J=Array.from({length:5},()=>[]);
   for(let a=0;a<3;a++)for(let b=3;b<5;b++){J[a].push(p);J[b].push(p++);}
   [x,y,z].forEach((v,i)=>J[i].push(v));F.push(...J);
   B.push([[bit(x),1],[bit(y),1]]);
  }else{
   const a=p++,b=p++,c=p++;F.push([x,a,b],[y,a,c],[z,b,c]);
  }
 }
 for(let i=0;i<h;i++){
  const x=4*i,y=x+1,z=x+2,w=x+3;
  tri(x,y,z,true);tri(x,4*h,w,false);
 }
 return {F,E,B,n:4*h+1};
}
for(const h of [2,3,5,8,24,80]){
 const {F,E,B,n}=linked(h),out=solveVeto(n,E,B);
 if(out.count!==2n*3n**BigInt(h)||out.rank!==2*h||out.width!==2)throw Error('linked width');
 if(h<=8){
  const {b,c}=compileRows(F),q=binary(c,b,7),w=countAffine(q);
  if(w.value!==out.count*(1n<<BigInt(h)))throw Error('physical linked count');
  console.log(h,out.rank,out.width,c.length,String(out.count),String(w.value));
 }else console.log(h,out.rank,out.width,String(out.count));
}
~~~

</details>


## A canonical rank-deficient core for veto feasibility

Use the normalized veto family from the preceding section. A test i forbids simultaneous equations `a*x=b` for its one or two pairs; avoiding it means making at least one of those equations false. Let `A_i` be the set of normals available for that choice and define
`d(S) = |S| - rank(union of A_i for i in S)`.
The empty subset is allowed. A set of independent representatives, one from each test, immediately gives a witness: prescribe each representative's value opposite to the forbidden value and solve the independent equations. The existence criterion for this particular certificate is the classical [Rado theorem](https://doi.org/10.1093/qmath/os-13.1.83), not a new characterization of satisfiability. The phases b matter for satisfiability but do not enter the rank criterion.

Even when there is no full transversal, there is a useful exact **decision** reduction. In polynomial time find the inclusion-smallest subset C maximizing d(S). It suffices to decide the tests in C, enumerating only the evaluations on a basis of their normal span (dimension k). Every satisfying assignment on those evaluations extends to all the other tests. Thus feasibility and witness recovery take a polynomial factor times 2^k, even if the full normal span forms one direct-sum block of unbounded dimension. The statement does not give a general solution count.

Here is a constructive proof. Maintain independent chosen normals from distinct tests, and call those tests matched. Start breadth-first search from all unmatched tests. For every candidate normal of a reached test, reduce against the chosen basis. If the candidate is in its span, reach all matched tests whose representatives have nonzero coefficient in that expansion. If the candidate is outside the span, augment along a shortest path to its test: use the outside candidate at the last test and give each predecessor the candidate that reached its successor. Modulo unchanged chosen vectors, the columns of the replacements for the removed vectors are triangular with nonzero diagonal, since a coefficient on a later successor would shorten the path. The final candidate is outside the old span. This increases the matching size by one.

If no augmentation exists, let C be all reached tests. The candidates of C span precisely the chosen representatives of C: every candidate is in their span by closure of the search, and every chosen representative in C is itself a candidate. If there are u unmatched tests in total, then d(C)=u. For any S, its rank is at least the number of its matched representatives, so d(S) cannot exceed the number of unmatched tests in S, which is at most u. Further, any maximizer S must contain all unmatched tests and its span must equal the span of its own matched representatives. It is therefore closed under reachability, and contains C. This proves both optimality and uniqueness of the inclusion-smallest core, independent of the chosen maximum transversal. Representatives of tests outside C are jointly independent modulo the core span. Consequently we can set every such representative to the opposite of its corresponding forbidden value, simultaneously with any fixed core evaluations. Ordinary elimination gives original free bits, and reversing the earlier affine substitution gives boundary bits.

For a family of width h+1 under the preceding decomposition, use tests forbidding `x_i=x_(i+1)=1` for i=0,...,h−1. They are connected in a single direct-sum block: successive tests share a nonzero normal. The representatives x_i are independent, so the core is empty. This family lifts physically to a path of exact-one triples (x_i,x_(i+1),z_i), each realized by the same K2,3 gadget; parity fixes z_i. Its physical count is 2^h F_(h+3), with F_0=0 and F_1=1, obtained independently by counting binary strings with no consecutive ones and multiplying by two completions per gadget. In the abstract residual system add the other three forbidden patterns on the first pair and the core has rank two and is unsatisfiable; add only two and the rank stays two but it is satisfiable. This shows both why right-hand sides must be tested inside the core and why the rank of the full block can be misleading. The physical regression below is for the path family only.

The check compares 1,200 random residual systems with brute-force decision, computes the smallest maximum-deficiency core independently over 115,745 subsets, and tests rank up to 129 in connected examples. Four unconditioned physical path counts agree with the Fibonacci formula, through 1,547 columns.

<details>
<summary>Independent transversal, exhaustive core check, and physical path regression</summary>

For the final loop reuse bits, propagate, passive, affine with optional seeds, factors, scc, binary, countAffine and compileRows.

~~~js
const low=x=>x&-x,bit=i=>1n<<BigInt(i);
function parity(x){let b=0;for(;x;x&=x-1n)b^=1;return b;}
function insert(R,[a,b]){
 while(a&&R.has(low(a))){const [x,y]=R.get(low(a));a^=x;b^=y;}
 if(!a)return [false,b];
 R.set(low(a),[a,b]);return [true,b];
}
function reduce(R,a){
 let p=0n;
 while(a&&R.has(low(a))){const [x,q]=R.get(low(a));a^=x;p^=q;}
 return [a,p];
}
function vetoCore(N){
 // Each (a,b) is a target a*x=b in a forbidden simultaneous pattern.
 const m=N.length,chosen=Array(m).fill(null),ids=new Map(N.map((_,i)=>[bit(i),i]));
 for(;;){
  const J=new Map();let matched=0;
  chosen.forEach((v,i)=>{
   if(!v)return;
   if(!insert(J,[v[0],bit(i)])[0])throw Error('dependent transversal');
   matched++;
  });
  const Q=[],seen=new Set(),parent=new Map();
  chosen.forEach((v,i)=>{if(!v){Q.push(i);seen.add(i);}});
  let end=null;
  for(let k=0;k<Q.length&&!end;k++){
   const i=Q[k];
   for(const v of N[i]){
    const [rem,s]=reduce(J,v[0]);
    if(rem){end=[i,v];break;}
    for(let W=s;W;W&=W-1n){
     const j=ids.get(low(W));
     if(!seen.has(j)){seen.add(j);parent.set(j,[i,v]);Q.push(j);}
    }
   }
  }
  if(end){
   let [i,v]=end;
   for(;;){chosen[i]=v;if(!parent.has(i))break;[i,v]=parent.get(i);}
   continue;
  }
  const C=Q.flatMap(i=>chosen[i]?[i]:[]),P=Q.map(i=>N[i].map(([a,b])=>{
   const [rem,s]=reduce(J,a);
   if(rem||C.reduce((w,j)=>w&~bit(j),s))throw Error('closure');
   return [s,b];
  }));
  for(let t=0n;t<bit(C.length);t++){
   const p=C.reduce((s,j,k)=>t&bit(k)?s|bit(j):s,0n);
   if(!P.every(T=>T.some(([s,b])=>parity(s&p)!==b)))continue;
   const R=new Map();
   chosen.forEach((v,i)=>{
    if(v&&!insert(R,[v[0],seen.has(i)?Number((p>>BigInt(i))&1n):v[1]^1])[0])
     throw Error('reconstruction');
   });
   let x=0n;
   for(const [k,[a,b]] of [...R].sort(([a],[b])=>a>b?-1:1))
    if(parity(a&x)!==b)x|=k;
   if(!N.every(T=>T.some(([a,b])=>parity(a&x)!==b)))throw Error('bad witness');
   return {x,core:[...seen],rank:C.length,matched};
  }
  return {x:null,core:[...seen],rank:C.length,matched};
 }
}
let seed=891178;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)|0;return (seed>>>8)%n;}
let comparisons=0;
for(let trial=0;trial<1200;trial++){
 const n=1+rng(8),m=rng(10);
 const N=Array.from({length:m},()=>Array.from({length:1+rng(2)},()=>[BigInt(1+rng((1<<n)-1)),rng(2)]));
 const out=vetoCore(N);let sat=false;
 for(let x=0n;x<bit(n);x++)if(N.every(T=>T.some(([a,b])=>parity(a&x)!==b))){sat=true;break;}
 if(sat!==(out.x!==null))throw Error('decision');
 let worst=-1,intersection=(1<<m)-1;
 for(let s=0;s<1<<m;s++){
  const R=new Map();let size=0;
  N.forEach((T,i)=>{if(s&(1<<i)){size++;for(const [a] of T)insert(R,[a,0n]);}});
  const d=size-R.size;
  if(d>worst){worst=d;intersection=s;}
  else if(d===worst)intersection&=s;
  comparisons++;
 }
 if(worst!==m-out.matched||intersection!==out.core.reduce((s,i)=>s|(1<<i),0)
    ||out.core.length-out.rank!==worst)throw Error('minimal core');
}
for(const h of [4,8,32,128]){
 const B=Array.from({length:h},(_,i)=>[[bit(i),1],[bit(i+1),1]]);
 // Four patterns on the first pair give a rank-two contradiction.
 const X=[...B,...[[0,0],[1,0],[0,1]].map(([u,v])=>[[1n,u],[2n,v]])];
 const Y=[...X.slice(0,-1)];
 const a=vetoCore(B),b=vetoCore(X),c=vetoCore(Y);
 if(a.core.length||b.rank!==2||b.x!==null||c.rank!==2||c.x===null)throw Error('linked cases');
 console.log(h,h+1,a.rank,b.rank,c.rank);
}
console.log('exhaustive subset comparisons',comparisons);
for(const h of [2,3,5,8]){
 let p=2*h+1;const F=[],N=[];
 for(let i=0;i<h;i++){
  const J=Array.from({length:5},()=>[]);
  for(let a=0;a<3;a++)for(let b=3;b<5;b++){J[a].push(p);J[b].push(p++);}
  [i,i+1,h+1+i].forEach((v,j)=>J[j].push(v));F.push(...J);
  N.push([[bit(i),1],[bit(i+1),1]]);
 }
 const o=vetoCore(N),{c,b}=compileRows(F),q=countAffine(binary(c,b,7));
 function fib(k){let a=0n,b=1n;while(k--)[a,b]=[b,a+b];return a;}
 if(o.x===null||q.value!==bit(h)*fib(h+3))throw Error('physical path');
 console.log(h,c.length,String(q.value));
}
~~~

</details>


## A large veto core at constant numerical-order run cutwidth

The rank parameter above is not bounded by run cutwidth, even when **each target run has at most seven bits**. Here is an unconditioned single-cycle family. It separates the two upper bounds; it is not hardness at constant cutwidth.

For h≥2 take a chain of h triangles on vertices x_0,...,x_h and y_0,...,y_(h−1), triangle i on (x_i,x_(i+1),y_i). For each of its 3h distinct edges ab, use a K2,3 positive Exact-One interface with terminals (a,b,z_ab), fresh z_ab. Its parity uniquely recovers z_ab, leaving one veto: a and b may not both be one. The residual normals are ordinary coordinate normals. Their sole direct-sum block has rank 2h+1: incident edges share a nonzero normal, and the graph is connected.

In this example the whole family is also the unique maximum-deficiency core. For an edge set S the rank is the number of its incident vertices. Deleting a nonempty set R of edges loses |R| tests and isolates a set W of vertices in the remaining graph. If W is empty, the deficiency strictly decreases. If W is a nonempty proper subset, its original degree sum is at least 2|W| and an edge crosses its boundary by connectedness. Every edge incident to W was deleted. Edges inside W count twice and boundary edges once, so 2|R| is strictly larger than that degree sum. If all vertices are in W, all 3h edges were deleted and 3h>2h+1 for h≥2. Thus in every case deletion strictly decreases deficiency. Enumerating this core has an exponential bound in h while the numerical run scan below has a linear arithmetic bound apart from the standard setup.

**Localizing the physical compiler.** For each triangle allocate one bit-order tile. Assign y_i, x_i and all private variables for its three K2,3 gadgets to tile i, and x_h to the last tile. Assign each of the 15 Exact-One rows to the tile of its gadget. Each variable has at most four occurrences. Start with the same two-position guard and anchored five-column row segments as before, but place each anchor and filler pair directly in the bit-order tile of its segment rather than in a global tail:

- A variable uses a zero block of length occurrence count plus three, followed by a six-column carry-one pin, its singleton one anchor, a six-column carry-zero pin, its pair of one fillers, and another carry-zero pin. The zero block must rise, the one anchor must fall, and the fillers have carry zero at both ends.
- A row uses a zero anchor, a carry-zero pin, one filler pair, and another carry-zero pin. The zero anchor and the pair are consequently flat with carry zero.
- For the selection cycle, visit each tile in forward order, with its guarded variable segments first and its row segments next. Then traverse all of the carry-pin paths in reverse order of tiles, keeping their own six-column permutation. Close the cycle. All the pins are in a single subdivided selection edge. Each transmits its endpoint bit unchanged and has a unique internal witness, so the two-position guard and the row bijection apply with no external conditioning.

Every original numerical boundary used by the guard and row arguments is now pinned (the first one has the external carry zero). The paired guard and row fillers have degree one; all anchors have degree zero. The guard forces either the first or the last switch slot and the five-column row then enforces positive Exact-One. The construction uses 822h+24 columns. The carry pins alternate their bits; neighboring patterns can extend an anchor or filler run to at most three, and the variable zero blocks do not merge with their adjacent pin bits. In particular no run is longer than seven.

Each selection edge joins columns whose tile indices differ by at most two: the active path visits adjacent tiles, each row port is from its own or its next tile, and the pin path visits adjacent tiles on the way back. The two joins between these paths are local too. A numerical cut can therefore be crossed only by selection edges incident to a constant number of neighboring tiles of bounded size, plus at most one carry. This also bounds the ordinary run cutwidth in the supplied increasing numerical order, which uses only cuts between runs. Neither this bound nor the absence of long runs controls the core rank.

For independent verification, a boundary witness is an independent set on the triangle chain. With endpoint membership fixed across a triangle, summing over y_i gives the two-state transfer `[[2,1],[1,0]]`: two choices if both endpoints are zero, one if exactly one endpoint is one, and none otherwise. Multiply over the chain with free ends and multiply by 2^(3h) for the independently chosen internal matchings. Four full physical contractions using the column equations agreed with this count, through 6,600 columns. Six generated instances up to 65,784 columns have measured numerical-order width 99, including cuts inside runs, and longest run seven. The last one's core rank is 161; it was not fully counted by the regression.

<details>
<summary>Localized compiler, physical checks, and rank check without core enumeration</summary>

Reuse propagate, affine with optional seeds, factors, scc, binary and countAffine. Copy vetoCore from the preceding section, add a second parameter profileOnly=false, and insert the following line immediately before its definition of C:
`if(profileOnly)return {core:Q,rank:Q.filter(i=>chosen[i]).length,matched};`

~~~js
const bits=(x,n)=>Array.from({length:n},(_,i)=>(x>>i)&1);
function tile(h){
 const B=1+2*h,rows=Array.from({length:h},()=>[]),V=Array.from({length:h},()=>[]);
 let v=B;
 const x=i=>i,y=i=>h+1+i;
 function own(a,i){V[i].push(a);}
 for(let i=0;i<h;i++){own(x(i),i);own(y(i),i);}own(x(h),h-1);
 const veto=[];
 for(let i=0;i<h;i++)for(const [a,b] of [[x(i),x(i+1)],[x(i),y(i)],[x(i+1),y(i)]]){
  veto.push([[1n<<BigInt(a),1],[1n<<BigInt(b),1]]);
  const z=v++;own(z,i);
  const F=Array.from({length:5},()=>[]);
  [a,b,z].forEach((w,j)=>F[j].push(w));
  for(let j=0;j<3;j++)for(let k=3;k<5;k++){own(v,i);F[j].push(v);F[k].push(v++);}
  rows[i].push(...F);
 }
 const occ=Array.from({length:v},()=>[]);
 const out=rows.map(R=>R.map(()=>[]));
 rows.forEach((R,i)=>R.forEach((T,j)=>T.forEach((a,k)=>occ[a].push([i,j,k]))));
 const b=[],c=[],P=[];
 const add=A=>A.map(a=>{let j=b.length;b.push(a);return j;});
 for(let i=0;i<h;i++){
  const p=[];P.push(p);
  function pin(d){
   const z=add(bits(d?21:42,6));
   p.push(...[1,2,5,4,0,3].map(j=>z[j]));
  }
  for(const a of V[i]){
   const w=add(Array(occ[a].length+3).fill(0));
   occ[a].forEach(([l,j,k],r)=>out[l][j][k]=w[r+2]);
   pin(1);const [z]=add([1]);pin(0);const [r,s]=add([1,1]);pin(0);
   c.push(z,w[1],w[0],r,w.at(-1),s);
  }
  // The next layer's boundary-variable port numbers are not allocated yet.
  for(let j=0;j<rows[i].length;j++){
   const [z]=add([0]);pin(0);const [r,s]=add([1,1]);pin(0);
   c.push(z,[i,j,0],r,[i,j,1],s,[i,j,2]);
  }
 }
 const C=c.map(a=>Array.isArray(a)?out[a[0]][a[1]][a[2]]:a).concat(P.reverse().flat());
 if(C.length!==b.length||new Set(C).size!==b.length||C.some(a=>!Number.isInteger(a)))throw Error('cycle');
 return {b,c:C,veto};
}
function scan(c,b){
 const D=new Int32Array(c.length+1);
 for(let i=0;i<c.length;i++){
  let a=c[i],z=c[(i+1)%c.length];if(a>z)[a,z]=[z,a];
  D[a+1]++;D[z+1]--;
 }
 let j=0,w=0,u=0,L=1,l=1;
 for(let i=1;i<c.length;i++){
  j+=D[i];u=Math.max(u,j+1);
  if(b[i]!==b[i-1]){w=Math.max(w,j+1);l=1;}else L=Math.max(L,++l);
 }
 return [w,u,L];
}
function expected(h){
 let a=1n,b=1n;
 for(let i=0;i<h;i++)[a,b]=[2n*a+b,a];
 return (a+b)*(1n<<BigInt(3*h));
}
const pinWords=[[],[]],perm=[1,2,5,4,0,3];
for(const d of [0,1])for(let x=0;x<128;x++)for(const a of [0,1])for(const b of [0,1]){
 const e=bits(x,7);
 if(a+perm.reduce((w,j,i)=>w+(e[i]+e[i+1])*(1<<j),0)===(d?21:42)+64*b)
  pinWords[d].push([a,b,e.join('')].join(':'));
}
if(pinWords.map(v=>v.sort().join(',')).join('|')!=='0:0:0110000,0:0:1100111|1:1:0011000,1:1:1001111')throw Error('pins');
for(const h of [2,3,5,8,24,80]){
 const {b,c,veto,seams}=tile(h),width=scan(c,b);
 if(width.join()!=='99,99,7'||c.length!==822*h+24)throw Error('length');
 if(h<=8){
  const q=binary(c,b,6),w=countAffine(q);
  if(w.value!==expected(h))throw Error('physical triangle chain');
 }
 // The full canonical core has high rank: test its shape without enumerating it.
 const o=vetoCore(veto,true);
 if(o.core.length!==3*h||o.rank!==2*h+1)throw Error('core');
 console.log(h,c.length,width,o.rank,h<=8?String(expected(h)):'not contracted');
}
~~~

</details>


## An empty veto core at unbounded optimum run cutwidth

The reverse separation also holds on unconditioned physical instances with target runs of length at most seven. For a square k-by-k grid, k≥2, put a boundary bit x at each grid vertex. Orient each edge e from its even chessboard class vertex x to its odd class vertex y. Give it three private bits p_e,z_e,q_e and use these two interfaces:
`Exact-One(x,p_e,z_e)` and `z_e xor y xor q_e = 1`.
Use K2,3 for the first interface and a triangle for the second, with their terminals distinct. The first is equivalent to its parity plus the veto of x=p_e=1; the second has no veto. In the affine system eliminate z_e and q_e in that order. The remaining free bits include all grid vertex bits and all p_e, with no affine equations on them. Each veto has the independent representative p_e, so the canonical core is empty. In particular every assignment to the grid bits extends to the system.

A check on the whole **physical count** is available independently. For a fixed left vertex bit x=0, each of its d incident edges gives two choices of p_e; for x=1 each gives one. For each choice, z_e and q_e are uniquely determined. Every right vertex bit is free. The first interface has two completions for every valid three-terminal setting, and the second one completion. Thus the exact count is `2^(m+|right|) times product over left vertices of (2^d+1)`, where m is the edge count. This formula applies to this family; an empty core does not generally imply a simple count.

**Physical graph certificate.** Compile all the positive Exact-One rows of the two matching gadgets using the locally anchored layout above. The variable segments can come first and the row segments next in bit order, and all pins can appear on one separate traversed portion of the selection cycle. Each original grid vertex variable occurs at most four times and each private variable at most twice. The original zero blocks of all variables are distinct runs, of length at most seven. The two degree-one fillers for a row are consecutive in bit order and lie in a single run distinct from every other row's filler run and all variable runs. In cyclic order the row segment is anchor, first port, first filler, second port, second filler, third port. Hence in the physical run graph the filler run is adjacent to all three participating variable runs. This gives a copy of the variable-row incidence graph as a subgraph, whether or not additional edges (including carry edges) are included. Inside each edge's pair of interfaces this incidence graph has a path from x to y using only that edge's private variables and rows. Paths for different grid edges have no common internal vertices. Contract the internal parts of these paths; the physical run graph contains the entire grid as a minor. The size is `24k²+432m` columns.

For a direct lower bound on *any* run order, a graph of cutwidth w in a specified order has a sequence of bags of size at most w+1: just before visiting the next vertex, take that vertex and the already visited vertices with an unvisited neighbor. Each vertex occurs in a nonempty interval of bags and the bags of adjacent vertices intersect. Deleting vertices and contracting edges preserve such a representation without enlarging any bag: at a contraction replace the intersecting intervals by their union. Thus the grid minor inherits these bags. For every choice of grid row and grid column, their union forms a connected cross. Its occupied bags form an interval, and any two crosses intersect. Pairwise intersecting intervals have a common point, so one bag hits every cross. Fewer than k vertices miss both a row and a column, and therefore miss their union. Some bag has at least k vertices, proving w≥k−1. This bound does not depend on the very wide bit-order scan produced by the example code.

The script checks every claimed incidence and the internally disjoint paths on five physical instances, up to 213,504 columns and 480 independent representatives. Full unconditioned contractions on the three smallest, up to 10,752 columns, agree with the product formula. Combined with the preceding construction, neither parameter bounds the other, even with no long target runs. These are separations between structural parameters, not lower bounds against algorithms that combine them.

<details>
<summary>Physical run-graph certificate and exact count checks</summary>

Reuse propagate, affine with optional seeds, factors, scc, binary and countAffine.

~~~js
const bits=(x,n)=>Array.from({length:n},(_,i)=>(x>>i)&1);
function source(k){
 const W=k*k,F=[],E=[],G=[];let v=W;
 for(let i=0;i<k;i++)for(let j=0;j<k;j++)
 for(const [a,b] of [[i+1,j],[i,j+1]])if(a<k&&b<k){
  let x=i*k+j,y=a*k+b;if((i+j)%2)[x,y]=[y,x];
  E.push([x,y]);const start=F.length,p=v++,z=v++,q=v++,priv=[p,z,q];
  const R=[[x],[p],[z],[],[]];
  for(let i=0;i<3;i++)for(let j=3;j<5;j++){R[i].push(v);R[j].push(v);priv.push(v++);}
  F.push(...R);
  const a0=v++,b0=v++,c0=v++;priv.push(a0,b0,c0);
  F.push([z,a0,b0],[y,a0,c0],[q,b0,c0]);
  G.push({x,y,p,priv,rows:Array.from({length:8},(_,j)=>start+j)});
 }
 return {W,E,F,G,v};
}
function compile(F,n){
 const occ=Array.from({length:n},()=>[]),ports=F.map(()=>[]),b=[],c=[],P=[],V=[],H=[];
 F.forEach((T,i)=>T.forEach((x,j)=>occ[x].push([i,j])));
 const add=A=>A.map(a=>{let j=b.length;b.push(a);return j;});
 function pin(d){
  const z=add(bits(d?21:42,6));P.push(...[1,2,5,4,0,3].map(j=>z[j]));
 }
 for(const T of occ){
  const w=add(Array(T.length+3).fill(0));V.push(w[0]);
  T.forEach(([i,j],k)=>ports[i][j]=w[k+2]);
  pin(1);const [z]=add([1]);pin(0);const [a,f]=add([1,1]);pin(0);
  c.push(z,w[1],w[0],a,w.at(-1),f);
 }
 ports.forEach(([x,y,z])=>{
  const [u]=add([0]);pin(0);const [a,f]=add([1,1]);pin(0);H.push([a,f]);
  c.push(u,x,a,y,f,z);
 });
 for(const p of P)c.push(p);
 if(c.length!==b.length||new Set(c).size!==b.length)throw Error('cycle');
 return {c,b,V,H,ports};
}
function verifyGrid(S,A){
 const {b,c,V,H,ports}=A,I=[];let run=0,L=1,l=1;
 b.forEach((v,i)=>{if(i&&v!==b[i-1]){run++;l=1;}else if(i)L=Math.max(L,++l);I.push(run);});
 if(L>7)throw Error('run cap');
 const U=V.map(p=>I[p]),R=H.map(([a,z])=>{if(I[a]!==I[z])throw Error('split pair');return I[a];});
 if(new Set([...U,...R]).size!==U.length+R.length)throw Error('merged branch runs');
 const J=Array.from({length:run+1},()=>new Set());
 let diff=new Int32Array(run+2);
 c.forEach((p,i)=>{
  let a=I[p],z=I[c[(i+1)%c.length]];
  if(a===z)return;J[a].add(z);J[z].add(a);if(a>z)[a,z]=[z,a];
  diff[a+1]++;diff[z+1]--;
 });
 S.F.forEach((T,i)=>T.forEach((x,j)=>{
  if(U[x]!==I[ports[i][j]]||!J[U[x]].has(R[i]))throw Error('missing incidence');
 }));
 const used=new Set();
 for(const {x,y,priv,rows} of S.G){
  const pool=priv.map(v=>U[v]).concat(rows.map(i=>R[i]));
  pool.forEach(v=>{if(used.has(v)||v===U[x]||v===U[y])throw Error('path overlaps');used.add(v);});
  const allowed=new Set([U[x],U[y],...pool]),q=[U[x]],seen=new Set(q);
  for(const a of q)for(const z of J[a])if(allowed.has(z)&&!seen.has(z)){q.push(z);seen.add(z);}
  if(!seen.has(U[y]))throw Error('no physical route');
 }
 let z=0,w=0;for(let i=1;i<=run;i++){z+=diff[i];w=Math.max(w,z+1);}
 return {L,w};
}
function formula(S){
 const left=new Map();let right=new Set();
 for(const [x,y] of S.E){left.set(x,(left.get(x)??0)+1);right.add(y);}
 let n=1n<<BigInt(S.E.length+right.size);
 for(const d of left.values())n*=1n+(1n<<BigInt(d));
 return n;
}
for(const k of [2,3,4,8,16]){
 const S=source(k),A=compile(S.F,S.v),{L,w}=verifyGrid(S,A);let cw=null;
 if(k<=4){
  const out=countAffine(binary(A.c,A.b,6));
  if(out.value!==formula(S))throw Error('count');
  cw=out.width;
 }
 const privateNormals=new Set(S.G.map(g=>g.p));
 if(privateNormals.size!==S.E.length||[...privateNormals].some(x=>x<S.W))throw Error('transversal');
 console.log(k,A.b.length,L,w,S.E.length,cw);
}
~~~

</details>


## Exact counts are hard even with a full transversal of private veto normals

An empty veto core guarantees feasibility, not easy counting. In fact exact unconditioned counting is #P-complete under polynomial-time Turing reductions even in the following physical subfamily: target runs have length at most six, and every veto after affine elimination has a nonzero normal private to that veto in its own free coordinate. All the instances in the hardness reduction are feasible.

For each edge xy of a graph H use the sequence of matching interfaces
`x xor y xor z = 1` and `Exact-One(z,p,t)`,
with fresh z,p,t. The triangle realizes the first with one completion and K2,3 the second with two completions for every valid setting. Eliminate z and t using their parity equations. The remaining veto forbids p=1 together with x=y. In normal coordinates it has forms p and x xor y; selecting all the p normals gives an independent transversal even modulo the span of the other normals. Every setting of graph bits admits p=0, but not every setting has the same number of extensions. Summing p on one edge leaves the matrix M with rows (1,2) and (2,1) in endpoint bit order, times two internal matchings. Consequently the whole count is exactly `2^|E(H)| Z_M(H)`, where `Z_M(H)=sum_x 2^cut(x)` sums over all vertex bit assignments. Recovering a solution in this family only needs choosing the graph bits and extending locally.

Compile the eight rows per edge with the preceding anchored compiler. For H of maximum degree three every graph variable appears at most three times, z appears twice, and all other private variables appear at most twice. Each variable zero block has length at most six and separate carry pins as before. There are `24|V(H)|+432|E(H)|` columns, a single simple selection cycle, and no externally imposed settings. The degree bound on H therefore implies the stated run-length cap.

**Exact evaluation remains hard at this degree.** On general graphs the usual expansion of each spin factor gives `Z_M(G)=2^m sum_A (-1/2)^|A| 2^k(A)`, where A is an edge subset, m the total edge count, and k(A) the number of components on all vertices. This is a known nonzero factor times `T_G(-3,1/2)`: the random-cluster parameters are q=2 and v=−1/2, giving x=1+q/v and y=1+v. This is a #P-hard point of the [Jaeger–Vertigan–Welsh exact classification](https://doi.org/10.1017/S0305004100068936). Isolated vertices only contribute a known power of two and self-loops a factor one to the spin sum.

To transfer this hardness without increasing the degree, give each incidence of a vertex of degree more than three its own copy. Keep the original edges between the copies, and link the copies of each split vertex on a path with new distinguished edges. Every copy has degree at most three. Write s for the number of distinguished edges. Define Q(r) as the spin sum with matrix M on original edges and weight 1 on an agreeing distinguished edge, r on a disagreeing one. It has degree at most s, and Q(0)=Z_M(G) because distinguished edges now enforce exact equality with weight one. To obtain Q at s+1 distinct points, replace **only** the distinguished edges by paths of even length L=2,4,...,2(s+1). Each path has effective matrix M^L with diagonal a_L=(3^L+1)/2 and off-diagonal b_L=(3^L−1)/2 (the eigenvalues of M are 3 and −1). The resulting spin sum is `a_L^s Q(b_L/a_L)`. The ratios are distinct, the graphs are subcubic, and graphs, integers and rational interpolation all have polynomial size. The physical counter supplies these sums after division by the known power of two above. It follows that computing the physical count is #P-hard under Turing reductions; membership in #P is verification of the selected subset. No hardness is claimed for feasibility here, and the known spin hardness itself is not a new result.

The regression interpolates four source examples. Nine full unconditioned physical contractions, up to 14,520 columns, agree with independent spin sums before interpolation; all interpolated constants agree with direct unsplit spin enumeration. Nine further source-query layouts are checked for occurrence and run-length caps, with the largest containing 70,128 columns; their interpolation uses the spin formula, not physical counting.

<details>
<summary>Subcubic split and stretch, exact interpolation, and physical checks</summary>

Reuse compile from the preceding section, and propagate, affine with optional seeds, factors, scc, binary and countAffine.

~~~js
const bits=(x,n)=>Array.from({length:n},(_,i)=>(x>>i)&1);
function softRows(n,E){
 let v=n;const F=[],privateBits=[];
 for(const [x,y] of E){
  const z=v++,p=v++,t=v++,a=v++,b=v++,c=v++;
  privateBits.push(p);F.push([x,a,b],[y,a,c],[z,b,c]);
  const R=[[z],[p],[t],[],[]];
  for(let i=0;i<3;i++)for(let j=3;j<5;j++){R[i].push(v);R[j].push(v++);}
  F.push(...R);
 }
 return {F,v,privateBits};
}
function split(n,E){
 const inc=Array.from({length:n},()=>[]),D=E.map(e=>e.slice()),J=[];
 let v=n;
 E.forEach((e,i)=>e.forEach((x,j)=>inc[x].push([i,j])));
 inc.forEach((L,x)=>{
  if(L.length<=3)return;
  let p=x;
  L.forEach(([i,j],k)=>{if(k){let q=v++;J.push([p,q]);p=q;}D[i][j]=p;});
 });
 return {n:v,D,J};
}
function stretch(S,L){
 let n=S.n;const E=S.D.slice();
 for(const [x,y] of S.J){
  let p=x;
  for(let j=1;j<L;j++){const q=n++;E.push([p,q]);p=q;}
  E.push([p,y]);
 }
 return {n,E};
}
function effective(S,a,b){
 let g=0n;
 for(let x=0;x<2**S.n;x++){
  let q=1n;
  for(const [i,j] of S.D)if(((x>>i)^(x>>j))&1)q*=2n;
  for(const [i,j] of S.J)q*=((x>>i)^(x>>j))&1?b:a;
  g+=q;
 }
 return g;
}
function constantTerm(P){
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;};
 let a=0n,b=1n;
 for(const [u,v,g] of P){
  let p=g,q=1n;
  for(const [x,y] of P)if(u!==x){p*=-y;q*=v*x-y*u;}
  [a,b]=[a*q+p*b,b*q];const d=gcd(a,b);a/=d;b/=d;
 }
 if(a%b)throw Error('interpolation not integral');
 return a/b;
}
const tests=[
 [3,[[0,1],[1,2],[2,0]]],
 [5,[[0,1],[0,2],[0,3],[0,4]]],
 [5,[[0,1],[0,2],[0,3],[0,4],[1,2],[2,3],[3,4],[4,1]]],
 [6,[[0,1],[0,2],[0,3],[0,4],[0,5],[1,2],[1,3],[1,4],[1,5],[2,3]]]
];
for(const [n,E] of tests){
 const S=split(n,E),P=[];let maxCols=0;
 for(let i=1;i<=1+S.J.length;i++){
  const L=2*i,C=stretch(S,L),{F,v,privateBits}=softRows(C.n,C.E);
  const occ=Array(v).fill(0);F.forEach(T=>T.forEach(x=>occ[x]++));
  if(Math.max(...occ)>3||new Set(privateBits).size!==C.E.length)throw Error('promise');
  const {c,b}=compile(F,v),a=(3n**BigInt(L)+1n)/2n,d=a-1n;
  let run=0,last=-1;for(const e of b){run=e===last?run+1:1;last=e;if(run>6)throw Error('run cap');}
  const g=effective(S,a,d);
  if(n<=5){const z=countAffine(binary(c,b,6));if(z.value!==g*(1n<<BigInt(C.E.length)))throw Error('physical exact count');}
  P.push([a,d,g]);maxCols=Math.max(maxCols,c.length);
 }
 let direct=0n;
 for(let x=0;x<2**n;x++){
  const cut=E.reduce((k,[v,w])=>k+(((x>>v)^(x>>w))&1),0);
  direct+=1n<<BigInt(cut);
 }
 if(constantTerm(P)!==direct)throw Error('wrong unsplit graph value');
 console.log(n,E.length,S.J.length,P.length,maxCols,String(direct));
}
~~~

</details>


## Certifying complete switch rectangles without scanning their cells

Fix a carry profile and a traversal word: at each column use its constant degree, or the degree determined by one changing run's switch. On each changing run choose a nonempty sorted set of candidate switch slots. Consider the Cartesian product of these sets. Fix both the entering selection bit and the required exiting bit; a full cycle with a fixed closing seed is included. We can decide whether **every tuple** extends through the word, and return a concrete failed tuple when it does not, without visiting the cells of the product. This is a test of universality for the given product, not an algorithm for finding a feasible tuple in a mixed product.

Let d_j(v) be the degree at traversal step j given switch tuple v, sigma the entry bit, and
`S_t(v)=sum_{j=1..t} (-1)^j d_j(v)`.
The formally propagated edge is `(-1)^t (sigma+S_t(v))`, even if an earlier edge was nonbinary. At even t, the allowed interval for S_t is `[-sigma,1-sigma]`; at odd t it is `[-1-sigma,-sigma]`. At the exit require the corresponding single value `(-1)^N end - sigma`, where N is the word length. Thus all tuples are valid exactly when the minimum and maximum of each S_t over the product lie in its prescribed interval.

Each S_t is a constant plus one unary function of the slot on each changing run, since each column reads at most one switch. Its extrema are therefore obtained by independently choosing the extremizer on each run. Maintain the minimum and maximum of each unary function under range additions. For a rising zero run at bit slot i, its degree as a function of the selected switch s is 1 if s<i, 2 if s=i, 0 otherwise. One prefix addition and one point addition on the sorted candidate list update the signed function. For a falling one run complement the degree, adding a constant 2 and reversing the updates' signs before weighting by traversal parity. Constant-degree columns change just the scalar. A segment tree per run gives O(D+N log(d+1)) work and O(D) auxiliary space for D total candidate slots and maximum candidate-list length d, not including storage for the input word. Accumulate the sum of extrema incrementally so changing one axis does not require checking every other one. On the first failed prefix (or a failed exit) descend each tree toward its chosen min or max to recover a violating tuple, with O(D) additional work as a loose bound. Passing every step gives a unique transfer with the prescribed entry bit, so a universal fixed-seed rectangle contributes exactly its number of cells.

**An obstruction to compiling arbitrary compatibility with passive ports.** Call a word passive on the product if every nonconstant column is away from the candidate switch slots and reads only one threshold: its degrees are 0 and 1, or 1 and 2, and the set of its candidates that pin an input (degree 0 or 2) is an initial or final interval. Then an even smaller universality certificate works: fix the other coordinates at all minima or all maxima, and vary each coordinate through all candidates. These two stars have at most `2(1+sum_i (|D_i|-1))` tuples.

To prove this, examine the first failure over the full product. Before that step the propagated binary bit is a sum of unary integer functions plus a constant. Its range length equals the sum of their range lengths, and is at most one; consequently it depends on at most one coordinate. If the next degree is constant or depends on that same coordinate, some whole coordinate slice fails, so a star detects it. If the bit and degree depend on different axes, failure occurs where the incoming bit disagrees with a pin, which is a product of a nonempty unary set on the input axis and a nonempty threshold interval containing an endpoint on the degree axis. One of the two stars, varying the input axis, hits that product. If the first failure is at the required exit, the exiting bit still depends on at most one coordinate, and a star again detects it.

Consequently no such passive word with common entry and exit can reject exactly one interior pair of candidate switches while accepting every other pair. A conjunction of independently anchored passive tests cannot do it either: every rejected pair has to be rejected by at least one test, and every test must accept all desired pairs. This blocks the direct approach of giving each missing edge of an arbitrary compatibility matrix its own passive test on the two switch runs. It is not a barrier to constructions that use the actual switch columns, free or shared boundary states, auxiliary axes with projected choices, or domains that are not Cartesian.

The checks compare the first rejected step and its witness over 67,766 explicit tuples. A finite-state exploration covers all passive words over the specified two three-slot axes and degree alphabet by reaching 9,206 prefix states across the two seeds, and checks 27,618 exit predicates (including free exit). Separate direct numerical subset enumeration verifies 200 fixed-seed products on 100 actual two-run cycles.

<details>
<summary>Range updates, first-failure witnesses, and exact tests</summary>

~~~js
function tree(n){
 const M=new Int32Array(4*n),X=new Int32Array(4*n),D=new Int32Array(4*n);
 function go(q,l,r,a,b,d){
  if(b<=l||r<=a)return;
  if(a<=l&&r<=b){M[q]+=d;X[q]+=d;D[q]+=d;return;}
  const j=(l+r)>>1;
  go(2*q,l,j,a,b,d);go(2*q+1,j,r,a,b,d);
  M[q]=D[q]+Math.min(M[2*q],M[2*q+1]);
  X[q]=D[q]+Math.max(X[2*q],X[2*q+1]);
 }
 function extremum(max){
  const A=max?X:M;
  let l=0,r=n,q=1;
  while(r-l>1){
   const j=(l+r)>>1;let a=A[2*q],b=A[2*q+1];
   if(max?a>=b:a<=b){r=j;q*=2;}else{l=j;q=2*q+1;}
  }
  return l;
 }
 return {get min(){return M[1];},get max(){return X[1];},add:(a,b,d)=>go(1,0,n,a,b,d),extremum};
}
function lower(A,s){
 let l=0,r=A.length;
 while(l<r){const i=(l+r)>>1;if(A[i]<s)l=i+1;else r=i;}
 return l;
}
function universal(dom,W,seed,end){
 // A column is either a fixed degree or [axis,bit-slot,target bit].
 const T=dom.map(A=>tree(A.length));let lo=0,hi=0,c=0;
 function fail(t,a,b){
  if(c+lo>=a&&c+hi<=b)return null;
  const max=c+lo>=a;
  return {t,witness:dom.map((A,i)=>A[T[i].extremum(max)])};
 }
 for(let t=1;t<=W.length;t++){
  let sign=t%2?-1:1;
  const col=W[t-1];
  if(typeof col==='number')c+=sign*col;
  else{
   const [i,s,B]=col,A=dom[i],F=T[i],j=lower(A,s);
   if(B){c+=2*sign;sign=-sign;}
   lo-=F.min;hi-=F.max;
   F.add(0,j,sign);if(A[j]===s)F.add(j,j+1,2*sign);
   lo+=F.min;hi+=F.max;
  }
  const bad=t%2?fail(t,-1-seed,-seed):fail(t,-seed,1-seed);
  if(bad)return bad;
 }
 const g=(W.length%2?-end:end)-seed;
 return fail(W.length+1,g,g);
}
function reject(W,v,seed,end){
 let x=seed;
 for(const [j,col] of W.entries()){
  let d=col;
  if(typeof col!=='number'){const [a,s,b]=col;d=v[a]<s?1:v[a]===s?2:0;if(b)d=2-d;}
  x=d-x;if(x!==0&&x!==1)return j+1;
 }
 return x===end?0:W.length+1;
}
let seed=761299;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)|0;return (seed>>>8)%n;}
let bad=0,checks=0;
for(let trial=0;trial<1600;trial++){
 const A=1+rng(4),D=Array.from({length:A},()=>[0,2,4,6,8].filter(()=>rng(3)!==0));
 D.forEach(R=>{if(!R.length)R.push(0);});
 const W=Array.from({length:rng(22)},()=>rng(3)===0?rng(3):[rng(A),rng(10),rng(2)]);
 const s=rng(2),t=rng(2),u=universal(D,W,s,t);let first=W.length+2;
 function walk(v){
  if(v.length===A){const k=reject(W,v,s,t);checks++;if(k)first=Math.min(first,k);return;}
  for(const a of D[v.length])walk([...v,a]);
 }
 walk([]);
 if((u?.t??W.length+2)!==first||u&&reject(W,u.witness,s,t)!==first)throw Error('range check');
 if(u)bad++;
}
let states=0,comparisons=0;
const C=[[0,0],[0,1],[0,2],[1,0],[1,1],[1,2],[2,0],[2,1],[2,2]];
const A=[...Array.from({length:3},(_,x)=>C.map(()=>x))];
for(const i of [0,1])for(const j of [0,1])for(const B of [0,1])
 A.push(C.map(v=>v[i]<=j?1:B?2:0));
for(const s of [0,1]){
 const Q=[String(s).repeat(9)],S=new Set(Q);
 for(const w of Q){
  states++;
  for(const d of A){
   const u=Array.from(w,(x,i)=>x==='2'||Math.abs(d[i]-Number(x)-0.5)>0.5?'2':String(d[i]-Number(x))).join('');
   if(!S.has(u)){S.add(u);Q.push(u);}
  }
  for(const e of [0,1,2]){
   const ok=Array.from(w,x=>x!=='2'&&(e===2||Number(x)===e));comparisons++;
   if(ok.filter(x=>!x).length===1&&!ok[4])throw Error('isolated interior hole');
   if(ok.every((x,i)=>i===4||x)!==ok.every(Boolean))throw Error('star certificate');
  }
 }
}
console.log({bad,checks,states,comparisons});
let physical=0;
for(let trial=0;trial<100;trial++){
 const p=2+rng(4),q=1+rng(5),n=p+q;
 const c=Array.from({length:n},(_,i)=>i);
 for(let i=n-1;i>0;i--){let j=rng(i+1);[c[i],c[j]]=[c[j],c[i]];}
 const W=c.map(i=>i<p?[0,i,0]:[1,i-p,1]),D=[p,q].map(k=>Array.from({length:k},(_,i)=>i).filter(i=>!i||rng(2)));
 const b=Array.from({length:n},(_,i)=>i<p?0:1),target=b.reduce((s,v,i)=>s+(v<<i),0);
 const sets=[new Set(),new Set()];
 for(let m=0;m<1<<n;m++){
  let sum=0;const g=Array(n).fill(0);
  c.forEach((v,i)=>{const u=c[(i+1)%n];if((m>>i)&1){sum+=(1<<v)+(1<<u);g[v]++;g[u]++;}});
  if(sum!==target)continue;
  const j=g.slice(0,p).indexOf(2),k=g.slice(p).indexOf(0);
  if(j<0||k<0)continue;
  sets[(m>>(n-1))&1].add(j+','+k);
 }
 for(let s=0;s<2;s++){
  const R=universal(D,W,s,s),expected=D[0].every(j=>D[1].every(k=>sets[s].has(j+','+k)));
  if((R===null)!==expected||R&&sets[s].has(R.witness.join(',')))throw Error('direct physical orbit');
  physical++;
 }
}
console.log({physical});
~~~

</details>


## Passive incompatibilities survive a freely chosen closing bit

Can the passive isolated-hole obstruction be bypassed by choosing either closing bit separately for each switch tuple? Not in the monotone passive model. Here a column is a constant degree, or it is degree one until a threshold on one axis activates its permanent degree-zero or degree-two pin. The activation intervals are suffixes, as they are for actual passive columns of rising zero and falling one runs ordered by switch slot. A column which never pins is allowed. The word is closed, with the same bit at the two ends but no prescribed value. Actual switch columns, whose special degrees can disappear again, are not passive.

A pin of degree 2b fixes both of its adjacent edge bits to b. Between consecutive active pins, every column has degree one and flips the bit. Thus a tuple with at least one active pin is feasible exactly when every consecutive pin pair agrees after the intervening flips, including the wraparound pair. A sole pin is paired with itself around the full loop. With no pins the even-length word is feasible and the odd-length word is not.

**A failed tuple needs at most two nonminimum coordinates.** Take consecutive conflicting active pins in any failed tuple. Lower every coordinate to its minimum except as needed to retain these two endpoint pins. Since activation is monotone, no new interior pin becomes active, so the same gap still conflicts. The endpoints require at most two coordinates above their minima, set to the least levels activating them. If failure was due to an odd word with no pins, the all-minimum tuple already fails. This gives a direct O(N²) test after threshold preprocessing without enumerating the product: for each possible first pin, scan possible second pins in cyclic order up to one full turn. When checking a candidate pair, the least enabling tuple activates an intervening pin exactly if there is an always-active intervening pin or if either endpoint axis reaches the minimum activation threshold of the intervening columns on that axis. Maintain those minima incrementally as the second endpoint advances. A pair with no active interior pin and incompatible endpoint bits yields the least enabling tuple as a witness. Sorted candidate lists allow threshold preprocessing by binary searches; columns whose activation threshold is beyond the list are never active. Storage is linear in the word and the number of axes. Timestamped arrays allow the minima to be logically reset between scans.

**An upward repair cannot be independent in two axes.** Suppose a failed tuple v has an active pin, and independently increase one or the other of two distinct coordinates. If both single increases make the closed word feasible, their joint increase does not. Fix a conflicting consecutive pin pair at v. Both pins remain active in all four tuples, hence the intervening path must take the same fixed input to the same fixed output in each feasible tuple. With this input fixed, its formal output is a constant plus unary functions of the switch coordinates, obtained by alternating the sum of degrees along the path. It disagrees with the required output at v. The two single changes each restore the required value. By separability their effects add under the joint change, so the joint formal output differs from the required value. This argument allows active pins inside the path after the increases, works across the seam, and does not rely on the parity of the full length.

In particular, on two independently chosen switch axes there cannot be exactly one rejected interior cell with the other cells accepted. If that cell has a pin, apply the upward-square argument. If it has no pins, failure requires odd length and the all-minimum cell would also be rejected. Thus even a closed passive word with free seed cannot implement a single interior-pair veto, and a conjunction of such tests cannot either. This remains a restriction on one candidate construction for arbitrary compatibility, not a result about all fixed-profile cycles or their computational hardness.

The checker compares the scan with both seeds on 62,186 tuples from 2,000 random passive words, verifies 120,310 upward squares, and explores 137,499 reachable two-seed state vectors for all words on a two-axis three-slot alphabet. These are degree-word checks; they do not assert that every such word can be extended to a physical layout with the required switch slots outside the word.

<details>
<summary>Quadratic scan, independent closure checks, and exhaustive small alphabet</summary>

~~~js
function brute(W,v){
 for(let seed=0;seed<2;seed++){
  let b=seed,ok=true;
  for(const [a,t,p] of W){
   const d=a<0||v[a]>=t?2*p:1;
   b=d-b;if(b!==0&&b!==1){ok=false;break;}
  }
  if(ok&&b===seed)return true;
 }
 return false;
}
function forbidden(W,dom){
 // [axis, activation index, pin value]; axis -1 is an always-active pin.
 // An always-inactive degree-one column uses threshold >= domain size.
 const n=W.length,r=dom.length,H=Array(r),epoch=new Int32Array(r);
 const cap=(a,i)=>epoch[a]===i+1?H[a]:Infinity;
 if(n%2&&!W.some(([a,t])=>a<0||t===0))return Array(r).fill(0);
 for(let i=0;i<n;i++){
  const [a,t,x]=W[i];if(a>=0&&t>=dom[a])continue;
  let fixed=false;
  for(let dist=1;dist<=n&&!fixed;dist++){
   const [b,u,y]=W[(i+dist)%n];
   if((b<0||u<dom[b])&&(x^((dist-1)&1))!==y){
    const L=a<0?0:Math.max(t,a===b?u:0);
    const R=b<0?0:Math.max(u,a===b?t:0);
    if((a<0||L<cap(a,i))&&(b<0||R<cap(b,i))){
     const v=Array(r).fill(0);
     if(a>=0)v[a]=L;if(b>=0)v[b]=R;
     return v;
    }
   }
   if(b<0||u===0)fixed=true;else {H[b]=Math.min(cap(b,i),u);epoch[b]=i+1;}
  }
 }
 return null;
}

let rngSeed=784456;
function rng(n){rngSeed=(Math.imul(rngSeed,1664525)+1013904223)|0;return(rngSeed>>>8)%n;}
let tuples=0,closures=0,forbids=0;
for(let k=0;k<2000;k++){
 const r=1+rng(4),D=Array.from({length:r},()=>1+rng(5));
 const W=Array.from({length:1+rng(30)},()=>{const a=rng(r+1)-1;return [a,a<0?0:rng(D[a]+1),rng(2)];});
 const u=forbidden(W,D);let exists=false,sparse=false;
 function walk(v){
  if(v.length<r){for(let j=0;j<D[v.length];j++)walk([...v,j]);return;}
  tuples++;
  if(brute(W,v))return;
  exists=true;if(v.filter(Boolean).length<=2)sparse=true;
  if(!W.some(([a,t])=>a<0||v[a]>=t))return;
  for(let i=0;i<r;i++)if(v[i]+1<D[i])for(let j=0;j<i;j++)if(v[j]+1<D[j]){
   const x=v.slice(),y=v.slice(),z=v.slice();
   x[i]=z[i]=D[i]-1;y[j]=z[j]=D[j]-1;closures++;
   if(brute(W,x)&&brute(W,y)&&brute(W,z))throw Error('upward repair square');
  }
 }
 walk([]);
 if(exists!==Boolean(u)||exists!==sparse||u&&(brute(W,u)||u.some((a,i)=>a>=D[i])||u.filter(Boolean).length>2))
  throw Error('witness');
 if(u)forbids++;
}
const tuples3=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]);
const A=[...Array.from({length:3},(_,x)=>tuples3.map(()=>x))];
for(const a of [0,1])for(const t of [1,2])for(const p of [0,1])
 A.push(tuples3.map(v=>v[a]>=t?2*p:1));
function advance(w,d){
 return Array.from(w,(x,i)=>x==='2'||Math.abs(d[i]-Number(x)-0.5)>0.5?'2':String(d[i]-Number(x))).join('');
}
const C=['0'.repeat(9)+'1'.repeat(9)],S=new Set(C);
for(const w of C){
 const pass=tuples3.map((_,i)=>w[i]==='0'||w[i+9]==='1');
 if(pass.filter(x=>!x).length===1&&!pass[4])throw Error('free-seed hole');
 for(const d of A){
  const u=advance(w.slice(0,9),d)+advance(w.slice(9),d);
  if(!S.has(u)){S.add(u);C.push(u);}
 }
}
console.log({tuples,closures,forbids,freeSeedStates:C.length});
~~~

</details>


## The obstruction survives at the actual switch columns

The passive proof suggested trying the exceptional degree at a switch slot. It does not rescue an isolated interior hole **within one carry profile**. The polarity of a pin changes at that slot, but its presence is still monotone. Keeping the endpoint values as variables makes the path equation separable even when they change.

At bit slot i in a changing zero run, the degree for switch s is 1 if s<i, 2 if s=i, and 0 if s>i. In a changing one run the degrees are the complements 1, 0, and 2. Thus the column is an active pin precisely for s≥i. It has at most two nonempty phases on any sorted candidate list: the singleton s=i with one pin value, and the suffix s>i with the other. A fixed non-unit degree is a single always-active phase.

**Exact description of failure.** For two cyclically ordered positions p,q, also allowing a full turn with p=q, choose one phase at each endpoint. Keep this pair if the prescribed endpoint bits disagree across the degree-one gap. The tuples witnessing this conflict form one Cartesian box: intersect the endpoint phase intervals and the requirements s<i for every changing-run column i inside the gap. A fixed pin in the gap makes the box empty. Each box has lower bounds above the candidate minima on at most two coordinates, those of the endpoints; all remaining requirements are upper bounds. If the word length is odd, add the box where no pin is active at all. The union of these boxes is exactly the failed set by the consecutive-pin criterion, even with both possible closing seeds.

This gives at most four boxes per ordered pair, plus the no-pin case. In the quadratic scan it is not necessary to store the boxes: maintain the minimum activation thresholds already passed, check the at most four pairs of endpoint phases, and use their least compatible candidate ranks to test for a nonempty gap. This again takes O(N²) work after binary-search preprocessing and uses linear space. A failed product always has a counterexample differing from the all-minimum tuple on at most two axes, now even if the word includes every switch column of a physical cycle.

**Upward-square obstruction with varying pin values.** At a failed tuple v with a pin, fix a consecutive conflicting pair p,q. These endpoints stay pins on the whole upward orthant, even if a change in switch position flips their values. If there are m columns strictly between the two positions, every feasible tuple w in the orthant satisfies
`(-1)^m b_p(w) + sum_(j=1..m) (-1)^(m-j) d_j(w) - b_q(w) = 0`,
where b_p and b_q are the endpoint pin values and the d_j are the intervening degrees. This equality is required even if there are additional pins inside the path. Each term is unary in the switch tuple or constant, including the endpoint terms. It fails at v. For changes in two disjoint sets of coordinates, the left side at the joint change is the sum of its values at the two separate changes minus its value at v. Thus all three upgraded tuples cannot be feasible. If a failed tuple has no pin, it is in an odd-length word, in which case the all-minimum tuple fails too. It follows that neither active columns nor free choice of seed allow a two-axis matrix with exactly one rejected interior cell on a product of candidate slots.

This does not say which cells of a mixed product pass, does not exclude arbitrary relations after projections or nonmonotone encodings, and does not apply to a union of different carry profiles without further work. It rules out the direct encoding of a missing edge by a single interior hole even when the real switch events are used and all tests share the same selection cycle in one profile.

The scan finds precisely the failed products among 2,200 random words, checked against both seeds on 237,265 tuples and 640,102 upward squares. On 140 physical single cycles, direct enumeration of edge subsets confirms all 726 candidate tuples in the chosen switching profiles and the reported failed-product witnesses.

<details>
<summary>Endpoint phase scan and independent numerical verification</summary>

~~~js
function degree(col,v){
 if(typeof col==='number')return col;
 const [a,t,B]=col,s=v[a];let d=s<t?1:s===t?2:0;
 return B?2-d:d;
}
function feasible(W,v){
 for(let seed=0;seed<2;seed++){
  let b=seed,ok=true;
  for(const col of W){b=degree(col,v)-b;if(b!==0&&b!==1){ok=false;break;}}
  if(ok&&b===seed)return true;
 }
 return false;
}
function lower(A,t){
 let lo=0,hi=A.length;
 while(lo<hi){const j=(lo+hi)>>1;if(A[j]<t)lo=j+1;else hi=j;}
 return lo;
}
function firstBad(D,W){
 const L=W.length,r=D.length,H=Array(r),epoch=new Int32Array(r);
 const cap=(a,i)=>epoch[a]===i+1?H[a]:Infinity;
 const C=W.map(col=>{
  if(col===1)return null;
  if(typeof col==='number')return {a:-1,first:0,P:[[0,Infinity,col/2]]};
  const [a,t,B]=col,A=D[a],first=lower(A,t),same=A[first]===t,P=[];
  if(same)P.push([first,first,1-B]);
  const j=first+Number(same);if(j<A.length)P.push([j,A.length-1,B]);
  return P.length?{a,first,P}:null;
 });
 if(L%2&&!C.some(p=>p&&p.first===0))return D.map(A=>A[0]);
 for(let i=0;i<L;i++){
  const p=C[i];if(!p)continue;
  for(let dist=1;dist<=L;dist++){
   const q=C[(i+dist)%L];if(!q)continue;
   for(const [x,X,b] of p.P)for(const [y,Y,c] of q.P){
    if((b^((dist-1)&1))===c)continue;
    const {a}=p,k=q.a,s=a===k?Math.max(x,y):x,t=a===k?Math.max(x,y):y;
    if(s>X||t>Y||a>=0&&s>=cap(a,i)||k>=0&&t>=cap(k,i))continue;
    const v=D.map(A=>A[0]);if(a>=0)v[a]=D[a][s];if(k>=0)v[k]=D[k][t];
    return v;
   }
   if(q.first===0)break;
   H[q.a]=Math.min(cap(q.a,i),q.first);epoch[q.a]=i+1;
  }
 }
 return null;
}
let seed=778403;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)|0;return(seed>>>8)%n;}
function each(D,v,F){
 if(v.length===D.length){F(v);return;}
 for(const a of D[v.length])each(D,[...v,a],F);
}
let checked=0,squares=0,fail=0;
for(let trial=0;trial<2200;trial++){
 const r=1+rng(4),D=Array.from({length:r},()=>Array.from({length:6},(_,i)=>i).filter(i=>!i||rng(3)));
 const W=Array.from({length:1+rng(26)},()=>rng(3)===0?rng(3):[rng(r),rng(7),rng(2)]);
 const u=firstBad(D,W);let bad=false;
 each(D,[],v=>{
  checked++;
  if(feasible(W,v))return;bad=true;
  if(!W.some(c=>degree(c,v)!==1))return;
  for(let a=0;a<r;a++)if(v[a]<D[a].at(-1))for(let b=0;b<a;b++)if(v[b]<D[b].at(-1)){
   const x=v.slice(),y=v.slice(),z=v.slice();
   x[a]=z[a]=D[a].at(-1);y[b]=z[b]=D[b].at(-1);squares++;
   if(feasible(W,x)&&feasible(W,y)&&feasible(W,z))throw Error('upward repair square with active slots');
  }
 });
 if(bad!==Boolean(u)||u&&(feasible(W,u)||u.filter((v,a)=>v!==D[a][0]).length>2))throw Error('failed witness');
 if(u)fail++;
}
let physical=0,choices=0,feasibleChoices=0;
for(let k=0;k<140;k++){
 const R=2+2*rng(3),D=[],P=[];
 for(let a=0;a<R;a++){
  const d=1+rng(R===2?5:2);
  D.push(Array.from({length:d},(_,t)=>t).filter(t=>!t||rng(3)));
  for(let t=0;t<d;t++)P.push([a,t,a%2]);
 }
 if(P.length===2){P.push([1,1,1]);D[1].push(1);}
 const N=P.length,C=Array.from({length:N},(_,i)=>i);
 for(let i=N-1;i>1;i--){const j=1+rng(i);[C[j],C[i]]=[C[i],C[j]];}
 const W=C.map(i=>P[i]),T=new Set(),target=P.reduce((s,[a,t,b],i)=>s+(b<<i),0);
 for(let mask=0;mask<1<<N;mask++){
  let s=0;const g=Array(N).fill(0);
  C.forEach((v,i)=>{const u=C[(i+1)%N];if((mask>>i)&1){s+=(1<<v)+(1<<u);g[v]++;g[u]++;}});
  if(s!==target)continue;
  const V=Array(R).fill(-1);
  P.forEach(([a,t,b],i)=>{if(g[i]===(b?0:2))V[a]=t;});
  if(V.every(v=>v>=0))T.add(V.join(','));
 }
 let expected=false;
 each(D,[],v=>{
  const ok=T.has(v.join(','));choices++;
  if(ok)feasibleChoices++;else expected=true;
  if(ok!==feasible(W,v))throw Error('physical enumeration');
 });
 const u=firstBad(D,W);
 if(expected!==Boolean(u)||u&&T.has(u.join(',')))throw Error('physical witness');
 physical++;
}
console.log({checked,squares,fail,physical,choices,feasibleChoices});
~~~

</details>


## A logarithmic search for the first conflicting gap

The quadratic universality scan above can be replaced by a near-linear test, even with actual switch columns, free closing seed and an arbitrary number of axes. The algorithm returns a failed tuple, or certifies that the whole product passes. Its running time is O(N log(N+1) + N log(d+1) + r) on sorted candidate lists of maximum size d, with O(N+r) extra space for r axes. It does not construct the quadratic list of forbidden boxes.

Duplicate the traversal word so that a forward gap starting in the first copy and ending within a full turn is an ordinary interval. Position indices in this doubled word are absolute; in particular, parity includes the wrap if the original length is odd. Preprocess the pin phases and their lower ranks. Call a position global if its pin is already active at the all-minimum tuple; also include fixed non-unit degrees. Store the nearest global position in each direction. For each variable axis separately, index its positions by traversal location. A min segment tree on their activation ranks finds the nearest position after or before a given location with rank at most a given threshold. The query keeps the segment tree's left or right order and skips subtrees whose minimum is too high. It decomposes an initial or final interval into O(log N) subtrees, finds the first eligible subtree, then descends once. The total size of all these trees is linear.

Fix a possible first endpoint p and a phase of p of lower rank t. If a conflicting pair uses at most one axis, it is enough to check *single-axis settings*. In the same-axis case choose the endpoint whose phase has larger lower rank, and put that axis at the larger lower rank; both endpoint phases still hold. Set all other axes to their minima. Monotonicity preserves the gap. If one or both endpoints are fixed pins the same argument applies, with no restriction from a fixed phase. Thus for every endpoint phase at its lower rank, inspect both nearest active positions under its single-axis setting. Each search only needs the nearest global position and nearest active position on the endpoint's axis. Include the same physical endpoint in the other copy, to allow a sole pin's full-turn gap.

For distinct endpoint axes, the least enabling tuple simply selects the two phase lower ranks independently. For a first phase p, let U be the earliest among its next same-axis pin active at t, its next global pin, and the end of one turn excluding its own duplicate. A possible second phase q must be in the interval (p,U]. A q on a different axis cannot itself be the first blocking same-axis pin, so the weak upper bound is harmless. A q at the next global pin is allowed. For each second phase q, precompute V(q), the previous pin on its own axis active at the phase's lower rank (minus infinity for fixed pins). The absence of interior pins on q's axis is exactly V(q)<p when q is on a different axis. Earlier positions outside the doubled word cannot affect this test.

A directed gap conflicts exactly when the two phase colors `pin bit xor (absolute position mod 2)` are equal. Hence for p the remaining query is: among second phases of its color with locations in (p,U], find one of a different axis with smallest V(q). Use a segment tree on each color's phase locations, keeping in each node its two smallest V(q) records from distinct axes. These two records suffice under range merging and exclusion of one specified axis. If an eligible record has V(q)<p, the two phase ranks give a witness. This also handles two variable axes when one endpoint is already active at rank zero. The odd-length no-pin case is checked separately at the all-minimum tuple, as before. All checks together exhaust the conflicting-gap descriptions from the preceding section.

The implementation agrees with both-seed enumeration on 237,265 candidate tuples and with direct numerical subset search on 140 cycles. It also agrees with the quadratic scan on 100 larger words. On a universally feasible paired word of 16,384 positions and 8,192 axes, it certifies the full product without enumeration; changing one pin then yields a verified failing tuple. This only certifies a rectangle or gives a counterexample, not a way to find an accepting tuple in a mixed rectangle.

<details>
<summary>Nearest active pins and colored interval minima</summary>

For the earlier random and physical tests, replace calls to firstBad by fastBad and retain firstBad as the quadratic comparator. The additional tests after this implementation reuse feasible and the seeded rng from the previous section.

~~~js
function lb(A,x){let l=0,r=A.length;while(l<r){const m=(l+r)>>1;if(A[m]<x)l=m+1;else r=m;}return l;}
function phases(D,W){
 return W.map(col=>{
  if(col===1)return null;
  if(typeof col==='number')return {a:-1,first:0,P:[[0,Infinity,col/2]]};
  const [a,t,B]=col,A=D[a],first=lb(A,t),same=A[first]===t,P=[];
  if(same)P.push([first,first,1-B]);
  const j=first+Number(same);if(j<A.length)P.push([j,A.length-1,B]);
  return P.length?{a,first,P}:null;
 });
}
function lineIndex(A,T){
 let n=1;while(n<A.length)n*=2;
 const M=Array(2*n).fill(Infinity);
 T.forEach((v,i)=>M[n+i]=v);
 for(let i=n-1;i;i--)M[i]=Math.min(M[2*i],M[2*i+1]);
 function go(i,l,r,a,b,h,back){
  if(r<=a||b<=l||M[i]>h)return -1;
  if(r-l===1)return l;
  const j=(l+r)>>1;
  if(back){const q=go(2*i+1,j,r,a,b,h,back);return q<0?go(2*i,l,j,a,b,h,back):q;}
  const q=go(2*i,l,j,a,b,h,back);return q<0?go(2*i+1,j,r,a,b,h,back):q;
 }
 return {
  next(i,h){const x=go(1,0,n,lb(A,i+1),A.length,h,false);return x<0?Infinity:A[x];},
  prev(i,h){const x=go(1,0,n,0,lb(A,i),h,true);return x<0?-Infinity:A[x];}
 };
}
function merge(A,B){
 const W=[...A,...B].sort((a,b)=>a.prev-b.prev),R=[];
 for(const a of W){if(!R.some(b=>a.a===b.a))R.push(a);if(R.length===2)break;}
 return R;
}
function colorIndex(A){
 const P=A.map(q=>q.i);let n=1;while(n<A.length)n*=2;
 const T=Array.from({length:2*n},()=>[]);
 A.forEach((q,i)=>T[n+i]=[q]);for(let i=n-1;i;i--)T[i]=merge(T[2*i],T[2*i+1]);
 return (a,b,exclude)=>{
  let R=[];
  for(let l=n+lb(P,a),r=n+lb(P,b+1);l<r;l>>=1,r>>=1){
   if(l&1)R=merge(R,T[l++]);if(r&1)R=merge(R,T[--r]);
  }
  return R.find(q=>q.a!==exclude);
 };
}
function fastBad(D,W){
 const L=W.length,base=phases(D,W),C=base.concat(base),next=Array(2*L),prev=Array(2*L),A=new Map();
 let p=-Infinity,q=Infinity;
 for(let i=0;i<C.length;i++){
  prev[i]=p;next[C.length-1-i]=q;
  if(C[i]?.first===0)p=i;
  if(C[C.length-1-i]?.first===0)q=C.length-1-i;
  const z=C[i];
  if(z&&z.a>=0){
   if(!A.has(z.a))A.set(z.a,[[],[]]);const [U,V]=A.get(z.a);
   U.push(i);V.push(z.first);
  }
 }
 if(L%2&&p===-Infinity)return D.map(v=>v[0]);
 const E=new Map([...A].map(([a,[U,V]])=>[a,lineIndex(U,V)]));
 const K=[[],[]],out=(a,t,b=-1,u=0)=>{
  const v=D.map(R=>R[0]);if(a>=0)v[a]=D[a][t];if(b>=0)v[b]=D[b][u];return v;
 };
 const bad=(i,j,a,b)=>(a^(i&1))===(b^(j&1));
 for(let i=0;i<C.length;i++){
  const z=C[i];if(!z)continue;
  for(const [t,,b] of z.P){
   const h=E.get(z.a)?.prev(i,t)??-Infinity;
   K[b^(i&1)].push({i,a:z.a,t,prev:h});
  }
 }
 const query=K.map(colorIndex);
 const value=(j,a,t)=>C[j].P.find(([u,v])=>u<=(C[j].a===a?t:0)&&(C[j].a===a?t:0)<=v)[2];
 for(let i=0;i<L;i++){
  const z=C[i];if(!z)continue;
  for(const [t,,b] of z.P){
   const H=E.get(z.a),a=i+L;
   const n=Math.min(next[i],H?.next(i,t)??Infinity);
   const p=Math.max(prev[a],H?.prev(a,t)??-Infinity);
   if(n<=i+L&&bad(i,n,b,value(n,z.a,t)))return out(z.a,t);
   if(p>=i&&bad(p,a,value(p,z.a,t),b))return out(z.a,t);
   const cap=Math.min(n,i+L-1);
   const w=query[b^(i&1)](i+1,cap,z.a);
   if(w&&w.prev<i)return out(z.a,t,w.a,w.t);
  }
 }
 return null;
}

for(let trial=0;trial<100;trial++){
 const r=1+rng(30),D=Array.from({length:r},()=>[0,2,4,7,9]);
 const W=Array.from({length:50+rng(230)},()=>rng(20)===0?rng(3):[rng(r),1+rng(10),rng(2)]);
 const slow=firstBad(D,W),fast=fastBad(D,W);
 if(Boolean(slow)!==Boolean(fast)||fast&&feasible(W,fast))throw Error('large comparison');
}
for(const r of [12,512,8192]){
 const D=Array.from({length:r},()=>[0,2]),W=[];
 for(let a=0;a<r;a++)W.push([a,1,0],[a,1,0]);
 if(fastBad(D,W))throw Error('universal paired word');
 W[W.length-1]=[r-1,1,1];
 const t=fastBad(D,W);
 if(!t||feasible(W,t))throw Error('single modified pin');
}
~~~

</details>


## Finding a solution in a prescribed binary switch product is NP-complete

The universal checker above asks whether **every** tuple in a prescribed product of slots closes the cycle. The analogous existential question is NP-complete, even if the carry profile is supplied, every branching run has two permitted slots (its first and last), all branching runs are zero runs, and the maximum target run length is six. This concerns the *prescribed* product, not the unrestricted choice of every slot in each run.

Reduce from positive ONE-IN-THREE SAT, the ternary relation in [Schaefer, 1978, Section 2](https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf). For the run-length bound, replace each occurrence of a variable by a separate copy. Tie successive copies $x,y$ by the two clauses `EO(x,p,q)` and `EO(y,p,q)`, where the two auxiliaries are fresh per tie. Subtracting the equations gives $x=y$; either common value extends to the auxiliaries. An occurrence copy then appears at most three times, each auxiliary appears twice, and each clause has three distinct variables. This preprocessing preserves feasibility, not necessarily counts.

For each variable write a zero run in numerical order: the lower slot $L$, one column per clause occurrence, a private column $P$, and the higher slot $H$. Its supplied carries are $0$ in and $1$ out. Choose $L$ for false and $H$ for true. In this direction a column strictly before the switch has degree zero, the switch has degree two, and a column after it has degree one. Follow the zero run by three target-one columns: the first returns the carry to zero and has degree zero, while the other two keep it at zero and have degree one. Finally, for each clause append the target bits `011` with all boundary carries zero, supplying one more degree-zero anchor and two degree-one spacers. All these blocks start and end at carry zero on their exterior. The target starts and ends with the prescribed legal exterior carry zero. The resulting bit order has zero runs of length at most six and one runs of length three; each new block starts at a zero.

Now form the selection cycle in a different order. Every block has six columns and begins with its own degree-zero anchor; concatenate the blocks and close the cycle. Denote by $g_1,g_2$ its respective degree-one spacers. Use these two orders:

- **Variable:** `anchor, P, L, g1, H, g2`.
- **Clause:** `anchor, occurrence1, g1, occurrence2, g2, occurrence3`.

To verify the constraints, call a degree-zero or degree-two column a pin, with pin bit equal to half its degree. At absolute cycle position $i$, give it colour `pin bit xor (i mod 2)`. Between pins, degree-one columns toggle each edge bit. Two successive pins therefore permit precisely the same intervening assignment if and only if their colours differ. This also applies over the closing seam because the cycle length is even. Each anchor has colour zero, and because an anchor fixes both its incident edges, every valid tuple has exactly one selected edge set.

In a variable block, if $L$ is chosen, its lone interior pin is $L$, of colour one. If $H$ is chosen, the three interior pins $P,L,H$ have colours $1,0,1$. Either word connects the two colour-zero anchors. This private block is essential: it deals with the **actual switch columns**, not just with passive tests of their slot choices. In a clause block each true occurrence is a degree-zero pin at odd position, hence has colour one, and each false occurrence is not a pin. Zero true occurrences leave adjacent anchors of equal colour. Two or three true occurrences leave consecutive interior pins of equal colour. Exactly one true occurrence is the only case in which the interval closes.

The instance has $6(r+m)$ columns for $r$ variables and $m$ clauses after occurrence splitting. A satisfying assignment and an accepting slot tuple correspond through the two choices, and the numerical edge weights are $2^i+2^j$ for all successive columns in the explicit simple cycle. Constructing the instance takes polynomial bit size; membership in NP follows from verifying the selected cycle edges and the prescribed profile and slot restrictions, or from the linear two-seed degree scan given the tuple. The reduction from an already bounded formula gives one accepted tuple per satisfying assignment. We do not infer a parsimonious reduction from the *unbounded* input through the auxiliary ties.

This separates two queries on exactly the same representation: certifying a whole rectangle is fast, whereas finding a single feasible tuple is NP-hard. The bounded run length and binary domains alone are therefore not sufficient hypotheses for a polynomial mixed-product witness algorithm, unless P=NP. It does not settle P vs NP, say that all instances are hard, or imply any worst-case exponent without a further assumption.

The test below builds physical numerical columns, evaluates required degrees from actual carries and verifies each returned edge subset by its BigInt sum. It compares 42,630 binary tuples on 350 formulas and 16,552 additional tuples through four bounded-occurrence checks. A separate numerical meet-in-the-middle search over subsets verifies three small cases before filtering on profile and designated slots; one has an unrestricted solution but no solution in the specified product. A structural stress instance has 47,928 columns.

<details>
<summary>Physical compiler, two independent numerical checks, and occurrence splitting</summary>

~~~js
function compile(n,C){
 const T=[], mk=t=>(T.push(t),T.length-1);
 const O=C.map(q=>q.map(()=>-1)), V=[], K=[];
 const occ=Array.from({length:n},()=>[]);
 C.forEach((q,j)=>q.forEach((v,k)=>occ[v].push([j,k])));
 for(let i=0;i<n;i++){
  const L=mk(0);for(const [j,k] of occ[i])O[j][k]=mk(0);
  const P=mk(0),H=mk(0),A=mk(1),G=mk(1),F=mk(1);
  V.push({L,H,A});K.push([A,P,L,G,H,F]);
 }
 for(const [x,y,z] of O)K.push([mk(0),x,mk(1),y,mk(1),z]);
 const perm=K.flat(), N=T.length;
 if(perm.length!==N||new Set(perm).size!==N||N!==6*(n+C.length))throw Error('columns');
 const big=i=>1n<<BigInt(i);
 return {V,T,perm,N,target:T.reduce((s,t,i)=>s+BigInt(t)*big(i),0n),weights:perm.map((p,i)=>big(p)+big(perm[(i+1)%N]))};
}
function ok(C,x){return C.every(q=>q.reduce((s,v)=>s+x[v],0)===1);}
function physical(F,x){
 const {V,T,perm,N,target,weights}=F,c=Array(N+1).fill(0);
 V.forEach(({L,H,A},i)=>{for(let j=(x[i]?H:L)+1;j<=A;j++)c[j]=1});
 const d=T.map((t,i)=>t+2*c[i+1]-c[i]);let count=0;
 for(let seed=0;seed<2;seed++){
  let b=seed,s=0n,k=0;
  for(;k<N;k++){
   b=d[perm[k]]-b;if(b<0||b>1)break;
   if(b)s+=weights[k];
  }
  if(k===N&&b===seed){if(s!==target)throw Error('reconstructed sum');count++;}
 }
 return count;
}
function split(n,C){
 const A=Array.from({length:n},()=>[]);let m=0;
 const Z=C.map(q=>q.map(v=>(A[v].push(m),m++)));
 for(const a of A)for(let i=1;i<a.length;i++){
  const p=m++,q=m++;Z.push([a[i-1],p,q],[a[i],p,q]);
 }
 return {m,Z};
}
function fromSums(F){
 const {V,T,perm,N,target,weights}=F,k=Math.floor(N/2);
 function list(lo,hi){
  let out=[[0n,0]];
  for(let i=lo;i<hi;i++)out=out.concat(out.map(([v,m])=>[v+weights[i],m|(1<<i)]));
  return out;
 }
 const M=new Map();for(const [v,x] of list(0,k)){
  if(!M.has(v))M.set(v,[]);M.get(v).push(x);
 }
 let all=0,restricted=0;
 for(const [s,y] of list(k,N))for(const x of M.get(target-s)??[]){
  all++;const flag=x|y,B=Array(N).fill(0);
  for(let i=0;i<N;i++)if(flag>>i&1){B[perm[i]]++;B[perm[(i+1)%N]]++;}
  const pair=new Map(V.map(v=>[v.L,v.H]));
  let c=0,valid=true;
  for(let i=0;i<N;){
   const H=pair.get(i);
   if(H!==undefined){
    const sw=[];for(let j=i;j<=H;j++){
     const next=(B[j]+c-T[j])/2;if(next!==c)sw.push(j);c=next;
    }
    valid&&=c===1&&sw.length===1&&(sw[0]===i||sw[0]===H);i=H+1;
   }else{
    c=(B[i]+c-T[i])/2;valid&&=c===0;i++;
   }
  }
  if(valid)restricted++;
 }
 return [all,restricted];
}
let random=923123;function rng(n){random=(Math.imul(random,1664525)+1013904223)>>>0;return Number(BigInt(random>>>7)%BigInt(n));}
function all(n,fn){for(let k=0;k<2**n;k++)fn(Array.from({length:n},(_,i)=>k>>i&1));}
let tested=0, pos=0, maxN=0;
for(let k=0;k<350;k++){
 const n=1+rng(9), C=Array.from({length:1+rng(11)},()=>Array.from({length:3},()=>rng(n))),F=compile(n,C);
 maxN=Math.max(maxN,F.N);
 all(n,x=>{tested++;const a=Number(ok(C,x));pos+=a;if(physical(F,x)!==a)throw Error('profile count');});
}
for(const [n,C] of [[3,[[0,1,2]]],[3,[[0,1,2],[0,2,1]]],[2,[[0,0,1],[0,1,1]]]]){
 let expected=0;all(n,x=>expected+=Number(ok(C,x)));
 const actual=fromSums(compile(n,C));if(expected!==actual[1])throw Error('subset sums');
 print([n,C,actual]);
}
let sides=0;
for(const [n,C] of [[2,[[0,0,1],[0,1,1]]],[1,[[0,0,0]]],[2,[[0,1,1]]],[3,[[0,1,2]]]]){
 const {m,Z}=split(n,C),F=compile(m,Z),collect=new Set();
 if(Math.max(...Z.flat().map(v=>Z.flat().filter(x=>x===v).length))>3||F.T.join('').match(/0{7,}|1{4,}/))throw Error('bounded profile');
 if(Z.some(r=>new Set(r).size!==3))throw Error('distinct positions');
 all(m,x=>{sides++;const a=Number(ok(Z,x));if(physical(F,x)!==a)throw Error('split profile');if(a)collect.add(x.slice(0,C.length*3).join(''));});
 all(n,x=>{if(collect.has(C.flat().map(v=>x[v]).join(''))!==ok(C,x))throw Error('split projection');});
}
const C=Array.from({length:500},()=>[0,1,2]), {m,Z}=split(3,C), F=compile(m,Z);
if(F.T.join('').match(/0{7,}|1{4,}/)||new Set(F.perm).size!==F.N)throw Error('stress');
print({tested,pos,maxN,sides,stress:F.N});
~~~

</details>


## A matching algorithm for binary choices with at most two exposed unit changes

A prescribed binary product is tractable under the following checkable promise on its **degree word**, not just on the lengths of its numerical runs:

1. Optionally remove fixed-anchor intervals whose interior depends on one axis only, and evaluate both values of that axis locally. A fixed anchor is a column of constant degree zero or two; it sets both neighboring edge bits. Keep the remaining bits adjacent to interval endpoints fixed to those boundary values. Intersect the permitted values if multiple removed intervals apply to one axis. Empty domains reject; a forced axis is substituted everywhere. A wholly constant interval can likewise be checked and removed. An interval whose endpoint anchors are the same column is allowed if it leaves no cycle edge outside it.
2. In the remaining graph, each free axis changes at most two column degrees. At every such column the two degrees differ by one.

The private switch block of the preceding compiler meets step 1 (both values pass). As a consequence, the compiler's instances with each variable appearing in at most two clause positions satisfy the promise. The argument below also handles interleaved positions, both signs, pins of either degree, and intervals with no fixed anchor. It does not impose an Exact-One relation on individual gaps.

For each remaining column $v$ write $d_v(x)$ for its required degree, subtracting already fixed selected edge bits when applicable. Put $f_v=\max_x d_v(x)$. At a changing column introduce precisely one auxiliary incidence whose selected bit must be $z_v=f_v-d_v(x)$. It is a Boolean literal of the axis variable. For two ports of the same axis with identical literals, put one edge between the ports, so their two auxiliary incidences have the same bit. For complementary literals, connect the ports through a new vertex of required degree one, so exactly one incidence is selected. For a single port use one edge to an unrestricted leaf. Parallel copies of an original edge are allowed and remain separately marked. At constant columns put $f_v=d_v$ without an auxiliary incidence. Reject any forced residual negative degree and any demand exceeding available incidences. Nonnegative admissible demands suffice for applying the construction; if just one value of an axis yields an out-of-range residual degree, substitute the other first. Zero exposed ports require no gadget.

These degree demands are now ordinary exact graph degree constraints except that the new leaves are free. Every feasible original edge subset determines the literal at every exposed port, so the extension to auxiliary edges is unique. Conversely, an auxiliary solution gives consistent literals, hence a slot choice for every axis that has a port; choose any surviving slot for an unseen axis. Reinsert the unique fillings of the discarded intervals at their anchored boundaries. This is a feasibility and witness result, not a polynomial exact-count claim.

For completeness, adapt the classical [Tutte factor-to-matching construction](https://doi.org/10.4153/CJM-1954-033-3): use one port per incidence, join the two ports for each graph edge, and at each vertex of exact demand $f$ join its ports to $\deg-f$ new dummy vertices. Require saturation of its incidence ports and its dummies. The incidence port of an unrestricted leaf need not be saturated. A matching saturating the required vertices is equivalent to the demands, by interpreting the edges matched between endpoint ports as selected. It can be found by maximum-weight matching with each edge weighted by the number of its required endpoints. For a cycle with these gadgets all degrees are bounded by three and the expanded graph is linear in the word length. Thus the step from two such exposures to the general hard three-use construction cannot be inferred merely from the presence of varied pin colours or from straddling several anchors. As an immediate parameterized variant, branch on the $k$ axes violating step 2 after step 1, and apply the algorithm to each remaining word in $2^k\operatorname{poly}(N)$ time.

The first check below enumerates 112,728 original edge subsets across 800 mixed degree words, comparing the reduced graph's projections, including uniqueness of extensions in 838 feasible cases. The second uses the preceding physical compiler and confirms the effect of removing its private anchored intervals against 400 original numerical slot tuples. These are exhaustive small-instance comparisons of the reduction, not performance benchmarks for a matching implementation.

<details>
<summary>Exhaustive gadget and physical checks</summary>

Reuse `compile`, `physical` and `all` from the preceding section, through the definition of `all` (omit its test driver).

~~~js
function reduce(D){
 const f=D.map(p=>typeof p==='number'?p:Math.max(p[1],p[2])),N=D.length;
 const edges=D.map((_,i)=>[i,(i+1)%N,0]),ports=new Map();
 D.forEach((p,i)=>{if(typeof p==='number')return;
  const [a,l,h]=p;if(Math.abs(l-h)!==1)throw Error('non-unit change');
  if(!ports.has(a))ports.set(a,[]);ports.get(a).push([i,Number(l>h)]);
 });
 for(const [[v,s],w] of ports.values()){
  if(!w){edges.push([v,f.length,1]);f.push(-1);continue;}
  if(s===w[1])edges.push([v,w[0],1]);
  else{edges.push([v,f.length,1],[w[0],f.length,1]);f.push(1);}
 }
 return {f,edges};
}
function degrees(R,mask){
 const d=R.f.map(()=>0);R.edges.forEach(([u,v],j)=>{if(mask>>j&1){d[u]++;d[v]++;}});
 return d;
}
function factors(R,cb){
 for(let mask=0;mask<2**R.edges.length;mask++) {
  const d=degrees(R,mask);
  if(d.every((x,j)=>R.f[j]<0||x===R.f[j]))cb(mask,d);
 }
}
function allowed(D,d){
 const seen=new Map();
 return D.every((p,i)=>{
  if(typeof p==='number')return p===d[i];
  const a=p[0],bit=p.indexOf(d[i],1)-1;
  if(bit<0||seen.has(a)&&seen.get(a)!==bit)return false;
  seen.set(a,bit);return true;
 });
}
let cases=0, finite=0, projected=0;
for(let trial=0;trial<800;trial++){
 const N=3+rng(7), cnt=Array(4).fill(0);
 const D=Array.from({length:N},()=>{
  const a=rng(4);
  if(rng(3)===0||cnt[a]===2)return rng(3);
  cnt[a]++;const l=rng(2),r=rng(2);return [a,l+r,l+(r^1)];
 });
 const R=reduce(D),seen=new Set();
 factors(R,(mask,d)=>{
  const p=mask&((1<<N)-1);
  if(!allowed(D,degrees({f:D,edges:R.edges.slice(0,N)},p))||seen.has(p))throw Error('projection');
  seen.add(p);
 });
 for(let mask=0;mask<2**N;mask++){
  if(allowed(D,degrees({f:D,edges:R.edges.slice(0,N)},mask))!==seen.has(mask))throw Error('cycle subset');
  finite++;
 }
 projected+=seen.size;cases++;
}
let physicalCases=0;
for(let j=0;j<20;j++){
 const n=3+rng(4),rows=1+rng(Math.floor(n*2/3)), bag=Array.from({length:2*n},(_,i)=>i%n);
 for(let i=bag.length-1;i>0;i--){const k=rng(i+1);[bag[i],bag[k]]=[bag[k],bag[i]];}
 const C=Array.from({length:rows},(_,i)=>bag.slice(3*i,3*i+3)),F=compile(n,C);
 const owner=new Map();
 F.V.forEach(({L,H},i)=>{for(let p=L+1;p<H-1;p++)owner.set(p,i);});
 const D=F.perm.flatMap((p,i)=>{
  if(i<6*n)return i%6===0?[0]:[]; // retain the bounding anchors
  if(owner.has(p))return [[owner.get(p),1,0]];
  return [F.T[p]];
 });
 const R=reduce(D);
 if(!R.f.every(x=>x>=-1&&x<=2))throw Error('demand');
 all(n,x=>{
  const T=D.map(p=>Array.isArray(p)?p[1+x[p[0]]]:p);
  let b=0;
  const valid=T.every(v=>{b=v-b;return b===0||b===1;})&&b===0;
  if(Number(valid)!==physical(F,x))throw Error('physical reduction');
  physicalCases++;
 });
}
print({cases,finite,projected,physicalCases});
~~~

</details>


## Contracting anchor-free private intervals into the matching reduction

The preceding matching criterion can be tested after eliminating **anchor-free** local choices, not just intervals bounded by fixed pins. Consider a proper interval of columns in cycle order such that every axis on which an interior column depends has *all* its changing columns inside the interval. Use disjoint such intervals; no fixed anchor is required. The complement sees the interval only through the two binary edge bits crossing its boundary. In particular, if the interval depends on at most one binary axis, its exact boundary relation $R\subseteq\{0,1\}^2$ can be computed in linear time: try the two left bits and both axis values, propagate $e_{i+1}=d_i-e_i$, and keep successful pairs, along with a witness for each. The same procedure costs $O(2^k L)$ for $k$ internal axes and length $L$. A word consisting entirely of an eliminable interval can instead be evaluated with the ordinary two-seed closure check. No running-time assumption about finding the intervals is necessary: the proposed disjoint intervals and their private axes can be checked by scanning the degree word and its axis labels.

**Every binary boundary relation can be compiled into the same degree-constraint machinery** as in the preceding section, allowing free leaves.

- Empty relation rejects; the full relation terminates both boundary edges in independent free leaves.
- A singleton terminates each edge in a vertex of required degree zero or one, according to its bit. Two adjacent cells of the Boolean square fix one bit and leave the other free.
- The two diagonal cells impose equality or complementarity. A vertex of required degree one enforces complementarity of two edges; putting two such vertices in series enforces equality.
- For three cells, independently complement each external bit as needed to send the one forbidden pair to $00$. A complement uses a vertex of required degree one. Bring the resulting two edges to a vertex of required degree two, with one additional edge to a free leaf. Then $a+b+f=2$ for some $f\in\{0,1\}$ exactly when at least one of the two bits is on.

Attach the resulting gadgets to the original boundary edges, each retaining its bit. Every solution of the reduced graph lifts by the stored interval witnesses; conversely, restricting an original solution to the surviving edges satisfies each exact relation, which has an extension to its own gadget. Use distinct wire edges (if necessary two degree-one subdivisions keep the same bit) when gluing gadgets. Nothing is assumed about the parity of the boundary relation; the free leaves are what allow three cells. This is a feasibility reduction, not a way to forget internal witness multiplicities in an exact count.

Thus, after these contractions, the remaining axes may use the previous two-unit-change matching construction, with arbitrary interleaving outside the intervals. With at most $k$ private axes per interval the preprocessing costs $O(2^k N)$, followed by polynomial matching. In particular a genuine $0\leftrightarrow2$ switch can disappear from the decision instance **without an adjacent fixed pin,** provided its axis is wholly contained in such an interval.

**Physical example with no fixed pin.** Repeat the numerical target block `001111`. Prescribe each block to begin and end at carry zero, to switch up at one of its first two columns, and to switch down at one of the next two. The last two columns stay at carry zero and have degree one. Call the up and down pairs $U_L,U_H$ and $D_L,D_H$, and the two remaining columns $g_1,g_2$. Traverse the cycle by the repeating block `U_L,g1,U_H,D_L,g2,D_H`. The two three-column intervals have respectively the two degree words `211/012` and `011/210`. Their signatures are respectively $\{01,11\}$ and $\{00,10\}$. Their right bits are fixed to one and zero, so the blocks can be joined cyclically. Both axes have non-unit changes and no column is a constant pin, yet the entire word reduces to these independent two-port relations.

The checks below cover all 64 relation/boundary combinations, 176,756 original edge subsets across 1,100 words, and lift each admitted boundary assignment checked back to an original word. The physical example also checks integer sum at five sizes and verifies carries on 60,000 columns.

<details>
<summary>Boundary relations, witness lifting, and physical example</summary>

~~~js
function signature(D,vals){
 const M=new Map();for(let x=0;x<vals;x++)for(let a=0;a<2;a++){
  let b=a;
  if(D.every(d=>{b=(Array.isArray(d)?d[x]:d)-b;return b===0||b===1;})){
   if(!M.has(2*a+b))M.set(2*a+b,x);
  }
 }
 return M;
}
function relation(S,a,b){
 if(!S.length)return false;
 if(S.length===4)return true;
 if(S.length===1)return 2*a+b===S[0];
 if(S.length===2){
  const [i,j]=S;
  if((i^j)===1)return a===(i>>1);
  if((i^j)===2)return b===(i&1);
  return ((a+b)&1)===(i===0?0:1);
 }
 const t=[0,1,2,3].find(i=>!S.includes(i));
 const A=a^(t>>1),B=b^(t&1);
 for(let f=0;f<=1;f++)if(A+B+f===2)return true;
 return false;
}
let sets=0;
for(let mask=0;mask<16;mask++){
 const S=[0,1,2,3].filter(i=>mask>>i&1);
 for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  if(relation(S,a,b)!==S.includes(2*a+b))throw Error('gadget');
  sets++;
 }
}
let seed=20261210;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let words=0,subsets=0,long=0;
for(let it=0;it<1100;it++){
 const blocks=Array.from({length:1+rng(4)},()=>Array.from({length:1+rng(3)},()=>rng(3)?[rng(3),rng(3)]:rng(3)));
 const D=blocks.flat(), maps=blocks.map(B=>signature(B,2)), N=D.length;
 const offsets=blocks.map((_,j)=>blocks.slice(0,j).reduce((s,B)=>s+B.length,0));
 for(let e=0;e<2**N;e++){
  const bit=i=>e>>((i+N)%N)&1;
  const B=blocks.every((T,j)=>[0,1].some(x=>T.every((d,i)=>(Array.isArray(d)?d[x]:d)===bit(offsets[j]+i-1)+bit(offsets[j]+i))));
  const A=maps.every((m,j)=>m.has(2*bit(offsets[j]-1)+bit(offsets[(j+1)%blocks.length]-1)));
  if(B&&!A)throw Error('boundary completeness');
  if(A){
   const J=offsets.map((o,j)=>maps[j].get(2*bit(o-1)+bit(offsets[(j+1)%blocks.length]-1)));
   const edge=blocks.flatMap((T,j)=>{
    let b=bit(offsets[j]-1);
    return T.map(d=>b=(Array.isArray(d)?d[J[j]]:d)-b);
   });
   if(edge.some(b=>b!==0&&b!==1)||offsets.some(o=>edge[(o+N-1)%N]!==bit(o-1)))throw Error('lift');
  }
  subsets++;
 }
 words++;
}
function physical(k,checkSum=true){
 const target=[],order=[],blocks=[];
 for(let i=0;i<k;i++){
  const a=6*i;
  target.push(0,0,1,1,1,1);
  order.push(a,a+4,a+1,a+2,a+5,a+3);
  blocks.push([[2,0],1,[1,2]],[[0,2],1,[1,0]]);
 }
 const map=blocks.map(B=>signature(B,2));
 if(map.some((M,j)=>M.size!==2||[...M.keys()].some(k=>(k&1)!==(j%2?0:1))))throw Error('anchor-free clause');
 let b=0;
 const d=Array(target.length).fill(-1),selected=[];
 blocks.forEach((B,j)=>{
  const out=j%2?0:1,x=map[j].get(2*b+out);
  selected.push(x);
  if(x===undefined)throw Error('lift missing');
  B.forEach((raw,i)=>{const v=Array.isArray(raw)?raw[x]:raw;d[order[3*j+i]]=v;b=v-b;if(b!==0&&b!==1)throw Error('bad physical edge');});
 });
 let carry=0, sum=0n,kTarget=0n;
 d.forEach((D,i)=>{
  const c=(D+carry-target[i])/2;
  if(c!==0&&c!==1)throw Error('invalid carry');
  if(i%6===0&&c!==Number(!selected[2*Math.floor(i/6)]))throw Error('up slot');
  if(i%6===2&&c!==selected[2*Math.floor(i/6)+1])throw Error('down slot');
  if(checkSum){sum+=BigInt(D)<<BigInt(i);kTarget+=BigInt(target[i])<<BigInt(i);}
  carry=c;
 });
 if(carry!==0||sum!==kTarget)throw Error('numerical sum');
 return target.length;
}
for(const k of [1,2,5,21,80])physical(k);
long=physical(10000,false);
print({sets,words,subsets,long});
~~~

</details>


## A parity preprocessing test for a 2-SAT residual

The matching promises are sufficient conditions, not the only way to exploit the degree word. In a prescribed **binary** product let $a,b$ be the incoming and outgoing edge bits at a column and $x$ its axis bit. Keep one Boolean variable per edge and per axis. The exact local constraints are:

| Required degrees | Constraints |
| --- | --- |
| Constant $0$ or $2$ | Fix both edges to $0$ or to $1$, respectively. |
| Constant $1$ | $a\oplus b=1$. |
| $0\leftrightarrow2$ | $a=b=x$, or $a=b=\neg x$ if the low choice requires degree two. |
| Unit change, low degree $\ell$ | $a\oplus b\oplus x=\ell\bmod 2$; additionally forbid $11$ for degrees $\{0,1\}$ or forbid $00$ for $\{1,2\}$. |

The unit row follows because parity distinguishes the two degrees inside the permitted adjacent pair, and the extra clause excludes the remaining possible degree. Its parity equation in general cannot simply be dropped, nor is the local ternary relation necessarily 2-CNF: for degrees $(0,1)$ the satisfying triples $(a,b,x)$ include $000,101,011$, whose coordinatewise majority $001$ is not satisfying. Every 2-CNF relation, including projections with auxiliary variables, is closed under majority. This is the familiar bijunctive class, not a new general satisfiability theorem (see [Schaefer, 1978](https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf)).

Two useful consequences differ from the matching reduction:

1. **Pure flips and single-use unit axes.** An axis may occur at arbitrarily many $0\leftrightarrow2$ ports if it has no unit ports. Another axis may occur at a single unit port and nowhere else. For the latter, ignore its parity equation during solving, then recover its value uniquely from the two edges. All other constraints are directly 2-CNF. The resulting formula is linear in the word size and can be solved by strongly connected components of the implication graph. This is a degree-word statement: an actual pair of switch positions by itself has both a flip and a unit port, so the pure promise is not automatic for physical columns. Exact two-bit relations from contracted intervals can also be added by forbidding the inadmissible pairs.
2. **Collapse of mixed axes.** For an arbitrary product, propagate every unary and binary parity equation using signed equivalence classes (including the fixed zero). Substitute and cancel repeated representatives in each ternary equation. If it becomes unary or binary, feed it back; if it becomes inconsistent, reject. Iterate until no such equation remains. If the residual contains no ternary parity, solve the remaining clauses by 2-SAT and lift through the recorded equalities. Otherwise use any set of representatives meeting all the remaining triples: fixing those $h$ representatives leaves only unary and binary parity, so at most $2^h$ branches suffice. This is an upper bound from a supplied set, not a claim that finding the smallest set is easy. A repeated-scan version makes at most linearly many union-causing passes. Each branch again takes polynomial time. This test is sufficient, not necessary, for a 2-CNF representation.

The mixed-axis cancellation occurs in actual binary switches: if a $0\leftrightarrow 2$ column is adjacent in cycle order to a unit column of the same axis, their shared edge equals $x$ or $\neg x$. Substitution cancels it with $x$ in the unit equation and fixes the other edge. Constant degree-one chains mediate the same cancellation, with their parity determining the sign. For a numerical check use repeated target blocks `001111`, with up and down pairs as in the previous example, but traverse `U_L,U_H,D_L,D_H,g1,g2`. Each axis is mixed before any simplification. In the lower-slot witness the three adjacent pairs of operations propagate starting bit one through degrees `210111` and return bit one. The binary equations collapse the ternary ones, and the selected edges also give the required integer sum. This verifies the parity mechanism on physical columns; it does not assert that this example evades all interval contractions.

Below, 292,032 edge subsets from 2,000 mixed words establish the expected existential answers by direct enumeration; 54,328 of those edge masks are independently fixed and checked in the parity encoding. In 821 words the simplified system is consistent and has no residual ternary equation. Five physical instances check the adjacency cancellation and their exact numerical sums. The small test uses reachability for the 2-SAT decision, rather than a production SCC implementation.

<details>
<summary>Parity cancellation and exact numerical comparison</summary>

~~~js
function model(W){
 const n=W.length,m=n+2+Math.max(-1,...W.flatMap(p=>Array.isArray(p)?[p[0]]:[]));
 const X=[],B=[], add=(rhs,...v)=>X.push([rhs,v]);
 for(let i=0;i<n;i++){
  const a=i,b=(i+1)%n,p=W[i], [j,l,h]=Array.isArray(p)?p:[-1,p,p];
  const x=n+1+j;
  if(l===h){if(l===1)add(1,a,b);else{add(l/2,a,n);add(l/2,b,n);}continue;}
  if(Math.abs(l-h)===2){add(l/2,a,x);add(l/2,b,x);continue;}
  add(l&1,a,b,x);
  const c=Math.min(l,h);
  B.push([[a,c],[b,c]]);
 }
 return {n,m,X,B};
}
function simplify(M,assigned=[]){
 const P=Array.from({length:M.m},(_,i)=>i),S=P.map(()=>1),W=P.map(()=>0);
 function root(i){
  if(P[i]!==i){const j=P[i];P[i]=root(j);W[i]^=W[j];}
  return P[i];
 }
 function expr(v,rhs){
  const A=new Set();
  for(const i of v){const j=root(i);rhs^=W[i];if(A.has(j))A.delete(j);else A.add(j);}
  const c=root(M.n);
  if(A.delete(c))rhs^=W[M.n];
  return [rhs,[...A]];
 }
 const E=M.X.concat(assigned.map(([x,b])=>[b,[x,M.n]]));let changed=true;
 while(changed){
  changed=false;
  for(const [t,U] of E){
   const [q,V]=expr(U,t);
   if(!V.length&&q)return null;
   if(V.length===1||V.length===2){
    let u=V[0],v=V[1]??root(M.n), z=q^(V.length===1?W[M.n]:0);
    if(S[u]>S[v])[u,v]=[v,u];
    P[u]=v;W[u]=z;S[v]+=S[u];changed=true;
   }
  }
 }
 const T=E.map(([q,V])=>expr(V,q)).filter(([q,V])=>V.length===3);
 const B=M.B.map(C=>C.map(([i,b])=>{const [q,V]=expr([i],b);return [V[0]??-1,q];}));
 return {T,B,root,W,c:root(M.n)};
}
function sat(W,assigned=[]){
 const M=model(W),R=simplify(M,assigned);
 if(!R)return false;
 if(R.T.length){
  const v=R.T[0][1][0];
  return sat(W,assigned.concat([[v,0]]))||sat(W,assigned.concat([[v,1]]));
 }
 const n=2*M.m, E=Array.from({length:n},()=>[]);
 for(const C of R.B){
  if(C.some(([i,q])=>i<0&&q===0))continue;
  const V=C.filter(([i])=>i>=0).map(([i,q])=>2*i+q);
  if(!V.length)return false;
  const a=V[0],b=V[1]??a;
  E[a^1].push(b);E[b^1].push(a);
 }
 function reaches(a,b){
  const q=[a],s=new Set(q);
  for(let i=0;i<q.length;i++)for(const j of E[q[i]])if(!s.has(j)){s.add(j);q.push(j);}
  return s.has(b);
 }
 for(let a=0;a<n;a+=2)if(reaches(a,a+1)&&reaches(a+1,a))return false;
 return true;
}
function direct(W,e){
 const selected=new Map(),n=W.length;
 return W.every((p,i)=>{
  const d=(e>>i&1)+(e>>((i+1)%n)&1);
  if(!Array.isArray(p))return p===d;
  const [a,l,h]=p;if(l===h)return d===l;
  if(l!==d&&h!==d)return false;
  const x=Number(h===d);
  if(selected.has(a)&&selected.get(a)!==x)return false;
  selected.set(a,x);return true;
 });
}
let seed=2026121019, words=0,masks=0,projections=0,unbranched=0;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
for(let k=0;k<2000;k++){
 const n=3+rng(7), W=Array.from({length:n},()=>rng(3)?[rng(4),rng(3),rng(3)]:rng(3));
 let feasible=false;
 for(let e=0;e<2**n;e++){
  const d=direct(W,e);feasible||=d;masks++;
  if(k<380){if(sat(W,W.map((_,i)=>[i,e>>i&1]))!==d)throw Error('projection');projections++;}
 }
 const Q=simplify(model(W));
 if(Q&&!Q.T.length)unbranched++;
 if(sat(W)!==feasible)throw Error('existence');
 words++;
}
function physical(k){
 const W=[],order=[],target=[];
 for(let i=0;i<k;i++){
  const b=6*i;
  W.push([2*i,2,0],[2*i,1,2],[2*i+1,0,2],[2*i+1,1,0],1,1);
  order.push(b,b+1,b+2,b+3,b+4,b+5);
  target.push(0,0,1,1,1,1);
 }
 const Q=simplify(model(W));
 if(!Q||Q.T.length||!sat(W))throw Error('adjacent mixed axes should collapse');
 let b=1,s=0n,w=0n,d=[];
 for(let j=0;j<W.length;j++){
  const i=order[j],p=W[i],v=Array.isArray(p)?p[1]:p;
  d[i]=v;s+=BigInt(v)<<BigInt(i);w+=BigInt(target[i])<<BigInt(i);
  b=v-b;if(b<0||b>1)throw Error('physical witness');
 }
 if(b!==1||s!==w)throw Error('numerical witness');
 return W.length;
}
const checks=[1,2,3,7,25].map(physical);
print({words,masks,projections,unbranched,checks});
~~~

</details>


## Finding the private intervals and counting through nested components

The earlier two-port method used supplied private intervals. A fixed traversal seam admits a canonical hierarchy, which also gives an exact-count parameter rather than just a feasibility rule. Use the cycle word written as a line, labeling each genuinely varying degree column by its axis and leaving constant columns unlabeled. Ignore axes that have no varying column; this counts **edge subsets**, not nominal choices of inactive axes. For an active axis $a$ let $I_a$ be the interval from its first to its last occurrence in that linearization. Define the directed graph $a\to b$ when at least one occurrence of $b$ belongs to $I_a$.

For a strongly connected component $S$, write $J_S$ for the hull of its axis intervals. Its constituent intervals cover the hull without gaps: along each arc the two underlying intervals intersect, and paths inside $S$ connect the union. If two distinct hulls partially overlap without containment, each contains an endpoint of the other, hence an occurrence of an axis from the other component. The covering property then gives arcs both ways, a contradiction. Their endpoints cannot coincide, as a labeled column has just one axis. Therefore the hulls are laminar. If $J_T$ lies inside $J_S$, there is an arc from $S$ to $T$, and no occurrence of $S$ is inside $J_T$ or there would also be an arc back. Every label appearing in $J_S$ belongs to $S$ or to a descendant with its entire hull in $J_S$: a containing ancestor that has an occurrence there would force a return arc. Consequently each $J_S$ is private, the inclusion tree orders all contractions, and the leaves are exactly the minimal nonempty private intervals after trimming unlabeled ends. Indeed, any private interval containing an occurrence of $a$ must contain all axes reachable from $a$, hence contains the hull of at least one sink component.

**Sparse construction.** The explicit arc graph can be quadratic. On the column array, build a segment tree with arcs from parents to children and from a labeled leaf to its axis. Connect each axis vertex to the $O(\log(N+1))$ segment nodes partitioning its span. Replacing an axis-to-axis arc by these downward paths preserves reachability between axis vertices in both directions. Compute strongly connected components, retain only their axes, and sort hulls by their left endpoints to build the nesting tree with a stack. The construction and standard linear graph search (e.g. [Tarjan, 1972](https://doi.org/10.1137/0201010)) together take $O(N\log(N+1))$ time and space. This statement concerns the chosen seam; it does not optimize the seam.

**Count without expanding child intervals.** A constant degree $d$ is a $2\times2$ matrix with entry $(a,b)$ equal to one precisely when $a+b=d$. For each component fix a tuple of values of its own axes. Multiply these transition matrices in cycle order within the component hull, replacing every direct child interval by its already computed exact $2\times2$ count matrix. Then sum the resulting matrices over the component's tuples. At a virtual root with no axes compose its children and remaining constant columns, and take the trace to close the cycle. Each internal edge assignment is counted once: the boundary bits are summed exactly where segments meet, and the degrees of the selected edges determine each active axis value because it changes at least one column. No Boolean support substitution or normalization is used here. If $s$ is the maximum number of active axes in one strongly connected component, this uses $O(N2^s)$ arithmetic operations after construction: each original uncontracted column and each child matrix is visited only in one local sequence before tuple enumeration. Integer bit lengths are polynomial in $N$ since the counted configurations consist of binary edges and binary axes. Deep nesting alone is not expensive; the even word $a_1\cdots a_m a_m\cdots a_1$ has $m$ spans across its middle but singleton components, whereas $a_1\cdots a_m a_1\cdots a_m$ has one component of size $m$. Neither fact alone says that all large components are hard.

The tests compare exact counts on 647,984 possible subsets in 1,400 mixed words, including constant columns and unbalanced port counts. At 24,000 columns the nested pure-flip example counts exactly two edge sets with singleton components; rearranging the same columns across the seam interval creates one component with 12,000 axes. Twelve physical cases use an independent integer meet-in-the-middle subset-sum search filtered on the prescribed carries and test every rotation of the degree word. These are checks of the representation and algorithm, not a resolution of P vs NP.

<details>
<summary>Sparse component tree, exact counting, and independent numerical subsets</summary>

~~~js
function tree(W){
 const n=W.length,A=new Map(),L=[],H=[];
 for(let i=0;i<n;i++)if(Array.isArray(W[i])&&W[i][1]!==W[i][2]){
  const a=W[i][0];if(!A.has(a)){A.set(a,A.size);L.push(i);H.push(i);}else H[A.get(a)]=i;
 }
 const k=A.size;let m=1;while(m<n)m*=2;
 const E=Array.from({length:2*m+k},()=>[]),T=E.map(()=>[]),add=(i,j)=>(E[i].push(j),T[j].push(i));
 for(let j=1;j<m;j++){add(j,2*j);add(j,2*j+1);}
 for(let i=0;i<n;i++)if(Array.isArray(W[i])&&W[i][1]!==W[i][2])add(m+i,2*m+A.get(W[i][0]));
 for(let i=0;i<k;i++)for(let l=L[i]+m,r=H[i]+1+m;l<r;l>>=1,r>>=1){
  if(l&1)add(2*m+i,l++);if(r&1)add(2*m+i,--r);
 }
 const nV=E.length,seen=new Uint8Array(nV),order=[],C=new Int32Array(nV).fill(-1);
 for(let v=0;v<nV;v++)if(!seen[v]){
  const q=[v],idx=[0];seen[v]=1;
  while(q.length){const p=q.at(-1),i=idx.length-1;
   if(idx[i]===E[p].length){order.push(q.pop());idx.pop();}
   else {const w=E[p][idx[i]++];if(!seen[w]){seen[w]=1;q.push(w);idx.push(0);}}
  }
 }
 let count=0;while(order.length){const v=order.pop();if(C[v]>=0)continue;
  const q=[v];C[v]=count;while(q.length){for(const w of T[q.pop()])if(C[w]<0){C[w]=count;q.push(w);}}count++;
 }
 const S=new Map();
 for(const [a,i] of A){const u=C[i+2*m];
  if(!S.has(u))S.set(u,{lo:L[i],hi:H[i],axes:[],child:[]});
  const p=S.get(u);p.axes.push(a);p.lo=Math.min(p.lo,L[i]);p.hi=Math.max(p.hi,H[i]);
 }
 const all=[...S.values()].sort((a,b)=>a.lo-b.lo),root={lo:0,hi:n-1,axes:[],child:[]}, stack=[root];
 for(const p of all){
  while(stack.length>1&&p.lo>stack.at(-1).hi)stack.pop();
  if(p.hi>stack.at(-1).hi)throw Error('nonlaminar');
  stack.at(-1).child.push(p);stack.push(p);
 }
 return {all,root};
}
const mat=[[1n,0n,0n,0n],[0n,1n,1n,0n],[0n,0n,0n,1n]];
const mul=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
function exact(W,limit=15){
 const {all,root}=tree(W);
 for(const p of [root,...all].reverse()){
  if(p.axes.length>limit)return null;
  const where=new Map(p.axes.map((a,i)=>[a,i])),seq=[];
  for(let i=p.lo,j=0;i<=p.hi;){
   const b=p.child[j];
   if(b&&i===b.lo){seq.push({cached:b.M});i=b.hi+1;j++;continue;}
   const q=W[i++];if(!Array.isArray(q)||q[1]===q[2])seq.push({cached:mat[Array.isArray(q)?q[1]:q]});
   else{if(!where.has(q[0]))throw Error('unowned occurrence');seq.push({u:where.get(q[0]),p:q});}
  }
  p.M=[0n,0n,0n,0n];
  for(let a=0;a<2**p.axes.length;a++){
   let M=[1n,0n,0n,1n];
   for(const z of seq)M=mul(M,z.cached??mat[z.p[1+(a>>z.u&1)]]);
   M.forEach((v,j)=>p.M[j]+=v);
  }
 }
 return root.M[0]+root.M[3];
}
function brute(W){
 const n=W.length;let count=0n;
 for(let e=0;e<2**n;e++){
  const S=new Map();
  if(W.every((p,i)=>{
   const d=(e>>i&1)+(e>>((i+1)%n)&1);
   if(!Array.isArray(p)||p[1]===p[2])return d===(Array.isArray(p)?p[1]:p);
   const [a,l,h]=p,x=Number(d===h);
   if(d!==l&&d!==h||S.has(a)&&S.get(a)!==x)return false;
   S.set(a,x);return true;
  }))count++;
 }
 return count;
}
let seed=12102026;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let masks=0,words=0;
for(let it=0;it<1400;it++){
 const n=3+rng(9),r=1+rng(6),W=Array.from({length:n},()=>rng(4)?[rng(r),rng(3),rng(3)]:rng(3));
 if(exact(W)!==brute(W))throw Error('exact count');
 const {all}=tree(W);
 for(const p of all){
  const outside=new Set(W.map((q,i)=>i<p.lo||i>p.hi?Array.isArray(q)&&q[1]!==q[2]?q[0]:-1:-1));
  if(p.axes.some(a=>outside.has(a)))throw Error('private hull');
 }
 masks+=2**n;words++;
}
const m=12000,nest=[],cross=[];
for(let i=0;i<m;i++){nest.push([i,0,2]);cross.push([i,0,2]);}
for(let i=m-1;i>=0;i--)nest.push([i,0,2]);
for(let i=0;i<m;i++)cross.push([i,0,2]);
if(exact(nest,1)!==2n||exact(cross,1)!==null||tree(cross).all[0].axes.length!==m)throw Error('stress');
print({masks,words,nestedColumns:nest.length,crossingSCC:tree(cross).all[0].axes.length});
function numericCheck(k,layout){
 const N=6*k,T=[],X=[],lo=[],hi=[],G=[];
 for(let i=0;i<k;i++){
  const p=6*i;T.push(0,0,1,1,1,1);
  X.push([2*i,2,0],[2*i,1,2],[2*i+1,0,2],[2*i+1,1,0],1,1);
  lo.push(p,p+2);hi.push(p+1,p+3);G.push(p+4,p+5);
 }
 const O=layout===0?[...lo,...hi.reverse(),...G]:layout===1?[...lo,...hi,...G]:Array.from({length:N},(_,i)=>i);
 const powers=T.map((_,i)=>1n<<BigInt(i)),target=T.reduce((s,t,i)=>t?s+powers[i]:s,0n);
 const weights=O.map((p,j)=>powers[p]+powers[O[(j+1)%N]]);
 const L=new Map();
 function sums(a,b,cb){
  for(let m=0;m<2**(b-a);m++){
   let s=0n;for(let i=a;i<b;i++)if(m>>(i-a)&1)s+=weights[i];cb(s,m<<a);
  }
 }
 sums(0,N/2,(s,m)=>{if(!L.has(s))L.set(s,[]);L.get(s).push(m);});
 let count=0n;
 sums(N/2,N,(s,m)=>{for(const t of L.get(target-s)??[]){
  const D=Array(N).fill(0);
  for(let j=0;j<N;j++)if((t|m)>>j&1){D[O[j]]++;D[O[(j+1)%N]]++;}
  let c=0,ok=true;
  for(let i=0;i<N;i++){
   c=(D[i]+c-T[i])/2;
   if(c!==0&&c!==1||i%6===1&&c!==1||i%6>=3&&c!==0){ok=false;break;}
  }
  if(ok)count++;
 }});
 const W=O.map(i=>X[i]);
 if(exact(W)!==count)throw Error('integer subset sum');
 for(let s=1;s<N;s++)if(exact(W.slice(s).concat(W.slice(0,s)))!==count)throw Error('seam invariance');
 return Number(count);
}
const physical=[];
for(let k=1;k<=4;k++)for(let layout=0;layout<3;layout++)physical.push(numericCheck(k,layout));
print({physical});
~~~

</details>


## The counting exponent does not depend on the seam

The fixed-seam construction above did not optimize the choice of seam. In fact there is nothing to optimize in its exponential parameter: the partition into strongly connected components is the same at every seam. Its classical description is the **noncrossing closure** of the partition of changing columns by axis, as in [Kreweras, 1972, Section 1](https://users.math.msu.edu/users/earnshaw/research/kreweras.pdf). The application here is to identify exactly the components used by the span algorithm and to make its counting cost intrinsic to the cyclic word.

On the circle, join two axes if they have four distinct occurrences in cyclic order $a,b,a,b$. This criterion ignores the seam. Every joined pair gives arcs in both directions in the previous span graph: rotate the four witnesses to the chosen linearization, and each label still has a witness between two of the other label. Thus each connected component of the undirected crossing graph is contained in a span strongly connected component.

For the converse, observe that two noncrossing disjoint blocks each lie in a single cyclic gap between successive positions of the other (with the whole complement as the gap for a singleton). Fix an axis $b$ and a crossing component not containing it. Each axis of that component lies in one $b$-gap, and crossing axes cannot lie in different gaps. The whole component therefore lies in one $b$-gap, hence does not cross $b$. Now consider a second crossing component. Each of its axes is in one gap of the first component's union; connectivity again forces all its axes into the same gap. Thus the unions of distinct crossing components are noncrossing. Equivalently these unions form the finest noncrossing coarsening: any such coarsening must merge each crossing pair, and the unions just proved noncrossing already satisfy that requirement.

At any seam, hulls of these unions are disjoint or nested. In a nested pair, no occurrence of the containing block lies strictly in the inner hull, since with an outside occurrence that would witness a crossing. Any span-graph arc between the two distinct blocks therefore points from the outer to the inner block. No such arc can be part of a return path across different blocks. This proves the claimed equality of partitions at every seam. The nesting tree can change under rotation, but each component's axes, and therefore its exponential cost, do not.

**A weighted, seam-independent arithmetic bound.** For a component $S$, write $m_S$ for the number of columns labeled by its own axes, and $s_S$ for the number of those axes. Before enumerating assignments for $S$, precompose every gap between its own columns into a single $2\times2$ matrix using the already evaluated child matrices and constant columns. These are independent of $S$'s tuple. There are fewer than $m_S$ such gaps. Over the whole tree each child matrix and each constant column goes into one gap product (possibly at the virtual root), so this preprocessing costs $O(N)$ arithmetic in total. The exact counting recurrence now needs
$$
 O\!\left(N+\sum_S m_S 2^{s_S}\right)
$$
arithmetic operations after building the tree. Both $m_S$ and $s_S$ are invariant under the seam, even though the gap matrices themselves are not. This improves the preceding worst-case bound when a large component surrounds many cheap children. It does not claim that crossing blocks are always hard, nor that the closure can be optimized over different physical cycle orders without changing the instance.

The tests below compare the sparse component tree against direct enumeration of alternating quartets at 14,365 rotations of 1,800 words. They also check the exact weight-preserving gap compression against the preceding method and 2,790,712 brute-force edge masks. In a word with 2,000 children between two ports of a ten-axis parent, counting with compressed gaps uses 29,505 tuple-dependent matrix multiplications across the whole tree, versus 2,068,480 in the uncompressed parent alone; the count is two in both interpretations of the recurrence.

<details>
<summary>Crossing-closure and gap-product checks</summary>

Reuse `tree`, `mat`, `mul`, `exact` and `brute` from the preceding section, stopping before its test driver.

~~~js
function crossing(W){
 const a=W.map(p=>Array.isArray(p)&&p[1]!==p[2]?p[0]:-1),Q=new Map();
 a.forEach(x=>{if(x>=0)Q.set(x,x)});
 function root(x){while(Q.get(x)!==x)x=Q.get(x);return x;}
 const n=a.length;
 for(let i=0;i<n;i++)if(a[i]>=0)for(let j=i+1;j<n;j++)if(a[j]>=0&&a[i]!==a[j])
 for(let k=j+1;k<n;k++)if(a[i]===a[k])for(let l=k+1;l<n;l++)if(a[j]===a[l])Q.set(root(a[i]),root(a[j]));
 const M=new Map();for(const x of Q.keys()){const h=root(x);if(!M.has(h))M.set(h,[]);M.get(h).push(x);}
 return key([...M.values()]);
}
function key(A){return A.map(a=>[...a].sort((a,b)=>a-b).join(',')).sort().join(';');}
function compressed(W,limit=15){
 const {all,root}=tree(W);
 let local=0,expanded=0,pre=0;
 const I=[1n,0n,0n,1n];
 for(const p of [root,...all].reverse()){
  if(p.axes.length>limit)return null;
  const where=new Map(p.axes.map((a,i)=>[a,i])),S=[];
  let gap=I,used=false;
  function flush(){if(used){S.push({M:gap});gap=I;used=false;}}
  for(let i=p.lo,j=0;i<=p.hi;){
   const b=p.child[j];
   if(b&&i===b.lo){gap=mul(gap,b.M);used=true;pre++;i=b.hi+1;j++;continue;}
   const q=W[i++];
   if(!Array.isArray(q)||q[1]===q[2]){gap=mul(gap,mat[Array.isArray(q)?q[1]:q]);used=true;pre++;continue;}
   const u=where.get(q[0]);if(u===undefined)throw Error('wrong owner');
   flush();S.push({q,u});
  }
  flush();p.M=[0n,0n,0n,0n];
  for(let a=0;a<2**p.axes.length;a++){
   let M=I;for(const z of S){M=mul(M,z.M??mat[z.q[1+(a>>z.u&1)]]);expanded++;}
   M.forEach((v,j)=>p.M[j]+=v);local++;
  }
 }
 return {count:root.M[0]+root.M[3],local,expanded,pre};
}
let seed=12102027,rot=0,masks=0,words=0;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
for(let k=0;k<1800;k++){
 const n=3+rng(11),a=1+rng(8),W=Array.from({length:n},()=>rng(4)?[rng(a),rng(3),rng(3)]:rng(3));
 const label=crossing(W),old=exact(W);
 if(old!==brute(W))throw Error('direct count');
 words++;masks+=2**n;
 for(let j=0;j<n;j++){
  const R=W.slice(j).concat(W.slice(0,j));
  if(key(tree(R).all.map(p=>p.axes))!==label||compressed(R).count!==old)throw Error('seam check');
  rot++;
 }
}
const W=[],s=10,c=2000;
for(let a=0;a<s;a++)W.push([a,0,2]);
for(let a=s;a<s+c;a++)W.push([a,0,2],[a,0,2]);
for(let a=0;a<s;a++)W.push([a,0,2]);
const Q=compressed(W);
if(Q.count!==2n||Q.expanded>30000||Q.pre!==2001||tree(W).all[0].axes.length!==s)throw Error('wide repeated gap');
print({rot,masks,words,gapChildren:c,expanded:Q.expanded,pre:Q.pre,count:String(Q.count),naiveParent:(2*s+c)*2**s});
~~~

</details>


## A large crossing component can still be counted if its crossing graph is a tree

The previous bound would enumerate every axis in a connected crossing component. That can be exponential even when the crossing graph is a path. There is a different exact-count algorithm for a **crossing forest**, including weighted two-port matrices already obtained by interval contractions. It conditions on a centroid axis, not on all axes of its crossing component.

Consider a linear local word with any fixed $2\times2$ integer matrices between the active degree columns. Keep the four boundary counts, not just the trace. For a connected active component $C$ of the crossing graph, choose a tree centroid $v$: after deletion each component has at most $|C|/2$ axes. Such a vertex exists by walking toward any component heavier than half until none remains; a linear subtree-size pass also finds it. This is the classical centroid decomposition (see [Della Giustina, Prezza and Venturini](https://iris.unive.it/handle/10278/3729821)). Do the following for each of the two values of $v$.

1. Replace every occurrence of $v$ by its constant degree matrix for this value. Crossings between any remaining two axes are unaffected: the alternating witnesses only refer to their own occurrences.
2. The remaining graph components therefore have pairwise noncrossing unions and form a laminar hull tree in the current linearization. Process the hulls from inside out. In each hull substitute the already computed child hulls by their boundary matrices. All remaining active columns of the hull belong to one smaller connected component, and the other tokens are constant matrices. Recursively count that word.
3. Multiply the matrices and constants outside the maximal hulls in their original order. Sum the resulting four counts for the two choices of $v$.

The same hull procedure starts the algorithm if the original crossing graph is disconnected. Terminate on the empty active word by multiplying its constants; at the top take the trace to enforce cycle closure. Each step is an exact summation over the conditioned axis and all internal edges. A child summary can be nested inside a sibling's span, and replacing it by a weighted matrix is essential: treating the components as independent scalar multiplicative factors would discard boundary information. An assignment of selected edges fixes every genuinely varying axis, so the top result counts edge subsets, not axis labels that can be chosen freely.

Let $s$ be the largest original crossing component. The conceptual centroid recursion (one copy, ignoring the binary choices) has at most the number of active axes in nodes, and depth at most $1+\lfloor\log_2 s\rfloor$. At fixed depth $j$, the input to each conceptual node is copied at most $2^j$ times. In one copy of the conceptual level, each original token goes into at most one recursive word; every nested hull summary inserted as a token is charged to the hull that produced it. Such a token, if passed further down, goes into at most one word per level. Thus the sum of input lengths at one conceptual level is $O(N)$ even if many hulls are nested. Sorting hull endpoints and handling graph adjacency costs at most $O(N\log(N+1))$ for that level before the $2^j$ multiplier. Summing over levels gives $O(Ns\log(N+1))$ operations once the graph is given, instead of $O(N2^s)$. An elementary construction of the graph takes $O(N^2)$ time: merge the occurrences of each axis pair and stop once their two-label projection contains four runs. Alternatively the same recursion applies to supplied bounded-size balanced separators, with a larger polynomial exponent for fixed separator size. No general polynomial-time claim is made for decompositions without such separators.

For an unbounded-size example in the degree-word model, the two-occurrence sequence beginning `0,1,0,2,1,3,2,...` and ending in the last axis has a path as its crossing graph. If every occurrence has a $0\leftrightarrow2$ degree requirement with the same orientation, adjacent degree bits force a common choice throughout the word, giving exactly two edge subsets. The example separates this exact algorithm's guarantee from enumerating all axes of the component; the common-choice special case itself is even simpler.

The tests compare exact counts on 990,872 edge masks across 1,292 randomly generated forest words, explicitly reject eight nonforests, and check a 1,024-axis path component with search depth eleven. Thirty-two physical words, whose numerical carries switch up and down as above, have path crossing graphs on their changing columns; an independent meet-in-the-middle search on the actual integer sums, then a carry filter, confirms every count, including five positive cases.

<details>
<summary>Centroid recursion with exact weighted interfaces and numerical tests</summary>

Reuse `tree`, `mat`, `mul`, `exact` and `brute` from the nested-components section, stopping before its test driver.

~~~js
function graph(W){
 const O=new Map();
 W.forEach((v,i)=>{if(!Array.isArray(v)||v[1]===v[2])return;const a=v[0];if(!O.has(a))O.set(a,[]);O.get(a).push(i);});
 const K=[...O.keys()],G=new Map(K.map(a=>[a,[]]));
 for(let i=0;i<K.length;i++)for(let j=i+1;j<K.length;j++){
  const U=O.get(K[i]),V=O.get(K[j]);if(U.length<2||V.length<2)continue;
  let p=0,q=0,prev=-1,r=0;
  while(p<U.length||q<V.length){
   const b=q===V.length||p<U.length&&U[p]<V[q]?0:1;
   if(b===0)p++;else q++;
   if(b!==prev){r++;prev=b;}
   if(r===4){G.get(K[i]).push(K[j]);G.get(K[j]).push(K[i]);break;}
  }
 }
 return G;
}
const one=[1n,0n,0n,1n];
function forestCount(W,G=graph(W)){
 const parts=(K,pivot)=>{
  const left=new Set(K);left.delete(pivot);const P=[];
  while(left.size){
   const a=left.values().next().value,V=[a];left.delete(a);
   for(let j=0;j<V.length;j++)for(const b of G.get(V[j]))if(left.delete(b))V.push(b);
   P.push(V);
  }
  return P;
 };
 function centroid(K){
  const A=new Set(K),P=new Map([[K[0],null]]),O=[K[0]],M=new Map();
  for(let i=0;i<O.length;i++)for(const a of G.get(O[i]))if(A.has(a)&&!P.has(a)){P.set(a,O[i]);O.push(a);}
  for(let i=O.length-1;i>=0;i--){
   const a=O[i];let s=1,k=0;
   for(const b of G.get(a))if(P.get(b)===a){const t=M.get(b);s+=t;k=Math.max(k,t);}
   M.set(a,s);if(Math.max(k,K.length-s)*2<=K.length)return a;
  }
  throw Error('no centroid');
 }
 let calls=0,depth=0,entries=0;
 function combine(U,P,h){
  const C=P.map(K=>({K,l:U.length,r:-1,kids:[]})),R=new Map();
  C.forEach((c,j)=>c.K.forEach(a=>R.set(a,j)));
  U.forEach((z,i)=>{if(!z.M){const p=C[R.get(z.q[0])];p.l=Math.min(p.l,i);p.r=i;}});
  C.sort((a,b)=>a.l-b.l);
  const root={l:0,r:U.length-1,kids:[]},S=[root];
  for(const c of C){
   while(S.length>1&&c.l>S.at(-1).r)S.pop();
   if(c.r>S.at(-1).r||c.r<c.l)throw Error('invalid hull');
   S.at(-1).kids.push(c);S.push(c);
  }
  for(const c of [...C].reverse()){
   const V=[];
   for(let i=c.l,j=0;i<=c.r;){
    const b=c.kids[j];if(b&&i===b.l){V.push({M:b.M});i=b.r+1;j++;}
    else V.push(U[i++]);
   }
   c.M=solve(V,c.K,h);
  }
  let M=one;
  for(let i=0,j=0;i<U.length;){
   const b=root.kids[j];
   if(b&&i===b.l){M=mul(M,b.M);i=b.r+1;j++;}
   else M=mul(M,U[i++].M);
  }
  return M;
 }
 function solve(U,K,h){
  calls++;entries+=U.length;depth=Math.max(depth,h);
  const a=centroid(K),P=parts(K,a),M=[0n,0n,0n,0n];
  for(let x=0;x<2;x++){
   const V=U.map(z=>z.q?.[0]===a?{M:mat[z.q[x+1]]}:z);
   const v=combine(V,P,h+1);v.forEach((b,j)=>M[j]+=b);
  }
  return M;
 }
 const keys=[...G.keys()],P=parts(keys,-1);
 if(P.some(K=>K.reduce((s,a)=>s+G.get(a).length,0)!==2*(K.length-1)))return null;
 const U=W.map(q=>!Array.isArray(q)||q[1]===q[2]?{M:mat[Array.isArray(q)?q[1]:q]}:{q});
 const M=combine(U,P,1);
 return {count:M[0]+M[3],calls,depth,entries};
}
function pathWord(k){let a=[0];for(let i=1;i<k;i++)a.push(i,i-1);a.push(k-1);return a;}
let seed=2026121022;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let finite=0,sets=0,rejected=0;
for(let it=0;it<1300;it++){
 const n=3+rng(10),r=1+rng(6),W=Array.from({length:n},()=>rng(4)?[rng(r),rng(3),rng(3)]:rng(3));
 const z=forestCount(W);
 if(!z){rejected++;continue;}
 if(z.count!==brute(W)||z.count!==exact(W))throw Error('forest count');
 sets+=2**n;finite++;
}
for(let n=1;n<9;n++){
 const W=pathWord(n).map(a=>[a,0,2]),G=graph(W);
 if([...G].some(([a,S])=>S.sort((x,y)=>x-y).join(',')!==[a-1,a+1].filter(j=>j>=0&&j<n).join(',')))throw Error('path');
 if(forestCount(W,G).count!==2n)throw Error('path count');
}
const n=1024,W=pathWord(n).map(a=>[a,0,2]),G=graph(W);
const stress=forestCount(W,G);
if(stress.count!==2n||stress.depth!==11)throw Error('path stress');
print({finite,sets,rejected,stress:{...stress,count:String(stress.count)}});

let checked=0,positive=0;
for(let k=1;k<=4;k++)for(let trial=0;trial<8;trial++){
 const N=6*k,T=[],X=[],lo=[],hi=[],g=[];
 for(let i=0;i<k;i++){const p=6*i;
  T.push(0,0,1,1,1,1);X.push([2*i,2,0],[2*i,1,2],[2*i+1,0,2],[2*i+1,1,0],1,1);
  lo.push(p,p+2);hi.push(p+1,p+3);g.push(p+4,p+5);
 }
 const used=new Set(),ord=pathWord(2*k).map(a=>{const b=used.has(a);used.add(a);return (b!==Boolean(trial&1)?hi:lo)[a];});
 for(const i of g)ord.splice(rng(ord.length+1),0,i);
 const W=ord.map(i=>X[i]),q=forestCount(W);
 if(!q||graph(W).size!==2*k)throw Error('wrong graph');
 const pow=i=>1n<<BigInt(i);
 const weight=ord.map((p,j)=>pow(p)+pow(ord[(j+1)%N]));
 const S=T.reduce((s,t,i)=>t?s+pow(i):s,0n);
 const A=new Map();
 function sums(a,b,cb){for(let m=0;m<2**(b-a);m++){
  let t=0n;for(let i=a;i<b;i++)if(m>>(i-a)&1)t+=weight[i];cb(t,m<<a);
 }}
 sums(0,N/2,(t,m)=>{if(!A.has(t))A.set(t,[]);A.get(t).push(m);});
 let v=0n;
 sums(N/2,N,(t,m)=>{for(const b of A.get(S-t)??[]){
  const D=Array(N).fill(0);
  for(let j=0;j<N;j++)if((m|b)>>j&1){D[ord[j]]++;D[ord[(j+1)%N]]++;}
  let c=0,ok=true;
  for(let i=0;i<N;i++){c=(D[i]+c-T[i])/2;if(c!==0&&c!==1||i%6===1&&c!==1||i%6>=3&&c!==0){ok=false;break;}}
  if(ok)v++;
 }});
 if(v!==q.count)throw Error('integer subset sum');
 checked++;positive+=Number(v>0n);
}
print({checked,positive});
~~~

</details>


## Linear arithmetic for crossing forests with at most two occurrences per axis

When each active axis has at most two changing columns, the preceding centroid recursion can be replaced by a single tree contraction. The exponential parameter and centroid depth both disappear. A one-occurrence axis is summed at its own column, replacing its transition by the sum of the two allowed degree matrices. The remaining axes give chords joining the two occurrences around the cycle.

Planarize the chords of one crossing component by replacing each crossing with a degree-four node. The planarized chord union is a tree when the crossing component is a tree: root the abstract crossing tree and insert the chords in parent-before-child order. A newly inserted chord meets the earlier union at exactly one interior point, subdivides an existing segment there, and adds two leaf branches. A triple intersection would give a triangle in the crossing graph and cannot occur. The resulting geometry is the embedded-tree part of a [Halin graph](https://doi.org/10.1002/jgt.3190090311), except that we also permit an isolated two-ended chord. No general treewidth algorithm is needed.

For a component hull written from its first port to its last, let the first port be the root leaf in the planarized tree. A child subtree's descendant ports occupy a contiguous range in that component's port order. Indeed, deleting the parent edge separates two disjoint embedded trees, and alternating leaves from the two sides would force their respective connecting paths to intersect. The interval not containing the root's first port does not wrap across that port. Other components and fixed columns may lie between its ports; their already computed or constant matrices go into the gaps between consecutive ports in the same component, exactly as above.

For each nonroot tree vertex store two $2\times2$ matrices, indexed by the Boolean value on its edge to its parent. At a port, the external wire bit selects the required degree, so the two matrices are the two local degree matrices. At a crossing, the parent bit fixes the bit on the opposite segment of its own chord. Sum over the bit of the other chord, which must be identical on its two child segments. For each of those two cases, multiply the three child matrices in their leaf order, inserting their intervening gap matrices. At the root leaf, sum over its chord value and multiply its local degree matrix, its gap to the first child port, and the child's matrix. This yields the exact two-boundary counts. Then use the usual bottom-up evaluation of nested crossing components and take the trace to close the outside cycle. Equality along every chord selects precisely one bit for the axis; the artificial crossings neither introduce multiplicity nor equate the two different axes.

The tree structures can also be found without all-pairs crossing tests. With first/last positions as opening/closing events, keep a doubly linked list of open chords ordered by their opening position. On closing chord $a$, precisely the open chords after $a$ in that list cross it. This lists each crossing once. A disjoint-set cycle test can reject on the first forest violation. Along $a$, the order of its crossing nodes equals the order of the neighbor endpoints strictly between the two endpoints of $a$: in the cap on that side of $a$, any inversion would make two neighbors intersect, forming a crossing triangle. Scanning the occurrence positions and then the adjacency lists supplies these orders without a separate sort per chord. Component hulls appear in first-occurrence order on this same scan. There are $O(N)$ tree nodes and gaps, and constant work per tree node apart from integer arithmetic. This gives $O(N)$ arithmetic operations and space (in stored integers), with near-linear structural work for the disjoint-set implementation. Integer bit lengths are still accounted for separately. The argument does not apply when one axis has three or more changing ports, or when the crossing graph has cycles.

The tests cover 2,073,624 masks on 2,399 mixed words, including single-port axes and nested components, plus explicit rejection of crossing cycles and a separate numerical meet-in-the-middle count on 32 physical words (five positive). A path of 20,000 chords and a star of 20,001 chords both count two exact configurations and take roughly 400,000 matrix multiplications each.

<details>
<summary>Chord sweep, weighted tree contraction, and independent small numerical checks</summary>

Reuse `tree`, `mat`, `mul`, `exact` and `brute` from the nested-components section, stopping before its test driver.

~~~js
const I=[1n,0n,0n,1n],zero=()=>[0n,0n,0n,0n],plus=(A,B)=>B.forEach((v,i)=>A[i]+=v);
function chordCount(W){
 const n=W.length,A=new Map(),pos=[];
 W.forEach((p,i)=>{if(!Array.isArray(p)||p[1]===p[2])return;
  if(!A.has(p[0])){A.set(p[0],A.size);pos.push([]);}
  pos[A.get(p[0])].push(i);
 });
 if(pos.some(p=>p.length>2))return null;
 const nA=A.size,E=Array.from({length:n},()=>[]),adj=pos.map(()=>[]),along=pos.map(()=>[]);
 const P=pos.map((_,i)=>i),S=P.map(()=>1),pr=P.map(()=>-1),ne=P.map(()=>-1);
 function root(a){while(P[a]!==a){P[a]=P[P[a]];a=P[a];}return a;}
 function union(a,b){
  a=root(a);b=root(b);if(a===b)return false;
  if(S[a]<S[b])[a,b]=[b,a];P[b]=a;S[a]+=S[b];return true;
 }
 const axis=i=>Array.isArray(W[i])&&W[i][1]!==W[i][2]?A.get(W[i][0]):-1;
 let tail=-1,cross=0;
 for(let i=0;i<n;i++){
  const a=axis(i);if(a<0||pos[a].length!==2)continue;
  if(i===pos[a][0]){pr[a]=tail;if(tail>=0)ne[tail]=a;tail=a;continue;}
  for(let b=tail;b!==a;b=pr[b]){
   if(!union(a,b))return null;
   const node=E.length;E.push([]);cross++;
   adj[a].push([b,node]);adj[b].push([a,node]);
  }
  if(pr[a]>=0)ne[pr[a]]=ne[a];
  if(ne[a]>=0)pr[ne[a]]=pr[a];else tail=pr[a];
 }
 for(let i=0;i<n;i++){
  const a=axis(i);if(a<0)continue;
  for(const [b,z] of adj[a])if(pos[b][0]<i&&i<pos[b][1])along[b].push(z);
 }
 pos.forEach((p,a)=>{
  if(p.length===2){
   if(along[a].length!==adj[a].length)throw Error('crossing order');
   const L=[p[0],...along[a],p[1]];
   for(let j=1;j<L.length;j++){
    const u=L[j-1],v=L[j];E[u].push([v,a]);E[v].push([u,a]);
   }
  }
 });
 const C=new Map();
 for(let i=0;i<n;i++){
  const a=axis(i);if(a<0||pos[a].length<2)continue;
  const r=root(a);if(!C.has(r))C.set(r,{l:i,r:i,kids:[],ports:[]});
  const q=C.get(r);q.r=i;q.ports.push(i);
 }
 const H=[...C.values()],R={l:0,r:n-1,kids:[]},st=[R];
 for(const c of H){
  while(st.length>1&&c.l>st.at(-1).r)st.pop();
  if(c.r>st.at(-1).r)throw Error('hull');
  st.at(-1).kids.push(c);st.push(c);
 }
 function constant(i){
  const q=W[i];if(!Array.isArray(q)||q[1]===q[2])return mat[Array.isArray(q)?q[1]:q];
  if(pos[axis(i)].length!==1)throw Error('unremoved chord');
  const z=zero();plus(z,mat[q[1]]);plus(z,mat[q[2]]);return z;
 }
 let muls=0,nodes=0;
 const times=(a,b)=>{muls++;return mul(a,b);};
 for(const c of H.reverse()){
  const gap=new Map(),rk=new Map(c.ports.map((p,j)=>[p,j]));
  let M=I,last=null;
  for(let i=c.l,j=0;i<=c.r;){
   const b=c.kids[j];
   if(b&&i===b.l){M=times(M,b.M);i=b.r+1;j++;continue;}
   if(rk.has(i)){if(last!==null)gap.set(last,M);last=i;M=I;i++;}
   else M=times(M,constant(i++));
  }
  const O=[c.l],par=new Map([[c.l,-1]]);
  for(let i=0;i<O.length;i++)for(const [v,a] of E[O[i]])if(v!==par.get(O[i])){O.push(v);par.set(v,O[i]);}
  const Q=new Map();
  for(let i=O.length-1;i>0;i--){
   const u=O[i];nodes++;
   if(u<n){Q.set(u,{lo:u,hi:u,M:[mat[W[u][1]],mat[W[u][2]]]});continue;}
   const inc=E[u].find(([v])=>v===par.get(u))[1];
   const C=E[u].filter(([v])=>v!==par.get(u)).map(([v,a])=>({a,...Q.get(v)})).sort((a,b)=>a.lo-b.lo);
   if(C.length!==3||C.some((x,i)=>i>0&&rk.get(C[i-1].hi)+1!==rk.get(x.lo)))throw Error('noncontiguous subtree');
   const M=[zero(),zero()];
   for(let y=0;y<2;y++)for(let z=0;z<2;z++){
    let F=I;
    C.forEach((w,k)=>{
     if(k)F=times(F,gap.get(C[k-1].hi));
     F=times(F,w.M[w.a===inc?y:z]);
    });
    plus(M[y],F);
   }
   Q.set(u,{lo:C[0].lo,hi:C[2].hi,M});
  }
  const child=Q.get(E[c.l][0][0]);
  if(child.lo!==c.ports[1]||child.hi!==c.r)throw Error('root');
  c.M=zero();
  for(let y=0;y<2;y++)plus(c.M,times(times(mat[W[c.l][y+1]],gap.get(c.l)),child.M[y]));
 }
 let M=I;
 for(let i=0,j=0;i<n;){
  const c=R.kids[j];
  if(c&&i===c.l){M=times(M,c.M);i=c.r+1;j++;}
  else M=times(M,constant(i++));
 }
 return {count:M[0]+M[3],muls,nodes,cross};
}
let seed=2026121023;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
function pathWord(k){let a=[0];for(let i=1;i<k;i++)a.push(i,i-1);a.push(k-1);return a;}
let words=0,masks=0,rejected=0;
for(let it=0;it<2400;it++){
 const n=3+rng(10),r=1+rng(7),C=Array(r).fill(0);
 const W=Array.from({length:n},()=>{const a=rng(r);if(rng(4)===0||C[a]===2)return rng(3);
  C[a]++;return [a,rng(3),rng(3)];});
 const z=chordCount(W);if(!z){rejected++;continue;}
 if(z.count!==brute(W)||z.count!==exact(W))throw Error('count');
 masks+=2**n;words++;
}
const stress=chordCount(pathWord(20000).map(a=>[a,0,2]));
if(!stress||stress.count!==2n||stress.cross!==19999)throw Error('stress');
print({words,masks,rejected,stress:{...stress,count:String(stress.count)}});

for(let k=3;k<=32;k++){
 const W=Array.from({length:2*k},(_,j)=>[j%k,0,2]);
 if(chordCount(W)!==null)throw Error('dense crossings');
}
const rays=Array.from({length:20000},(_,i)=>i+1),star=chordCount([0,...rays,0,...rays.reverse()].map(a=>[a,0,2]));
if(!star||star.count!==2n||star.cross!==20000)throw Error('star');
print({star:{...star,count:String(star.count)}});
let checked=0,positive=0;

for(let k=1;k<=4;k++)for(let trial=0;trial<8;trial++){
 const N=6*k,T=[],X=[],lo=[],hi=[],g=[];
 for(let i=0;i<k;i++){const p=6*i;
  T.push(0,0,1,1,1,1);X.push([2*i,2,0],[2*i,1,2],[2*i+1,0,2],[2*i+1,1,0],1,1);
  lo.push(p,p+2);hi.push(p+1,p+3);g.push(p+4,p+5);
 }
 const used=new Set(),ord=pathWord(2*k).map(a=>{const b=used.has(a);used.add(a);return (b!==Boolean(trial&1)?hi:lo)[a];});
 for(const i of g)ord.splice(rng(ord.length+1),0,i);
 const W=ord.map(i=>X[i]),q=chordCount(W);
 if(!q||q.cross!==2*k-1)throw Error('wrong graph');
 const pow=i=>1n<<BigInt(i);
 const weight=ord.map((p,j)=>pow(p)+pow(ord[(j+1)%N]));
 const S=T.reduce((s,t,i)=>t?s+pow(i):s,0n);
 const A=new Map();
 function sums(a,b,cb){for(let m=0;m<2**(b-a);m++){
  let t=0n;for(let i=a;i<b;i++)if(m>>(i-a)&1)t+=weight[i];cb(t,m<<a);
 }}
 sums(0,N/2,(t,m)=>{if(!A.has(t))A.set(t,[]);A.get(t).push(m);});
 let v=0n;
 sums(N/2,N,(t,m)=>{for(const b of A.get(S-t)??[]){
  const D=Array(N).fill(0);
  for(let j=0;j<N;j++)if((m|b)>>j&1){D[ord[j]]++;D[ord[(j+1)%N]]++;}
  let c=0,ok=true;
  for(let i=0;i<N;i++){c=(D[i]+c-T[i])/2;if(c!==0&&c!==1||i%6===1&&c!==1||i%6>=3&&c!==0){ok=false;break;}}
  if(ok)v++;
 }});
 if(v!==q.count)throw Error('integer subset sum');
 checked++;positive+=Number(v>0n);
}
print({checked,positive});
~~~

</details>


## Linear arithmetic for forests of crossing events with multi-port axes

The two-port restriction can be replaced by a condition on **crossing events**, counting parallel crossings separately. Choose a seam and draw each axis as a path of chords joining its consecutive changing columns in the resulting linear order; do not close this path. Its open chords do not cross each other. Split each port into a junction of that axis path and a short stub to the actual degree column on the cycle boundary. The junction requires all incident wire bits to be equal, so every port still reads the same axis choice. Single-port axes can be summed into a local matrix as before.

Form a multigraph on the axes with one edge for **each** crossing of chord segments on different axis paths. If this multigraph is a forest, the planarized union of the paths and stubs is a forest as well. To see the exact obstruction, start with the disjoint path trees and subdivide at all crossing locations on each path. Identify the two vertices corresponding to each crossing. Joining two different components does not create a cycle; any identification inside an already connected component raises cycle rank by one. Thus the cycle rank of the planarized wire graph is exactly that of the crossing-event multigraph. This argument uses simple crossings; concurrent intersections can be separated by a generic geometrical perturbation preserving the crossing pairs. In the forest case no interior triple intersection is possible between distinct axes in the first place.

The linear contraction above now works unchanged at degree columns and crossings. A path junction has at most three incident wires, all carrying the parent bit while its child matrices are composed in port order. Only the degree-column stubs are boundary leaves. Subtree port contiguity and the nested-hull argument still apply because those proofs only need disjoint embedded trees. The number of path segments, stubs, crossings and gaps is linear in the number of columns. Run the existing closing-event sweep on **segments** instead of axes, closing before opening if two segments meet at an axis junction. Use their axis labels in the disjoint-set cycle test, so parallel crossings correctly cause rejection. Since in the accepted case the crossings along a segment are with mutually noncrossing segments, their order again follows from the sequence of their endpoints on one side. This gives linear arithmetic work and near-linear structural work, with no bound on ports per axis. The larger polynomial centroid algorithm still covers a forest of *distinct crossing pairs* even if the event multiplicity condition fails.

For example, the alternating port order `ababab` has a single edge in its simple crossing graph, but the two open paths have three crossings: for positions numbered 0 through 5, they are $(02,13),(24,13),(24,35)$. Parallel edges give cycle rank two, at every seam on this example. Thus the previous general forest result cannot simply be implemented by the new linear contraction without checking multiplicities. More generally, if $k$ axes meet every non-tree edge of a chosen spanning forest of the crossing-event multigraph, fix those axes and use the linear algorithm on each of the $2^k$ cases. The unconditioned wire forest remains after deleting those axis paths, and fixing a deleted axis supplies its degree matrices locally. Choosing one endpoint per non-tree edge guarantees $k$ no larger than the cycle rank, though it may be smaller. This is a fixed-seam parameter; unlike the simple crossing closure, changing the seam can change which segments were drawn.

The mixed-word checks compare 1,820,312 edge subsets across 2,337 accepted cases, 736 containing an axis with at least three ports. The synthetic stress word has 50,000 changing columns on 10,000 five-port axes, with 9,999 crossings and exactly two edge subsets. An independent meet-in-the-middle search on physical weights validates 21 accepted numerical instances whose up and down runs have three changing columns per axis, including 15 positive counts. The remaining 27 sampled numerical layouts were outside the event-forest promise and were not claimed to be infeasible.

<details>
<summary>Path sweep, junction contractions and physical multi-port checks</summary>

Reuse `tree`, `mat`, `mul`, `exact` and `brute` from the nested-components section, stopping before its test driver.

~~~js
const I=[1n,0n,0n,1n],zero=()=>[0n,0n,0n,0n],plus=(A,B)=>B.forEach((v,i)=>A[i]+=v);
function pathCount(W){
 const n=W.length,A=new Map(),pos=[];
 W.forEach((p,i)=>{if(!Array.isArray(p)||p[1]===p[2])return;
  if(!A.has(p[0])){A.set(p[0],A.size);pos.push([]);}
  pos[A.get(p[0])].push(i);
 });
 const nA=A.size,E=Array.from({length:2*n},()=>[]),links=[],open=new Int32Array(n).fill(-1),close=new Int32Array(n).fill(-1);
 pos.forEach((v,a)=>{for(let j=1;j<v.length;j++){open[v[j-1]]=links.length;close[v[j]]=links.length;links.push([v[j-1],v[j],a]);}});
 const adj=links.map(()=>[]),along=links.map(()=>[]),P=pos.map((_,i)=>i),S=P.map(()=>1),pr=links.map(()=>-1),ne=links.map(()=>-1);
 function root(a){while(P[a]!==a){P[a]=P[P[a]];a=P[a];}return a;}
 function union(a,b){
  a=root(a);b=root(b);if(a===b)return false;
  if(S[a]<S[b])[a,b]=[b,a];P[b]=a;S[a]+=S[b];return true;
 }
 const axis=i=>Array.isArray(W[i])&&W[i][1]!==W[i][2]?A.get(W[i][0]):-1;
 let tail=-1,cross=0;
 for(let i=0;i<n;i++){
  const a=close[i];
  if(a>=0){
   for(let b=tail;b!==a;b=pr[b]){
    if(!union(links[a][2],links[b][2]))return null;
    const node=E.length;E.push([]);cross++;
    adj[a].push([b,node]);adj[b].push([a,node]);
   }
   if(pr[a]>=0)ne[pr[a]]=ne[a];
   if(ne[a]>=0)pr[ne[a]]=pr[a];else tail=pr[a];
  }
  const b=open[i];
  if(b>=0){pr[b]=tail;if(tail>=0)ne[tail]=b;tail=b;}
 }
 for(let i=0;i<n;i++)for(const a of [close[i],open[i]])if(a>=0){
  for(const [b,z] of adj[a])if(links[b][0]<i&&i<links[b][1])along[b].push(z);
 }
 links.forEach(([l,r,a],j)=>{
  if(along[j].length!==adj[j].length)throw Error('crossing order');
  const L=[n+l,...along[j],n+r];
  for(let k=1;k<L.length;k++){
   const u=L[k-1],v=L[k];E[u].push([v,a]);E[v].push([u,a]);
  }
 });
 pos.forEach((p,a)=>{if(p.length>1)for(const i of p){E[i].push([n+i,a]);E[n+i].push([i,a]);}});
 const C=new Map();
 for(let i=0;i<n;i++){
  const a=axis(i);if(a<0||pos[a].length<2)continue;
  const r=root(a);if(!C.has(r))C.set(r,{l:i,r:i,kids:[],ports:[]});
  const q=C.get(r);q.r=i;q.ports.push(i);
 }
 const H=[...C.values()],R={l:0,r:n-1,kids:[]},st=[R];
 for(const c of H){
  while(st.length>1&&c.l>st.at(-1).r)st.pop();
  if(c.r>st.at(-1).r)throw Error('hull');
  st.at(-1).kids.push(c);st.push(c);
 }
 function constant(i){
  const q=W[i];if(!Array.isArray(q)||q[1]===q[2])return mat[Array.isArray(q)?q[1]:q];
  if(pos[axis(i)].length!==1)throw Error('unremoved chord');
  const z=zero();plus(z,mat[q[1]]);plus(z,mat[q[2]]);return z;
 }
 let muls=0,nodes=0;
 const times=(a,b)=>{muls++;return mul(a,b);};
 for(const c of H.reverse()){
  const gap=new Map(),rk=new Map(c.ports.map((p,j)=>[p,j]));
  let M=I,last=null;
  for(let i=c.l,j=0;i<=c.r;){
   const b=c.kids[j];
   if(b&&i===b.l){M=times(M,b.M);i=b.r+1;j++;continue;}
   if(rk.has(i)){if(last!==null)gap.set(last,M);last=i;M=I;i++;}
   else M=times(M,constant(i++));
  }
  const O=[c.l],par=new Map([[c.l,-1]]);
  for(let i=0;i<O.length;i++)for(const [v,a] of E[O[i]])if(v!==par.get(O[i])){O.push(v);par.set(v,O[i]);}
  const Q=new Map();
  for(let i=O.length-1;i>0;i--){
   const u=O[i];nodes++;
   if(u<n){Q.set(u,{lo:u,hi:u,M:[mat[W[u][1]],mat[W[u][2]]]});continue;}
   const inc=E[u].find(([v])=>v===par.get(u))[1];
   const C=E[u].filter(([v])=>v!==par.get(u)).map(([v,a])=>({a,...Q.get(v)})).sort((a,b)=>a.lo-b.lo);
   if((u>=2*n&&C.length!==3||u<2*n&&(C.length<1||C.length>2))||C.some((x,i)=>i>0&&rk.get(C[i-1].hi)+1!==rk.get(x.lo)))throw Error('noncontiguous subtree');
   const M=[zero(),zero()];
   for(let y=0;y<2;y++)for(let z=0;z<(u>=2*n?2:1);z++){
    let F=I;
    C.forEach((w,k)=>{
     if(k)F=times(F,gap.get(C[k-1].hi));
     F=times(F,w.M[w.a===inc?y:z]);
    });
    plus(M[y],F);
   }
   Q.set(u,{lo:C[0].lo,hi:C.at(-1).hi,M});
  }
  const child=Q.get(E[c.l][0][0]);
  if(child.lo!==c.ports[1]||child.hi!==c.r)throw Error('root');
  c.M=zero();
  for(let y=0;y<2;y++)plus(c.M,times(times(mat[W[c.l][y+1]],gap.get(c.l)),child.M[y]));
 }
 let M=I;
 for(let i=0,j=0;i<n;){
  const c=R.kids[j];
  if(c&&i===c.l){M=times(M,c.M);i=c.r+1;j++;}
  else M=times(M,constant(i++));
 }
 return {count:M[0]+M[3],muls,nodes,cross};
}

let seed=2026121100;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
function pathWord(k){let a=[0];for(let i=1;i<k;i++)a.push(i,i-1);a.push(k-1);return a;}
let words=0,masks=0,rejected=0,multi=0;
for(let it=0;it<2400;it++){
 const n=3+rng(10),r=1+rng(7);
 const W=Array.from({length:n},()=>rng(4)?[rng(r),rng(3),rng(3)]:rng(3));
 const z=pathCount(W);if(!z){rejected++;continue;}
 if(z.count!==brute(W)||z.count!==exact(W))throw Error('count');
 const f=new Map();for(const q of W)if(Array.isArray(q)&&q[1]!==q[2])f.set(q[0],(f.get(q[0])??0)+1);
 if([...f.values()].some(x=>x>2))multi++;
 masks+=2**n;words++;
}
const N=10000,used=new Set();
const large=pathWord(N).flatMap(a=>{
 if(used.has(a))return [[a,0,2]];
 used.add(a);return Array.from({length:4},()=>[a,0,2]);
});
const stress=pathCount(large);
if(!stress||stress.count!==2n||stress.cross!==N-1)throw Error('stress');
if(pathCount([0,1,0,1,0,1].map(a=>[a,0,2]))!==null)throw Error('parallel cycles');
print({words,masks,rejected,multi,stress:{...stress,count:String(stress.count)}});

let checked=0,positive=0,orderReject=0;
for(let k=1;k<=3;k++)for(let trial=0;trial<16;trial++){
 const N=8*k,T=[],X=[],ord=[];
 for(let i=0;i<k;i++){const p=8*i,a=2*i,b=a+1;
  T.push(0,0,0,1,1,1,1,1);
  X.push([a,2,0],[a,1,0],[a,1,2],[b,0,2],[b,1,2],[b,1,0],1,1);
  ord.push(p,p+1,p+2,p+6,p+3,p+4,p+5,p+7);
 }
 for(let j=0;j<trial;j++){const a=rng(N),b=rng(N);[ord[a],ord[b]]=[ord[b],ord[a]];}
 const W=ord.map(i=>X[i]),q=pathCount(W);
 if(!q){orderReject++;continue;}
 const pow=i=>1n<<BigInt(i);
 const weight=ord.map((p,j)=>pow(p)+pow(ord[(j+1)%N]));
 const target=T.reduce((s,t,i)=>t?s+pow(i):s,0n);
 const A=new Map();
 function sums(a,b,cb){for(let m=0;m<2**(b-a);m++){
  let t=0n;for(let i=a;i<b;i++)if(m>>(i-a)&1)t+=weight[i];cb(t,m<<a);
 }}
 sums(0,N/2,(t,m)=>{if(!A.has(t))A.set(t,[]);A.get(t).push(m);});
 let v=0n;
 sums(N/2,N,(t,m)=>{for(const b of A.get(target-t)??[]){
  const D=Array(N).fill(0);
  for(let j=0;j<N;j++)if((m|b)>>j&1){D[ord[j]]++;D[ord[(j+1)%N]]++;}
  let c=0,ok=true;
  for(let i=0;i<N;i++){const prev=c;c=(D[i]+c-T[i])/2;const j=i%8;
   if(c!==0&&c!==1||(j===1||j===4)&&c!==prev||j===2&&c!==1||j>=5&&c!==0){ok=false;break;}}
  if(ok)v++;
 }});
 if(v!==q.count)throw Error('integer subset sum');
 checked++;positive+=Number(v>0n);
}
print({checked,positive,orderReject});
~~~

</details>


## Optimizing the seam for the crossing-event rank

The simple crossing graph is seam-invariant, but the number of crossing events between two axes need not be. There is an exact interval formula for this variation. It yields an $O(N\log(N+1))$ recognition algorithm for **existence of a seam with a crossing-event forest**, including instances where the initially chosen seam gives a large cycle rank.

Fix two axes $a,b$. Project the cyclic word onto their changing ports; all other columns are ignored. If one axis is absent or the projection has just one cyclic run of each, the pair never crosses. Otherwise let $k\ge2$ be the number of cyclic $a$-runs, also the number of cyclic $b$-runs. Let $I_{ab}(s)$ be 1 if the predecessor and successor of seam $s$ in the two-label projection have the **same** label, and 0 otherwise. Then the multiplicity in the open-path crossing graph at seam $s$ is
$$
m_{ab}(s)=2k-3+I_{ab}(s).
$$

**Proof.** Temporarily draw the cyclic successor chords, including one closing chord per axis. The endpoints of a chord within a run cannot alternate with the endpoints of a chord of the other color. Each chord traversing a gap between successive $a$-runs has precisely one entire $b$-run in its forward open arc, so it crosses the two successor chords entering and leaving that $b$-run, and no others. There are accordingly $2k$ crossing pairs in the closed construction. If an axis has just two ports, its two directed cyclic successor chords are counted as distinct copies here; alternation of endpoints, rather than a drawing with overlapping edges, defines the pairs. The open construction deletes the one successor chord of each axis whose forward arc contains the seam. If the projected neighbors have the same label, these two chords have respectively zero and two incident crossing pairs. Otherwise both have two, and cross each other: their endpoints alternate across the two adjacent runs separated by the seam. The two deletions remove respectively two or three distinct crossing pairs. When $k=1$, the only inter-run chord of one label has all opposite-label ports on one side, so there is no crossing even before deletion. This proves the formula in every case.

For the simple crossing graph $G$, write $\beta(G)=|E(G)|-|V(G)|+c(G)$, including isolated axes. The rank of the crossing-event multigraph is therefore
$$
r(s)=\beta(G)+\sum_{ab\in E(G)}(2k_{ab}-4)+\sum_{ab\in E(G)} I_{ab}(s).
$$
For example, the word $aabab$ has one crossing at a seam between different labels, but two between the initial two $a$'s. The difference between the maximum and minimum rank is at most $|E(G)|$, and this is tight: the cyclic word $aa\,b_1\cdots b_h\,a\,b_h\cdots b_1$ has rank $h$ between the initial $a$'s, and zero just before the first $a$. The leaves do not cross each other. In contrast, the word $ababab$ has rank two **at every seam**. A zero-rank seam exists exactly when $G$ is a forest, every edge has $k_{ab}=2$, and a seam avoids all of the same-label arcs for those edges.

**Computing an optimal seam, or rejecting a rank threshold.** At any starting seam enumerate crossing pairs of the open chords by sweeping the endpoints. Store live chords in order of their opening endpoints. When a chord closes, every still-live chord opened after it crosses it; scan exactly that suffix, remove the closing chord by a linked-list deletion, and only then open the chord starting at the same port, if any. This also handles degenerate input such as singleton axes or constant columns. Pair multiplicities at this reference seam recover $G$, since every true edge has at least one event at every seam.

For a prescribed budget $R$, keep a union-find of discovered **simple** edges, and the multiplicity $d_e$ observed so far on each. At all times
$$
\beta(G_{\rm seen})+\sum_{e\in E(G_{\rm seen})}\max(0,d_e-2)
$$
is a lower bound on $r(s)$ at **every** seam, since an edge's multiplicity can drop by at most one from the reference seam. Stop immediately when the bound exceeds $R$. Otherwise, with $p$ edges found and $A$ axes, the number of reports so far is at most $2p+R-\beta(G_{\rm seen})$, hence at most $2(A-1)+2R$ when $A\ge1$. Thus even a dense instance can be rejected without enumerating all its crossings.

To compute the ranks when the first pass does not reject, scan each retained pair using the less frequent label's sorted positions. For each arc between cyclically consecutive positions of this label, binary search for the opposite-label positions in the arc. An empty arc adds 1 over the entire interval of seams between its endpoints. A nonempty arc adds 1 only over the interval from its first to its last opposite-label port (empty as an interval when there is just one such port). The number of nonempty arcs is $k_{ab}$. Use one shared cyclic difference array for the additions, with seam $s$ immediately before column $s$: an arc from column $x$ to column $y$ includes seams $(x,y]$ in the cyclic index order. A prefix sum plus the seam-independent terms gives all ranks and a minimizing seam. The interval work is $O(\log(N+1)\sum_{ab\in E(G)}\min(n_a,n_b))$, where $n_a$ counts the ports of axis $a$. For a forest the sum is at most $N$: root each tree and charge an edge to its child's port count. More generally, under budget $R$ any retained simple graph has at most $R$ non-tree edges, giving the coarser bound $O((R+1)N\log(N+1))$ including the sweep. If there are no ports, all ranks are zero.

Combined with the preceding tree contraction, this gives the near-linear structural and linear-arithmetic counting bounds whenever **some** seam yields an event forest. For rank up to $R$, take a spanning forest of the optimized multigraph, choose one incident axis for each of its at most $R$ non-tree edges, and branch once on the chosen distinct axes. Conditioning deletes all their open chords; the remaining multigraph is a subgraph of that spanning forest. This is safe even if a single pair had multiple events, and it gives at most $2^R$ forest counts. No choice or subset is duplicated. The seam rotates the trace of the compatibility matrices, not the numerical bit-column order used in carry arithmetic.

**Checks.** All seams of all nonempty three-label words up to length eight, plus 2,000 random words (with constant positions), independently compared to explicitly constructing and intersecting the open chords. Also tested 37,224 threshold decisions against the brute minimum. The 40,003-port star with 20,000 leaves gives rank zero at the good seam and rank 20,000 at the bad seam; starting the computation at either still finds a forest, with respectively 20,000 and 40,000 crossing reports. A dense 20,000-axis word is rejected for budget zero by the early lower bound.

<details>
<summary>Executable JavaScript check (define print as needed)</summary>

~~~js
function optimal(W,r=Infinity){
 const n=W.length,P=[],id=new Map(),X=W.map(a=>{
  if(a<0)return -1;if(!id.has(a)){id.set(a,P.length);P.push([]);}return id.get(a);
 });
 X.forEach((a,i)=>{if(a>=0)P[a].push(i);});
 const L=[],R=[];P.forEach((S,a)=>{for(let j=1;j<S.length;j++){L[S[j]]=S[j-1];R[S[j-1]]=S[j];}});
 const p=[],t=[],U=P.map((_,i)=>i),S=P.map(()=>1),E=P.map(()=>new Map());
 const root=a=>{while(U[a]!==a){U[a]=U[U[a]];a=U[a];}return a;};
 let h=-1,bound=0,base=0,steps=0;
 for(let i=0;i<n;i++){
  const l=L[i];
  if(l!==undefined){
   for(let j=t[l];j!==-1;j=t[j]){
    steps++;const a=X[i],b=X[j],m=E[a].get(b)??0;
    if(a===b)throw Error('self cross');
    if(!m){
     let u=root(a),v=root(b);
     if(u===v){bound++;base++;}
     else {if(S[u]<S[v])[u,v]=[v,u];U[v]=u;S[u]+=S[v];}
    }else if(m>=2)bound++;
    if(bound>r)return null;
    E[a].set(b,m+1);E[b].set(a,m+1);
   }
   if(p[l]!==-1)t[p[l]]=t[l];
   if(t[l]!==-1)p[t[l]]=p[l];else h=p[l];
  }
  if(R[i]!==undefined){p[i]=h;t[i]=-1;if(h!==-1)t[h]=i;h=i;}
 }
 const dif=Array(n+1).fill(0);
 function add(x,y){
  if(x===y)return;
  if(x<y){dif[x+1]++;dif[y+1]--;}
  else{dif[x+1]++;dif[n]--;dif[0]++;dif[y+1]--;}
 }
 function lower(A,x){let l=0,h=A.length;while(l<h){let m=(l+h)>>1;if(A[m]<x)l=m+1;else h=m;}return l;}
 for(let a=0;a<P.length;a++)for(const [b] of E[a])if(b>a){
  let A=P[a],B=P[b];if(A.length>B.length)[A,B]=[B,A];
  let k=0;
  for(let j=0;j<A.length;j++){
   const x=A[j],y=A[(j+1)%A.length],u=lower(B,x),v=lower(B,y);
   const m=x<y?v-u:B.length-u+v;
   if(!m)add(x,y);
   else {k++;if(m>1)add(B[u%B.length],B[(v+B.length-1)%B.length]);}
  }
  if(k<2)throw Error('spurious pair');
  base+=2*k-4;
 }
 let h0=0,min=Infinity;const ranks=X.map((_,i)=>{h0+=dif[i];min=Math.min(min,base+h0);return base+h0;});
 return min<=r?{min,ranks,steps}:null;
}
function direct(W,s){
 const n=W.length,prev=new Map(),G=new Map(),P=[];
 for(let i=0;i<n;i++){
  const a=W[(s+i)%n];if(a<0)continue;
  if(prev.has(a))P.push([prev.get(a),i,a]);else G.set(a,a);
  prev.set(a,i);
 }
 const root=a=>G.get(a)===a?a:root(G.get(a));
 let rank=0;
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
  const [l,h,a]=P[i],[x,y,b]=P[j];
  if((l<x&&x<h&&h<y)||(x<l&&l<y&&y<h)){
   const u=root(a),v=root(b);if(u===v)rank++;else G.set(v,u);
  }
 }
 return rank;
}
let words=0,seams=0,cutoffs=0,varying=0,zeroVarying=0;
function check(W){
 const D=W.map((_,s)=>direct(W,s)),m=Math.min(...D),z=optimal(W);
 if(z.min!==m||z.ranks.some((r,i)=>r!==D[i]))throw Error('ranks '+JSON.stringify({W,D,z}));
 for(const r of new Set([0,1,2,m,m-1].filter(r=>r>=0))){if((optimal(W,r)!==null)!==(m<=r))throw Error('threshold');cutoffs++;}
 words++;seams+=W.length;
 if(Math.max(...D)>m){varying++;zeroVarying+=+(m===0);}
}
for(let n=1;n<=8;n++)for(let x=0;x<3**n;x++){
 let k=x;check(Array.from({length:n},()=>{const r=k%3;k=(k-r)/3;return r;}));
}
let seed=2026121101;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
for(let k=0;k<2000;k++){
 const n=1+rng(30),a=2+rng(10);
 check(Array.from({length:n},()=>rng(a+1)-1));
}
const m=20000,B=Array.from({length:m},(_,i)=>i+1);
const tier=[0,0,...B,0,...B.slice().reverse()];
const z=optimal(tier,0);
if(!z||z.ranks[1]!==m||z.ranks[0]!==0||z.steps!==m)throw Error('star');
const v=optimal(tier.slice(1).concat(0),0);
if(!v||v.ranks[0]!==m||v.min!==0||v.steps!==2*m)throw Error('rotation');
if(optimal([...B,...B],0)!==null)throw Error('dense');
print({words,seams,cutoffs,varying,zeroVarying,starN:tier.length,starCrossings:[z.steps,v.steps],starRanks:[z.ranks[0],v.ranks[0]]});
~~~

</details>


## Minimizing conditioned axes rather than crossing cycles

The cycle-rank budget can be much larger than the number of binary axes one actually needs to condition. Suppose the **simple** crossing graph $G$ is a forest. At a given seam define $H_s$ to have just those edges of $G$ whose crossing-event multiplicity is at least two. The minimum number of axes to condition to leave an event forest is exactly the minimum vertex-cover size of $H_s$. This holds because every parallel pair makes a cycle, so one of its axes must be fixed; and after removing a cover, the graph has neither parallel edges nor any simple cycle. Conditioning an axis deletes all its wire segments, and no new crossing is introduced among the remaining axes. Recover a cover at a selected seam by the ordinary two-state tree traceback, then evaluate the remaining event forest once per assignment of the cover bits. Each original choice vector belongs to just one branch.

In particular, on $h$ distinct leaves take the cyclic concatenation of the blocks $a b_i a b_i a b_i$, one per leaf. Leaves do not cross each other because their ports lie in disjoint blocks. Each projection onto $a,b_i$ has three cyclic runs of each label, so the multiplicity is at least three at **every** seam. The rank is at least $2h$ at every seam, but conditioning the single center $a$ always suffices. Thus optimizing the seam for cycle rank cannot remove this separation.

**An exact seam sweep for the cover budget.** An edge with at least three runs per label belongs to every $H_s$. For an edge with two runs per label, the preceding interval sweep gives precisely its membership intervals. The total number of interval endpoints is $O(\sum_{ab\in E(G)}\min(n_a,n_b))=O(N)$ for a forest. Process seam indices in order, and update a dynamic tree DP only when an edge interval starts or ends. Batch events at the same seam (or process removals before additions) before recording the cover size.

For completeness, root each component of $G$, and let $F_v(t)$ be the minimum cost in the subtree of $v$ given its cover bit $t\in\{0,1\}$. An edge from $v$ to child $w$ contributes $\min(F_w(0),F_w(1))$ to both parent states if inactive. If active, the contribution to state 0 is $F_w(1)$ and to state 1 it is still $\min(F_w(0),F_w(1))$. Add $t$ for the vertex itself. Choose each largest subtree child as heavy, using the standard heavy-path size argument (cf. [Sleator and Tarjan, Dynamic Trees](https://www.cs.cmu.edu/~sleator/papers/dynamic-trees.pdf)). Let $g_v(t)$ include the vertex and all light children. The step down a heavy chain is a $2\times2$ min-plus matrix: entry $(t,u)$ is $g_v(t)$, except that $(0,0)$ is infinite when the heavy edge is active. At the end of the chain use the vector $(0,0)$ so a terminal vertex returns exactly $g_v$. Ordered segment-tree products give both costs at the head of any heavy chain. Flipping a heavy edge changes only its parent matrix. Flipping a light edge changes only its parent's light-child aggregate. After either flip, propagate changes of the chain-head costs upwards across light edges, updating the next parent aggregate in constant time from the two old and two new costs. There are $O(\log(N+1))$ light edges on any root path, and each requires $O(\log(N+1))$ work for segment-tree operations. Sum the minima over the component roots by updating the affected root's old and new contribution. A single traceback at the minimizing seam recovers an optimal cover.

No assumption about access to $G$ is necessary. Use the preceding chord sweep at any reference seam, coalescing reports for an already-known pair, and stop if a new simple edge closes a cycle. While the discovered simple graph is a forest, the running total of reports is at most twice the sum of $\min(n_a,n_b)$ over its discovered edges, since the total multiplicity at this seam is at most $2k-2$. This sum is at most $N$ even with a partially discovered forest. Thus the sweep processes at most $2N+1$ reports **even before a rejection**. The resulting total bound for the cover sweep and traceback is $O(N\log^2(N+1))$ time and $O(N)$ space, using constant-time arithmetic on integer costs bounded by $N$ and the separate infinity sentinel. Counting afterwards has $2^{\min_s \tau(H_s)}$ branches and $O(N)$ matrix arithmetic per branch. Structural preprocessing for those branches can be done by restricting the same crossing drawing to the surviving axes, since the cover is independent of its assigned bits.

This gives the exact deletion budget only **under the simple-forest promise**. With simple cycles present, covering just the parallel edges is not sufficient. Neither parameter is claimed necessary for arbitrary counting algorithms.

**Checks.** All nonempty three-label words up to length eight, plus 2,000 random cyclic words with constant positions. The independent routine enumerated chord pairs and all possible covers at each accepted seam: 79,479 seams, 1,013,977 cover subsets, 1,489 cyclic graphs rejected. The changing path test exercised 47,996 updates. The persistent 12,000-leaf star exercised 47,999 crossing reports on 72,000 ports and had deletion budget one at every seam.

<details>
<summary>Executable JavaScript check (define print as needed)</summary>

~~~js
function forestCover(W){
 const n=W.length,P=[],id=new Map(),X=W.map(a=>{
  if(a<0)return -1;
  if(!id.has(a)){id.set(a,P.length);P.push([]);}return id.get(a);
 });
 X.forEach((a,i)=>{if(a>=0)P[a].push(i);});
 const A=P.length,L=[],R=[],adj=P.map(()=>new Set()),U=P.map((_,i)=>i),wt=P.map(()=>1);
 P.forEach((Q,a)=>{for(let j=1;j<Q.length;j++){L[Q[j]]=Q[j-1];R[Q[j-1]]=Q[j];}});
 const root=a=>{while(U[a]!==a){U[a]=U[U[a]];a=U[a];}return a;};
 const prev=[],next=[];let hottest=-1,reports=0;
 for(let i=0;i<n;i++){
  const l=L[i];
  if(l!==undefined){
   for(let j=next[l];j!==-1;j=next[j]){
    reports++;const a=X[i],b=X[j];
    if(adj[a].has(b))continue;
    let u=root(a),v=root(b);if(u===v)return null;
    if(wt[u]<wt[v])[u,v]=[v,u];U[v]=u;wt[u]+=wt[v];
    adj[a].add(b);adj[b].add(a);
   }
   if(prev[l]!==-1)next[prev[l]]=next[l];
   if(next[l]!==-1)prev[next[l]]=prev[l];else hottest=prev[l];
  }
  if(R[i]!==undefined){prev[i]=hottest;next[i]=-1;if(hottest!==-1)next[hottest]=i;hottest=i;}
 }
 const par=Array(A).fill(-2),heavy=Array(A).fill(-1),size=Array(A).fill(1),order=[],roots=[];
 for(let a=0;a<A;a++)if(par[a]===-2){
  roots.push(a);par[a]=-1;const l=order.length;order.push(a);
  for(let i=l;i<order.length;i++)for(const b of adj[order[i]])if(b!==par[order[i]]){
   par[b]=order[i];order.push(b);
  }
 }
 for(let i=A-1;i>=0;i--){
  const v=order[i],p=par[v];if(p<0)continue;size[p]+=size[v];
  if(heavy[p]<0||size[v]>size[heavy[p]])heavy[p]=v;
 }
 const head=[],tail=[],pos=[];let idx=0;
 for(const v of order)if(par[v]<0||heavy[par[v]]!==v){
  for(let u=v;u>=0;u=heavy[u]){head[u]=v;pos[u]=idx++;}
  tail[v]=idx;
 }
 const I=[0,Infinity,Infinity,0],active=Array(A).fill(false),g=P.map(()=>[0,1]);
 const mat=v=>{
  const [a,b]=g[v];
  return [heavy[v]>=0&&active[heavy[v]]?Infinity:a,a,b,b];
 };
 function mul(x,y){
  return [Math.min(x[0]+y[0],x[1]+y[2]),Math.min(x[0]+y[1],x[1]+y[3]),
          Math.min(x[2]+y[0],x[3]+y[2]),Math.min(x[2]+y[1],x[3]+y[3])];
 }
 let N=1;while(N<A)N*=2;
 const seg=Array(2*N).fill(I);for(let i=0;i<A;i++)seg[pos[i]+N]=mat(i);
 for(let i=N-1;i;i--)seg[i]=mul(seg[2*i],seg[2*i+1]);
 function put(v){
  let i=pos[v]+N;seg[i]=mat(v);
  for(i>>=1;i;i>>=1)seg[i]=mul(seg[2*i],seg[2*i+1]);
 }
 function dp(h){
  let l=pos[h]+N,r=tail[h]+N,x=I,y=I;
  for(;l<r;l>>=1,r>>=1){if(l&1)x=mul(x,seg[l++]);if(r&1)y=mul(seg[--r],y);}
  const M=mul(x,y);return [Math.min(M[0],M[1]),Math.min(M[2],M[3])];
 }
 let total=0,updates=0;
 const mn=x=>Math.min(x[0],x[1]);
 function set(c,b){
  const pp=par[c];if(active[c]===b)return;updates++;
  if(heavy[pp]===c)active[c]=b;
  else{
   const d=dp(c);g[pp][0]+=(b?d[1]:mn(d))-(active[c]?d[1]:mn(d));active[c]=b;
  }
  for(let p=pp;p>=0;){
   const h=head[p],before=dp(h);put(p);const after=dp(h);
   const delta=mn(after)-mn(before);p=par[h];
   if(p<0){total+=delta;break;}
   g[p][0]+=active[h]?after[1]-before[1]:delta;g[p][1]+=delta;
  }
 }
 const events=Array.from({length:n},()=>[]);
 function lower(Q,x){
  let i=0,j=Q.length;while(i<j){const m=(i+j)>>1;if(Q[m]<x)i=m+1;else j=m;}return i;
 }
 for(let c=0;c<A;c++){
  const p=par[c];if(p<0)continue;
  let B=P[c],C=P[p];if(B.length>C.length)[B,C]=[C,B];
  let k=0;const same=[];
  for(let i=0;i<B.length;i++){
   const x=B[i],y=B[(i+1)%B.length],u=lower(C,x),v=lower(C,y);
   const d=x<y?v-u:C.length-u+v;
   if(d===0)same.push([x,y]);else {k++;if(d>1)same.push([C[u%C.length],C[(v+C.length-1)%C.length]]);}
  }
  if(k<2)throw Error('simple edge');
  if(k>2)set(c,true);else{
   for(const [x,y] of same){
    if(x===y)continue;
    if(x>y)set(c,true);
    if(x+1<n)events[x+1].push([c,true]);
    if(y+1<n)events[y+1].push([c,false]);
   }
  }
 }
 const at=events.map(E=>{for(const [v,b] of E)if(!b)set(v,false);for(const [v,b] of E)if(b)set(v,true);return total;});
 let minimum=Infinity,seam=-1;at.forEach((v,i)=>{if(v<minimum){minimum=v;seam=i;}});
 return {seam,minimum,at,reports,updates};
}
function brute(W){
 const A=[...new Set(W.filter(a=>a>=0))],E=A.map(()=>new Set()),D=[];
 for(let s=0;s<W.length;s++){
  const prev=new Map(),C=[],bad=[];
  for(let i=0;i<W.length;i++){
   const a=A.indexOf(W[(i+s)%W.length]);if(a<0)continue;
   if(prev.has(a))C.push([prev.get(a),i,a]);prev.set(a,i);
  }
  const M=new Map();for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){
   const [l,h,a]=C[i],[x,y,b]=C[j];
   if(!((l<x&&x<h&&h<y)||(x<l&&l<y&&y<h)))continue;
   E[a].add(b);E[b].add(a);const m=Math.min(a,b)*A.length+Math.max(a,b);
   M.set(m,(M.get(m)??0)+1);if(M.get(m)===2)bad.push((1<<a)|(1<<b));
  }
  D.push(bad);
 }
 const seen=new Set();function visit(a,p){if(seen.has(a))return false;seen.add(a);
  for(const b of E[a])if(b!==p&&!visit(b,a))return false;return true;
 }
 for(let i=0;i<A.length;i++)if(!seen.has(i)&&!visit(i,-1))return null;
 const pop=m=>{let k=0;while(m){m&=m-1;k++;}return k;};
 return D.map(E=>{let min=A.length;for(let m=0;m<2**A.length;m++)
  if(E.every(e=>m&e))min=Math.min(min,pop(m));return min;
 });
}
let words=0,seams=0,covers=0,rejected=0,varying=0;
function check(W){
 const d=brute(W),z=forestCover(W);
 if((d===null)!==(z===null))throw Error('forest');
 if(!z){rejected++;return;}
 if(z.at.some((v,i)=>v!==d[i])||z.minimum!==Math.min(...d)||d[z.seam]!==z.minimum)throw Error(JSON.stringify({W,d,z}));
 words++;seams+=W.length;covers+=W.length*2**new Set(W.filter(a=>a>=0)).size;
 varying+=+(Math.min(...d)!==Math.max(...d));
}
for(let n=1;n<=8;n++)for(let i=0;i<3**n;i++){
 let k=i;check(Array.from({length:n},()=>{const r=k%3;k=(k-r)/3;return r;}));
}
let seed=2026121102;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
for(let k=0;k<2000;k++){
 const n=1+rng(26),a=2+rng(9);check(Array.from({length:n},()=>rng(a+1)-1));
}
const h=12000,V=Array.from({length:h},(_,i)=>i+1);
const S=[0,...V,0,...V.slice().reverse(),0,...V,0];
if(forestCover(S)!==null)throw Error('cyclic stress');
const local=V.flatMap(b=>[0,b,0,b,0,b]);
const z=forestCover(local);if(!z||z.minimum!==1||z.at.some(x=>x!==1))throw Error('persistent star');
const ladder=[0,0];for(let i=1;i<h;i++)ladder.push(i,i,i-1);ladder.push(h-1);
const y=forestCover(ladder);
if(!y||y.minimum!==0||Math.max(...y.at)!==1)throw Error('changing path');
print({words,seams,covers,rejected,varying,pathUpdates:y.updates,persistentPorts:local.length,persistentReports:z.reports});
~~~

</details>


## A small cyclic skeleton for the conditioning sweep

The exact axis-deletion sweep can extend beyond simple forests. Let $G$ be the seam-invariant simple crossing graph, let $k=\beta(G)$, and let $q$ be the least number of axes whose deletion leaves a crossing-event forest at **some** seam. One can find $q$ and an optimal seam and deletion set in $2^{O(k)}N\log^2(N+1)$ time and $2^{O(k)}N$ space. The relevant cyclic information has only $O(k)$ **bits** in the forest DP below, not a general partition of a boundary. This is a fixed-graph, all-seams optimization. Single-exponential fixed-instance feedback-vertex algorithms from connectivity DP are already known; see [Bodlaender, Cygan, Kratsch and Nederlof](https://arxiv.org/abs/1211.1505).

Choose a spanning forest $F$ of $G$. There are $k$ extra simple edges, and their endpoints form a set $B$ of at most $2k$ vertices. Retain the minimal forest in $F$ connecting the marked vertices of $B$ within each component; equivalently, prune unmarked leaves until none remain. Its junctions are the marked vertices plus the remaining vertices of degree at least three. There are $O(k)$ junctions and maximal paths between consecutive junctions: all leaves are marked, and the number of unmarked branching vertices is bounded by the number of leaves. Components without marked vertices have empty skeletons.

Use one flag for each deleted junction and one flag per skeleton path **with an internal vertex**, indicating whether any internal vertex on that path is deleted. Every vertex thus has at most one flag to set upon deletion, and other vertices have none. A proposed deletion set meets two requirements:

1. Each edge having at least two crossing events has a deleted endpoint, including such edges outside the skeleton.
2. On the junctions that survive, keep an edge for each unbroken skeleton path between them (no internal deletion), then add every extra edge whose endpoints survive. This auxiliary graph, keeping parallel edges separate, is a forest.

For equivalence, the first condition removes every length-two multigraph cycle, leaving the underlying simple graph on the surviving vertices. A different cycle has to use an extra edge, since edges of $F$ are acyclic. Its intervening forest paths are necessarily in the minimal forest connecting $B$. Contracting unbroken paths preserves and reflects cycles; pieces of broken paths cannot connect two surviving junctions and so make no contribution. Conversely a cycle in the contracted graph lifts along the forest paths, which have disjoint interiors. This includes the case of an extra edge parallel to one compressed path. Parallel obligations of extra edges are checked directly at their two marked endpoints.

**Local tree DP with flags.** For each assignment in the spanning forest, store a table of minimum cardinalities over *exact* flag sets, conditioned on the vertex's deletion bit when needed. Enforce the parallel obligations for edges of $F$ using the earlier two-state recurrence. For a deleted vertex charge one and set its flag; for a retained one charge zero and set none. Combine disjoint parts by adding costs and taking the union of their flags, minimizing over all decompositions of the output flag set. This is the associative product
$$
(f\star g)[S]=\min_{U\cup V=S}\bigl(f[U]+g[V]\bigr),
$$
with pointwise minimum as the alternative operation. It distributes over that minimum. The unit is zero cost only at the empty set, and the zero table is everywhere infinite. In particular, two different deleted vertices on a single skeleton path both set the same flag, but both costs are charged. Taking an XOR, or requiring disjoint flag sets in the product, would not work. The previous min-plus heavy-chain recurrence now uses these two operations. With $O(k)$ flags, each table product costs $2^{O(k)}$.

To support updates, keep a segment tree of light-child contributions at each parent; these tables cannot in general be subtracted. Their total number of leaves is $O(N)$. Keep the heavy-path matrix products as before. After a forest edge's parallel status changes, change its parent matrix or the parent's light-child entry, and propagate changed chain-head messages through the $O(\log(N+1))$ light edges. Each visited chain needs $O(\log(N+1))$ products, including the parent's light-child segment tree and the chain product tree. Use one more segment tree to combine the root tables of all components. Changing the status of an extra edge does not change those tables, only the admissibility test on flags. On every seam, minimize over flag sets passing both the extra-edge obligations and the auxiliary forest test (union-find on $O(k)$ vertices and edges). At the final best seam, standard DP traceback through product decompositions gives a minimizing deletion set. Only its assignments need to be branched on in the actual counting algorithm.

**End-to-end complexity.** At an arbitrary seam, report chord crossings as before, coalescing into $G$ and choosing $F$ by union-find. The total report count is at most twice $\sum_{ab\in E(G)}\min(n_a,n_b)\le2(k+1)N$: the forest edges charge to child port counts, and each of the $k$ extra edges charges at most $N$. The same charging works before the first crossing exceeding a prescribed simple-rank bound. Across the cyclic seam sweep the number of parallel-status changes is also $O((k+1)N)$ by the minority-gap interval construction; extra edges with three or more runs always have multiplicity at least two. This yields the stated preprocessing bound, then $2^q$ forest counts of $O(N)$ matrix arithmetic per count. The bound concerns the exact minimum to reach an **event forest**; it is not a bound on what more general algorithms must branch on.

**Checks.** The executable check uses explicit chord intersections for the seam multiplicities, tests the dynamic flag DP against brute vertex deletion, and independently tests the same DP on synthetic forests with up to three extra edges and arbitrary parallel-status flips. It checked 36,971 accepted seam/stage states, including 10,668 cyclic ones, 24,634 flips and a range of 3,107,873 brute subset candidates (with pruning), plus a 15,000-vertex simple cycle with updates. The efficient seam interval preprocessing is checked separately above.

<details>
<summary>Executable JavaScript check (define print as needed)</summary>

~~~js
function data(W){
 const ids=[...new Set(W.filter(a=>a>=0))],n=W.length,A=ids.length;
 const E=new Map();
 function pairs(s){
  const at=new Map(),C=[],M=new Map();
  for(let i=0;i<n;i++){
   const a=ids.indexOf(W[(i+s)%n]);if(a<0)continue;
   if(at.has(a))C.push([at.get(a),i,a]);at.set(a,i);
  }
  for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){
   const [l,h,a]=C[i],[x,y,b]=C[j];
   if((l<x&&x<h&&h<y)||(x<l&&l<y&&y<h)){
    const u=Math.min(a,b),v=Math.max(a,b),key=u*A+v;
    E.set(key,[u,v]);M.set(key,(M.get(key)??0)+1);
   }
  }
  return M;
 }
 const M=Array.from({length:n},(_,i)=>pairs(i));
 return {A,E,M};
}
function root(P,i){while(P[i]!==i)i=P[i];return i;}
function join(P,a,b){a=root(P,a);b=root(P,b);if(a===b)return false;P[b]=a;return true;}
function scalarBrute(A,E,M){
 let best=A;
 for(let s=0;s<2**A;s++){
  const P=Array.from({length:A},(_,i)=>i);
  let cost=0,ok=true;for(let i=0;i<A;i++)cost+=s>>i&1;
  if(cost>=best)continue;
  for(const [key,[a,b]] of E){
   if(s&(1<<a|1<<b))continue;
   if(M.get(key)>1||!join(P,a,b)){ok=false;break;}
  }
  if(ok)best=cost;
 }
 return best;
}
function kernel(A,E){
 const F=Array.from({length:A},()=>[]),P=F.map((_,i)=>i),extra=[],B=F.map(()=>false);
 for(const [key,[a,b]] of E){
  if(join(P,a,b)){F[a].push(b);F[b].push(a);}
  else{extra.push([key,a,b]);B[a]=B[b]=true;}
 }
 if(extra.length>3)return null;
 const deg=F.map(x=>x.length),erase=F.map(()=>false),q=[];
 for(let i=0;i<A;i++)if(deg[i]<=1&&!B[i])q.push(i);
 for(let j=0;j<q.length;j++){
  const i=q[j];if(erase[i])continue;erase[i]=true;
  for(const v of F[i])if(!erase[v]&&--deg[v]===1&&!B[v])q.push(v);
 }
 const tag=F.map(()=>0),J=[],paths=[],junction=F.map(()=>false);
 let bits=0;for(let i=0;i<A;i++)if(!erase[i]&&(B[i]||deg[i]>2)){tag[i]=1<<bits++;J.push(i);junction[i]=true;}
 for(const a of J)for(let b of F[a])if(!erase[b]){
  const mid=[];let p=a;
  while(!junction[b]){
   mid.push(b);let c=F[b].find(v=>v!==p&&!erase[v]);p=b;b=c;
  }
  if(a<b){
   const f=mid.length?1<<bits++:0;
   for(const v of mid)tag[v]=f;
   paths.push([a,b,f]);
  }
 }
 if(bits>20)return null;
 return {F,extra,paths,tag,bits};
}
function algebra(K,A){
 const plus=(x,y)=>{const z=new Map(x);for(const [m,v] of y)if(v<(z.get(m)??Infinity))z.set(m,v);return z;};
 const prod=(x,y)=>{const z=new Map();for(const [m,u]of x)for(const[n,v]of y){
  const k=m|n;if(u+v<(z.get(k)??Infinity))z.set(k,u+v);}return z;};
 const zero=new Map(),one=new Map([[0,0]]),I=[one,zero,zero,one];
 const own=K.tag.map(t=>[one,new Map([[t,1]])]);
 const pair=(x,y)=>[prod(x[0],y[0]),prod(x[1],y[1])];
 const add=(a,b)=>a*A+b, key=(a,b)=>add(Math.min(a,b),Math.max(a,b));
 const mul=(x,y)=>[plus(prod(x[0],y[0]),prod(x[1],y[2])),plus(prod(x[0],y[1]),prod(x[1],y[3])),
                   plus(prod(x[2],y[0]),prod(x[3],y[2])),plus(prod(x[2],y[1]),prod(x[3],y[3]))];
 function admissible(m,parallel){
  const {tag,paths,extra}=K,P=Array.from({length:A},(_,i)=>i);
  for(const [u,v,f] of paths){
   if(m&(tag[u]|tag[v]|f))continue;
   if(!join(P,u,v))throw Error('kernel forest');
  }
  for(const [k,u,v] of extra){
   if(m&(tag[u]|tag[v]))continue;
   if(parallel(k)||!join(P,u,v))return false;
  }
  return true;
 }
 return {zero,one,I,own,pair,key,mul,plus,prod,admissible};
}
function bags(K,A){
 const {F}=K,par=F.map(()=>-2),order=[],roots=[],sz=F.map(()=>1),heavy=F.map(()=>-1);
 for(let a=0;a<A;a++)if(par[a]===-2){
  roots.push(a);par[a]=-1;const l=order.length;order.push(a);
  for(let i=l;i<order.length;i++)for(const b of F[order[i]])if(b!==par[order[i]]){
   par[b]=order[i];order.push(b);
  }
 }
 for(let i=A-1;i>=0;i--){
  const v=order[i],p=par[v];if(p<0)continue;sz[p]+=sz[v];
  if(heavy[p]<0||sz[v]>sz[heavy[p]])heavy[p]=v;
 }
 const h=[],pos=[],end=[];let j=0;
 for(const v of order)if(par[v]<0||heavy[par[v]]!==v){
  for(let u=v;u>=0;u=heavy[u]){h[u]=v;pos[u]=j++;}end[v]=j;
 }
 return {par,order,roots,heavy,h,pos,end};
}
function seg(L,I,mul){
 let N=1;while(N<L.length)N*=2;
 const a=Array(2*N).fill(I);for(let i=0;i<L.length;i++)a[N+i]=L[i];
 for(let i=N-1;i;i--)a[i]=mul(a[2*i],a[2*i+1]);
 return {all:()=>a[1],put:(i,x)=>{
  for(a[i+=N]=x,i>>=1;i;i>>=1)a[i]=mul(a[2*i],a[2*i+1]);
 },get:(l,r)=>{
  let x=I,y=I;for(l+=N,r+=N;l<r;l>>=1,r>>=1){
   if(l&1)x=mul(x,a[l++]);if(r&1)y=mul(a[--r],y);
  }return mul(x,y);
 }};
}
function dynamic(K,A){
 const {zero,one,I,own,pair,key,mul,plus,prod,admissible}=algebra(K,A);
 const {par,order,roots,heavy,h,pos,end}=bags(K,A),where=[],active=new Set(),d=[],lseg=[],mats=[];
 const neutral=[one,one];
 function contribution(c,f){const z=plus(f[0],f[1]);return [active.has(key(c,par[c]))?f[1]:z,z];}
 const vdp=M=>[plus(M[0],M[1]),plus(M[2],M[3])];
 function mat(v){
  const [a,b]=pair(own[v],lseg[v].all());
  return [heavy[v]>=0&&active.has(key(v,heavy[v]))?zero:a,a,b,b];
 }
 for(let i=A-1;i>=0;i--){
  const v=order[i],L=[];
  for(const c of K.F[v])if(c!==par[v]&&c!==heavy[v]){
   where[c]=L.length;L.push(contribution(c,d[c]));
  }
  lseg[v]=seg(L,neutral,pair);
  const M=mat(v);mats[pos[v]]=M;
  if(heavy[v]<0)d[v]=vdp(M);
  else{
   const [a,b]=d[heavy[v]];
   d[v]=[plus(prod(M[0],a),prod(M[1],b)),plus(prod(M[2],a),prod(M[3],b))];
  }
 }
 const T=seg(mats,I,mul);
 for(let i=0;i<roots.length;i++)where[roots[i]]=i;
 const R=seg(roots.map(r=>plus(d[r][0],d[r][1])),one,prod);
 const query=r=>vdp(T.get(pos[r],end[r]));
 function flip(a,b,t){
  const e=key(a,b);if(t===active.has(e))return;
  if(t)active.add(e);else active.delete(e);
  if(par[a]===b)[a,b]=[b,a];
  if(par[b]!==a)return;
  if(heavy[a]!==b)lseg[a].put(where[b],contribution(b,query(b)));
  for(let v=a;v>=0;){
   const r=h[v];T.put(pos[v],mat(v));const f=query(r);v=par[r];
   if(v<0)R.put(where[r],plus(f[0],f[1]));
   else lseg[v].put(where[r],contribution(r,f));
  }
 }
 return {flip,best:()=>{
  let best=Infinity;for(const [m,c] of R.all())if(c<best&&admissible(m,e=>active.has(e)))best=c;
  return best;
 }};
}
let words=0,seams=0,cyclic=0,flips=0,comparisons=0;
function check(D){
 const {A,E,M}=D,K=kernel(A,E);if(!K)return;
 const D2=dynamic(K,A),prev=new Set();
 for(const Q of M){
  for(const [k,[a,b]] of E){
   const t=Q.get(k)>1;if(t===prev.has(k))continue;
   D2.flip(a,b,t);if(t)prev.add(k);else prev.delete(k);flips++;
  }
  const want=scalarBrute(A,E,Q);
  if(want!==D2.best())throw Error(JSON.stringify({A,E:[...E],Q:[...Q],K,want,got:D2.best()}));
  comparisons+=2**A;cyclic+=+(K.extra.length>0);seams++;
 }
 words++;
}
for(let n=1;n<=7;n++)for(let i=0;i<3**n;i++){
 let k=i;check(data(Array.from({length:n},()=>{const r=k%3;k=(k-r)/3;return r;})));
}
let seed=2026121103;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
for(let k=0;k<430;k++){
 const n=1+rng(22),a=2+rng(7);check(data(Array.from({length:n},()=>rng(a+1)-1)));
}
for(let k=0;k<700;k++){
 const A=3+rng(8),E=new Map(),put=(a,b)=>{if(a!==b)E.set(Math.min(a,b)*A+Math.max(a,b),[a,b]);};
 for(let a=1;a<A;a++)put(a,rng(a));
 for(let j=0;j<1+rng(3);j++)put(rng(A),rng(A));
 const Q=new Map(),M=[];
 for(let j=0;j<16;j++){for(const e of E.keys())if(!rng(4))Q.set(e,Q.get(e)>1?1:2);M.push(new Map(Q));}
 check({A,E,M});
}
const H=15000,E=new Map();for(let i=1;i<H;i++)E.set((i-1)*H+i,[i-1,i]);
E.set(H-1,[0,H-1]);const D=dynamic(kernel(H,E),H);
if(D.best()!==1)throw Error('long simple cycle');
for(let i=1;i<=2000;i++){
 D.flip(i-1,i,true);if(D.best()!==1)throw Error('single parallel edge');
 D.flip(i-1,i,false);
}
D.flip(0,1,true);D.flip(2,3,true);if(D.best()!==2)throw Error('two disjoint parallel obligations');
print({words,seams,cyclic,flips,comparisons,longCycle:H});
~~~

</details>


## Linear contraction on rooted interval certificates

There is a different linear-arithmetic case which need not have small crossing-event rank, small axis-deletion budget, or small live-axis width. The order of the columns, not just the multiplicity graph, specifies the contraction.

Give a rooted forest on the changing binary axes. For axis $v$, let $J_v$ be the hull of all changing columns belonging to $v$ or its descendants in the linear word. Use a dummy root for the whole word if there are multiple components or external constants. Require:

- the hulls of siblings are pairwise disjoint;
- the only changing axis allowed inside $J_v$ from outside its subtree is its parent.

Call this a rooted interval certificate. A descendant hull is automatically included in its ancestor's hull. It suffices to check the second condition on the **exposed** columns of each hull, that is, those left after skipping child hulls: at every such column the axis must be the current one or its parent. Indeed, the parent of a proper descendant is still inside the current subtree. The simple crossing graph is a subgraph of the edges of the certificate forest. Incomparable axes have disjoint hulls. For an ancestor at distance at least two, there is no ancestral port in the descendant hull, so those two axes cannot alternate.

**Contraction.** For each nonroot axis $v$, its block sends two $2\times2$ matrices to its parent, indexed by the parent's fixed bit. For each such bit, fix $v$'s own bit temporarily and multiply the column matrices of the exposed positions, in order, inserting each child matrix indexed by $v$'s bit in the appropriate slot. Each local exposed matrix is determined by one of the two bits or is constant. Sum the two resulting products over $v$'s bit. At the dummy root multiply the top-level blocks and constants and take the trace, with neither a root spin nor a parent spin. This is just distributivity of matrix multiplication, with full order preserved. Every changing axis is summed exactly once, and its bit is consistently used in its own block and wherever it appears inside a child. Its two bit values differ at at least one actual column, so the usual uniqueness of an axis assignment given a feasible degree vector is preserved.

Compute extrema in one postorder traversal. Bucket the children by their integer starting columns, reject overlapping consecutive siblings, then traverse each exposed column and child slot exactly once. This verifies the supplied certificate and performs the contraction in $O(N)$ structural work, $O(N)$ matrix operations and $O(N)$ space, counting arithmetic operations rather than bit operations. It does not claim that every simple crossing forest has a certificate or that one can always find it in linear time given only a cyclic word.

**A connected separation.** Take the path on $2h+1$ axes rooted at its midpoint, so that it has two arms of length $h$. Define $W_v$ recursively: start with $v$, and for each child $u$ append the block $u\,v\,u\,v\,W_u\,v$. The whole word is $W_{\rm root}$. Each nonroot hull begins with the first $u$ in its parent's wrapper and ends at the end of $W_u$. Thus the certificate holds. On an edge $uv$ the cyclic two-label projection has exactly three runs of each label, so that edge has at least three crossing events **at every seam**. No other pair crosses. The minimum cycle rank over seams is at least $4h$. The minimum number of axes to condition into an event forest is exactly $h$: every edge of the path has a parallel obligation, a matching of size $h$ gives the lower bound, and the alternating internal vertices give a cover of size $h$.

Moreover the minimum possible maximum **live-axis width** over all circular starts is at least $h$. Here a live axis has a port on each side of the current prefix cut in the linear order from the selected seam. The two complete wrappers of the root's children occupy disjoint intervals, so one arm's wrapper is uncut by the seam. Use the cut there immediately before the deepest leaf's one-symbol recursive word. Its $h$ arm axes all have ports before and after that cut **within the uncut interval**: a proper ancestor has its own preceding symbol and its child wrapper's final symbol, and the deepest leaf has a preceding occurrence in its wrapper and its final occurrence immediately after the cut. The claim does not identify this axis width with the earlier numerical *run graph* cutwidth; it concerns a direct scan of this degree word. The nested contraction nevertheless only keeps a parent bit and a boundary matrix per block. In particular this is a separation for connected crossing graphs, not just a collection of easy components combined independently.

**Checks.** Generated 800 mixed degree words with a certificate and compared against full axis enumeration, then tested the certificate criterion independently on 1,500 other words and compared every accepted small case with direct enumeration of edge subsets. There were 776,434 direct subset candidates and 572 positive cases across the two sets. Independently checked the simple crossing graph and the live-width lower bound at all seams for arm lengths 1 through 18. The 60,001-axis stress word had 360,001 changing ports, two feasible edge sets, and used 1,679,995 matrix products. These are checks on the degree-word interface; this separation does not assert numerical realization by actual carry runs.

<details>
<summary>Executable JavaScript check (define print as needed)</summary>

~~~js
const I=[1n,0n,0n,1n],mat=[[1n,0n,0n,0n],[0n,1n,1n,0n],[0n,0n,0n,1n]];
const mul=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
const sum=(a,b)=>a.map((x,i)=>x+b[i]);
const active=p=>Array.isArray(p)&&p[1]!==p[2];
function count(W,par){
 const N=W.length,A=par.length,root=A,children=Array.from({length:A+1},()=>[]);
 for(let v=0;v<A;v++){
  const p=par[v];if(p>=A||p< -1||p===v)return null;
  children[p<0?root:p].push(v);
 }
 const tour=[root];for(let i=0;i<tour.length;i++)for(const c of children[tour[i]])tour.push(c);
 if(tour.length!==A+1)return null;
 const lo=Array(A+1).fill(N),hi=Array(A+1).fill(-1);
 W.forEach((p,i)=>{if(active(p)){lo[p[0]]=Math.min(lo[p[0]],i);hi[p[0]]=i;}});
 if(lo.length>A+1||lo.slice(0,A).some((x,i)=>x===N||!Number.isInteger(hi[i])))return null;
 for(let j=A;j>0;j--){
  const v=tour[j],p=par[v]<0?root:par[v];
  lo[p]=Math.min(lo[p],lo[v]);hi[p]=Math.max(hi[p],hi[v]);
 }
 lo[root]=0;hi[root]=N-1;
 const order=Array.from({length:N},()=>[]);
 for(let v=0;v<A;v++)order[lo[v]].push(v);
 for(let v=0;v<=A;v++)children[v]=[];
 for(const L of order)for(const v of L)children[par[v]<0?root:par[v]].push(v);
 const D=[];let ops=0;
 for(let j=A;j>=0;j--){
  const v=tour[j],p=v===root?-1:par[v],L=children[v];
  for(let i=1;i<L.length;i++)if(lo[L[i]]<=hi[L[i-1]])return null;
  const F=Array(4).fill(I);
  for(let i=lo[v],k=0;i<=hi[v];){
   const u=L[k],q=W[i],isChild=u!==undefined&&i===lo[u];
   if(!isChild&&active(q)&&q[0]!==v&&q[0]!==p)return null;
   for(let r=0;r<(p<0?1:2);r++)for(let t=0;t<(v===root?1:2);t++){
    const x=isChild?D[u][t]:mat[Array.isArray(q)?q[active(q)?1+(q[0]===v?t:r):1]:q];
    F[2*r+t]=mul(F[2*r+t],x);ops++;
   }
   if(isChild){i=hi[u]+1;k++;}else i++;
  }
  D[v]=v===root?F[0]:[sum(F[0],F[1]),p<0?null:sum(F[2],F[3])];
 }
 return {count:D[root][0]+D[root][3],ops};
}
function brute(W){
 let s=0n;const n=W.length;
 for(let e=0;e<2**n;e++){
  const val=new Map();
  if(W.every((p,i)=>{
   const d=(e>>i&1)+(e>>((i+1)%n)&1);
   if(!active(p))return d===(Array.isArray(p)?p[1]:p);
   const [a,l,h]=p,x=+(d===h);
   if(d!==l&&d!==h||val.has(a)&&val.get(a)!==x)return false;
   val.set(a,x);return true;
  }))s++;
 }
 return s;
}
function exact(W,axes){
 const P=new Map(axes.map((a,i)=>[a,i]));let s=0n;
 for(let m=0;m<2**axes.length;m++){
  let F=I;
  for(const p of W)F=mul(F,mat[Array.isArray(p)?p[active(p)?1+(m>>P.get(p[0])&1):1]:p]);
  s+=F[0]+F[3];
 }
 return s;
}
function word(par){
 const C=par.map(()=>[]),S=[],W=[];
 for(let a=0;a<par.length;a++)if(par[a]<0)S.push(a);else C[par[a]].push(a);
 S.reverse();
 while(S.length){
  const u=S.pop();if(u<0){W.push(~u);continue;}
  W.push(u);
  for(const v of [...C[u]].reverse())S.push(~u,v,~u,~v,~u,~v);
 }
 return W;
}
let seed=2026121104;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let mixed=0,random=0,masks=0,positive=0,rejected=0;
function decorate(Q){
 return Q.map(a=>{const l=rng(3),h=(l+1+rng(2))%3;return a<0?rng(3):[a,l,h];});
}
for(let j=0;j<800;j++){
 const A=1+rng(8),P=Array.from({length:A},(_,i)=>i&&rng(5)?rng(i):-1);
 const W=decorate(word(P));
 for(let k=rng(5);k>0;k--)W.splice(rng(W.length+1),0,rng(3));
 const z=count(W,P);if(!z||z.count!==exact(W,P.map((_,i)=>i)))throw Error('grammar');
 if(W.length<15){if(z.count!==brute(W))throw Error('grammar masks');masks+=2**W.length;}
 mixed++;positive+=+(z.count>0n);
}
for(let j=0;j<1500;j++){
 const A=1+rng(4),P=Array.from({length:A},(_,i)=>i&&rng(5)?rng(i):-1);
 const Q=P.map((_,i)=>i);
 for(let k=rng(9);k>0;k--)Q.splice(rng(Q.length+1),0,rng(A+1)-1);
 const W=decorate(Q),z=count(W,P);
 const inside=(a,d)=>{for(let v=d;v>=0;v=P[v])if(v===a)return true;return false;};
 const J=P.map((_,a)=>Q.map((d,i)=>d>=0&&inside(a,d)?i:-1).filter(i=>i>=0));
 let ok=true;for(let a=0;a<A;a++)for(let i=J[a][0];i<=J[a].at(-1);i++){
  if(Q[i]>=0&&Q[i]!==P[a]&&!inside(a,Q[i]))ok=false;
  for(let b=0;b<a;b++)if(!inside(a,b)&&!inside(b,a)&&J[b][0]<=i&&i<=J[b].at(-1))ok=false;
 }
 if(Boolean(z)!==ok)throw Error('recognition');
 if(!z){rejected++;continue;}
 if(z.count!==brute(W))throw Error('random masks');
 random++;positive+=+(z.count>0n);masks+=2**W.length;
}
function arms(h){return [-1,...Array.from({length:2*h},(_,i)=>i===h?0:i)];}
for(let h=1;h<=18;h++){
 const P=arms(h),Q=word(P);
 for(let a=0;a<P.length;a++)for(let b=0;b<a;b++){
  const Z=Q.filter(x=>x===a||x===b);
  const runs=Z.filter((x,i)=>x!==Z[(i+Z.length-1)%Z.length]).length;
  if((P[a]===b||P[b]===a)?runs!==6:runs!==2)throw Error('cross graph');
 }
 for(let s=0;s<Q.length;s++){
  const W=Q.slice(s).concat(Q.slice(0,s)),R=new Map();
  for(const a of W)R.set(a,(R.get(a)??0)+1);
  let live=0,high=0;const U=new Set();
  for(const a of W){
   const r=R.get(a)-1;R.set(a,r);if(r&&!U.has(a)){U.add(a);live++;}
   if(!r&&U.delete(a))live--;high=Math.max(high,live);
  }
  if(high<h)throw Error('seam unexpectedly small');
 }
}
const h=30000,P=arms(h),W=word(P).map(a=>[a,0,2]),z=count(W,P);
if(!z||z.count!==2n||z.ops>4*(W.length+P.length))throw Error('long arms');
print({mixed,random,rejected,positive,masks,stressPorts:W.length,ops:z.ops,coverAtLeast:h,liveAtLeast:h});
~~~

</details>


## Finding the interval certificate over all seams and roots

When the invariant simple crossing graph is a **connected tree**, one can find a rooted interval certificate, or prove that none exists at any seam, in $O(N\log(N+1))$ time. The algorithm also tests any supplied tree as the proposed unrooted certificate. The connected hypothesis is what lets us conclude that searching this tree suffices: every true crossing edge must belong to any rooted interval certificate, and a connected spanning tree takes up all those edges. This does not claim that a disconnected simple forest must be used verbatim as a certificate.

Sibling disjointness need not be checked separately. For disjoint nonempty port sets whose hulls overlap, some port of one set lies in the other's hull. A sibling axis is outside the subtree and cannot be the parent. Thus the exterior-parent condition on all nonroot hulls already implies the required sibling disjointness.

Fix an orientation $u\to v$ of a tree edge, meaning that $u$ is parent and $v$ is child. Let $S$ be the vertex side containing $v$ upon cutting the edge. Ignore constant columns and delete the ports of $u$ from the cyclic word. In this **projection only**, call the remaining columns inside if their axis is in $S$, and outside otherwise. At least one inside column exists. The valid seams for the hull constraint have a particularly simple form:

- If there are no outside columns, every seam is allowed.
- If there is precisely one cyclic outside run, take the last inside column before it and the first inside column after it. The allowed seams are the cyclic arc $(a,b]$ from those inside columns $a$ to $b$, inclusive of the seam before $b$ and exclusive of the seam before $a$. If $a=b$, there is just one inside port and the arc is the entire circle.
- If there are two or more outside runs, no seam is allowed.

Indeed, once a seam is chosen all inside ports must come consecutively in the projected order (an outside column between any of them violates the hull constraint). A valid seam therefore cuts in the unique outside gap, not necessarily directly next to a port that survives the projection. Restoring ignored original columns does not change the cyclic arc of valid seam positions.

**Computing the two arcs per edge without explicitly projecting.** Temporarily root the proposed tree arbitrarily. For each adjacent pair of active columns $(i,j)$ in the original cyclic word, with distinct labels $x,y$, the transition crosses precisely the tree edges on the path from $x$ to $y$. Split the path at the least common ancestor. A signed count difference (add at $x$, subtract at the ancestor) accumulates the number of upward transitions across every edge in one postorder traversal. Across each cut the upward and downward counts agree, because the word is cyclic. Separately accumulate the XOR of all start positions and the XOR of all end positions for each direction: deposit each pair of identities at both endpoints of its upward or downward path segment, and postorder XOR to obtain the per-edge aggregates. Identity of a surviving single endpoint can then be recovered even if many endpoints were cancelled. Position IDs can in particular be treated as bit vectors of length $O(\log(N+1))$.

Now scan the maximal cyclic runs of a single label $u$ in the active word. In the word with $u$ deleted, a run is replaced by one adjacency from its preceding to its following port. Consider orientation $u\to v$. If those two ports are both in the side $S$, then the deletion removes one outgoing and one incoming transition of $S$, and one must XOR out respectively the preceding and the following inside positions. If just one is in $S$, the replacement preserves the one transition and **its inside endpoint**, so no correction to the maintained count per direction or its inside XOR is needed. If neither is inside no correction is needed either. Therefore each $u$-run contributes to at most one directed edge, determined by whether both ports lead from $u$ into the same first tree neighbor. With a binary-lifting ancestor table this test, and the original path updates, take $O(\log(N+1))$ work per run or transition. If all active columns have one label there are no tree edges to process. After corrections, a count of one per direction gives exactly the two inside endpoints by their XOR aggregates. The upward or downward data to use depends only on which side is inside.

**Testing all roots simultaneously.** For a fixed edge orientation $u\to v$, every root on the $u$ side requires the corresponding seam constraint. Euler preorder in the temporary rooting represents that root set as either a subtree interval or its complement (two intervals). While sweeping the seams in cyclic order, add one penalty to this root set when the constraint becomes false, subtract one when true. All/none constraints have no events. Each other constraint has just two boundary events, including the wrap handled by initialization. A range-add / range-minimum segment tree over candidate roots gives a root at zero total penalty whenever one exists and returns a witness root by a tree descent. A postorder pass from a found root at a found seam then constructs the interval certificate and counts by the preceding linear contraction. The earlier reference-seam segment sweep finds the simple crossing tree in near-linear time, rejecting a cycle if the goal is to find this kind of certificate. Total space in the binary-lifting implementation is $O(N+A\log(A+1))$ for $A$ axes; the segment updates and seam output are not quadratic.

**Checks.** Compared the **number of failed directed-edge hull constraints** (not only the final yes/no answer) for 571,595 root/seam pairs from 3,500 words against literal rotations, rerooting, and hull scans. Tests include 900 certified constructions given random starting seams and 2,600 arbitrary words with separately supplied trees, including constant columns. A 144,001-port two-arm stress instance recovered a valid seam and root after rotation, finding 72,007 seams with at least one valid root. The code only assumes a valid input tree and at least one occurrence of every axis in the active word, as in the stated test.

<details>
<summary>Executable JavaScript check (define print as needed)</summary>

~~~js
function seams(W,edges,full=false){
 const N=W.length,A=edges.length+1,adj=Array.from({length:A},()=>[]);
 for(const [a,b] of edges){adj[a].push(b);adj[b].push(a);}
 const p=Array(A).fill(-1),d=new Int32Array(A),lo=new Int32Array(A),sz=new Int32Array(A).fill(1),order=[],S=[0];
 while(S.length){const v=S.pop();lo[v]=order.length;order.push(v);
  for(const w of adj[v])if(w!==p[v]){p[w]=v;d[w]=d[v]+1;S.push(w);}}
 for(let i=A-1;i>0;i--)sz[p[order[i]]]+=sz[order[i]];
 const up=[p.map((x,i)=>x<0?i:x)];
 for(let b=1;(1<<b)<=A;b++)up.push(up[b-1].map(x=>up[b-1][x]));
 function jump(v,k){for(let b=0;k;k>>=1,b++)if(k&1)v=up[b][v];return v;}
 function lca(a,b){
  if(d[a]<d[b])[a,b]=[b,a];a=jump(a,d[a]-d[b]);if(a===b)return a;
  for(let i=up.length-1;i>=0;i--)if(up[i][a]!==up[i][b]){a=up[i][a];b=up[i][b];}
  return p[a];
 }
 function dir(u,a){
  if(lo[u]<=lo[a]&&lo[a]<lo[u]+sz[u])return 2*jump(a,d[a]-d[u]-1);
  return 2*u+1;
 }
 const act=[];W.forEach((v,i)=>{if(v>=0)act.push(i);});
 const T=[],base=Array.from({length:A},()=>[0,0,0,0,0]);
 function sign(v,b,i,j,h){const K=base[v];K[b]^=i;K[b+1]^=j;K[0]+=h;}
 for(let k=0;k<act.length;k++){
  const i=act[k],j=act[(k+1)%act.length],a=W[i],b=W[j];if(a===b)continue;
  const c=lca(a,b);T.push([i,j]);sign(a,1,i,j,1);sign(c,1,i,j,-1);sign(b,3,i,j,0);sign(c,3,i,j,0);
 }
 for(let i=A-1;i>0;i--){
  const v=order[i],x=base[v],y=base[p[v]];y[0]+=x[0];for(let j=1;j<=4;j++)y[j]^=x[j];
 }
 const fix=Array.from({length:2*A},()=>[0,0,0]);
 for(let k=0;k<T.length;k++){
  const [i,j]=T[k],[,o]=T[(k+1)%T.length],u=W[j],a=dir(u,W[i]),b=dir(u,W[o]);
  if(a===b){const f=fix[a];f[0]++;f[1]^=i;f[2]^=o;}
 }
 const ev=Array.from({length:N},()=>[]),L=new Int32Array(4*A),m=new Int32Array(4*A);
 function add(l,r,z,x=1,a=0,b=A){
  if(r<=a||b<=l)return;
  if(l<=a&&b<=r){L[x]+=z;m[x]+=z;return;}
  const c=(a+b)>>1;add(l,r,z,2*x,a,c);add(l,r,z,2*x+1,c,b);
  m[x]=L[x]+Math.min(m[2*x],m[2*x+1]);
 }
 function penalize(v,reverse,z){
  const a=lo[v],b=a+sz[v];if(reverse)add(a,b,z);else{add(0,a,z);add(b,A,z);}
 }
 function constraints(v,rev){
  const x=base[v],f=fix[2*v+rev],n=x[0]-f[0];if(n<0)throw Error('negative transitions');
  if(n===0)return;
  if(n>1){penalize(v,rev,1);return;}
  const a=x[rev?3:1]^f[1],b=x[rev?2:4]^f[2];
  if(a===b)return; // A single inside port: its outside gap is the whole circle.
  if(a<b)penalize(v,rev,1);
  if(a+1<N)ev[a+1].push([v,rev,-1]);
  if(b+1<N)ev[b+1].push([v,rev,1]);
 }
 for(let v=1;v<A;v++){constraints(v,0);constraints(v,1);}
 const out=[],good=[];let first=null;
 function point(i,x=1,a=0,b=A){
  if(b-a===1)return L[x];
  const c=(a+b)>>1;return L[x]+(i<c?point(i,2*x,a,c):point(i,2*x+1,c,b));
 }
 function arg(x=1,a=0,b=A){
  if(b-a===1)return order[a];const c=(a+b)>>1;
  return m[2*x]===m[x]-L[x]?arg(2*x,a,c):arg(2*x+1,c,b);
 }
 for(let i=0;i<N;i++){
  for(const [v,rev,z] of ev[i])penalize(v,rev,z);
  if(m[1]===0){good.push(i);if(!first)first=[i,arg()];}
  if(full)out.push(Array.from({length:A},(_,v)=>point(lo[v])));
 }
 return {first,out,good};
}
function brute(W,E,R,s){
 const W1=W.slice(s).concat(W.slice(0,s)),A=E.length+1,P=Array(A).fill(-2),S=[R],adj=P.map(()=>[]);
 for(const [a,b] of E){adj[a].push(b);adj[b].push(a);}
 P[R]=-1;for(let i=0;i<S.length;i++)for(const b of adj[S[i]])if(P[b]===-2){P[b]=S[i];S.push(b);}
 function below(a,v){for(;v>=0;v=P[v])if(v===a)return true;return false;}
 let bad=0;
 for(let a=0;a<A;a++)if(a!==R){
  const Q=W1.map((v,i)=>below(a,v)?i:-1).filter(x=>x>=0);
  if(W1.slice(Q[0],Q.at(-1)+1).some(v=>v>=0&&v!==P[a]&&!below(a,v)))bad++;
 }
 return bad;
}
let seed=2026121105;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let words=0,trials=0,positive=0;
function test(W,E){
 const z=seams(W,E,true);
 for(let i=0;i<W.length;i++)for(let r=0;r<=E.length;r++){
  if(z.out[i][r]!==brute(W,E,r,i))throw Error(JSON.stringify({W,E,i,r,z,want:brute(W,E,r,i)}));
  trials++;
 }
 if(z.first&&brute(W,E,z.first[1],z.first[0]))throw Error('witness');
 words++;positive+=+(z.first!==null);
}
for(let t=0;t<2600;t++){
 const A=1+rng(12),E=Array.from({length:A-1},(_,i)=>[i+1,rng(i+1)]);
 const W=Array.from({length:A},(_,i)=>i);for(let i=A-1;i>0;i--){const j=rng(i+1);[W[i],W[j]]=[W[j],W[i]];}
 for(let j=rng(27);j>0;j--)W.splice(rng(W.length+1),0,rng(A+1)-1);
 test(W,E);
}
function make(par){
 const C=par.map(()=>[]),S=[0],W=[];for(let a=1;a<par.length;a++)C[par[a]].push(a);
 while(S.length){
  const u=S.pop();if(u<0){W.push(~u);continue;}
  W.push(u);for(const v of [...C[u]].reverse())S.push(~u,v,~u,~v,~u,~v);
 }
 return W;
}
for(let t=0;t<900;t++){
 const A=1+rng(11),P=[-1,...Array.from({length:A-1},(_,i)=>rng(i+1))],W=make(P),s=rng(W.length);
 test(W.slice(s).concat(W.slice(0,s)),P.slice(1).map((a,i)=>[i+1,a]));
}
const h=12000,P=[-1,...Array.from({length:2*h},(_,i)=>i===h?0:i)],W=make(P),cut=rng(W.length);
const z=seams(W.slice(cut).concat(W.slice(0,cut)),P.slice(1).map((a,i)=>[i+1,a]));
if(!z.first||!z.good.includes((W.length-cut)%W.length))throw Error('long arms');
print({words,trials,positive,armPorts:W.length,armGoodSeams:z.good.length});
~~~

</details>


## When the interval certificate exists: a local criterion and the path case

For a **connected** simple crossing tree the seam constraints simplify further. Call an orientation $u\to v$ *locally impossible* if, after deleting the ports of $u$, the $v$ side of the tree edge has two or more cyclic inside runs in the inside/outside projection. Such a direction has no permitted seam at all. The following are equivalent for any chosen root $r$:

1. There is a seam at which this rooting is a valid interval certificate.
2. None of the edges directed away from $r$ is locally impossible.

Necessity follows from the preceding projection test. Here is why the nonempty seam constraints cannot conflict within a rooting that passes the local tests. If the root is a leaf, choose a seam immediately before a root port. The root's sole child constraint has no outside port after deleting the root. Any deeper direction still has the root port as an outside port, so the seam lies in the unique allowed outside gap. The single-vertex case is unconstrained.

If $r$ has at least two children, project out $r$ itself. Every top-level child subtree occupies one cyclic block in that projection, by its local test, and the blocks are disjoint. Choose **any** seam between adjacent top-level blocks. These seams pass all root-to-child constraints. For a deeper direction, all inside ports are within one of the top-level blocks $C$. Its complement on the circle, running from the last to the first port of $C$, contains the chosen seam. Moreover it contains a root port: select another top-level child $w$. The axis of $w$ crosses $r$, because this is an edge of the **actual** simple crossing tree. Hence a root port lies between two occurrences of $w$ within the block of $w$. This port survives the deeper projection, whose deleted axis is not $r$, and it is an outside port. The complement of $C$ lies in one gap between inside ports and contains that outside port, so the seam is in the unique allowed gap of the deeper direction as well. This proves sufficiency and does not apply to arbitrary supplied trees whose edges need not be crossings.

There is consequently no need for the all-seams range-min sweep when the goal is to find *one* certificate on a connected crossing tree. Use the previous path-count and run-correction procedure just to obtain the run counts (ignore the XOR fields). Every locally impossible direction $u\to v$ forces the root to lie on the $v$ side of its edge. Conversely a root in the intersection of these sides works. Test the intersection by Euler-interval difference additions and one prefix sum. For a surviving root, obtain a seam by scanning the top blocks as above. If no root survives, at most **two** impossible directions already witness failure: the permitted root-side sets are connected subtrees, and connected subtrees of a tree have the Helly property. For an elementary proof, root the tree arbitrarily, take the deepest of the vertices closest to that temporary root in the given subtrees, and note that every other subtree intersecting its subtree must contain that vertex. Thus pairwise intersection would imply a common root.

**Every connected simple crossing path passes.** For any directed edge $u\to v$ of a path, removing $u$ leaves the $v$ side and at most one other connected component. These two components have no pair of crossing axes. Their projected port sets cannot alternate: join consecutive same-axis ports by chords inside the disk, so the union for each component is connected (crossing pairs have intersecting chords) and the two unions are disjoint. Alternating boundary ports would give disjoint connecting paths in a disk with alternating endpoints, which is impossible. The projection therefore has at most one inside run. This applies to every direction, so **every root has some valid seam**. The resulting exact counting bound on simple crossing paths is $O(N\log(N+1))$ structural time and $O(N)$ matrix arithmetic, even with arbitrarily many ports per axis and crossings per pair. This subsumes the previous constructed two-arm separation as a counting case, without taking its interval arrangement on trust.

**Counterexamples among trees.** For the word $a\,b\,c\,d\,e\,a\,e\,d\,c\,b$, the actual graph is a star at $a$. Both directions $a\to c$ and $a\to d$ are locally impossible, each with four projected inside/outside transitions. They force the root into two disjoint singleton sides. More generally the two-port star with $h\ge4$ leaves in reverse order about its central ports has $h-2$ such directions to interior leaves; any two suffice. The more restricted degree-three tree from the word $a\,b\,a\,c\,d\,b\,e\,f\,d\,f\,e\,c$ has edges $ab,bc,bd,de,df$. The two impossible directions $b\to c$ and $d\to e$ again require disjoint singleton roots. These particular two-port obstructions are still solvable by the earlier crossing-event forest routine; they refute universality of this interval certificate, not tractability of crossing trees.

**Checks.** Enumerated consecutive-distinct, cyclically reduced words in first-occurrence label order through 13 ports, retaining connected simple crossing trees with at least two axes. Every one of their 58,667 rootings was tested against the prior all-seam algorithm: 28,781 roots failed the local test and precisely those roots failed at every seam; the constructive seam rule was checked at **all** top-block boundaries for the remaining roots. No failed word occurred before 10 ports, and no maximum-degree-three failed word before 12. The 1,221 words failing overall through size 13 had nonempty sets of locally impossible directions with contradictory root requirements. Suppressing neighboring equal labels on the circle does not change any projection's cyclic run count, so it cannot hide a smaller obstruction. These minimum-size statements are finite exhaustive checks; the specific failures and the crossing-path theorem have the proofs above.

<details>
<summary>Executable enumeration (reuse seams from the preceding section)</summary>

~~~js
function tree(W,A){
 let n=A-1;const E=[],P=Array.from({length:A},(_,i)=>i);
 const r=x=>P[x]===x?x:r(P[x]);
 for(let a=0;a<A;a++)for(let b=0;b<a;b++){
  const Q=W.filter(x=>x===a||x===b);
  if(Q.filter((x,i)=>x!==Q[(i+Q.length-1)%Q.length]).length<4)continue;
  const u=r(a),v=r(b);if(u===v)return null;
  P[u]=v;E.push([a,b]);
 }
 return E.length===n?E:null;
}
function status(W,E){
 const V=seams(W,E,true),A=E.length+1;
 const P=Array.from({length:A},()=>[]);
 for(let a=0;a<A;a++)for(let s=0;s<W.length;s++)P[a].push(V.out[s][a]);
 return P;
}
let found=null,total=0;
function enumWords(n,fn){
 const W=[0],C=[1];function go(m){
  if(W.length===n){if(C.length!==m||W.at(-1)===0||C.filter(x=>x>=2).length!==m)return;fn(W,m);return;}
  if(C.filter(x=>x===1).length>n-W.length)return;
  for(let a=0;a<=m;a++)if(a!==W.at(-1)){if(a===m)C.push(1);else C[a]++;
   W.push(a);go(Math.max(a+1,m));W.pop();if(a===m)C.pop();else C[a]--;
  }
 }go(1);
}

function firstRootTests(W,E){
 const V=seams(W,E,true),A=E.length+1,adj=Array.from({length:A},()=>[]);
 for(const[a,b]of E){adj[a].push(b);adj[b].push(a);}
 let hardRoots=0,checked=0;
 for(let r=0;r<A;r++){
  const p=Array(A).fill(-2),S=[r],top=Array(A).fill(-1);p[r]=-1;
  for(let i=0;i<S.length;i++)for(const b of adj[S[i]])if(p[b]===-2){
   p[b]=S[i];top[b]=i===0?b:top[S[i]];S.push(b);
  }
  const below=(a,v)=>{for(;v>=0;v=p[v])if(v===a)return true;return false;};
  let hard=false;
  for(let a=0;a<A;a++)if(a!==r){
   const Q=W.filter(x=>x!==p[a]).map(x=>below(a,x));
   if(Q.filter((x,i)=>x!==Q[(i+Q.length-1)%Q.length]).length>2){hard=true;break;}
  }
  hardRoots+=+hard;checked++;
  if(hard===V.out.some(x=>x[r]===0))throw Error(JSON.stringify({W,E,r,hard,V}));
  if(!hard){
   if(adj[r].length<=1){
    const c=W.indexOf(r);if(V.out[c][r])throw Error('at root port');
   }else{
    const C=W.flatMap((a,i)=>a===r?[]:[i]);let ok=0;
    for(let i=0;i<C.length;i++){
     const a=C[i],b=C[(i+1)%C.length];
     if(top[W[a]]===top[W[b]])continue;
     ok++;for(let j=(a+1)%W.length;;j=(j+1)%W.length){
      if(V.out[j][r])throw Error('at child boundary');
      if(j===b)break;
     }
    }
    if(!ok)throw Error('no boundary');
   }
  }
 }
 return [checked,hardRoots,V.first===null?1:0];
}
const totals=[0,0,0],sizes=[];
for(let n=4;n<=13;n++){
 const c=[0,0,0,0];enumWords(n,(W,A)=>{
 const E=tree(W,A);if(!E)return;
 const q=firstRootTests(W,E);c[0]++;for(let i=0;i<3;i++){c[i+1]+=q[i];totals[i]+=q[i];}
 });sizes.push([n,...c]);
}
print({sizes,totals});
~~~

</details>


## A deletion parameter for path components, with ordered transfers

Let $b$ be the minimum number of axes to delete from the simple crossing graph so that the remainder is a disjoint union of paths, allowing singleton vertices. Once given such a deletion set of size $b$, the weighted cyclic count uses $O(2^bN)$ matrix arithmetic after structural preprocessing. This uses the simple **path** algorithm, not the event-forest algorithm: a remaining path can have arbitrarily many parallel crossing events and large cycle rank at every seam.

**Recovering the prescribed ordered product from cyclic traces.** The local counting primitive actually needs the matrix sum $M$ with both boundary indices open, in the order specified by its containing interval. That prescribed seam may not admit an interval certificate, even for a simple path. For example, before the second $b$ in $a\,b\,a\,c\,b\,d\,c\,d$, there is no valid root at that seam. Insert the constant matrix unit $E_{ji}$ at this specified gap. The entry $M_{ij}$ is the trace with this marker, since $\operatorname{tr}(E_{ji}M)=M_{ij}$. Now choose **any** valid seam for the path certificate. Cyclically rotate the entire product, including the marker; trace is unchanged even though the ordered product is not. Repeat for the four pairs $(i,j)$. All four evaluations use the same structure, since gap matrices and the marker are not changing ports. For a path an endpoint axis is a leaf of the crossing tree, so the seam immediately before any of its ports works. Arbitrary constant and bit-dependent $2\times2$ matrices are allowed in this algebraic extension. The identities use only addition and multiplication of matrix entries (over a commutative coefficient semiring).

**Composition.** Condition on the deleted axes. The remaining crossing components are noncrossing blocks of ports. Their hulls in the original order are disjoint or nested, and a nested immediate child hull lies wholly in a gap between consecutive ports of its parent. Otherwise two components would have four alternating boundary ports; their disjoint connected chord unions would have to meet inside the disk. Since fixing an axis replaces every one of its columns by a known matrix, it does not change this residual decomposition between branches. Process hulls bottom-up, precompose constant-column and already-computed child matrices in each gap, and compute the path's full ordered matrix by the four-marker method. Insert the latter back into its parent's gap. Then perform the final ordered product and trace at the top. Each original column and each child matrix slot is handled only a bounded number of times per branch. Summing over the assignments to the deletion set counts each original assignment once. This works also for several nested components whose valid seams differ; no physical carry order is permuted, because only individual cyclic **trace evaluations** rotate.

**Finding a small deletion set.** For a simple forest the optimum is obtained by a linear tree DP. At vertex $v$, keep costs for $v$ deleted, $v$ retained with a deleted parent (or no parent), and $v$ retained with a retained parent. If $v$ is deleted, charge one and minimize each child independently with no retained parent. If $v$ is kept, take the base cost where every child is deleted; one may retain at most $2-p$ children, where $p$ is the parent's retention bit. Choose the most negative $2-p$ differences between the cost of retaining a child with retained parent and the cost of deleting that child. A constant-size selection and then traceback suffice. The optimum can be much smaller than the number of branching vertices: join a central vertex to $h$ neighbors, each with two additional leaf neighbors. Removing the center leaves paths, so the optimum is one for $h\ge3$, though there are $h+1$ branching vertices.

For general simple graphs, a budget-$b$ search branches on a vertex of degree at least three and any three of its neighbors: at least one of these four must be deleted, or its degree remains at least three. Once the degree is at most two, delete an arbitrary vertex from each remaining cycle, which is independently necessary and sufficient. This gives an elementary $O(4^b(A+|E|))$ search on the graph. The graph itself can be recovered with a budget-sensitive reference-seam sweep: if the path-deletion budget is at most $b$, the crossing-event count at that seam is at most $2(b+1)N$. Edges in the residual path forest charge their lesser port count to their child, as before. Each of the $b$ deleted axes charges each incident edge at most the other endpoint's port count, at most $N$ in total per deleted axis (assign each edge with two deleted endpoints only once). Multiply this bound by two for the number of reports. Thus reject the budget immediately if the sweep exceeds that many reports. For a simple forest the same bound holds with no deleted vertices for the purpose of **graph enumeration** (not for counting). In that case the optimal deletion set and the marker/hull setup give near-linear structural work, and the counting work is linear per branch.

The two parameters are different: the earlier two-arm crossing path has $b=0$ and requires linearly many deletions to achieve an event forest, even after seam optimization. This extension also gives a way to count even when the prescribed seam of an inner component fails the simple path certificate test.

**Checks.** All four entries compared with explicit full ordered products on 1,200 mixed words with random integer matrix entries (74,032 full assignments). The checks include nested components, arbitrary simple crossing graphs reduced by an optimum deletion set, and verification of the bounded search at the true budget and the budget one smaller. The linear DP was also compared with exhaustive deletion on 1,000 additional synthetic forests. A 24,002-port path with $b=0$ used 960,033 matrix products and returned the expected diagonal transfer. The reference graph sweep is checked in the earlier sections; the small weighted test driver computes the graph by pair projections.

<details>
<summary>Executable JavaScript check (define print as needed)</summary>

~~~js
const I=[1n,0n,0n,1n],Z=[0n,0n,0n,0n];
const mm=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
const plus=(a,b)=>a.map((x,i)=>x+b[i]);
function forestDelete(E){
 const C=E.map(()=>[]),P=E.map(()=>-2),order=[],roots=[];
 for(let a=0;a<E.length;a++)if(P[a]===-2){
  roots.push(a);P[a]=-1;const l=order.length;order.push(a);
  for(let i=l;i<order.length;i++)for(const b of E[order[i]])if(b!==P[order[i]]){
   if(P[b]!==-2)return null;P[b]=order[i];C[order[i]].push(b);order.push(b);
  }
 }
 const F=[],keep=[];
 for(let i=order.length-1;i>=0;i--){
  const v=order[i],best=[],A=C[v];let gone=1,delAll=0;
  for(const w of A){
   const f=F[w];gone+=Math.min(f[0],f[1]);delAll+=f[0];
   const diff=f[2]-f[0];if(diff<0){best.push([diff,w]);best.sort((a,b)=>a[0]-b[0]);if(best.length>2)best.pop();}
  }
  F[v]=[gone,delAll+(best[0]?.[0]??0)+(best[1]?.[0]??0),delAll+(best[0]?.[0]??0)];keep[v]=best;
 }
 const S=roots.map(r=>[r,F[r][0]<=F[r][1]?0:1]),D=new Set();
 while(S.length){
  const [v,s]=S.pop();if(!s)D.add(v);
  for(const w of C[v]){
   if(!s)S.push([w,F[w][0]<=F[w][1]?0:1]);
   else S.push([w,keep[v].slice(0,3-s).some(x=>x[1]===w)?2:0]);
  }
 }
 return D;
}
function graph(W,A){
 const P=Array.from({length:A},()=>[]),E=P.map(()=>[]);
 W.forEach((v,i)=>{if(v>=0)P[v].push(i);});
 for(let a=0;a<A;a++)for(let b=0;b<a;b++){
  const S=W.filter(x=>x===a||x===b);
  if(S.filter((x,i)=>x!==S[(i+S.length-1)%S.length]).length<4)continue;E[a].push(b);E[b].push(a);
 }
 return E;
}
function feasible(E,D){
 const P=new Set();
 for(let i=0;i<E.length;i++)if(!D.has(i)&&!P.has(i)){
  const S=[[i,-1]];
  while(S.length){
   const [a,p]=S.pop();if(P.has(a))return false;P.add(a);
   const K=E[a].filter(x=>!D.has(x));if(K.length>2)return false;
   for(const b of K)if(b!==p)S.push([b,a]);
  }
 }
 return true;
}
function opt(E){
 let best=E.length,B=new Set(E.map((_,i)=>i));
 for(let m=0;m<2**E.length;m++){
  const D=new Set(E.flatMap((_,i)=>m>>i&1?[i]:[]));
  if(D.size<best&&feasible(E,D)){best=D.size;B=D;}
 }
 return B;
}
function bounded(E,b,dead=new Set()){
 if(b<0)return null;
 for(let a=0;a<E.length;a++)if(!dead.has(a)){
  const C=E[a].filter(x=>!dead.has(x));
  if(C.length>=3){
   for(const v of [a,...C.slice(0,3)]){
    dead.add(v);const z=bounded(E,b-1,dead);dead.delete(v);
    if(z)return z;
   }
   return null;
  }
 }
 const seen=new Set(),D=new Set(dead);
 for(let a=0;a<E.length;a++)if(!dead.has(a)&&!seen.has(a)){
  const Q=[a];let cycle=true;seen.add(a);
  for(let i=0;i<Q.length;i++){
   const C=E[Q[i]].filter(x=>!dead.has(x));if(C.length!==2)cycle=false;
   for(const v of C)if(!seen.has(v)){seen.add(v);Q.push(v);}
  }
  if(cycle){if(!b--)return null;D.add(a);}
 }
 return D;
}
function plan(W,E,D){
 if(!feasible(E,D))throw Error('not a path deletion set');
 const A=E.length,n=W.length,V=Array(A).fill(null),labels=Array(A).fill(-1),deg=E.map(N=>N.filter(a=>!D.has(a)).length),all=[];
 for(let a=0;a<A;a++)if(!D.has(a)&&!V[a]&&deg[a]<=1){
  const C={areas:[],ports:[],children:[]};
  for(let p=-1,v=a;v!==undefined;){
   labels[v]=C.areas.length;C.areas.push(v);V[v]=C;
   const w=E[v].find(w=>w!==p&&!D.has(w));p=v;v=w;
  }
  all.push(C);
 }
 const top={lo:0,hi:n-1,children:[]},first=[],stack=[top];
 W.forEach((a,i)=>{if(a>=0&&V[a]){
  const C=V[a];if(!C.ports.length){first.push(C);C.lo=i;}
  C.ports.push(i);C.hi=i;
 }});
 for(const C of first){
  while(stack.length>1&&C.lo>stack.at(-1).hi)stack.pop();
  if(C.hi>stack.at(-1).hi)throw Error('crossing hulls');
  stack.at(-1).children.push(C);stack.push(C);
 }
 for(const C of first){
  const Q=[-1],port=[],gaps=[];let k=0;
  for(const i of C.ports){
   Q.push(labels[W[i]]);port.push(i);
   if(++k<C.ports.length){Q.push(-1);gaps.push([i+1,C.ports[k]-1]);}
  }
  const s=Q.indexOf(0),T=Q.slice(s).concat(Q.slice(0,s)),r=C.areas.length;
  const lo=Array(r),hi=Array(r);
  T.forEach((a,i)=>{if(a>=0){if(lo[a]===undefined)lo[a]=i;hi[a]=i;}});
  for(let a=r-1;a>0;a--){lo[a-1]=Math.min(lo[a-1],lo[a]);hi[a-1]=Math.max(hi[a-1],hi[a]);}
  const exposed=Array.from({length:r},()=>[]),outer=[];
  for(let i=0;i<T.length;){
   if(i===lo[0]){outer.push(-1);i=hi[0]+1;}else outer.push((s+i++)%T.length);
  }
  for(let a=0;a<r;a++)for(let i=lo[a];i<=hi[a];){
   if(a+1<r&&i===lo[a+1]){exposed[a].push(-1);i=hi[a+1]+1;}
   else{
    if(T[i]>=0&&T[i]!==a&&T[i]!==a-1)throw Error('path certificate');
    exposed[a].push((s+i++)%T.length);
   }
  }
  C.Q=Q;C.exposed=exposed;C.outer=outer;C.gaps=gaps;
 }
 return {first,top,V,D};
}
function weighted(W,E,M,D){
 const {first,top,V}=plan(W,E,D),A=E.length,B=[...D],where=new Map(B.map((a,i)=>[a,i]));
 let ops=0;
 function mul(a,b){ops++;return mm(a,b);}
 let answer=Z;
 for(let f=0;f<2**B.length;f++){
  const subs=new Map();
  function gap(l,r,L,j){
   let F=I;
   for(let i=l;i<=r;){
    const c=L[j[0]];
    if(c&&i===c.lo){
     if(c.hi>r)throw Error('child straddles port');
     F=mul(F,subs.get(c));i=c.hi+1;j[0]++;
    }else{
     if(W[i]>=0&&V[W[i]])throw Error('unremoved active port');
     F=mul(F,W[i]<0?M[i]:M[i][f>>where.get(W[i])&1]);i++;
    }
   }
   return F;
  }
  for(let j=first.length-1;j>=0;j--){
   const C=first[j],N=C.areas.length,T=Array(C.Q.length),g=[0],out=[];
   for(let k=1;k<T.length;k++)T[k]=k&1?M[C.ports[(k-1)/2]]:gap(...C.gaps[k/2-1],C.children,g);
   if(g[0]!==C.children.length)throw Error('not all children');
   for(let entry=0;entry<4;entry++){
    T[0]=[0n,0n,0n,0n];T[0][(entry%2)*2+(entry>>1)]=1n;
    let child=null;
    for(let a=N-1;a>=0;a--){
     const paths=[];
     for(let r=0;r<(a?2:1);r++){
      let total=Z;
      for(let q=0;q<2;q++){
       let F=I;
       for(const k of C.exposed[a]){
        const v=C.Q[k];
        F=mul(F,k<0?child[q]:v<0?T[k]:T[k][v===a?q:r]);
       }
       total=plus(total,F);
      }
      paths.push(total);
     }
     child=paths;
    }
    let X=I;
    for(const k of C.outer)X=mul(X,k<0?child[0]:T[k]);
    out.push(X[0]+X[3]);
   }
   subs.set(C,out);
  }
  answer=plus(answer,gap(0,W.length-1,top.children,[0]));
 }
 return {answer,ops};
}
function exhaustive(W,M,A){
 let T=Z;
 for(let f=0;f<2**A;f++){
  let h=I;for(let i=0;i<W.length;i++)h=mm(h,W[i]<0?M[i]:M[i][f>>W[i]&1]);T=plus(T,h);
 }
 return T;
}
let seed=2026121107;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let weightedCases=0,bChoices=0,forestCases=0,sum=0;
for(let t=0;t<1200;t++){
 const A=1+rng(8),W=Array.from({length:A},(_,i)=>i);
 for(let j=rng(25);j>0;j--)W.splice(rng(W.length+1),0,rng(A+1)-1);
 const E=graph(W,A),O=opt(E),F=forestDelete(E),D=F??O;
 if(F&&(!feasible(E,F)||F.size!==O.size))throw Error('forest optimum');
 const mat=()=>Array.from({length:4},()=>BigInt(rng(4))),M=W.map(x=>x<0?mat():[mat(),mat()]);
 const z=weighted(W,E,M,D);if(String(z.answer)!==String(exhaustive(W,M,A)))throw Error(JSON.stringify({W,E,A}));
 const B=bounded(E,O.size);if(!B||B.size!==O.size||!feasible(E,B)||bounded(E,O.size-1))throw Error('bounded optimum');
 weightedCases++;bChoices+=2**D.size;sum+=2**A;
}
for(let t=0;t<1000;t++){
 const A=rng(12)+1,E=Array.from({length:A},()=>[]);
 for(let a=1;a<A;a++)if(rng(5)){const p=rng(a);E[a].push(p);E[p].push(a);}
 const D=forestDelete(E);if(!D||!feasible(E,D)||D.size!==opt(E).size)throw Error('synthetic forest optimum');
 forestCases++;
}
const h=12000,A=h+1,E=Array.from({length:A},()=>[]),W=[0];
for(let i=1;i<A;i++){E[i].push(i-1);E[i-1].push(i);W.push(i,i-1);}W.push(A-1);
const z=weighted(W,E,W.map(()=>[[1n,0n,0n,0n],[0n,0n,0n,1n]]),new Set());
if(String(z.answer)!=='1,0,0,1')throw Error('long path');
print({weightedCases,bChoices,forestCases,sum,stressPorts:W.length,ops:z.ops});
~~~

</details>


## Realizing the crossing-path separation with numerical carry runs

The previous two-arm construction was a degree word. Its port geometry can also be realized by one actual cycle of binary weights, with prescribed carries at run boundaries, in a way that avoids the degeneracy of infeasible patterns. The construction below allows **every** binary assignment of the original switch choices. It is not a reduction from an arbitrary binary degree function, nor a hardness claim.

Start with any cyclic port word of length $L$ in which each of its $A$ labels has multiplicity $m_a\ge2$. For label $a$ allocate a numerical zero run of length $m_a$ with boundary carries $0\to1$, followed by a singleton one run with carry $1\to0$. Use the positions of that zero run as the ports of $a$, aligned in their occurrence order in the given word. Restrict its switch to the earliest and latest slots. The original matrix lists are therefore the following actual degree profiles:
$$
\text{early: }(2,1,\ldots,1),\qquad \text{late: }(0,\ldots,0,2).
$$
A singleton closing one has degree zero. Any fixed degree-one columns needed below can come from **one leading numerical one run** with carry $0\to0$. Thus the target can be written as $1^F$ followed by the blocks $0^m1$ for every original or auxiliary axis. All carries return to zero at the end. Nothing in that prescription requires the selection-cycle order to agree with numerical bit order.

**An exact all-ones transfer from two physical switches.** Write $P_0,P_1$ for the pins at the two selection bits and $X$ for the swap, so the matrices for degrees 0, 1, 2 are $P_0,X,P_1$. Allocate two auxiliary length-two zero runs $a,b$ of the above type. Their four ports and two fixed degree-one columns appear in the selection order
$$
a_0,\ 1,\ a_1,\ b_1,\ 1,\ b_0 ,
$$
where each subscript is the **numerical** slot in that auxiliary run. Summing early and late for the first three columns gives
$$
P_1XX+P_0XP_1=\begin{pmatrix}0&1\\0&1\end{pmatrix}.
$$
For the last three it gives
$$
XXP_1+P_1XP_0=\begin{pmatrix}0&0\\1&1\end{pmatrix}.
$$
Multiplying gives $J$, the all-ones matrix with each entry **exactly one**. Thus every pair of boundary selection bits has exactly one local realization. The singleton closing columns of the auxiliary runs are actual, separate vertices: include them with the original closing columns in one consecutive zero-degree block elsewhere on the selection cycle. Put that block between two copies of the six-column transfer. Since $JP_0^kJ=J$ for every positive $k$, the pooled closing columns do not change the transfer. No two auxiliary axes cross each other or any original axis: each one's pair of ports stays within its own consecutive three-column strip after ignoring constants.

Insert one all-ones transfer between each consecutive pair of original ports; in one gap use the doubled transfer with pooled closers as above. With $L+1$ copies this has $L+6(L+1)+A+2(L+1)=9L+A+8$ total binary columns. Order the selection cycle by the resulting list of actual positions, and emit the weights $2^i+2^j$ for its successive pairs, including the wraparound pair. For any assignment of original switches the cyclic count is
$$
\operatorname{tr}(M_1J M_2J\cdots M_LJ)
  = \prod_{i=1}^{L} \left(\sum_{p,q}(M_i)_{pq}\right).
$$
Indeed $J$ is the outer product of two all-ones vectors. Each original degree-one port supplies a factor two, while each degree-zero or degree-two port supplies a factor one. For each original switch assignment the profiled exact count is therefore $2^{\sum_{\text{early }a}(m_a-1)}$, strictly positive. Its sum over the original assignments is $\prod_a(1+2^{m_a-1})$. Counts here restrict to the **prescribed product** and carry boundaries, not all numerical subsets with the given target.

In particular, apply this to the two-arm port word. The original axes still form one path with the same two-label projections, so every opening seam needs at least $h$ conditioned axes to reach an event forest and has live-axis width at least $h$ within that component. Auxiliary axes add only isolated crossing vertices and cannot reduce those lower bounds. The physical construction has nonzero restricted solutions for each of the $2^{2h+1}$ original assignments. It is deliberately *easy* after the local transfers are recognized; the purpose is to realize the geometric separation without using fictitious degree profiles or empty solution spaces, not to make every hard case trivial.

**Checks.** Compared the marginal counts by original choice against explicit enumeration of 241,024 joint original/auxiliary switch vectors on 42 words. Independently assembled the actual integer weights and used meet-in-the-middle subset-sum search on 27 and 36 binary columns; after imposing the prescribed choices and carry profile, the respective histograms were $(2,1)$ and $(4,1)$, as predicted. There were respectively 4 and 8 unfiltered numerical subsets, demonstrating the importance of specifying the restriction. Verified that the auxiliary ports add no crossings in the two-arm examples for arm lengths 1 through 18. The 24,001-original-port stress construction yielded 220,018 total columns; this stress does not enumerate its solutions.

<details>
<summary>Executable JavaScript check (define print as needed)</summary>

~~~js
function complete(W){
 const A=[...new Set(W)],P=new Map(A.map((a,i)=>[a,i])),L=W.length,H=L+1;
 const lengths=Array(A.length+2*H).fill(2);
 for(let a=0;a<A.length;a++)lengths[a]=0;
 for(const a of W)lengths[P.get(a)]++;
 if(lengths.some(m=>m<2))throw Error('need two ports per axis');
 const one=2*H,T=Array(one).fill(1),pos=[],mark=[],runs=[];
 for(const m of lengths){
  const a=T.length;for(let i=0;i<m;i++)T.push(0);
  runs.push([a,T.length-1]);pos.push(a);mark.push(T.length);T.push(1);
 }
 const O=[],deg=[],at=Array(A.length).fill(0);
 function port(a,t){
  O.push(pos[a]+t);deg.push([a,t===0?2:1,t===lengths[a]-1?2:0]);
 }
 function bridge(j){
  const a=A.length+2*j,b=a+1;
  port(a,0);O.push(2*j);deg.push(1);port(a,1);
  port(b,1);O.push(2*j+1);deg.push(1);port(b,0);
 }
 W.forEach((v,i)=>{const a=P.get(v);port(a,at[a]++);bridge(i);});
 for(const v of mark){O.push(v);deg.push(0);}
 bridge(L);
 if(new Set(O).size!==T.length||O.length!==T.length)throw Error('columns');
 return {T,O,runs,one,deg,A:A.length,lengths};
}
function allowed(D,c){
 const {T,runs,one}=c,up=new Array(T.length+1).fill(-1);up[0]=0;
 for(let i=1;i<=one;i++)up[i]=0;
 for(const [a,b] of runs){up[a]=0;up[b+1]=1;up[b+2]=0;}
 let carry=0;
 for(let i=0;i<T.length;i++){
  if(carry!==up[i]&&up[i]!==-1)return false;
  const next=(D[i]+carry-T[i])/2;if(next!==0&&next!==1)return false;
  carry=next;
 }
 if(carry!==0)return false;
 for(const [a,b]of runs)if(D[a]===2){if(D.slice(a+1,b+1).some(d=>d!==1))return false;}
 else if(D[b]!==2||D.slice(a,b).some(x=>x!==0))return false;
 return true;
}
const I=[1n,0n,0n,1n],K=[[1n,0n,0n,0n],[0n,1n,1n,0n],[0n,0n,0n,1n]];
const mul=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
function mitm(c){
 const {T,O,runs}=c,N=T.length,h=N>>1,tab=new Map(),res=Array(2**runs.length).fill(0n);
 const pow=i=>1n<<BigInt(i);
 const weight=O.map((i,p)=>pow(i)+pow(O[(p+1)%N]));
 const target=T.reduce((s,t,i)=>t?s+pow(i):s,0n);
 function sums(a,b,cb){
  for(let m=0;m<2**(b-a);m++){
   let x=0n;for(let i=a;i<b;i++)if(m>>(i-a)&1)x+=weight[i];cb(x,m);
  }
 }
 sums(0,h,(x,m)=>{if(!tab.has(x))tab.set(x,[]);tab.get(x).push(m);});
 let num=0n;
 sums(h,N,(x,m)=>{for(const t of tab.get(target-x)??[]){
  num++;const D=Array(N).fill(0);for(let i=0;i<N;i++)if((i<h?t>>i:m>>(i-h))&1){
   D[O[i]]++;D[O[(i+1)%N]]++;
  }
  if(!allowed(D,c))continue;
  const b=runs.reduce((x,[a],i)=>x+((D[a]===2?0:1)<<i),0);res[b]++;
 }});
 return {num,res};
}
function graph(W){
 const A=[...new Set(W)],E=[];
 for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){
  const a=A[j],b=A[i],Q=W.filter(x=>x===a||x===b);
  const k=Q.filter((x,p)=>x!==Q[(p+Q.length-1)%Q.length]).length;
  if(k>=4)E.push([a,b,k/2]);
 }return E;
}
function family(h){
 let next=1,W=[0];
 for(let side=0;side<2;side++){
  for(let i=0;i<h;i++){
   const a=i?next-1:0,b=next++;W.push(b,a,b,a,b);
  }
  for(let i=next-2;i>next-1-h;i--)W.push(i);W.push(0);
 }
 return W;
}

function marginal(H,A){
 const M=Array(2**A).fill(0n);for(let i=0;i<H.length;i++)M[i%M.length]+=H[i];return M;
}
function raw(c){
 const g=c.runs.length,H=Array(2**g).fill(0n);
 for(let m=0;m<2**g;m++){
  let M=I;for(const x of c.deg)M=mul(M,K[Array.isArray(x)?x[1+(m>>x[0]&1)]:x]);
  H[m]=M[0]+M[3];
 }
 return marginal(H,c.A);
}
function exp(c){
 return Array.from({length:2**c.A},(_,m)=>{
  let w=0;for(let a=0;a<c.A;a++)if(!(m>>a&1))w+=c.lengths[a]-1;
  return 1n<<BigInt(w);
 });
}
let seed=2026121108;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let weighted=0,candidates=0;
for(let t=0;t<42;t++){
 const A=1+rng(2),W=Array.from({length:2*A},(_,i)=>i%A);
 for(let k=rng(6-W.length);k;k--)W.push(rng(A));
 for(let j=W.length-1;j>0;j--){const i=rng(j+1);[W[j],W[i]]=[W[i],W[j]];}
 const c=complete(W);if(String(raw(c))!==String(exp(c)))throw Error('weighted mismatch');
 candidates+=2**c.runs.length;weighted++;
}
const numeric=[];
for(const m of [2,3]){
 const c=complete(Array(m).fill(0)),q=mitm(c),M=marginal(q.res,c.A);
 if(String(M)!==String(exp(c)))throw Error('numerical mismatch');
 numeric.push({m,columns:c.T.length,total:String(q.num),retained:M.map(String)});
}
for(let h=1;h<=18;h++){
 const W=family(h),c=complete(W),E=graph(W);
 if(E.length!==2*h||E.some(e=>e[2]!==3))throw Error('path');
 const pairs=graph(c.deg.filter(Array.isArray).map(x=>x[0]));
 if(String(pairs)!==String(E))throw Error('new crossing');
}
const W=family(2000),c=complete(W);
if(c.T.length!==9*W.length+(2*2000+1)+8)throw Error('columns formula');
print({weighted,candidates,numeric,armPorts:W.length,binaryColumns:c.T.length});
~~~

</details>


## Linear arithmetic for every simple crossing forest via two outer layers

**Theorem.** For the binary degree-word counting problem, if the simple crossing graph is a forest, exact counting takes $O(N)$ arithmetic operations and $O(N\log(N+1))$ structural time. This places **no** bound on the number of ports per axis or on repeated crossings between a pair. It requires no interval certificate, special seam, or branching on axes.

Draw the open consecutive-port chords as above. Treat the degree columns as vertices of the selection-cycle polygon on the outside, and make each interior crossing a vertex with two independent equality constraints linking opposite half-edges. Equivalently, each degree column is a local tensor with its two selection bits and up to two equality-wire bits. All boundary vertices lie on the outside. The claim is that after deleting all boundary vertices, **every remaining crossing is on the outside of the remaining arrangement**. Thus the original tensor graph is 2-outerplanar.

**The empty-sector argument.** Consider any crossing $x$ of a chord of axis $a$ and a chord of axis $b$. Each chord has a cap between it and the forward boundary arc between its consecutive ports. This cap contains no other port of its own axis in its open arc; all other chords of that axis stay out of the cap's interior. The two caps meet in a sector at $x$ bounded by two rays along the chords out to their boundary endpoints, and by the boundary arc between those endpoints. Call its closure $K$. There is **no second $a$–$b$ crossing anywhere in $K$**, including along those two rays: in $K$ the only chord of each of these axes away from boundary ports is the original one.

Because $ab$ is an edge of a forest, it is a bridge of its connected component. Partition the axes into the two sides of this bridge, putting other components on either side. Away from the boundary ports, chord segments of the two sides can meet only at an $a$–$b$ crossing. Consequently in $K$ they cannot touch except at $x$. Along the ray on the chord of $a$ there are only segments and crossing vertices on the $a$ side, away from $x$; along the ray on the chord of $b$ there are only those on the $b$ side.

If $x$ were not incident to the unbounded face of the graph after removal of all boundary vertices, there would be a simple cycle of that graph enclosing $x$ and avoiding it. This is the ordinary plane-graph separation fact, obtained by decomposing an enclosing facial boundary walk into simple cycles if needed. Let $C$ be such a cycle. Its portions in $K$ stay away from the boundary arc of the original disk. Its intersections with the two rays are on opposite sides of the axis bridge. Perturb both rays slightly **inwards** within $K$ to be transverse to $C$. All intersection points still have the respective side labels: the compact portion of $C$ on the wrong side of the bridge is disjoint from the original ray in $K$, and therefore is a positive distance from it. Both perturbed rays start inside $C$ and end outside $C$, so each meets it an odd number of times. The pieces of $C$ in the narrowed sector pair up these intersections. If none joined one ray to the other, each intersection count would be even. A piece joining the two rays would connect opposite bridge sides within $K$, without passing through $x$, which was just ruled out. This contradiction proves the claim. It also covers disconnected portions of the planarization, rather than only testing the outer face of each separately. For any one crossing the same argument only needs that its simple axis edge be a bridge; the forest assumption lets it apply at every crossing.

**Counting algorithm.** In a simple forest the number of crossing events is $O(N)$: the chord sweep reports at most twice the sum of lesser port multiplicities per distinct edge, and that sum is at most $N$ by charging each edge to a child in a rooted forest. Discover this graph and reject a simple cycle as in the earlier sweep. For the arrangement, at most two chords sharing a boundary end can have the same inside endpoint in a given chord's cap. Chords crossing a fixed chord have mutually disjoint interiors: a crossing between distinct neighboring axes would give a triangle, and same-axis chords never cross. Their intersection order along the fixed chord is therefore their endpoint order on its cap arc, with ties sorted by **reverse** endpoint order on the complementary boundary arc. This follows by cutting the disk along the fixed chord and drawing the nonintersecting arcs in the cap; the tie rule resolves the order of the arcs sharing one endpoint by following them to the opposite arc. Thus sorting $O(N)$ crossing records gives the subdivisions and their planar rotation system in near-linear structural time. A triple crossing does not occur under the forest hypothesis.

The 2-outerplanar tensor graph has treewidth at most five by the standard $3k-1$ bound; see [Katsikarelis, *Computing bounded-width tree and branch decompositions of k-outerplanar graphs*](https://arxiv.org/abs/1301.5896) for the corresponding linear-size decomposition algorithm. Use the underlying simple graph for treewidth if a boundary edge and a wire share both endpoints. For counting, a state at a vertex is the tuple of its incident edge bits (at most four), with the specified local factor as its weight. An edge factor requires the two vertex states to agree on that edge's bit. With a fixed-width decomposition the standard bag product and summation therefore has linear arithmetic cost with a constant state bound. The two ends of a crossing wire are never identified with the other wire. For a changing one-port axis, sum its bit directly at its degree tensor. Every feasible edge selection has one possible setting for each changing-axis bit, since its two degree words differ somewhere. Thus the tensor sum is the exact count, not a count of sweep orders or of extra geometric routings. The construction also works for arbitrary local $2\times2$ transfer matrices with bit-indexed entries, in which case it calculates the weighted sum; in particular inserting one matrix unit at a boundary cut gives a prescribed ordered transfer as before.

**Checks.** Generated 130,056 forest arrangements by adding leaves and inserting more ports without changing the simple tree, sampling seams along the way. A floating-point planar face check never found an interior crossing after removing all boundary columns; 27,224 of these arrangements had a bounded face after this deletion, so the check was not just testing forests of individual crossing events. The geometric crossing order agreed with the two-arc sorting rule, including ties. On 500 small words, an independent prototype of local tensor elimination agreed with exhaustive edge-subset counting over 1,731,712 candidates, including 86 positive cases. The prototype uses greedy variable elimination, not the linear decomposition-construction algorithm in the proof. The two-layer assertion rests on the empty-sector proof, not on numerical face orientation.

<details>
<summary>Executable geometry and tensor tests (define print as needed)</summary>

~~~js
function geom(W){
 const n=W.length,T=Array.from({length:n},(_,i)=>{const a=i/(n-1)+1e-5*Math.sin(i*i+i);return [a,a*a];}),P=new Map(),C=[];
 W.forEach((v,i)=>{if(P.has(v))C.push([P.get(v),i,v,[]]);P.set(v,i);});
 const cross=(a,b)=>a[0]*b[1]-a[1]*b[0],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]];
 const M=[],E=[],types=[];
 for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){
  const [a,b,x,U]=C[i],[c,d,y,V]=C[j];
  if(!((a<c&&c<b&&b<d)||(c<a&&a<d&&d<b)))continue;
  const u=sub(T[b],T[a]),v=sub(T[d],T[c]),w=sub(T[c],T[a]),k=cross(u,v),p=cross(w,v)/k,q=cross(w,u)/k;
  const g=M.length;M.push([T[a][0]+p*u[0],T[a][1]+p*u[1]]);E.push([]);types.push([x,y]);
  U.push([p,g,a<c&&c<b?c:d,a<c&&c<b?d:c]);V.push([q,g,c<a&&a<d?a:b,c<a&&a<d?b:a]);
 }
 for(const [a,b,x,U] of C){
  U.sort((p,q)=>p[0]-q[0]);const A=U.slice().sort((p,q)=>p[2]-q[2]||((q[3]-b+n)%n)-((p[3]-b+n)%n));if(A.some((x,i)=>x!==U[i]))throw Error('crossing order '+JSON.stringify({W,a,b,U,A}));for(let i=1;i<U.length;i++){const u=U[i-1][1],v=U[i][1];E[u].push(v);E[v].push(u);}
 }
 for(let x=0;x<M.length;x++){
  const angle=v=>Math.atan2(M[v][1]-M[x][1],M[v][0]-M[x][0]);
  E[x].sort((a,b)=>angle(a)-angle(b));
 }
 const L=new Set(),faces=[];
 for(let t=0;t<M.length;t++)for(const p of E[t]){
  let x=t,y=p,z=0,F=[];if(L.has(x*M.length+y))continue;
  while(!L.has(x*M.length+y)){
   L.add(x*M.length+y);z+=cross(M[x],M[y]);F.push(x);
   const v=E[y],o=v.indexOf(x);[x,y]=[y,v[(o+v.length-1)%v.length]];
  }
  faces.push({z,F});
 }
 const outer=new Set(faces.filter(x=>x.z<1e-14).flatMap(x=>x.F));
 function contains(F,i){
  if(F.includes(i))return false;
  const [x,y]=M[i];let odd=false;
  for(let j=0,k=F.length-1;j<F.length;k=j++){
   const [a,b]=M[F[j]],[c,d]=M[F[k]];
   if((b>y)!==(d>y)&&x<(c-a)*(y-b)/(d-b)+a)odd=!odd;
  }
  return odd;
 }
 const inn=M.flatMap((m,i)=>(E[i].length&&!outer.has(i))||faces.some(f=>f.z>1e-14&&contains(f.F,i))?[i]:[]);
 return {inn,M,E,faces,C,types};
}
function edges(W,A){
 const E=[];for(let a=0;a<A;a++)for(let b=0;b<a;b++){
  const T=W.filter(x=>x===a||x===b);
  if(T.filter((x,i)=>x!==T[(i+T.length-1)%T.length]).length>=4)E.push([a,b]);
 }return E;
}

function contract(W,G){
 const {C,M,types}=G,n=W.length,N=n+M.length,E=Array.from({length:N},()=>[]);
 let vars=0;
 function add(u,v,a){
  E[u].push([vars,a]);E[v].push([vars++,a]);
 }
 for(let i=0;i<n;i++)add(i,(i+1)%n,-1);
 for(const [a,b,x,U] of C){
  let p=a;
  for(const [,j] of U){add(p,n+j,x);p=n+j;}
  add(p,b,x);
 }
 const F=E.map((S,u)=>{
  const X=[];
  for(let m=0;m<2**S.length;m++){
   const look=new Map();let d=0,ok=true;
   for(let i=0;i<S.length;i++){
    const a=S[i][1],q=m>>i&1;
    if(a<0)d+=q;else if(look.has(a)&&look.get(a)!==q){ok=false;break;}else look.set(a,q);
   }
   if(!ok){X.push(0n);continue;}
   if(u>=n){X.push(1n);continue;}
   const q=W[u];
   if(!Array.isArray(q))X.push(BigInt(d===q));
   else if(look.has(q[0]))X.push(BigInt(d===q[1+look.get(q[0])]));
   else X.push(BigInt(d===q[1])+BigInt(d===q[2]));
  }
  return [S.map(([e])=>e),X];
 });
 const U=new Set(Array.from({length:vars},(_,i)=>i));
 let width=0;
 while(U.size){
  let best=null,near=[],selected=[];
  for(const a of U){
   const H=F.filter(f=>f[0].includes(a)),B=[...new Set(H.flatMap(f=>f[0]))].filter(e=>e!==a);
   if(best===null||B.length<near.length){best=a;near=B;selected=H;}
  }
  width=Math.max(width,near.length);if(width>16)throw Error('prototype too wide');
  const ib=new Map(near.map((a,i)=>[a,i]));
  const how=selected.map(([S])=>S.map(a=>a===best?-1:ib.get(a)));
  const out=[];
  for(let m=0;m<2**near.length;m++){
   let c=0n;
   for(let b=0;b<2;b++){
    let f=1n;
    for(let i=0;i<selected.length;i++){
     const x=how[i].reduce((r,j,k)=>r+((j<0?b:m>>j&1)<<k),0);
     f*=selected[i][1][x];if(!f)break;
    }
    c+=f;
   }
   out.push(c);
  }
  for(const f of selected)F.splice(F.indexOf(f),1);
  F.push([near,out]);U.delete(best);
 }
 return {count:F.reduce((c,[s,t])=>c*t[0],1n),width};
}
function brute(W){
 let z=0n;
 for(let m=0;m<2**W.length;m++){
  const S=new Map();
  if(W.every((p,i)=>{
   const d=(m>>i&1)+(m>>((i+1)%W.length)&1);
   if(!Array.isArray(p))return d===p;
   const [a,l,h]=p,q=+(d===h);
   if(d!==l&&d!==h||S.has(a)&&S.get(a)!==q)return false;
   S.set(a,q);return true;
  }))z++;
 }
 return z;
}
let seed=2026121109;function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let total=0,runs=0,masks=0,cycles=0,width=0,positive=0;
for(let it=0;it<16000;it++){
 const A=3+rng(10),W=[0,0],Gs=[];
 for(let a=1;a<A;a++){
  const p=rng(W.length),b=W[p];W.splice(p,1,a,b,a);Gs.push([a,b]);
 }
 Gs.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);const key=JSON.stringify(Gs);
 for(let j=0;j<20;j++){
  const i=rng(W.length+1),a=rng(A);W.splice(i,0,a);
  if(JSON.stringify(edges(W,A))!==key){W.splice(i,1);continue;}
  const s=rng(W.length),X=W.slice(s).concat(W.slice(0,s));
  const g=geom(X);
  if(g.inn.length)throw Error(JSON.stringify({W:X,g,E:Gs}));
  cycles+=+(g.faces.some(f=>f.z>1e-14));total++;
  if(X.length>13||runs>=500)continue;
  const Q=X.map(x=>{const a=rng(3),b=(a+1+rng(2))%3;return [x,a,b];});
  const t=contract(Q,g);
  if(t.count!==brute(Q))throw Error('contraction');
  runs++;masks+=2**X.length;positive+=+(t.count>0n);width=Math.max(width,t.width);
 }
}
print({total,runs,masks,cycles,width,positive});
~~~

</details>


## A bounded-layer count for cyclic crossing graphs

The two-layer forest result extends in parameterized form to crossing graphs with many cycles. Let $G$ be the simple crossing graph, let $G^\circ$ be obtained by deleting its bridges, and put
$$
D=\max_{ab\in E(G^\circ)}\min\{\deg_{G^\circ}(a),\deg_{G^\circ}(b)\},
$$
where the maximum over an empty set is zero. Only one endpoint of each nonbridge edge has to have low nonbridge degree. **Theorem:** the tensor arrangement is $(D+2)$-outerplanar. For the degree word on $N$ columns, exact counting takes $2^{O(D)}N$ arithmetic operations, with expected $O((D+1)N\log(N+1))$ arrangement construction and an additional $O((D+1)^2N)$ time for the tree decomposition. As usual the arithmetic operation count is not a bit-complexity bound for potentially large output integers. With no bridge stripping one can similarly use $D_{\rm all}=\max_{ab\in E(G)}\min\{\deg_G(a),\deg_G(b)\}$ and $D_{\rm all}+1$ layers.

**Layer bound.** A fixed chord of axis $a$ crosses **at most two** consecutive-port chords of any other axis $b$. In the cyclic list of $b$'s ports, those in the cap of the fixed chord occupy a single interval, so there are at most two transitions between inside and outside. Only a transition chord can cross the fixed chord, and opening that list into a path cannot add transitions. Thus on a chord of $a$ there are at most $2\deg_{G^\circ}(a)$ crossings on nonbridge axis edges. By the previous empty-sector lemma, after removing boundary columns, every crossing of a bridge is exposed; after two rounds of outer peeling all such vertices and all ports are gone. Take a nonbridge crossing $x$ of $a,b$ and use a chord belonging to the endpoint with smaller nonbridge degree. Consider the list of just its nonbridge crossings. From $x$, head towards the end containing fewer other entries of that list. Before reaching the first already removed vertex (a port or a bridge crossing), the path contains at most $\min(\deg_{G^\circ}(a),\deg_{G^\circ}(b))$ not-yet-accounted-for vertices, including $x$. In a plane embedding every remaining neighbor of a removed outer vertex becomes exposed by the next round: removing that vertex opens the adjacent faces to the exterior. Peeling along this path takes at most its number of unremoved vertices in further rounds, so $x$ is gone by round $D+2$. The version without bridge stripping is the same argument with only the boundary round and all crossings in the chord list. Coinciding intersections are separated in the generic realization described below.

**Exact structural construction.** The reference chord sweep reports the crossing pairs in output-sensitive time without coordinates. Total reports $K$ obey $K\le2(D+1)N$. For bridge pairs, the sum of lesser port multiplicities is at most $N$, because the set of bridges is a forest. For every other pair charge its lesser multiplicity to an endpoint of degree at most $D$ in $G^\circ$; each such endpoint is charged at most $D$ times. Multiply by two for the multiplicity bound. This also supplies a sound early cutoff when testing a prescribed upper bound on $D$. Compute bridges on the discovered simple graph by the usual depth-first low-link values, or equivalently use any linear graph bridge algorithm.

To order the individual crossings along their segments, put port $i$ at $(t_i,t_i^2)$ with $t_i=iM+r_i$, where the $r_i$ are independent uniform integers in $[0,M)$ and $M>2N^3$. Their strict order on a convex boundary is fixed. Two intersecting segment endpoints with abscissae $(a,b)$ and $(c,d)$ have exact rational crossing abscissa $(ab-cd)/(a+b-c-d)$. Sort these fractions on each chord by cross multiplication. If any two report fractions tie on the same chord, resample the positions; ties are the only excluded multiple interior intersections. A triple of properly crossing chords has six distinct endpoints. With five endpoint abscissae fixed, concurrence would require the sixth to be the other intersection of the parabola with the line through the already fixed chord endpoint and the crossing of the other two chords. This permits at most one value of its independently chosen offset. With fewer than $N^3$ triples the union bound gives success probability above one half per placement. The exact tie check makes this **Las Vegas**: the output is always correct and only the number of placement rounds is random. The fractions use $O(\log(N+1))$-bit integer operands. The crossing order plus alternating half-edges at each crossing supplies the rotation system. Sorting requires $O((N+K)\log(N+1))$ structural operations in expectation. Applying the same outerplanar tree-decomposition and bounded local-state contraction as above gives the claimed arithmetic bound.

**Why the parameter is not a cycle budget.** Concatenate $k$ disjoint port blocks $a\,b_i\,c_i\,a\,b_i\,c_i$, sharing only $a$. The simple graph consists of $k$ triangles joined at $a$, and has cycle rank $k$. Around one occurrence of each $b_i,c_i$, insert $h$ new axes as nested pairs surrounding just that occurrence. Each new pair crosses only its host, since its cap contains exactly the host port plus complete nested pairs. This makes the unstripped $D_{\rm all}=h+2$ on the $b_i c_i$ edges, but $D=2$ after bridge stripping, regardless of $h$ and $k$. Conversely two groups of $s$ chords, internally nested and each crossing every chord of the other group, give simple graph $K_{s,s}$. After the boundary ports are removed the arrangement is an $s\times s$ grid. Its outer layers grow as $\lceil s/2\rceil$, so a constant layer bound independent of the crossing graph is false.

**Checks.** An output-sensitive sweep, exact fraction order and low-link bridge core were checked on 2,100 degree words, including 1,047 with simple cycles and 19,750 crossing events in total. The tests compare the graph distances to the ports, and to the ports plus bridge crossings, against both local bounds and also verify the structural event budget. A deliberately concurrent triple was rejected by the fraction tie check. The windmill stress had 17,640 columns, rank 180, and dropped the degree parameter from 25 to 2; 8,280 crossing events were on bridges. A $23\times23$ chord grid gave 529 crossings and maximum graph distance 12 to boundary ports. The tests do not implement a separate tree-decomposition constructor; the theorem uses the decomposition algorithm cited above.

<details>
<summary>Executable chord sweep, exact arrangement and distance checks</summary>

~~~js
function sweep(W){
 const n=W.length,id=new Map(),lab=W.map(a=>{
  if(a<0)return -1;if(!id.has(a))id.set(a,id.size);return id.get(a);
 });
 const A=id.size,prevPort=[],left=[],right=[],C=[],X=[],pairs=[],graph=Array.from({length:A},()=>new Map());
 for(let i=0;i<n;i++){
  const a=lab[i];if(a<0)continue;const l=prevPort[a];
  if(l!==undefined){const c=C.length;C.push([l,i,a]);left[i]=c;right[l]=c;}
  prevPort[a]=i;
 }
 const p=[],t=[];let h=-1;
 for(let i=0;i<n;i++){
  const c=left[i];
  if(c!==undefined){
   for(let j=t[c];j!==-1;j=t[j]){
    const a=lab[i],b=C[j][2];if(a===b)throw Error('same-axis crossing');
    let k=graph[a].get(b);
    if(k===undefined){k=pairs.length;pairs.push([a,b]);graph[a].set(b,k);graph[b].set(a,k);}
    X.push([c,j,k]);
   }
   if(p[c]!==-1)t[p[c]]=t[c];
   if(t[c]!==-1)p[t[c]]=p[c];else h=p[c];
  }
  const d=right[i];
  if(d!==undefined){p[d]=h;t[d]=-1;if(h!==-1)t[h]=d;h=d;}
 }
 return {C,X,pairs,graph};
}
function bridgeFlags({graph,pairs}){
 const A=graph.length,P=graph.map(q=>[...q]),time=Array(A).fill(0),low=[],out=Array(pairs.length).fill(false);
 let tick=0;
 for(let a=0;a<A;a++)if(!time[a]){
  const S=[[a,-1,0]];low[a]=time[a]=++tick;
  while(S.length){
   const H=S.at(-1),[v,e,j]=H;
   if(j===P[v].length){
    S.pop();if(e>=0){
     const u=S.at(-1)[0];out[e]=low[v]>time[u];low[u]=Math.min(low[u],low[v]);
    }
    continue;
   }
   H[2]++;const [u,k]=P[v][j];if(k===e)continue;
   if(!time[u]){low[u]=time[u]=++tick;S.push([u,k,0]);}else low[v]=Math.min(low[v],time[u]);
  }
 }
 return out;
}
function arrangement(S,t){
 const n=t.length,{C,X}=S,along=C.map(()=>[]);
 for(let z=0;z<X.length;z++){
  const [c,d]=X[z],[a,b]=C[c].map(k=>t[k]),[u,v]=C[d].map(k=>t[k]);
  let q=a+b-u-v,p=a*b-u*v;if(q===0n)throw Error('parallel reported as crossing');
  if(q<0n){p=-p;q=-q;}
  if(!(a*q<p&&p<b*q&&u*q<p&&p<v*q))throw Error('event outside chord');
  const R=[p,q,n+z];along[c].push(R);along[d].push(R);
 }
 const E=Array.from({length:n+X.length},()=>[]);
 function e(a,b){E[a].push(b);E[b].push(a);}
 for(let j=0;j<C.length;j++){
  const Q=along[j];
  Q.sort(([p,q],[r,s])=>p*s<r*q?-1:p*s>r*q?1:0);
  let u=C[j][0];
  for(let i=0;i<Q.length;i++){
   const [p,q,v]=Q[i];
   if(i&&p*Q[i-1][1]===q*Q[i-1][0])return null;
   e(u,v);u=v;
  }
  e(u,C[j][1]);
 }
 return E;
}
function bfs(E,A){
 const d=Array(E.length).fill(Infinity),S=[...A];
 for(const a of S)d[a]=0;
 for(let i=0;i<S.length;i++)for(const b of E[S[i]])if(d[b]===Infinity){
  d[b]=d[S[i]]+1;S.push(b);
 }
 return d;
}
let seed=2026121110;
function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
function rng(n){return (rnd()>>>8)%n;}
function uniform(M){
 let z;
 const bit=M.toString(2).length,k=(bit+31)>>5,mask=(1n<<BigInt(bit))-1n;
 do{z=0n;for(let i=0;i<k;i++)z=(z<<32n)|BigInt(rnd());z&=mask;}while(z>=M);
 return z;
}
function verify(W){
 const n=W.length,S=sweep(W),B=bridgeFlags(S),X=S.X,C=S.C;
 const bd=W.map((_,i)=>i),both=[...bd],all=S.graph.map(a=>a.size),rest=all.map(()=>0);
 for(let j=0;j<B.length;j++)if(!B[j]){const[a,b]=S.pairs[j];rest[a]++;rest[b]++;}
 for(let i=0;i<X.length;i++)if(B[X[i][2]])both.push(n+i);
 const M=2n*BigInt(n+1)**3n;let G,tries=0;
 do{
  if(++tries>20)throw Error('degeneracy');
  G=arrangement(S,bd.map(i=>BigInt(i)*M+uniform(M)));
 }while(!G);
 const d=bfs(G,bd),f=bfs(G,both),bound=[0,0];let depth=0,bridgeCount=0;
 for(let j=0;j<X.length;j++){
  const [a,b]=S.pairs[X[j][2]],D=Math.min(all[a],all[b]);bound[0]=Math.max(bound[0],D);
  if(d[n+j]>D)throw Error('unstripped distance');
  depth=Math.max(depth,d[n+j]);
  if(!B[X[j][2]]){
   const D=Math.min(rest[a],rest[b]);bound[1]=Math.max(bound[1],D);
   if(f[n+j]>D)throw Error('stripped distance');
  }else bridgeCount++;
 }
 if(X.length>2*bound[0]*n||X.length>2*(bound[1]+1)*n)throw Error('sweep budget');
 return {events:X.length,depth,bound,bridgeCount,rank:S.pairs.length-S.graph.length+components(S.graph),tries};
}
function components(E){
 let k=0;const U=new Set();for(let i=0;i<E.length;i++)if(!U.has(i)){
  k++;const Q=[i];U.add(i);for(let j=0;j<Q.length;j++)for(const u of E[Q[j]].keys())if(!U.has(u)){U.add(u);Q.push(u);}
 }return k;
}
const T=sweep([0,1,2,0,1,2]);
if(arrangement(T,[0n,2n,3n,8n,9n,10n])!==null)throw Error('missed concurrent triple');
let words=0,events=0,cyclic=0,bridgeEvents=0;
for(let it=0;it<2100;it++){
 const n=2+rng(31),A=2+rng(12),W=Array.from({length:n},()=>rng(A+1)-1),t=verify(W);
 words++;events+=t.events;cyclic+=+(t.rank>0);bridgeEvents+=t.bridgeCount;
}
function windmill(k,h){
 const F=[];for(let j=0;j<k;j++){const a=2*j+1,b=a+1;F.push(0,a,b,0,a,b);}
 const S=new Set();let id=2*k+1;
 return F.flatMap(a=>{
  if(S.has(a)||a===0)return [a];S.add(a);
  const L=Array.from({length:h},()=>id++);return [...L,a,...L.reverse()];
 });
}
const W=windmill(180,23),z=verify(W);
if(z.rank!==180||z.bound[0]!==25||z.bound[1]!==2)throw Error('windmill cap');
function grid(n){
 const A=Array.from({length:n},(_,i)=>i),B=A.map(i=>i+n);
 return [...A,...B,...A.slice().reverse(),...B.slice().reverse()];
}
const g=verify(grid(23));
if(g.depth!==12||g.events!==23**2)throw Error('grid arrangement');
print({words,events,cyclic,bridgeEvents,windmill:{columns:W.length,...z},grid:g});
~~~

</details>


## A physical identity across the closing columns

The preceding all-ones construction realizes the desired port geometry, but it deliberately erases interactions between adjacent ports. There is also a **parsimonious** realization that preserves those interactions. It uses a physical identity transfer spanning all required degree-zero closers. Crucially, one auxiliary bit has ports on **both** sides of the pooled pins; multiplying unrelated matrices across a fixed pin could only give rank at most one.

Use the earlier six-column gadget $J$ from two length-two up runs. Take a third length-two up run, with relay ports $r_0,r_1$. Put the following in a single gap of the original selection-cycle word:
$$
r_0\; J\; P_0^k\; X\; r_1\; X.
$$
Here $k\ge1$ pools all singleton zero-degree helper columns, and the two displayed swaps are distinct degree-one columns. There are also the two degree-one columns inside $J$. Summing the choices of the relay axis gives **exactly the identity**, entry by entry:
$$
\underbrace{P_1 J P_0^k X X X}_{\text{early at }r_0}
\;+\;
\underbrace{P_0 J P_0^k X P_1 X}_{\text{late at }r_1}
= P_1+P_0=I.
$$
For each of the two allowed connected boundary pairs there is only one realization, not just at least one. The early relay is forced by boundary bit 1 and the late relay by bit 0; the $J$ entries themselves were exactly one. This remains true if some mandatory helper columns have degree two: a consecutive group of such columns can be placed inside the pin pool with a swap on either side, since $X P_1^j X=P_0$ for $j\ge1$. The physical identity then still contains every one of those mandatory columns.

**Embedding an entire profiled word.** An input consists of a cyclic word on $L$ columns, some fixed to degrees 0, 1, or 2, the others tagged by a numerical slot of a prescribed up or down run. Every run of length $m\ge2$ occurs with each slot exactly once; their selection-cycle order is arbitrary. Each run has an allowed set of switch slots, not necessarily binary. At an up switch in slot $s$ its numerical degrees are 0 before, 2 at $s$, and 1 after. A down switch has the complementary profile. The claim is about these actual run profiles, not arbitrary independently specified binary degree pairs.

In numerical order allocate an up block $0^m1$ with boundary changes $0\to1$ and then $1\to0$, or a down block $0\,1^m$ with a singleton $0\to1$ and then the $1\to0$ run. Each block starts and ends with carry zero, and neighboring blocks meet in differing target bits. The extra singleton from an up block is a forced degree-zero column; that from a down block is forced degree two. Prescribe boundaries and allowed internal switch slots. Within a zero run a carry cannot decrease, and within a one run it cannot increase, as the required degree would be $-1$ or $3$, respectively. Thus the intended profiles are exactly those admitted by the specified boundaries and slots.

Both fixed degree-zero and fixed degree-one original columns can be taken from leading constant-carry zero and one runs, respectively; the leading one run also supplies all gadget swaps. For a fixed degree-two original column, use the up singleton of a $01$ block and put its forced degree-zero closer in the pool. Add the three length-two auxiliary up runs of the identity construction to numerical order. Place all original columns in the required **selection** order; insert the entire identity gadget, including every extra singleton, in one gap. Assign each successive pair of numerical positions $i,j$ around that selection cycle the actual integer weight $2^i+2^j$. The size is $L+A+13+C_2+2[\text{some down run}]$, for $A$ original variable runs and $C_2$ original constants at degree two. The last two columns, when needed, are the swaps around the group of forced degree-two singletons.

Deleting the gadget from any profiled numerical solution gives one original feasible edge selection: restore the original edge at the gap using the common boundary bit. Conversely an original edge selection fixes that bit and has exactly one gadget extension. Its original switch tuple is unchanged. Hence the counts agree **separately for every tuple**. All auxiliary-changing ports are inserted in one gap, and their intervals there are disjoint or nested, so they introduce no new simple crossing edges. The embedding preserves original port multiplicities and permits arbitrary rotation of the prescribed selection order. In the physical two-arm family this gives a version that retains original degree interactions rather than inserting $J$ between every pair of original ports. The equality is for the prescribed carry profile and slots; unfiltered numerical subsets can still be extra.

**Checks.** Built actual integer weights and used meet-in-the-middle subset-sum search on 233 arrangements, with up and down runs, fixed degrees of all three kinds, arbitrary placement of numerical ports, and switch domains that can include middle slots. The 812 original tuple counts agreed with exhaustive selection-cycle counts: 29 feasible and 783 infeasible tuples; the feasible tuples gave 30 retained physical solutions, compared with 206 unfiltered subsets. The largest numerical checks used 33 columns. A separate linear-size construction stress used 36,015 physical columns; it does not enumerate its solutions.

<details>
<summary>Executable physical identity checks (define print as needed)</summary>

~~~js
function build(W,P){
 const A=P.length,Q=[...P,{m:2,up:true,B:[0,1]},{m:2,up:true,B:[0,1]},{m:2,up:true,B:[0,1]}];
 const pad=P.some(p=>!p.up)?2:0,T=[],O=[],zero=[],two=[],checks=[],fixed=[],up=[];
 let F=4+pad;
 for(const x of W)if(x===0){fixed.push(T.length);T.push(0);}else fixed.push(-1);
 const firstOne=T.length;
 for(const x of W)if(x===1)F++;
 for(let i=0;i<F;i++)T.push(1);
 let one=firstOne;
 for(let i=0;i<W.length;i++)if(W[i]===1)fixed[i]=one++;
 for(let i=0;i<W.length;i++)if(W[i]===2){
  fixed[i]=T.length;T.push(0);zero.push(T.length);T.push(1);up.push(fixed[i]);
 }
 for(const p of Q){
  if(!p.up){two.push(T.length);T.push(0);}
  const l=T.length;
  for(let j=0;j<p.m;j++)T.push(p.up?0:1);
  checks.push({l,...p});
  if(p.up){zero.push(T.length);T.push(1);}
 }
 const port=(a,j)=>checks[a].l+j;
 W.forEach((v,i)=>O.push(Array.isArray(v)?port(...v):fixed[i]));
 const a=A,u=A+1,v=A+2;
 O.push(port(a,0),port(u,0),one++,port(u,1),port(v,1),one++,port(v,0));
 for(const k of zero)O.push(k);
 if(two.length){O.push(one++);for(const k of two)O.push(k);O.push(one++);}
 O.push(one++,port(a,1),one++);
 if(one!==firstOne+F||O.length!==T.length||new Set(O).size!==T.length)throw Error('wrong positions');
 if(T.length!==W.length+A+13+pad+W.filter(x=>x===2).length)throw Error('columns formula');
 const pins=new Int8Array(T.length+1).fill(-1);
 for(let i=0;i<=firstOne+F;i++)pins[i]=0;
 for(const i of up){pins[i]=0;pins[i+1]=1;pins[i+2]=0;}
 for(const p of checks){pins[p.l]=p.up?0:1;pins[p.l+p.m]=p.up?1:0;}
 for(const i of zero){pins[i]=1;pins[i+1]=0;}
 for(const i of two){pins[i]=0;pins[i+1]=1;}
 return {T,O,checks,A,pins};
}
function degrees(W,assign,P){
 return W.map(p=>{
  if(!Array.isArray(p))return p;
  const [a,j]=p,t=assign[a],d=j<t?0:j===t?2:1;
  return P[a].up?d:2-d;
 });
}
function tuple(c,D){
 const {T,checks,A,pins}=c,N=T.length,U=new Int8Array(N+1);
 for(let i=0;i<N;i++){
  if(pins[i]>=0&&U[i]!==pins[i])return null;
  const v=(D[i]+U[i]-T[i])/2;if(v!==0&&v!==1)return null;U[i+1]=v;
 }
 if(U[N]!==0)return null;
 const S=[];
 for(let a=0;a<checks.length;a++){
  const p=checks[a],f=Number(p.up),i=U.slice(p.l+1,p.l+p.m+1).indexOf(f);
  if(!p.B.includes(i))return null;if(a<A)S.push(i);
 }
 return String(S);
}
function mitm(c){
 const {T,O}=c,N=T.length,h=N>>1,tab=new Map(),res=new Map();
 const pow=p=>1n<<BigInt(p);
 const wt=O.map((i,p)=>pow(i)+pow(O[(p+1)%N]));
 const target=T.reduce((s,t,i)=>t?s+pow(i):s,0n);
 function sums(a,b,cb){
  for(let m=0;m<2**(b-a);m++){
   let x=0n;for(let i=a;i<b;i++)if(m>>(i-a)&1)x+=wt[i];cb(x,m);
  }
 }
 sums(0,h,(x,m)=>{if(!tab.has(x))tab.set(x,[]);tab.get(x).push(m);});
 let num=0;
 sums(h,N,(x,m)=>{for(const t of tab.get(target-x)??[]){
  num++;const D=Array(N).fill(0);
  for(let i=0;i<N;i++)if((i<h?t>>i:m>>(i-h))&1){D[O[i]]++;D[O[(i+1)%N]]++;}
  const s=tuple(c,D);if(s!==null)res.set(s,(res.get(s)??0)+1);
 }});
 return {num,res};
}
function brute(W,P){
 const H=new Map(),B=[];
 function go(a){
  if(a<P.length){for(const b of P[a].B){B.push(b);go(a+1);B.pop();}return;}
  const D=degrees(W,B,P),n=D.length;let h=0;
  for(let m=0;m<2**n;m++)if(D.every((d,i)=>d===(m>>i&1)+(m>>((i+1)%n)&1)))h++;
  H.set(String(B),h);
 }
 go(0);return H;
}
let seed=2026121111;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let words=0,assignments=0,positive=0,infeasible=0,multiple=0,accepted=0,unfiltered=0,colMax=0;
function check(W,P){
 const c=build(W,P),{num,res}=mitm(c),d=brute(W,P);
 if([...d].some(([k,v])=>v!==(res.get(k)??0))||[...res].some(([k])=>!d.has(k)))throw Error(JSON.stringify({W,P,d:[...d],res:[...res]}));
 for(const v of d.values()){assignments++;positive+=+(v>0);infeasible+=+(v===0);multiple+=+(v>1);accepted+=v;}
 words++;unfiltered+=num;colMax=Math.max(colMax,c.T.length);
}
for(let t=0;t<230;t++){
 const A=1+rng(3),W=[],P=Array.from({length:A},(_,i)=>{
  const m=2+rng(2),S=Array.from({length:m},(_,j)=>j),B=S.filter(()=>rng(3));
  W.push(...S.map(j=>[i,j]));return {m,up:!!rng(2),B:B.length?B:[rng(m)]};
 });
 for(let q=rng(5);q>0;q--)W.push(rng(3));
 for(let j=W.length-1;j>0;j--){const i=rng(j+1);[W[j],W[i]]=[W[i],W[j]];}
 check(W,P);
}
check([1,1,1],[]);
check([1,1,1,1],[]);
check([[0,1],1,[0,0],2,[0,2],0],[{m:3,up:false,B:[0,1,2]}]);
const A=4500,W=[],P=[];for(let a=0;a<A;a++){P.push({m:3,up:!(a&1),B:[0,1,2]});W.push([a,0],0,[a,1],1,[a,2],2);}
const c=build(W,P);
print({words,assignments,positive,infeasible,multiple,accepted,unfiltered,colMax,stressColumns:c.T.length});
~~~

</details>


## A fixed carry profile is NP-complete with every switch slot offered

The binary-product hardness above can be strengthened. **Given a cycle instance and the prescribed carry at each maximal target-run boundary, deciding whether there is a compatible subset is NP-complete even when every switch slot is allowed, every branching run is a zero run, and all maximal target runs have length at most six.** No restriction on an internal switch slot is part of the input.

Use the same bounded-occurrence positive one-in-three formulas and the same two anchored block words as in the binary-product reduction. The private variable block now also excludes unwanted slots. In numerical order its slots are $L$, the occurrence columns, $P$, and $H$. In the selection-cycle block the order is `anchor, P, L, g1, H, g2`. Local indices are 0 to 5; the two anchors at indices 0 and 6 have colour zero. If the switch is at an occurrence, $P$ has degree one and $L$ has degree zero, so the first pin after the anchor is $L$, at even index 2 and of the same colour. If the switch is at $P$, the degree-two pin at odd index 1 likewise has colour zero. Neither choice can close the interval. A switch at $L$ or $H$ satisfies the interval exactly as before. The clause blocks then enforce exactly one $H$ among their three occurrences. Because the fixed anchors prescribe both incident edge bits, every satisfying assignment of the bounded formula has exactly one feasible edge subset in this abstract word.

Here is a physical layout that avoids both a designated slot in a down run and any long target run. For each variable, allocate a numerical block $0^m1$, with $m$ its number of occurrences plus three. Start it at carry zero, prescribe carry one at the end of the zero run, and return to zero at the singleton one. The latter is forced degree zero and is its variable block's anchor. The choices in the zero run are unrestricted. A numerical pair `01` with carry zero at all boundaries supplies a fixed degree-zero and a fixed degree-one column. Take $2(r+q)+4$ such pairs for $r$ variables and $q$ clauses. Allocate $q$ zeros to clause anchors, $2(r+q)$ ones to spacers and the remaining four ones to the physical identity of the preceding section. Also allocate its three length-two up runs as three numerical `001` blocks with carries $0,1,0$ at their boundaries.

Place every excess zero from the pairs and all three auxiliary closers in the identity's pin pool. Insert the complete identity at a single gap of the abstract cycle. Its two given auxiliary slots on each axis are **all** the slots of that axis. Its unique realization for each equal boundary bit preserves the edge subset count, not just feasibility. This is important: simply inserting the spare degree-zero pins would impose new constraints. All physical columns have now been placed exactly once. Numerical blocks begin with zero, end with one and return to carry zero, so runs cannot merge across blocks. One runs are all singleton, and the zero runs have length at most six by bounded occurrence. The construction has $8r+7q+17$ columns, with each cycle edge carrying the integer weight formed by summing the two endpoint powers of two. It has polynomial bit size.

Membership in NP follows by taking the selected edges as the certificate and checking the numerical carry at each run boundary. The reduction proves hardness for a **supplied** carry profile; it does not assert hardness with only the length bound and the profile omitted. Occurrence splitting above preserves feasibility; the exact count statement here is relative to the already bounded formula, not the original unbounded input.

**Checks.** For 80 bounded formulas, verified all 265,874 original slot tuples, including interior slots, and all 2,126,992 combinations with the three auxiliaries; 371 had an extension, all unique and corresponding to satisfying assignments. A separate numerical search generated actual subsets using only the target residue and tested the profile afterwards, never filtering slots. On five instances of 25, 33, 48, 55 and 62 columns it found respectively 4, 8, 7, 8 and 8 unprofiled solutions; imposing only the run boundaries left 2, 4, 3, 3 and 3. A bounded-occurrence conversion of 500 input clauses passed the layout checks at 60,427 columns.

<details>
<summary>Reproducible compiler and numerical verification</summary>

~~~js
function build(n,C){
 const T=[],R=[],mk=t=>(T.push(t),T.length-1),B=[];
 const run=(len)=>{let l=T.length;for(let i=0;i<len;i++)mk(0);R.push([l,len]);B.push([T.length,1]);let a=mk(1);B.push([T.length,0]);return [l,a];};
 const O=C.map(q=>q.map(()=>-1)),V=[],P=[],Q=[],K=[];
 const occ=Array.from({length:n},()=>[]);
 C.forEach((q,j)=>q.forEach((v,k)=>occ[v].push([j,k])));
 for(let i=0;i<n;i++){
  const [l,a]=run(occ[i].length+3),h=a-1;
  occ[i].forEach(([j,k],s)=>O[j][k]=l+1+s);
  V.push([l,h]);K.push([a,h-1,l,-1,h,-1]);
 }
 for(const [x,y,z] of O)K.push([-2,x,-1,y,-1,z]);
 const [a,ap]=run(2),[b,bp]=run(2),[r,rp]=run(2);
 for(let i=0;i<2*K.length+4;i++){P.push(mk(0));B.push([T.length,0]);Q.push(mk(1));B.push([T.length,0]);}
 const core=K.flat().map(j=>j===-2?P.pop():j===-1?Q.pop():j);
 const perm=core.concat(r,a,Q.pop(),a+1,b+1,Q.pop(),b,ap,bp,rp,...P,Q.pop(),r+1,Q.pop());
 const N=T.length;
 if(perm.length!==N||new Set(perm).size!==N||Q.length||/0{7,}|11/.test(T.join('')))throw Error('partition');
 const pow=Array.from({length:N},(_,i)=>1n<<BigInt(i));
 return {T,V,R,B,perm,N,target:T.reduce((s,t,i)=>s+BigInt(t)*pow[i],0n),weights:perm.map((p,i)=>pow[p]+pow[perm[(i+1)%N]])};
}
function scan(F,slots){
 const c=Array(F.N+1).fill(0);
 F.R.forEach(([l,m],i)=>{for(let j=l+slots[i]+1;j<=l+m;j++)c[j]=1});
 const d=F.T.map((t,i)=>t+2*c[i+1]-c[i]);let b=0,s=0n;
 // Start at the fixed anchor at index zero; both incident bits are zero.
 for(let i=0;i<F.N;i++){b=d[F.perm[i]]-b;if(b<0||b>1)return 0;if(b)s+=F.weights[i];}
 if(b!==0)return 0;
 if(s!==F.target)throw Error('reconstructed sum');
 return 1;
}
function numerical(F){
 const {T,B,perm,N,target,weights}=F;const at=Array(N);
 perm.forEach((v,i)=>at[v]=[(i+N-1)%N,i]);
 const bits=Array(N).fill(-1), carries=Array(N+1).fill(0);
 let count=0,all=0,nodes=0;
 function go(i,s){nodes++;
  if(i===N){
   if(s!==target)return;
   all++;if(B.every(([k,c])=>carries[k]===c))count++;
   return;
  }
  const [a,b]=at[i], unknown=[a,b].filter(e=>bits[e]<0);
  for(let m=0;m<2**unknown.length;m++){
   let t=s;unknown.forEach((e,j)=>{bits[e]=m>>j&1;if(bits[e])t+=weights[e];});
   // Check only the target residue, not the prescribed profile.
   const u=bits[a]+bits[b]+carries[i]-T[i];
   if(u===0||u===2){carries[i+1]=u/2;go(i+1,t);}
  }
  for(const e of unknown)bits[e]=-1;
 }
 go(0,0n);return {count,all,nodes};
}
function sat(C,x){return C.every(q=>q.reduce((s,v)=>s+x[v],0)===1);}
function split(n,C){
 const A=Array.from({length:n},()=>[]);let m=0;
 const Z=C.map(q=>q.map(v=>(A[v].push(m),m++)));
 for(const a of A)for(let i=1;i<a.length;i++){
  const p=m++,q=m++;Z.push([a[i-1],p,q],[a[i],p,q]);
 }return [m,Z];
}
let random=551371;
function rng(n){random=(Math.imul(random,1664525)+1013904223)>>>0;return (random>>>12)%n;}
let slotsChecked=0,auxChecked=0,positive=0;
for(let z=0;z<80;z++){
 const n=3+rng(4),C=[],uses=Array(n).fill(0);
 for(let j=0;j<1+z%6;j++){
  const q=Array.from({length:n},(_,i)=>i).filter(i=>uses[i]<3);
  if(q.length<3)break;
  const clause=Array.from({length:3},()=>q.splice(rng(q.length),1)[0]);
  clause.forEach(v=>uses[v]++);C.push(clause);
 }
 const F=build(n,C);
 function walk(v,x){
  if(v<n){for(let j=0;j<F.R[v][1];j++)walk(v+1,x.concat(j));return;}
  const wanted=Number(x.every((s,i)=>s===0||s===F.R[i][1]-1)&&sat(C,x.map(s=>Number(s>0))));
  let count=0;
  for(let a=0;a<8;a++){count+=scan(F,x.concat(a&1,a>>1&1,a>>2&1));auxChecked++;}
  if(count!==wanted)throw Error('slot-by-slot mismatch');
  slotsChecked++;positive+=count;
 }
 walk(0,[]);
}
const small=[];
for(const [n,C] of [[1,[]],[2,[]],[3,[[0,1,2]]],[3,[[0,1,2],[0,2,1]]],[3,[[0,1,2],[0,1,2],[0,1,2]]]]){
 const F=build(n,C), u=numerical(F);let want=0;
 for(let a=0;a<2**n;a++)want+=Number(sat(C,Array.from({length:n},(_,i)=>a>>i&1)));
 if(want!==u.count)throw Error('unprofiled numerical search mismatch');
 small.push([F.N,u]);
}
const [n,C]=split(3,Array.from({length:500},()=>[0,1,2]));
const F=build(n,C);
if(F.R.some(([,m])=>m>6)||C.some(q=>new Set(q).size!==3))throw Error('split stress');
print({slotsChecked,auxChecked,positive,small,stress:F.N});
~~~

</details>


## Parsimonious counting hardness with every switch slot offered

**Counting subsets of a cycle compatible with a supplied run-boundary carry profile is #P-complete under parsimonious polynomial-time reductions, even with every slot offered, all branching runs zero runs, and maximal run length six.** The previous construction is one-to-one from bounded-occurrence positive one-in-three formulas. To obtain counting hardness we need a count-preserving replacement for its occurrence splitting; the earlier existence-only ties are not sufficient.

Write $E(x,y,z)$ for $x+y+z=1$ over Boolean variables. The following gadgets have no repeated variable within a clause.

- **Pins.** For fresh $a,b,c$, use $E(t,a,b), E(t,a,c), E(t,b,c)$. Subtracting gives $a=b=c$, so the unique extension is $t=1$ and $a=b=c=0$. One of these clauses' auxiliary variables can supply a private pinned false bit. A pin on a designated output $t$ enforces acceptance, also with a unique extension.
- **Negation.** Use $E(x,z,f)$ with its own pinned false $f$. Then $z=1-x$ with exactly one extension.
- **AND.** Use four flags $a,b,c,z$ in the order $00,01,10,11$. Create private selector bits $t,\bar t$ and complements $\bar x,\bar y$ using the negation gadget. Include $E(a,b,t),E(c,z,\bar t),E(c,z,\bar x),E(b,z,\bar y)$. The first two equations set the sum of the four flags to one; the last two set $x=c+z$ and $y=b+z$. Thus the two input bits select a unique flag, and $z=x\land y$. The selector and all private variables are then unique. Even if a gate uses the same wire twice, its two complement variables are distinct, and each clause still contains three distinct variables.

For any acyclic Boolean circuit in the AND/NOT basis, use these gadgets and pin its output true. In topological order every gate extends a given input assignment uniquely, and the final pin accepts precisely the satisfying inputs. If an input wire is unused, retain its free bit; it contributes its correct factor of two. This yields a parsimonious reduction from counting satisfying circuit inputs, the canonical #P-complete count: a polynomial-time verifier on fixed-length witness strings can be compiled to a polynomial-size circuit with those witness bits as its inputs and one acceptance bit as output.

Now replace each occurrence of a variable by a fresh copy. For each adjacent pair $x,y$ of copies, create fresh $p$ and a fresh pin gadget with two of its false variables $f,g$. Use $E(x,p,f),E(y,p,g)$. This requires $x=y$ and has exactly one extension ($p=1-x$). Every occurrence copy has degree at most three (one original clause and at most two ties). The false variables used here have degree three each, their third sibling degree two, the true pin degree three and $p$ degree two. For a variable without occurrences keep one free copy. Thus the split instance still represents exactly the original circuit's satisfying inputs and meets the degree bound.

Apply the full-slot physical layout of the previous section. All interior slots are rejected by the variable blocks, not removed from the domains; the two surviving slots represent the two Boolean values. Each satisfying assignment has exactly one compatible physical subset. Conversely the selected subset determines its carry sequence from the least significant end and thereby the slot at every changing run and the originating Boolean assignment. The transformations are polynomial, and #P membership follows by guessing one bit per edge and checking the numerical sum and boundary carries. Nothing here requires counting unprofiled solutions or implies a separation of P and NP.

**Checks.** Exhaustive local pin and tie checks, followed by 100 circuits and all their 1,240 input assignments. The positive exact-one formula counts matched direct circuit evaluation at each input, with 495 accepting inputs. The unique lifted solutions passed the occurrence checks and actual integer-sum reconstruction, with 3,960 trials of the three physical auxiliary switches. The largest numerical instance had 22,409 columns. The preceding section independently checks rejection of all extraneous slots on smaller examples.

<details>
<summary>Reproducible checks (use build and scan from the preceding section)</summary>

~~~js
function eoCircuit(inputs,gates,out){
 let n=inputs;const C=[],pins=[],v=()=>n++,E=(...q)=>C.push(q);
 const wire=Array.from({length:inputs},(_,i)=>i);
 function pin(t){const a=v(),b=v(),c=v();E(t,a,b);E(t,a,c);E(t,b,c);pins.push([t,1],[a,0],[b,0],[c,0]);return a;}
 function neg(x,z){E(x,z,pin(v()));}
 for(const [op,i,j] of gates){
  const x=wire[i],y=wire[j],z=v();
  if(op==='N')neg(x,z);
  else{
   const a=v(),b=v(),c=v(),t=v(),u=v(),p=v(),q=v();
   neg(t,u);neg(x,p);neg(y,q);
   E(a,b,t);E(c,z,u);E(c,z,p);E(b,z,q);
  }
  wire.push(z);
 }
 pin(wire[out]);return [n,C,pins];
}
function bound(n,C){
 const by=Array.from({length:n},()=>[]),lift=[];let m=0;
 const Z=C.map(q=>q.map(v=>(by[v].push(m),lift.push([v,0]),m++)));
 for(let i=0;i<n;i++){
  const a=by[i];
  if(!a.length){a.push(m++);lift.push([i,0]);}
  for(let j=1;j<a.length;j++){
   const p=m++,t=m++,f=m++,g=m++,h=m++;
   lift.push([i,1],[-1,1],[-1,0],[-1,0],[-1,0]);
   Z.push([t,f,g],[t,f,h],[t,g,h],[a[j-1],p,f],[a[j],p,g]);
  }
 }
 return [m,Z,lift];
}
function solve(n,C,pins,visit){
 const V=Array(n).fill(-1);
 for(const [i,b] of pins){if(V[i]>=0&&V[i]!==b)return 0;V[i]=b;}
 function rec(x){
  let changed=true;
  while(changed){
   changed=false;
   for(const q of C){
    let s=0,u=0;
    for(const i of q){if(x[i]<0)u++;else s+=x[i];}
    if(s>1||s+u<1)return 0;
    if(u&&(s===1||u===1))for(const i of q)if(x[i]<0){x[i]=1-s;changed=true;}
   }
  }
  const i=x.indexOf(-1);
  if(i<0){visit(x);return 1;}
  const y=x.slice();x[i]=0;y[i]=1;return rec(x)+rec(y);
 }
 return rec(V);
}
const pin=[[0,1,2],[0,1,3],[0,2,3]];
if(solve(4,pin,[],x=>{if(x.join('')!=='1000')throw Error('pin');})!==1)throw Error('pin count');
for(let x=0;x<2;x++)for(let y=0;y<2;y++){
 const count=solve(7,[[3,4,5],[3,4,6],[3,5,6],[0,2,4],[1,2,5]],[[0,x],[1,y]],()=>{});
 if(count!==Number(x===y))throw Error('tie count');
}
let state=612537,suite=0,assignments=0,accepting=0,largest=0,numericalChecks=0;
function rng(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n;}
for(let k=0;k<100;k++){
 const ni=1+k%5,G=[],q=k<5?0:1+rng(10);
 for(let j=0;j<q;j++)G.push([rng(3)?'A':'N',rng(ni+j),rng(ni+j)]);
 const out=k%11===0?0:ni+q-1;
 const [n,C,pins]=eoCircuit(ni,G,out),[m,Z,lift]=bound(n,C),F=build(m,Z);
 if(Z.some(r=>new Set(r).size!==3)||F.R.some(([,l])=>l>6))throw Error('not bounded');
 for(let a=0;a<2**ni;a++){
  const x=Array.from({length:ni},(_,j)=>a>>j&1),evals=x.slice();
  G.forEach(([op,i,j])=>evals.push(op==='N'?1-evals[i]:evals[i]&evals[j]));
  const wanted=evals[out];accepting+=wanted;assignments++;
  const actual=solve(n,C,pins.concat(x.map((b,j)=>[j,b])),y=>{
   const yy=lift.map(([i,b])=>(i<0?0:y[i])^b);
   if(Z.some(q=>q.reduce((s,j)=>s+yy[j],0)!==1))throw Error('lift');
   const slots=yy.map((b,j)=>b*(F.R[j][1]-1));let count=0;
   for(let b=0;b<8;b++){count+=scan(F,slots.concat(b&1,b>>1&1,b>>2&1));numericalChecks++;}
   if(count!==1)throw Error('wrong physical multiplicity');
  });
  if(actual!==wanted)throw Error('not parsimonious');
 }
 suite++;largest=Math.max(largest,F.N);
}
print({suite,assignments,accepting,largest,numericalChecks});
~~~

</details>


## The sharp run-length threshold for a supplied carry profile

**With a prescribed carry profile, decision is NP-complete and exact counting is #P-complete under parsimonious reductions even when every maximal target run has length at most two and every switch slot is allowed.** All one runs in the construction are singletons; only zero runs branch. The threshold is sharp: with runs of length one, the boundary carries specify every column degree, so one two-seed scan of the selection cycle suffices for both decision and counting.

The construction uses the same positive exact-one formulas as above but allocates one independent numerical `001` block per *occurrence*, rather than a single longer switch per variable. Each block has entering carry zero, carry one at the end of its zero run, and final carry zero. Its two zero columns are called $p$ and $q$ in numerical order, its singleton one is a compulsory degree-zero closer, and its two options have degree profiles $(2,1)$ (early) and $(0,2)$ (late) at $p,q$. Define true to mean late.

**Variable blocks.** In the selection-cycle order, place all $p$ columns for a variable consecutively. At such a column both incident edge bits must be 1 (early) or both 0 (late). In a consecutive chain, neighboring columns therefore enforce identical choices. For either shared choice, the chain has exactly one local realization, fixing both boundary bits to the same value. Place a physical all-ones transfer $J$ between neighboring variable chains, and at each exterior end. As proved above, the six-column $J$ has exactly one realization for each pair of boundary bits, so those chains may independently choose their Boolean values.

**Clause blocks.** For a clause use its three $q$ columns in the selection word
`anchor, g, q1, g, q2, g, q3, g`, ending at the anchor of the next interval. Every $g$ has degree one; all anchors have degree zero. Each true $q$ is a degree-two pin and is at an even index relative to the anchor, so its pin colour is one. An early (false) $q$ has degree one and is not a pin. As in the preceding anchored parity argument, the interval closes uniquely exactly when there is one true occurrence: zero leave two identical anchor colours, while two or three leave consecutive identical interior colours. No comparison across the whole cycle is needed for this parity test because both end anchors are already fixed to zero, eight steps apart.

**Physical layout.** Place all clause blocks first in the selection order, then one extra anchor, then the $J$-separated variable chains leading back to the first anchor. With $r$ variables appearing in $m$ clauses, there are $r+1$ required free transfers. Replace the first by $JP_0^kJ$ to absorb all unused zero-degree columns without changing its entries; now there are $j=r+2$ copies of $J$. Allocate two additional `001` blocks for each copy. Use $4m+2j$ numerical `01` pairs with all boundary carries zero for the degree-one spacers and swaps of the transfers. Supply the $m+1$ anchors from the forced singleton closers and/or the constant zero columns of the pairs; put every other such column into the pool between the two initial transfers. The pool is nonempty since the number of zero-degree columns is $3m+2j+4m+2j>m+1$. Every physical column is used exactly once. Numerical blocks start with zero and end with one; no runs merge across their boundary. The instance has $17m+10j$ columns, and weights of successive selection columns $i,h$ are $2^i+2^h$.

Every profiled subset determines all the switches, hence an assignment consistent across each variable, and the clause intervals enforce the formula. Conversely every satisfying assignment fixes these switches and all the interface edge bits, then has precisely one extension inside each variable block, each clause block, and each transfer (including the doubled transfer with its fixed-zero pool). Thus the reduction preserves the number of solutions. If an initial formula includes an unused variable $x$, add $E(x,a,f)$ with fresh $a$ and a privately pinned false $f$ using the previous pin gadget, so both assignments of $x$ still contribute once. The construction does not require bounded occurrences: adding occurrences lengthens a selection-order chain, not a numerical run. Membership in NP/#P is by an explicit selected-edge certificate, as above.

For the length-one claim, each numerical column is its own run and both of its carry boundaries are prescribed. Compute its degree $t_i+2c_{i+1}-c_i$ directly. A negative degree or degree above two is impossible; otherwise prescribe either starting edge bit, walk the cycle propagating the next bit as degree minus incoming bit, and test closure. This uses $O(N)$ small-integer operations and yields a count of zero, one, or two. Both hardness claims for length two remain conditional on the supplied profiles and do not resolve P vs NP.

**Checks.** An independent branch search over physical edge subsets propagated the actual integer carries in numerical order, filtering only the specified outer boundaries and summing actual weights. On seven small formulas (including unsatisfiable and repeated-occurrence stress cases) it visited 2,123,046 search nodes and agreed on the multiplicity of each of 728 original occurrence tuples. Exactly 11 tuples extended, each uniquely. The largest exact instance had 111 columns. A separate 220-clause construction checked the permutation and numerical run bound at 5,760 columns.

<details>
<summary>Executable compiler and numerical verification</summary>

~~~js
function build(n,C){
 const T=[],R=[],B=[0],pool=[],A=[],S=[],F=[],O=[],U=Array.from({length:n},()=>[]);
 function up(){
  const i=T.length;T.push(0,0,1);B[i]=0;B[i+2]=1;B[i+3]=0;pool.push(i+2);R.push(i);return i;
 }
 C.forEach(q=>F.push(q.map(v=>{const p=up();U[v].push(p);return p+1;})));
 const used=U.filter(q=>q.length);
 for(let j=0;j<used.length+2;j++)A.push([up(),up()]);
 const nswaps=4*C.length+2*A.length;
 for(let j=0;j<nswaps;j++){const i=T.length;T.push(0,1);B[i]=B[i+1]=B[i+2]=0;pool.push(i);S.push(i+1);}
 for(const [a,b,c] of F)O.push(pool.pop(),S.pop(),a,S.pop(),b,S.pop(),c,S.pop());
 O.push(pool.pop());
 function bridge([a,b]){O.push(a,S.pop(),a+1,b+1,S.pop(),b);}
 bridge(A[0]);O.push(...pool);bridge(A[1]);
 used.forEach((q,j)=>{O.push(...q);bridge(A[j+2]);});
 const N=T.length;
 if(O.length!==N||new Set(O).size!==N||S.length||/000|11/.test(T.join('')))throw Error('partition');
 const pow=Array.from({length:N},(_,i)=>1n<<BigInt(i));
 return {T,R,B,O,N,U,aux:A,target:T.reduce((s,t,i)=>s+BigInt(t)*pow[i],0n),
  weights:O.map((i,k)=>pow[i]+pow[O[(k+1)%N]])};
}
function scan(F,assign){
 const {O,R,N,T,B,weights,target}=F,D=T.map((t,i)=>t+2*(B[i+1]??0)-(B[i]??0));
 R.forEach((a,i)=>{D[a]=assign[i]?0:2;D[a+1]=assign[i]?2:1;});
 let b=0,s=0n;
 for(let i=0;i<N;i++){b=D[O[i]]-b;if(b<0||b>1)return 0;if(b)s+=weights[i];}
 if(b!==0)return 0;if(s!==target)throw Error('reconstructed sum');return 1;
}
function numeric(F){
 const {N,T,O,B,target,weights,R}=F,at=Array(N);
 O.forEach((v,i)=>at[v]=[(i+N-1)%N,i]);
 const bits=Array(N).fill(-1), c=Array(N+1).fill(0),H=new Map();let nodes=0;
 function go(i,s){nodes++;
  if(i===N){
   if(s!==target)return;
   const k=R.map(a=>String(1-c[a+1])).join('');
   H.set(k,(H.get(k)??0)+1);return;
  }
  const [a,b]=at[i],unknown=[a,b].filter(e=>bits[e]<0);
  for(let m=0;m<2**unknown.length;m++){
   let t=s;unknown.forEach((e,j)=>{bits[e]=m>>j&1;if(bits[e])t+=weights[e];});
   const u=bits[a]+bits[b]+c[i]-T[i];
   if((u===0||u===2)&&(B[i+1]===undefined||u===2*B[i+1])){c[i+1]=u/2;go(i+1,t);}
  }
  for(const e of unknown)bits[e]=-1;
 }
 go(0,0n);return {H,nodes};
}
function bitvec(n,k){return Array.from({length:n},(_,i)=>k>>i&1);}
function sat(C,x){return C.every(q=>q.reduce((s,v)=>s+x[v],0)===1);}
let tested=0,nodes=0,positive=0,maxN=0;
const Ccases=[[1,[[0,0,0]]],[2,[[0,0,1]]],[2,[[0,1,1],[0,0,1]]],[3,[[0,1,2]]],
 [3,[[0,1,2],[0,1,2]]],[4,[[0,1,2],[1,2,3]]],[4,[[0,1,2],[0,1,3],[0,2,3]]]];
for(const [n,C] of Ccases){
 const F=build(n,C),{H,nodes:q}=numeric(F),to=new Map();
 for(const [k,v] of H){
  const prefix=k.slice(0,C.length*3);
  to.set(prefix,(to.get(prefix)??0)+v);
  if(scan(F,[...k].map(Number))!==1)throw Error('candidate reconstruction failed');
 }
 for(let k=0;k<2**(3*C.length);k++){
  const y=bitvec(C.length*3,k),anchors=new Map(),truth= C.flat().every((v,i)=>{
   if(!anchors.has(v))anchors.set(v,y[i]);return anchors.get(v)===y[i];
  })&&C.every((_,j)=>y[3*j]+y[3*j+1]+y[3*j+2]===1);
  if((to.get(y.join(''))??0)!==Number(truth))throw Error('wrong multiplicity');
  tested++;positive+=Number(truth);
 }
 maxN=Math.max(maxN,F.N);nodes+=q;
}
print({tested,nodes,positive,maxN,stress:build(200,Array.from({length:220},(_,j)=>[j%200,(j+1)%200,(j+2)%200])).N});
~~~

</details>


## A two-occurrence matching boundary at run length two

The sharp run-length threshold leaves an additional structural boundary. **For a supplied profile of maximum run length two, if the normalized signed exact-one formula described below has at most two surviving literal positions per free variable, feasibility and witness recovery are polynomial-time, while exact counting is #P-complete under polynomial-time counting reductions.** The count reduction from the permanent to this promised physical subfamily is parsimonious; we do not claim a parsimonious reduction from #SAT to a subfamily with polynomial feasibility.

**Normalize the selection cycle.** Give every cycle edge a Boolean bit. At a fixed degree-zero or degree-two column, both neighbors are pinned to zero or one, respectively. A fixed degree-one column says its two bits are opposite. For each changing length-two run introduce one bit $x$: both edge bits at its first numerical slot must equal $x$. In an up run the second slot imposes $x+u+v=2$, and in a down run it imposes $x+u+v=1$, where $u,v$ are its two edge bits. Indeed the up degree pairs are $(2,1),(0,2)$, and the down pairs are $(0,1),(2,0)$. Convert the up equation to exact-one by complementing all three literals. These rules cover constant carries as well as forced singleton switches.

Solve the affine equalities with a parity disjoint-set union, identifying each literal with its representative or its complement, or with a fixed constant. An inconsistent union rejects. In a clause replace any occurrence of a variable and its complement together by one true constant. Subtract true constants from the clause demand (initially one); reject negative demand. Count occurrences as literal *positions* after this normalization, not merely distinct clauses. Each assignment of the remaining representatives determines a single physical subset, and that subset determines all the representative values, because each switch bit is attached to at least one selection edge.

**Matching for feasibility and identity for the count.** Use a vertex per remaining clause, required to have matching degree one if its residual demand is one, and zero otherwise. A variable with two occurrences of the same sign gives one edge between its clauses; selecting it makes both literals true. If they are in the same clause, omit the would-be loop: two same-sign true positions in one clause are invalid. For opposite signs, add a required degree-one auxiliary vertex with one edge to each occurrence, so exactly one literal is true. Keep parallel edge labels if both positions are in the same clause. A singleton occurrence gives an edge to an unrestricted leaf. Remove all degree-zero clause vertices and their incident edges. The degree-one clause and auxiliary vertices are required to be saturated. As in the preceding matching reduction, maximum-weight matching with each edge weighted by the number of required endpoints decides and returns a witness. Graph size is linear in the normalized word length. Counting legal subsets is exactly the number of saturating matchings times $2^f$, where $f$ counts unconstrained representatives absent from the clauses. In particular, complementary-pair cancellation does not silently discard free choices. This criterion applies even though the first columns of changing runs have jumps of size two, so the earlier unit-change criterion does not apply directly. Branching on the $k$ representatives violating the occurrence bound also gives $2^k\operatorname{poly}(N)$ feasibility after normalization.

**Counting remains hard inside the promise.** Given a bipartite graph, put a Boolean variable on each edge. At a vertex of degree $d$ list its edge bits $e_i$, use private prefix bits $s_i$ for $0<i<d$, and impose the exact-one equation
$$
e_i+s_{i-1}+(1-s_i)=1,\qquad s_0=0,\quad s_d=1 .
$$
It says $s_i=s_{i-1}+e_i$, so exactly one incident edge is chosen and the prefix bits are uniquely determined. Every edge bit occurs twice, and every internal prefix bit occurs twice with opposite signs. Removing false constants at the endpoints gives clauses of arity one through three. An isolated vertex can instead yield two contradictory singleton clauses on the same variable.

Compile these signed clauses using the preceding physical circuit. Generalize its clause strip to `anchor,(g,q) repeated,g` with $k$ copies of the pair for arity $k$; the right anchor is at index $2k+2$, and the same pin-colour proof applies. Between adjacent first-slot ports of a variable, insert a fixed degree-one column exactly when the desired literal sign changes. Equality then turns into complementation exactly where needed, and every Boolean assignment still has exactly one physical extension.

To verify the structural promise **on the compiled instance**, first consider the six-port transfer $J$: after parity union each of its two second-slot clauses contains the boundary bit and its complement, so cancellation leaves only a condition on the common central edge. That edge has just two occurrences and is not identified with a variable-chain boundary. Thus the transfers and pin pool do not add any surviving occurrence to a variable representative. Within a clause strip, the edges attached to adjacent second ports share a representative (with one complement), with at most two positions, while the endpoints are fixed by the anchors. The remaining representatives are the original signed variable chains, each of which appears at most twice. All additional fixed columns come from singleton `01` pairs as before, and the physical instructions are uniform, so this is a reduction into the stated promise with all numeric runs at most two. The preserved number is the number of perfect matchings, i.e. the 0–1 permanent, which is #P-complete by [Valiant's counting reduction](https://doi.org/10.1016/0304-3975(79)90044-6). Membership is again verification of a selected edge subset. This is a distinction between finding and counting inside the model, not an implication about P vs NP.

**Checks.** For 1,750 normalized words inside the promise, the matching count (including free representatives) agreed with direct enumeration across 141,480 edge subsets. Checked 1,800 independent signed formulas and 619 actual numerical profiles by a carry-filtered sum search. Tested 100 bipartite matrices (47 with nonzero permanent): the physical compilers all passed the promise test, and their matching counts agreed with permutation enumeration. For five of the smallest compiled matrices, independently matched the integer-weight subsets too (58,443 search nodes).

<details>
<summary>Executable normalization, compilation, and count checks</summary>

~~~js
// Word entries: fixed degree, or [axis, slot, up?1:0].
function normalize(W){
 const N=W.length,A=new Set(W.filter(Array.isArray).map(w=>w[0])),K=N+(A.size?Math.max(...A)+1:0),P=Array.from({length:K+1},(_,i)=>i),S=P.map(()=>0);
 function root(v){if(P[v]===v)return [v,0];const [r,p]=root(P[v]);S[v]^=p;P[v]=r;return [r,S[v]];}
 let ok=true;function join(u,v,x){const [a,p]=root(u),[b,q]=root(v);
  if(a===b){if((p^q)!==x)ok=false;}else if(a!==K){P[a]=b;S[a]=x^p^q;}else{P[b]=a;S[b]=x^p^q;}
 }
 const C=[];
 W.forEach((w,i)=>{
  const left=(i+N-1)%N,right=i;
  if(!Array.isArray(w)){
   if(w===1)join(left,right,1);
   else{join(left,K,w/2);join(right,K,w/2);}return;
  }
  const [a,j,up]=w,x=N+a;
  if(!j){join(left,x,0);join(right,x,0);}
  else C.push([x,left,right].map(v=>[v,up]));
 });
 const seen=new Set(),clauses=C.map(q=>q.map(([v,s])=>{const [r,p]=root(v);seen.add(r);return [r,p^s];}));
 const roots=new Set(P.slice(0,N).map((_,i)=>root(i)[0]));
 const free=[...roots].filter(r=>r!==K&&!seen.has(r)).length;
 return {ok,clauses,K,free};
}
function matchify(F){
 if(!F.ok)return null;
 const D=F.clauses.map(()=>1),pos=new Map(),edges=[],removed=new Set();
 F.clauses.forEach((raw,i)=>{
  const q=raw.slice();
  for(let j=0;j<q.length;j++){
   const k=q.findIndex(([v,s],l)=>l>j&&v===q[j][0]&&v!==F.K&&s!==q[j][1]);
   if(k<0)continue;removed.add(q[j][0]);q.splice(k,1);q.splice(j,1);D[i]--;j--;
  }
  q.forEach(([v,s])=>{
  if(v===F.K){D[i]-=s;return;}
  if(!pos.has(v))pos.set(v,[]);pos.get(v).push([i,s]);
  });
 });
 if(D.some(d=>d<0))return null;
 if([...pos.values()].some(p=>p.length>2))return undefined;
 for(const [[a,s],q] of pos.values()){
  if(!q){edges.push([a,D.length]);D.push(-1);continue;}
  const [b,t]=q;
  if(s===t){if(a!==b)edges.push([a,b]);}
  else{edges.push([a,D.length],[b,D.length]);D.push(1);}
 }
 return {free:F.free+[...removed].filter(v=>!pos.has(v)).length,need:D,edges:edges.filter(([a,b])=>D[a]!==0&&D[b]!==0)};
}
function countMatching(G){
 const D=G.need.map(()=>0),adj=D.map(()=>[]);
 for(const [a,b] of G.edges){adj[a].push(b);adj[b].push(a);}
 function go(){
  let best=-1,K;
  for(let a=0;a<D.length;a++)if(G.need[a]===1&&!D[a]){
   const avail=adj[a].filter(b=>!D[b]);
   if(!avail.length)return 0;
   if(best<0||avail.length<K.length){best=a;K=avail;if(K.length===1)break;}
  }
  if(best<0)return 1;
  let c=0;D[best]=1;
  for(const b of K){D[b]=1;c+=go();D[b]=0;}
  D[best]=0;return c;
 }
 return go();
}
function direct(W){
 const N=W.length;let n=0;
 for(let m=0;m<2**N;m++){
  const h=new Map();let ok=true;
  for(let i=0;i<N&&ok;i++){
   const d=(m>>i&1)+(m>>((i+N-1)%N)&1),w=W[i];
   if(!Array.isArray(w)){ok=d===w;continue;}
   const [a,j,up]=w,possible=(!j?d===0||d===2:up?d===1||d===2:d===0||d===1);
   if(!possible){ok=false;continue;}
   const x=!j?d/2:up?2-d:1-d;
   if(h.has(a)&&h.get(a)!==x)ok=false;h.set(a,x);
  }
  n+=Number(ok);
 }
 return n;
}
let state=9130133;
function rng(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n;}
let passed=0,unsupported=0,positive=0,total=0;
for(let j=0;j<3200;j++){
 const W=[],a=rng(5);
 for(let i=0;i<a;i++){const u=rng(2);W.push([i,0,u],[i,1,u]);}
 while(W.length<3+rng(7))W.push(rng(3));
 while(W.length<3)W.push(rng(3));
 for(let k=W.length-1;k>0;k--){const i=rng(k+1);[W[i],W[k]]=[W[k],W[i]];}
 const F=normalize(W),M=matchify(F);
 if(M===undefined){unsupported++;continue;}
 const v=M?countMatching(M)*2**M.free:0,u=direct(W);
 if(v!==u)throw Error('matching count absent: '+JSON.stringify([W,v,u]));
 passed++;positive+=u>0;total+=2**W.length;
}
// Independent signed-clause layer, including repeated positions and dummy parallel edges.
let signed=0,signedSat=0;
for(let j=0;j<1800;j++){
 const n=1+rng(6),pos=Array.from({length:2*n},(_,i)=>i%n);
 for(let k=pos.length-1;k>0;k--){const i=rng(k+1);[pos[i],pos[k]]=[pos[k],pos[i]];}
 const c=Array.from({length:1+rng(6)},()=>[]),used=1+rng(2*n),seen=new Set();
 for(const v of pos.slice(0,used)){
  const avail=c.filter(q=>q.length<3);if(!avail.length)break;
  avail[rng(avail.length)].push([v,rng(2)]);seen.add(v);
 }
 for(const q of c)if(q.length<3&&rng(2))q.push([n,rng(2)]);
 const F={ok:true,clauses:c,K:n,free:n-seen.size},M=matchify(F);let k=0;
 for(let x=0;x<2**n;x++)if(c.every(q=>q.reduce((s,[v,b])=>s+((x>>v&1)^b),0)===1))k++;
 if((M?countMatching(M)*2**M.free:0)!==k)throw Error('signed layer');
 signed++;signedSat+=k>0;
}
print({passed,unsupported,positive,total,signed,signedSat});
function physical(n){
 const W=[],T=[],B=[0];let axis=0;
 const col=(d,t,k)=>{W.push(d);T.push(t);if(k!==null)B[T.length]=k;};
 for(let j=0;j<n;j++){
  switch(rng(4)){
   case 0:col(0,0,0);col(1,1,0);break;
   case 1:col(2,0,1);col(0,1,0);break;
   case 2:col([axis,0,1],0,null);col([axis++,1,1],0,1);col(0,1,0);break;
   case 3:col(2,0,1);col([axis,0,0],1,null);col([axis++,1,0],1,0);break;
  }
 }
 const O=W.map((_,i)=>i);
 for(let k=O.length-1;k>0;k--){const i=rng(k+1);[O[i],O[k]]=[O[k],O[i]];}
 return {W:O.map(i=>W[i]),T,B,O};
}
function fromSums({T,B,O}){
 const N=T.length,at=Array(N);
 O.forEach((v,i)=>at[v]=[(i+N-1)%N,i]);
 const bits=Array(N).fill(-1),c=Array(N+1).fill(0);
 const pow=T.map((_,i)=>1n<<BigInt(i));
 const weight=O.map((i,k)=>pow[i]+pow[O[(k+1)%N]]);
 const target=T.reduce((s,t,i)=>s+BigInt(t)*pow[i],0n);
 let nodes=0,count=0;
 function go(i,s){nodes++;
  if(i===N){if(s!==target)throw Error('arithmetic mismatch');count++;return;}
  const [a,b]=at[i],unknown=[a,b].filter(e=>bits[e]<0);
  for(let m=0;m<2**unknown.length;m++){
   let t=s;unknown.forEach((e,j)=>{bits[e]=m>>j&1;if(bits[e])t+=weight[e];});
   const u=bits[a]+bits[b]+c[i]-T[i];
   if((u===0||u===2)&&(B[i+1]===undefined||u===2*B[i+1])){c[i+1]=u/2;go(i+1,t);}
  }
  for(const e of unknown)bits[e]=-1;
 }
 go(0,0n);return {nodes,count};
}
let numerical=0,numericalPositive=0,numericalNodes=0;
for(let j=0;j<620;j++){
 const R=physical(2+rng(7)),F=normalize(R.W),M=matchify(F);
 if(M===undefined)continue;
 const q=fromSums(R);
 if((M?countMatching(M)*2**M.free:0)!==q.count)throw Error('physical exact count');
 numerical++;numericalPositive+=q.count>0;numericalNodes+=q.nodes;
}
print({numerical,numericalPositive,numericalNodes});
function compileSigned(C){
 const T=[],B=[0],pool=[],A=[],S=[],F=[],O=[],U=new Map();
 function up(){
  const i=T.length;T.push(0,0,1);B[i]=0;B[i+2]=1;B[i+3]=0;pool.push(i+2);return i;
 }
 C.forEach(q=>F.push(q.map(([v,s])=>{const p=up();if(!U.has(v))U.set(v,[]);U.get(v).push([p,s]);return p+1;})));
 const used=[...U.values()];
 const inversions=used.reduce((z,q)=>z+q.reduce((n,[p,s],j)=>n+Number(j>0&&s!==q[j-1][1]),0),0);
 for(let j=0;j<used.length+2;j++)A.push([up(),up()]);
 const nswaps=F.reduce((s,q)=>s+q.length+1,0)+2*A.length+inversions;
 for(let j=0;j<nswaps;j++){const i=T.length;T.push(0,1);B[i]=B[i+1]=B[i+2]=0;pool.push(i);S.push(i+1);}
 for(const clause of F){O.push(pool.pop());for(const q of clause)O.push(S.pop(),q);O.push(S.pop());}
 O.push(pool.pop());
 function bridge([a,b]){O.push(a,S.pop(),a+1,b+1,S.pop(),b);}
 bridge(A[0]);O.push(...pool);bridge(A[1]);
 used.forEach((q,j)=>{q.forEach(([p,s],k)=>{if(k&&s!==q[k-1][1])O.push(S.pop());O.push(p);});bridge(A[j+2]);});
 const W=T.map((t,i)=>t+2*(B[i+1]??0)-(B[i]??0));let id=0;
 for(let i=0;i<T.length;){if(T[i+1]===0){W[i]=[id,0,1];W[i+1]=[id++,1,1];i+=3;}else i+=2;}
 if(O.length!==T.length||new Set(O).size!==O.length||S.length||/000|11/.test(T.join('')))throw Error('partition');
 return {T,B,O,W:O.map(i=>W[i])};
}
function permanentFormula(A){
 const n=A.length,rows=A.map(()=>[]),cols=A.map(()=>[]),C=[];let id=0;
 A.forEach((r,i)=>r.forEach((a,j)=>{if(a){rows[i].push(id);cols[j].push(id++);}}));
 for(const list of rows.concat(cols)){
  if(!list.length){const v=id++;C.push([[v,0]],[[v,1]]);continue;}
  let s=-1;
  list.forEach((v,i)=>{
   const q=[[v,0]];if(s>=0)q.push([s,0]);
   s=i===list.length-1?-1:id++;
   if(s>=0)q.push([s,1]);C.push(q);
  });
 }
 return C;
}
function permanent(A){
 let n=0;function go(i,mask){if(i===A.length){n++;return;}
  for(let j=0;j<A.length;j++)if(A[i][j]&&!(mask>>j&1))go(i+1,mask|(1<<j));
 }go(0,0);return n;
}
let perms=0,permsSat=0,physicalPermanent=0,permanentNodes=0;
for(let trial=0;trial<100;trial++){
 const n=1+rng(4),A=Array.from({length:n},()=>Array.from({length:n},()=>rng(2)));
 const C=permanentFormula(A),F=compileSigned(C),D=normalize(F.W),M=matchify(D);
 if(M===undefined)throw Error('compiled formula outside promise');
 if((M?countMatching(M)*2**M.free:0)!==permanent(A))throw Error('physical permanent mismatch');
 if(trial<20&&n===1){
  const q=fromSums(F);
  if(q.count!==permanent(A))throw Error('physical permanent numeric mismatch');
  physicalPermanent++;permanentNodes+=q.nodes;
 }
 perms++;permsSat+=permanent(A)>0;
}
print({perms,permsSat,physicalPermanent,permanentNodes});
~~~

</details>


## Approximation in the two-occurrence matching subproblem

**The promised physical counting problem above is approximation-equivalent to counting perfect matchings of general graphs via polynomial-time relative-approximation oracle reductions.** Moreover, an instance whose normalized matching graph is bipartite admits a fully polynomial randomized approximation scheme. The latter is a testable restriction, not a consequence of the physical two-occurrence promise.

**Lower reduction.** The perfect-matching incidence equations and unique prefix bits in the previous section did not use a bipartition. Give each edge of any undirected simple graph one variable, order its incident edges independently at each vertex, and use the same prefix-constraint formula. The same signed compiler and occurrence argument apply, with one physical subset per perfect matching. In particular take a triangle with one additional leaf adjacent to a triangle vertex. It has exactly one perfect matching; its compiled instance has 204 columns, obeys the two-occurrence bound, is satisfiable, and its actual normalized graph is nonbipartite (checked below). Thus even a feasible bounded-run instance can fail the bipartite test.

**Upper reduction by cardinality, without subtracting estimates.** Let $G$ be the normalized graph with all zero-demand vertices deleted, $n$ vertices remaining, and $U$ its optional vertices. Write $a_t$ for the number of matchings of exactly $t$ edges saturating all required vertices. For each $0\le t\le \lfloor n/2\rfloor$ with $k=n-2t\le |U|$, add $k$ new vertices, each adjacent to every vertex in $U$ and with no edges to each other. In any perfect matching of this enlarged graph, exactly those $k$ optional vertices matched to new vertices are unmatched in its restriction to $G$. Conversely, each matching counted by $a_t$ extends in exactly $k!$ ways, by bijecting its unmatched vertices with the new vertices. Thus the enlarged perfect matching count is $k!a_t$. The answer is $2^f\sum_t a_t$. Parallel edges may be made simple for an unweighted perfect matching oracle: replace each edge $uv$ by a private path $u-a-b-v$; its internal vertices are matched either to each other or both to the endpoints. This is a bijection, not an interpolation. The graph size, number of queries and bit lengths of the factorial factors are polynomial. Check zero terms by ordinary matching, amplify each nonzero estimate to failure probability at most $\delta/(n+1)$, divide by the exact factors, and sum. On simultaneous success, every term and hence the sum has the same relative-error guarantee. This upper reduction does not identify a general-graph approximation scheme.

**Bipartite case.** If the normalized graph has sides $L,R$, a size-$t$ matching leaves exactly $k_L=|L|-t$ unmatched on the left and $k_R=|R|-t$ on the right. Add $k_L$ vertices on the right adjacent to all optional left vertices, and $k_R$ on the left adjacent to all optional right vertices, with no edges between new vertices. Omit an impossible stratum if either side lacks enough optional vertices. Each matching has exactly $k_L!k_R!$ extensions; the two augmented sides are equal in size. The path replacement above preserves bipartiteness, or encode parallel edges by matrix entry multiplicities. Apply the [Jerrum–Sinclair–Vigoda permanent approximation scheme](https://people.eecs.berkeley.edu/~sinclair/perm2.pdf) to each nonzero stratum. Exact counting hardness from the earlier bipartite **input** construction alone should not be read as a claim about whether its **normalized output** graph is bipartite. This subsection establishes the approximation result conditional on the latter, and shows why general inputs cannot all use it directly.

**Checks.** Through five vertices, all 1,099 undirected simple graphs compiled into the promise and matched independent perfect-matching enumeration; 38 had a perfect matching, and 19 of those produced a nonbipartite normalized graph. Independent edge-subset enumeration checked all cardinalities and choices of required vertices for 101,522 general and 6,994 bipartite padding comparisons. Tests check exact multiplicities, not empirical accuracy of an approximation scheme. The conclusions concern a prescribed-carry subproblem, not P vs NP.

<details>
<summary>Executable checks (append to the previous JavaScript block)</summary>

~~~js

const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
const edgesOf=n=>Array.from({length:n},(_,a)=>Array.from({length:n-a-1},(_,i)=>[a,a+i+1])).flat();
const maskEdges=(E,z)=>E.filter((_,i)=>z>>i&1);
const factorial=k=>{let f=1;for(let i=2;i<=k;i++)f*=i;return f};
function graphFormula(n,E){
 let varId=E.length,C=[];
 for(let a=0;a<n;a++){
  const es=E.flatMap(([u,v],k)=>u===a||v===a?[k]:[]);
  if(!es.length){C.push([[varId,0]],[[varId++,1]]);continue;}
  let s=-1;
  for(let i=0;i<es.length;i++){
   const q=[[es[i],0]];if(s>=0)q.push([s,0]);
   s=i===es.length-1?-1:varId++;
   if(s>=0)q.push([s,1]);C.push(q);
  }
 }
 return C;
}
// Brute original size histogram by independent edge-subset enumeration.
function histogram(n,E,need){
 const out=Array(n/2|0).concat(0).fill(0);
 for(let m=0;m<2**E.length;m++){
  let bits=0,k=0;for(let i=0;i<E.length;i++)if(m>>i&1){const [a,b]=E[i],e=(1<<a)|(1<<b);if(bits&e){k=-1;break;}bits|=e;k++;}
  if(k>=0&&(bits&need)===need)out[k]++;
 }
 return out;
}
// Different recursion for the enlarged perfect matching graph, edges distinguished.
function pm(n,E){
 const A=Array.from({length:n},()=>[]);for(const [a,b] of E){A[a].push(b);A[b].push(a);}
 const memo=new Map([[0,1]]);function go(state){
  if(memo.has(state))return memo.get(state);
  const a=31-Math.clz32(state&-state),rest=state^(1<<a);
  let num=0;for(const b of A[a])if(rest>>b&1)num+=go(rest^(1<<b));memo.set(state,num);return num;
 }
 return go((1<<n)-1);
}
function pad(n,E,need,t,color=null){
 const D=E.slice();let N=n,factor=1;
 for(let c=0;c<(color?2:1);c++){
  const V=Array.from({length:n},(_,a)=>a).filter(a=>!color||color[a]===c),k=color?V.length-t:n-2*t;
  const optional=V.filter(a=>!(need>>a&1));
  if(k<0||k>optional.length)return [0,1];
  for(let i=0;i<k;i++){for(const a of optional)D.push([a,N]);N++;}
  factor*=factorial(k);
 }
 return [pm(N,D),factor];
}
function isBipartite(M){
 const adj=M.need.map(()=>[]),col=M.need.map(()=>-1);
 for(const [a,b] of M.edges){adj[a].push(b);adj[b].push(a);}
 for(let i=0;i<col.length;i++)if(col[i]<0){
  col[i]=0;const todo=[i];
  for(const a of todo)for(const b of adj[a])if(col[b]===col[a])return false;
   else if(col[b]<0){col[b]=1-col[a];todo.push(b);}
 }
 return true;
}
let checkedPhysical=0,nonzero=0,nonBipartitePositive=0,paddedGeneral=0,paddedBipartite=0;
for(let n=1;n<=5;n++){
 const E0=edgesOf(n);
 for(let mask=0;mask<2**E0.length;mask++){
  const E=maskEdges(E0,mask),F=compileSigned(graphFormula(n,E)),M=matchify(normalize(F.W)),truth=pm(n,E);
  assert(M!==undefined,'two-occurrence promise');
  assert((M?countMatching(M)*2**M.free:0)===truth,'physical compilation');
  checkedPhysical++;nonzero+=Number(truth>0);nonBipartitePositive+=Number(truth>0&&M&&!isBipartite(M));
  for(let u=0;u<2**n;u++){
   const h=histogram(n,E,u);for(let t=0;t<h.length;t++){
    const [q,f]=pad(n,E,u,t);assert(q===h[t]*f,'general padding');paddedGeneral++;
   }
  }
 }
}
for(let n=1;n<=5;n++){
 const c=Array.from({length:n},(_,a)=>a%2),E0=edgesOf(n).filter(([a,b])=>c[a]!==c[b]);
 for(let m=0;m<2**E0.length;m++)for(let u=0;u<2**n;u++){
  const E=maskEdges(E0,m),h=histogram(n,E,u);
  for(let t=0;t<h.length;t++){const [q,f]=pad(n,E,u,t,c);assert(q===h[t]*f,'bipartite padding');paddedBipartite++;}
 }
}
const T=compileSigned(graphFormula(4,[[0,1],[1,2],[2,0],[0,3]])),M=matchify(normalize(T.W));
assert(M&&countMatching(M)*2**M.free===1&&!isBipartite(M),'triangle plus leaf witness');
print({checkedPhysical,nonzero,nonBipartitePositive,paddedGeneral,paddedBipartite,witnessColumns:T.T.length});

~~~

</details>


## One perfect-matching instance suffices

The preceding cardinality reduction is correct, but we can preserve the exact count in **one** simple undirected graph, with only linear-size overhead after normalization. This also yields an FPRAS for the entire promised two-occurrence subproblem, not just its bipartite part: the general-graph perfect-matching FPRAS was given in [OpenAI's September 2026 manuscript](https://github.com/openai/math/tree/main/preprints/A-Fully-Polynomial-Randomized-Approximation-Scheme-for-Perfect-Matchings-in-General-Graphs-September-23-2026), with a [simplified proof by Liu and Meng, Theorem 1.1](https://arxiv.org/html/2610.26803v1). This is an application of their result, not a new general-graph FPRAS.

**Optional vertices, with no factorial overcount.** Let $G$ have $n$ vertices and optional set $U=\{u_1,\ldots,u_m\}$. Remove parallel edges as above using private length-three paths, all their internal vertices required; this preserves the parity of $n$ and the distinction between parallel edge labels. If $m=0$, the resulting graph already encodes the required perfect matchings. Otherwise add a chain of $m$ disjoint triangles. Triangle $i$ has a left vertex, a terminal, and a right vertex. Join right $i$ to left $i+1$ by a single bridge, and join terminal $i$ to $u_i$. There is no outgoing bridge at the right end. At the left end attach a pendant vertex to left 1 if $n+m$ is odd; its edge is forced in any perfect matching. The use of a triangle to express odd parity is standard in [parity matchgates](https://homepages.inf.ed.ac.uk/hguo/papers/ParityHP.pdf); here it ensures a unique completion of each original matching.

For any matching of $G$ saturating its required vertices, let $y_i=1$ precisely when $u_i$ is unmatched inside $G$. Then those and only those $u_i$ use their terminal edges. Write $x_i$ for the bit choosing bridge $i$, with $x_m=0$ and $x_0=(n+m)\bmod 2$ set by the pendant. Within a triangle the port bits obey $x_{i-1}+y_i+x_i\equiv1\pmod 2$: if one vertex is used externally the remaining two have exactly one pairing, and if all three are used externally the empty matching is unique. The recurrence therefore determines every bridge and every triangle edge uniquely. It gives the stipulated $x_m=0$ because $\sum_i y_i\equiv n\pmod 2$ for every matching of $G$ saturating all required vertices. Conversely, restricting a perfect matching of the augmented graph to its original choices gives a matching saturating precisely the required condition, and the same recurrence precludes multiple extensions. The length-three paths are decoded before taking this restriction.

The normalized physical count also contains the factor $2^f$ for independent free bits. Add $f$ disjoint four-cycles, each with exactly two perfect matchings, to incorporate that factor bijectively. An inconsistent normalization maps to a fixed graph with no perfect matching; an empty residual graph needs no padding. All overhead is linear in vertices, edges, and free bits. Thus the upper reduction is parsimonious, as is the previously checked reverse reduction from general simple graphs. A single call to the general FPRAS keeps the same relative error and confidence without amplifying separate cardinality estimates. Exact #P-completeness remains; this changes neither exact tractability nor the complexity of P vs NP.

**Checks.** Independent edge-subset enumeration and perfect-matching recursion agreed for all 33,867 pairs of simple graphs through five vertices and required vertex subsets (including the empty graph), plus 800 labeled multigraph cases. Independently checked 16,380 boundary/port patterns for triangle chains of lengths 1 through 12.

<details>
<summary>Executable checks (append to the two preceding blocks)</summary>

~~~js
function chain(n,E,need){
 if(E.some(([a,b])=>a===b))throw Error('loops must not be present');
 const U=Array.from({length:n},(_,i)=>i).filter(i=>!(need>>i&1));
 const D=[];let N=n;
 // Preserve distinguishable parallel edges via dedicated two-vertex paths.
 const multiplicity=new Map();
 for(const [a,b] of E){const key=[Math.min(a,b),Math.max(a,b)].join(':');multiplicity.set(key,(multiplicity.get(key)||0)+1);}
 for(const [a,b] of E){
  const key=[Math.min(a,b),Math.max(a,b)].join(':');
  if(multiplicity.get(key)===1)D.push([a,b]);
  else {const p=N++,q=N++;D.push([a,p],[p,q],[q,b]);}
 }
 if(!U.length)return [N,D];
 let right=-1;
 U.forEach((v,i)=>{
  const left=N++,port=N++,r=N++;
  D.push([left,port],[left,r],[port,r],[v,port]);
  if(i)D.push([right,left]);
  else if((n+U.length)%2)D.push([N++,left]);
  right=r;
 });
 return [N,D];
}
let exhaustiveChain=0,parallelChain=0,portCases=0;
for(let n=0;n<=5;n++){
 const E0=edgesOf(n);
 for(let m=0;m<2**E0.length;m++){
  const E=maskEdges(E0,m);
  for(let need=0;need<2**n;need++){
   const [N,D]=chain(n,E,need),value=histogram(n,E,need).reduce((a,b)=>a+b,0);
   assert(pm(N,D)===value,'one-call simple reduction');exhaustiveChain++;
  }
 }
}
for(let j=0;j<800;j++){
 const n=2+rng(4),E0=edgesOf(n),E=[];
 for(let c=rng(9);c;c--)E.push(E0[rng(E0.length)]);
 const need=rng(2**n),[N,D]=chain(n,E,need),value=histogram(n,E,need).reduce((a,b)=>a+b,0);
 assert(N<31,'test bit bound');assert(pm(N,D)===value,'one-call parallel reduction');parallelChain++;
}
for(let m=1;m<=12;m++)for(let y=0;y<2**m;y++)for(let b=0;b<=1;b++){
 // Independent terminal test: count compatible transfer paths.
 let dp=[1-b,b],pop=0;
 for(let i=0;i<m;i++){
  const used=y>>i&1;pop+=used;
  dp=[dp[(1-used)],dp[used]];
 }
 assert(dp[0]===Number(pop%2===((m+b)%2)),'chain boundary signature');portCases++;
}
print({exhaustiveChain,parallelChain,portCases});
~~~

</details>

## Three normalized occurrences already give hardness

**For a supplied profile of maximum run length two, with every switch slot offered, allowing three surviving literal positions per normalized free representative makes feasibility NP-complete and exact counting #P-complete under parsimonious reductions.** Thus the decision threshold is sharp between two and three **after** the fixed-column and parity normalization, even in the physically compiled family. In the hard instances only zero runs branch; every representative of multiplicity three can be oriented so that all three occurrences are positive.

Start with the positive exact-one formula of arity at most three supplied by the [parsimonious circuit gadgets above](#parsimonious-counting-hardness-with-every-switch-slot-offered). Use the AND/NOT, pin, and negation gadgets described in the run-length-six counting construction, before its occurrence splitting; each accepting input has exactly one circuit-formula extension. For every variable $x$ with $k$ literal positions, replace them by separate copies $x_1,\ldots,x_k$. For $1\le i<k$, introduce a fresh $p_i$ and put in the two **binary** exact-one clauses
$$
x_i+p_i=1,\qquad x_{i+1}+p_i=1.
$$
They enforce equality and fix $p_i=1-x_i$ uniquely. Each copy occurs once in an original row and in at most two binary ties; the tie auxiliaries occur twice. If a declared variable has no position at all, substitute a private binary clause $x+y=1$ with a fresh $y$ so both original choices still contribute once. Splitting operates on literal positions, so repeated variables in a source clause cause no ambiguity.

Apply the signed physical compiler of the two-occurrence section, which accepts positive clauses of sizes one, two, and three as a special case. It realizes each clause with an anchored strip of length determined by its arity, and each variable with its own first-slot chain. Each intervening $J$ transfer has a unique completion for any two boundary bits. Thus this composition preserves counts, not just feasibility.

The abstract occurrence bound alone would not establish the physical promise. In the **actual normalized word**, all first-slot copies of a split variable form just its own parity representative. In each $J$ transfer the two appearances of a boundary representative cancel as a complementary pair; it therefore has no extra surviving literal position there. A strip's internal edge representatives connect only adjacent second-slot ports and have at most two positions, while the anchors pin its endpoints. No auxiliary of a transfer has more than two surviving positions. The only possible multiplicity-three representatives are consequently the split-variable chains with three source appearances. Those positions share one sign up to the choice of orientation of their representative, because the clauses use positive literals and no sign-changing column is inserted along such a chain. All numerical blocks are still `001` or `01`; the longest target run is two. The construction uses a linear number of columns in the explicit clause list.

Verification of a selected edge subset gives membership in NP and #P; checking the normalization promise is polynomial. The existing two-occurrence matching reduction gives polynomial feasibility and the known approximation scheme there. An FPRAS valid for the three-occurrence counts would imply NP = RP: under the parsimonious reduction, query it on circuits with successive input bits fixed, implement the prefix by hardwired bits, amplify the estimates' success probabilities so all polynomially many prefix tests are simultaneously correct with probability at least $3/4$, and verify the resulting input on the original circuit. A zero estimate versus a positive one distinguishes empty and nonempty branches on the success event. This is a conditional obstruction, not a separation claim or a result for the unprofiled model.

**Checks.** Compared count and verified the literal-position bound on 320 small positive formulas (including mixed arities, repeated source positions and unused variables), 72 independently evaluated Boolean circuits, and a 1,000-occurrence source-variable stress test (50,986 columns and 998 multiplicity-three representatives). Also compared four cases directly against the actual integer weights and supplied boundary carries (112,125 states in the search). The counts and chain-representative identities agreed in every tested case.

<details>
<summary>Executable checks</summary>

Use `normalize`, `compileSigned`, and `fromSums` from the two-occurrence section, and `eoCircuit` from the run-length-six counting construction. Append the following to those function definitions.

~~~js
function splitThree(n,C){
 const copies=Array.from({length:n},()=>[]);let m=0;
 const Z=C.map(q=>q.map(v=>(copies[v].push(m),[m++,0])));
 for(const a of copies){
  if(!a.length){Z.push([[m++,0],[m++,0]]);continue;}
  for(let j=1;j<a.length;j++){
   const p=m++;
   Z.push([[a[j-1],0],[p,0]],[[a[j],0],[p,0]]);
  }
 }
 return Z;
}
function reduced(F){
 if(!F.ok)return null;
 const pos=new Map(), canceled=new Set(), C=[];
 for(const raw of F.clauses){
  let d=1,q=[];
  for(const [v,s] of raw){
   if(v===F.K){d-=s;continue;}
   const j=q.findIndex(([u,t])=>u===v&&s!==t);
   if(j<0)q.push([v,s]);else{q.splice(j,1);d--;canceled.add(v);}
  }
  for(const [v] of q)pos.set(v,(pos.get(v)||0)+1);
  C.push([d,q]);
 }
 return {C,pos,f:F.free+[...canceled].filter(v=>!pos.has(v)).length};
}
function normalizedCount(R){
 const variables=[...R.pos.keys()];
 function go(V){
  let changed=true;
  while(changed){
   changed=false;
   for(const [d,q] of R.C){
    let s=0;const todo=[];
    for(const [v,t] of q)if(V.has(v))s+=V.get(v)^t;else todo.push([v,t]);
    if(s>d||s+todo.length<d)return 0;
    if(todo.length&&(s===d||s+todo.length===d)){
     const b=Number(s!==d);
     for(const [v,t] of todo){
      if(V.has(v)&&V.get(v)!==(b^t))return 0;
      V.set(v,b^t);changed=true;
     }
    }
   }
  }
  const v=variables.find(v=>!V.has(v));
  return v===undefined ? 1 : go(new Map([...V,[v,0]]))+go(new Map([...V,[v,1]]));
 }
 return go(new Map())*2**R.f;
}
function verify(n,C,want){
 const Z=splitThree(n,C),F=compileSigned(Z),D=normalize(F.W),R=reduced(D);
 if(!R)throw Error('compiler affine contradiction');
 const q=Z.flat(),p=D.clauses.slice(0,q.length),a=new Map(),b=new Map(),occ=new Map();
 for(let i=0;i<q.length;i++){
  const [v,s]=q[i],[r,t]=p[i][0];
  occ.set(v,(occ.get(v)||0)+1);
  if(r===D.K||s!==0)throw Error('unexpected port');
  if(a.has(v)&&(a.get(v)[0]!==r||a.get(v)[1]!==t))throw Error('split variable chain');
  if(b.has(r)&&b.get(r)!==v)throw Error('distinct chains merged');
  a.set(v,[r,t]);b.set(r,v);
 }
 let max=0,three=0;
 for(const [r,k] of R.pos){max=Math.max(max,k);three+=k===3;if(k>3||k===3&&!b.has(r))throw Error('normalized bound');}
 for(const [v,[r]] of a)if(R.pos.get(r)!==occ.get(v))throw Error('normalized count differs');
 if(want!==null&&normalizedCount(R)!==want)throw Error('count mismatch');
 return {F,max,three};
}
let seed=981022;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let sat=0,withThree=0,maxCols=0,sum=0;
for(let j=0;j<320;j++){
 const n=1+rng(7),C=Array.from({length:rng(10)},()=>Array.from({length:1+rng(3)},()=>rng(n)));
 let want=0;
 for(let x=0;x<2**n;x++)if(C.every(q=>q.reduce((s,v)=>s+(x>>v&1),0)===1))want++;
 const r=verify(n,C,want);sat+=want>0;withThree+=r.three>0;sum+=want;maxCols=Math.max(maxCols,r.F.T.length);
}
let accepts=0,circuitMax=0;
for(let j=0;j<72;j++){
 const n=1+rng(5),G=Array.from({length:rng(5)},(_,i)=>[rng(2)?'N':'A',rng(n+i),rng(n+i)]);
 const o=rng(n+G.length);let want=0;
 for(let x=0;x<2**n;x++){
  const w=Array.from({length:n},(_,i)=>x>>i&1);
  for(const [op,a,b] of G)w.push(op==='N'?1-w[a]:w[a]&w[b]);
  want+=w[o];
 }
 const [m,C]=eoCircuit(n,G,o),r=verify(m,C,want);accepts+=want;circuitMax=Math.max(circuitMax,r.F.T.length);
}
print({positiveFormulas:320,sat,withThree,solutions:sum,maxCols,circuits:72,accepts,circuitMax});
let numericalNodes=0;
for(const [n,C,want] of [[1,[],2],[1,[[0]],1],[1,[[0,0]],0],[2,[[0,1]],2]]){
 const q=fromSums(verify(n,C,want).F);
 if(q.count!==want)throw Error('actual integer mismatch');
 numericalNodes+=q.nodes;
}
const stress=verify(1,Array.from({length:1000},()=>[0]),null);
if(stress.max!==3||stress.three!==998)throw Error('stress');
print({integerChecks:4,numericalNodes,stressColumns:stress.F.T.length});
~~~

</details>

## When many three-occurrence variables still have a small interface

**With a supplied profile of maximum run length two, feasibility and witness recovery take $2^{w+1}\operatorname{poly}(N)$ time given an elimination order of width $w$ for the interaction graph below. The same parameter gives a randomized relative approximation for the count in $2^{O(w)}\operatorname{poly}(N,1/\varepsilon,\log(1/\delta))$ time.** This does not require the number of variables with more than two occurrences to be bounded. The construction works for any multiplicity, by treating all variables above two in the same way.

**Separate the matching blocks.** Normalize to residual signed exact-one rows, whose demands are zero or one; reject an inconsistent normalization or a negative demand. Let $H$ be the surviving representatives with at least three literal positions. Make one vertex per row and join two rows when they share a representative outside $H$. A representative outside $H$ which survives in any row belongs to a unique component, including the case of two positions in one row. Representatives absent from all residual rows give the same global factor $2^f$ as before; they are not duplicated by this partition. For each row component $B$, let $S_B$ be the set of members of $H$ that occur in it. Set
$$
g_B(\alpha)=\#\{\text{assignments to the low-occurrence variables of }B
\text{ satisfying }B\text{ when }H|_{S_B}=\alpha\}.
$$
Each table entry is a two-occurrence matching problem: substitute the chosen literals, subtract their true positions from the row demand, reject negative demand, then use the earlier matching construction with the new zero- and one-demand rows. In particular, assigning a representative once still subtracts **every** true position, including repeated positions within a row. The count is exactly $2^f\sum_{a\in\{0,1\}^H}\prod_B g_B(a|_{S_B})$: conditional on $a$, low-occurrence variables in different blocks are disjoint.

**Eliminate only the interface.** Make each $S_B$ a clique on $H$. For a supplied elimination order, its width is the largest number of remaining neighbors of a vertex when its remaining neighbors are filled into a clique and it is deleted. Every initial scope has size at most $w+1$. Standard [bucket elimination](https://doi.org/10.1016/S0004-3702(99)00059-4) contracts the nonnegative tables using at most $2^{w+1}\operatorname{poly}(N)$ arithmetic operations: multiply the tables touching the next variable, sum over its bit, and return the resulting table on its remaining neighbors. For feasibility use AND/OR and local matching decisions; retain a choice at each elimination for traceback and use a local matching witness in each block. This is a fixed-parameter bound given a width certificate, not a claim that finding the best order is easy.

For approximate counting, if there are $m$ blocks and $T$ table entries, request each local count with relative tolerance $\varepsilon/(3\max(1,m))$ and failure probability at most $\delta/\max(1,T)$, for $0<\varepsilon,\delta<1$. Decide local zeros exactly. Use the single perfect-matching reduction and known general matching FPRAS of the preceding section for positive entries. On simultaneous success, every product differs by factors between $(1-\varepsilon/(3m))^m$ and $(1+\varepsilon/(3m))^m$ when $m>0$, hence by at most the desired $1\pm\varepsilon$; nonnegative summation preserves those bounds, with the no-block case exact. Retaining rational table values uses at most polynomial bit complexity in the total table size and input precision: each expression is a sum of products containing at most one entry per original factor, so a common denominator can be bounded by the product of all input-entry denominators. In particular constant $w$ gives an FPRAS, but exact counting is already #P-hard at an empty interface. The standard elimination step is not the novelty; the matching-block contraction is what permits large internal components.

**The distinction occurs on actual physical profiles.** For $k\ge3$ form positive rows $E(x_i,x_{i+1},u_i)$ cyclically and $E(x_i,v_i)$ for each $i$, with private $u_i,v_i$. Each $x_i$ occurs three times. Each independent set of the cycle specifies which $x_i$ are true and fixes all private variables uniquely. After the same physical compilation and parity normalization, low representatives from a clause strip stay inside that strip, transfers do not link strips through any low representative, and $u_i,v_i$ are private. Consequently only the adjacent pairs $\{x_i,x_{i+1}\}$ are nonsingleton scopes. The interface is a single connected cycle of width two for arbitrary $k$, not a union of isolated copies. Its count is $F_{k-1}+F_{k+1}$ for Fibonacci numbers $F_0=0,F_1=1$, obtained by splitting on whether a distinguished cycle vertex is chosen. Sequential enumeration would branch on all $k$ interface variables, while elimination uses tables of at most eight entries.

**Checks.** Exact table contraction agreed with brute force on 1,250 small signed systems (27,338 assignments after normalization; 506 systems had both high- and low-occurrence representatives). In 20 small compiled cycles and a compiled cycle with 1,000 high-occurrence representatives, checked the actual normalized scopes, width, and Fibonacci count. The latter used 59,020 physical columns, 9,002 initial table entries and returned a 209-digit count. The executable check uses exact enumerative matching on the small blocks; it does not benchmark the FPRAS.

<details>
<summary>Executable checks</summary>

Use `normalize`, `compileSigned`, `matchify`, and `countMatching` from the two-occurrence section and `reduced` from the three-occurrence section. Then run the following.

~~~js
function blockFactors(R){
 const N=R.C.length,p=Array.from({length:N},(_,i)=>i),first=new Map(),parts=new Map();
 function root(i){while(i!==p[i]){p[i]=p[p[i]];i=p[i];}return i;}
 R.C.forEach(([,q],i)=>{for(const [v] of q)if(R.pos.get(v)<=2){
  if(first.has(v))p[root(i)]=root(first.get(v));else first.set(v,i);
 }});
 R.C.forEach((row,i)=>{const j=root(i);if(!parts.has(j))parts.set(j,[]);parts.get(j).push(row);});
 return [...parts.values()].map(B=>{
  const scope=[...new Set(B.flatMap(([,q])=>q.filter(([v])=>R.pos.get(v)>2).map(([v])=>v)))];
  const idx=new Map(scope.map((v,i)=>[v,i])),val=[];
  const low=new Map();let label=0;
  for(let m=0;m<2**scope.length;m++){
   let bad=false;const clauses=B.map(([d,q])=>{
    const row=[];
    for(const [v,t] of q)if(idx.has(v))d-=((m>>idx.get(v))&1)^t;
    else{if(!low.has(v))low.set(v,label++);row.push([low.get(v),t]);}
    if(d<0)bad=true;
    return {d,row};
   });
   if(bad){val.push(0n);continue;}
   const C=clauses.map(({d,row})=>d===0?[[label,1],...row]:row);
   const G=matchify({ok:true,K:label,free:0,clauses:C});
   if(G===undefined)throw Error('not a low block');
   val.push(G===null?0n:BigInt(countMatching(G))*2n**BigInt(G.free));
  }
  return {scope,val};
 });
}
function eliminate(F,order,free){
 const tables=new Map(),buckets=new Map(order.map(v=>[v,new Set()]));let id=0,constant=2n**BigInt(free),width=0;
 function add(t){
  if(!t.scope.length){constant*=t.val[0];return;}
  tables.set(id,t);
  for(const v of t.scope)buckets.get(v).add(id);
  id++;
 }
 F.forEach(add);
 for(const v of order){
  const input=[];
  for(const i of buckets.get(v)){
   const t=tables.get(i);input.push(t);tables.delete(i);
   for(const u of t.scope)if(u!==v)buckets.get(u).delete(i);
  }
  buckets.get(v).clear();
  const scope=[...new Set(input.flatMap(t=>t.scope).filter(u=>u!==v))];
  width=Math.max(width,scope.length);
  const idx=new Map(scope.map((u,j)=>[u,j])),V=[];
  const maps=input.map(t=>t.scope.map(u=>u===v?-1:idx.get(u)));
  for(let a=0;a<2**scope.length;a++){
   let sum=0n;
   for(let b=0;b<2;b++){
    let d=1n;
    input.forEach((t,k)=>{
     let u=0;
     maps[k].forEach((j,l)=>{u+=((j<0?b:(a>>j)&1)<<l);});
     d*=t.val[u];
    });
    sum+=d;
   }
   V.push(sum);
  }
  add({scope,val:V});
 }
 if(tables.size)throw Error('missed variable');
 return {constant,width};
}
function brute(R){
 const vs=[...R.pos.keys()],idx=new Map(vs.map((v,i)=>[v,i]));
 let s=0n;
 for(let a=0;a<2**vs.length;a++)if(R.C.every(([d,q])=>q.reduce((n,[v,t])=>n+(((a>>idx.get(v))&1)^t),0)===d))s++;
 return s*2n**BigInt(R.f);
}
let z=5214701;
function rand(n){z=(Math.imul(z,1664525)+1013904223)>>>0;return (z>>>9)%n;}
let nonzero=0,mixed=0,assignments=0;
for(let j=0;j<1250;j++){
 const n=1+rand(8),C=Array.from({length:1+rand(12)},()=>Array.from({length:rand(4)},()=>[rand(n+1),rand(2)]));
 const R=reduced({ok:true,K:n,free:0,clauses:C}),T=blockFactors(R),H=[...R.pos].filter(([,k])=>k>2).map(([v])=>v);
 const r=eliminate(T,H,R.f),want=brute(R);
 if(r.constant!==want)throw Error('decomposition mismatch');
 nonzero+=want>0n;assignments+=2**R.pos.size;
 mixed+=H.length>0&&H.length<R.pos.size;
}
function cycle(k){
 const C=[];
 for(let i=0;i<k;i++)C.push([[i,0],[(i+1)%k,0],[k+i,0]],[[i,0],[2*k+i,0]]);
 const F=compileSigned(C),D=normalize(F.W),R=reduced(D),T=blockFactors(R),H=[];
 for(let i=0;i<k;i++)H.push(D.clauses[5*i][0][0]);
 const index=new Map(H.map((v,i)=>[v,i]));
 if(index.size!==k||[...R.pos].filter(([,d])=>d>2).length!==k||H.some(v=>R.pos.get(v)!==3))throw Error('wrong heavy vertices');
 let edges=0;
 for(const {scope:q} of T){
  if(q.length>2||q.some(v=>!index.has(v)))throw Error('wrong scope');
  if(q.length===2){
   const d=Math.abs(index.get(q[0])-index.get(q[1]));
   if(d!==1&&d!==k-1)throw Error('wrong cycle adjacency');
   edges++;
  }
 }
 if(edges!==k)throw Error('wrong edges');
 const r=eliminate(T,H,R.f);
 function fib(i){let a=0n,b=1n;while(i--)[a,b]=[b,a+b];return a;}
 if(r.width!==2||r.constant!==fib(k-1)+fib(k+1))throw Error('wrong cycle count');
 return {k,columns:F.T.length,cells:T.reduce((s,t)=>s+t.val.length,0),digits:r.constant.toString().length};
}
const small=Array.from({length:20},(_,i)=>cycle(i+3));
print({formulas:1250,nonzero,mixed,assignments,physicalCycles:small.length,stress:cycle(1000)});
~~~

</details>

## Alternating targets without rebuilding the original cycle

**Every single-cycle instance with an arbitrary target bit word and any prescribed subset of its numerical carries has a parsimonious unprofiled reduction to a strictly alternating target by subdividing just one selection edge.** All original columns keep their numerical and cyclic orders. After contraction the solution bijection keeps every old edge bit and every old numerical carry. There are at most $17N+8$ columns for $N\ge3$ original columns. The emitted weights are distinct and below the target. This is a structure-preserving compiler, not a new general hardness theorem for alternating targets: [Note 01](01-alternating-target.md) already proves that hardness with a different compiler.

**Two independent bits at one insertion.** Number the $k$ new consecutive numerical columns from zero and traverse them in a permutation $p$ on the subdivided selection path. Its local solution conditions are the arithmetic carries $(c,d)$ before and after the numerical block, and the terminal selection bits $(l,r)$ of the path. For a path-edge word $e_0,\ldots,e_k$, its local contribution is
$$
\sum_{j=0}^{k-1}2^{p_j}(e_j+e_{j+1})=U+2^k d-c,
\qquad(e_0,e_k)=(l,r).
$$
A block is *transparent* if it realizes $l=r$ and each admitted $(c,d,l,r)$ has exactly one path word. The six-column carry pins above and the arithmetic-only identities in Note 01 do not themselves give arbitrary alternating insertions on an intact cycle. The missing primitive is a path that transmits **both** bits: $c=d$ and $l=r$, independently, with one completion each.

All starts and ends below refer to least-to-most-significant bit order. For each of the following templates the local target alternates; the table gives its first bit, the traversal, and **every** accepted path word. A blank signal is forbidden. Complementing the target and all selection bits sends $(c,d,l,r)$ to $(1-c,1-d,1-l,1-r)$, so it supplies the other start bit and (for pins) the other pinned value.

| Template | Start | Path order | Accepted $(c,l;\;e_0\ldots e_k)$, with $d=c,r=l$ |
|---|---:|---|---|
| even pin (previous) | 0 | $(1,2,5,4,0,3)$ | $(0,0;0110000),(0,1;1100111)$ |
| odd pin, aligned | 0 | $(1,2,5,6,4,0,3)$ | $(0,0;01100000),(0,1;11000111)$ |
| odd pin, opposite | 0 | $(1,0,3,4,2,5,8,7,6)$ | $(1,0;0010001100),(1,1;1100010111)$ |
| even two-bit wire | 0 | $(2,3,5,0,6,1,7,4)$ | $(0,0;001000100),(0,1;111110001),(1,0;011101110),(1,1;100011111)$ |
| odd two-bit wire | 0 | $(1,6,3,0,4,7,8,5,2)$ | $(0,0;0001110000),(0,1;1111100001),(1,0;0001001100),(1,1;1111011001)$ |

The tables can be verified just by the displayed weighted equation over all $2^{k+1}$ path words and four carry pairs. In particular no block conditions one wire bit on the other. The odd pinned blocks compose to give either even pinned orientation: first use the odd pin with the desired start and carry, then the odd pin starting at the other bit with the same carry. This costs $7+9=16$ columns, transmits both terminals identically and is still alternating.

**Compile.** At a numerical boundary following target bit $b$ and preceding target bit $b'$, the insert must start at $1-b$ and end at $1-b'$. Its length must be odd when $b=b'$ and even otherwise. If the boundary is prescribed, insert the corresponding pinned template (possibly the pair just described). If the boundary is not prescribed, equal neighbors get the odd wire and different neighbors need no insertion. To start the full target at zero when the old first bit is one, prepend an odd start-zero pin for carry zero. To end at one when the old end is zero, append an odd start-one pin for carry zero. Put all new paths on one old selection edge in the numerical order of the blocks. No new paths touch any other old edge.

Every inserted path transmits its selection bit unchanged. Every unchecked numerical boundary transmits its old carry unchanged; the pins enforce the old prescribed boundaries. Thus expanding the old subdivided edge and the old carry list gives exactly one solution, and no augmented solution can collapse to anything else. The boundary pins preserve the usual endpoint carries zero. The local equations justify both directions even though numerical order and selection order are generally different. The construction imposes no extra within-run slot restrictions; if an original instance also had arbitrary allowed-slot lists, those are not encoded by this claim.

Finally append the even start-zero wire at the highest end; this preserves the alternating target and is allowed by the same bijection. In that last eight-column block the two highest vertices are not adjacent in its path and neither is a path endpoint. So the full cycle omits their pair, and every weight is at most $2^{M-1}+2^{M-3}<2(2^M-1)/3$ for the final even width $M\ge 8$. Distinct weights follow from a simple cycle on distinct indices. The width is at most $N+16(N-1)+7+9+8=17N+8$. A limitation of this compiler: it does not preserve the uncontracted carry graph or its planarity/width. The old normalized occurrence promise can be read on the contracted annotated instance, not inferred merely from the raw alternating target.

**Checks.** Enumerated all local orders up to reversal through nine columns (204,556 orders over lengths two through nine); the odd two-bit wire first appeared at nine. Checked 800 physical small instances with partial carry prescriptions (124,600 original subsets, 170 extensions checked as actual augmented integer sums). For ten small instances, including eight zero-count cases, independent meet-in-the-middle search over the *unprofiled* weights found exactly the prescribed original counts (46,208 half-subsets).

<details>
<summary>Executable search and unprofiled compiler tests</summary>

~~~js
function oracle(p,U){
 const n=p.length,pow=p.map(i=>1<<i),e=1<<n,cnt=new Uint8Array(16),words=[];
 for(let m=0;m<2**(n+1);m++){
  let s=0;for(let i=0;i<n;i++)s+=pow[i]*(((m>>i)&1)+((m>>(i+1))&1));
  for(let c=0;c<2;c++)for(let d=0;d<2;d++)if(s===U+e*d-c){
   const l=m&1,r=(m>>n)&1;cnt[8*c+4*d+2*l+r]++;words.push([c,d,l,r,[...Array(n+1)].map((_,i)=>(m>>i)&1).join('')]);
  }
 }
 return {cnt,words};
}
function search(max){
 const first={};const out=[];
 for(let n=2;n<=max;n++){
  let visited=0;const len=1<<n,evenTarget=Array.from({length:n},(_,i)=>i%2?(1<<i):0).reduce((a,b)=>a+b,0),U=[evenTarget,len-1-evenTarget];
  const p=Array(n).fill(0),table=new Uint8Array(2*len),sum=new Int32Array(2**(n-1));
  function rec(i,mask){
   if(i<n){for(let j=0;j<n;j++)if(!(mask>>j&1)){p[i]=j;rec(i+1,mask|(1<<j));}return;}
   if(p[0]>p[n-1])return;
   visited++;sum[0]=0;
   let a=1;for(let j=0;j<n-1;j++){
    const w=(1<<p[j])+(1<<p[j+1]);
    for(let k=0;k<a;k++)sum[a+k]=sum[k]+w;
    a*=2;
   }
   table.fill(0);for(const q of sum)table[q]++;
   for(let start=0;start<2;start++){
    const c=new Uint8Array(16);let nsol=0;
    for(let j=0;j<16;j++){
     const x=U[start]+len*((j>>2)&1)-((j>>3)&1)-((j>>1)&1)*(1<<p[0])-(j&1)*(1<<p[n-1]);
     c[j]=x>=0&&x<table.length?table[x]:0;
     nsol+=c[j];
    }
    const kind=nsol===4&&c[0]===1&&c[3]===1&&c[12]===1&&c[15]===1?"wire":
      nsol===2&&c[0]===1&&c[3]===1?"pin0":
      nsol===2&&c[12]===1&&c[15]===1?"pin1":null;
    const k=kind+":"+start+":"+(n%2);
    if(kind&&!first[k])first[k]={n,start,kind,p:[...p],U:U[start],rows:oracle(p,U[start]).words};
   }
  }
  rec(0,0);out.push({n,visited});
 }
 return {first,out};
}
print(search(9));
const W9=[1,6,3,0,4,7,8,5,2],W8=[2,3,5,0,6,1,7,4];
const P6=[1,2,5,4,0,3],P7=[1,2,5,6,4,0,3],P9=[1,0,3,4,2,5,8,7,6];
function pinParts(s,odd,c){
 const part=(s,p)=>({s,p,pin:c});
 if(odd)return [part(s,s===c?P7:P9)];
 if(s===c)return [part(s,P6)];
 return [part(s,P9),part(1-s,P7)];
}
function lift(T,O,P){
 const N=T.length,bits=[],blocks=[],index=[];
 function add(part){
  const {s,p,pin}=part,o=bits.length;
  p.forEach((_,i)=>bits.push(s^(i&1)));
  blocks.push({o,s,p,pin});
 }
 if(T[0])pinParts(0,1,0).forEach(add);
 for(let i=0;i<N;i++){
  if(i){
   const b=1-T[i-1],odd=Number(T[i-1]===T[i]);
   if(P[i]!==undefined)pinParts(b,odd,P[i]).forEach(add);
   else if(odd)add({s:b,p:W9,pin:null});
  }
  index.push(bits.length);bits.push(T[i]);
 }
 if(!T[N-1])pinParts(1,1,0).forEach(add);
 add({s:0,p:W8,pin:null});
 const walk=O.map(i=>index[i]).concat(blocks.flatMap(({o,p})=>p.map(i=>o+i)));
 if(bits.length%2||bits.some((b,i)=>b!==(i&1))||new Set(walk).size!==bits.length)throw Error('not alternating cycle');
 const top=walk.indexOf(bits.length-1);
 if([walk[(top+1)%walk.length],walk[(top+walk.length-1)%walk.length]].includes(bits.length-2))throw Error('largest pair');
 return {bits,walk,blocks,index};
}
function numeric(A,O){
 const w=O.map((i,k)=>(1n<<BigInt(i))+(1n<<BigInt(O[(k+1)%O.length])));
 const t=A.reduce((s,b,i)=>s+(BigInt(b)<<BigInt(i)),0n);
 return [w,t];
}
function oldWitness(T,O,P,a){
 const deg=Array(T.length).fill(0);
 O.forEach((v,i)=>{if((a>>i)&1){deg[v]++;deg[O[(i+1)%O.length]]++;}});
 let c=0;const cs=[0];
 for(let i=0;i<T.length;i++){
  const z=deg[i]+c-T[i];if(z!==0&&z!==2)return null;
  c=z/2;cs.push(c);
  if(P[i+1]!==undefined&&P[i+1]!==c)return null;
 }
 return c===0?cs:null;
}
function testLift(T,O,P){
 const N=T.length,L=lift(T,O,P),[w,t]=numeric(L.bits,L.walk);
 const rowMap=L.blocks.map(({p,s})=>oracle(p,p.reduce((a,_,i)=>a+((s^(i&1))<<i),0)).words);
 let sol=0;
 for(let a=0;a<2**N;a++){
  const cs=oldWitness(T,O,P,a);if(!cs)continue;sol++;
  const b=(a>>(N-1))&1, edges=O.map((_,i)=>(a>>i)&1);
  let split=edges.pop();
  if(split!==b)throw Error('split index');
  for(let j=0;j<L.blocks.length;j++){
   const {o}=L.blocks[j];
   let boundary=0;while(boundary<N&&L.index[boundary]<o)boundary++;
   const c=cs[boundary],rows=rowMap[j].filter(([x,y,l,r])=>x===c&&y===c&&l===b&&r===b);
   if(rows.length!==1)throw Error('bad internal completion');
   edges.push(...[...rows[0][4]].slice(0,-1).map(Number));
  }
  edges.push(b);
  if(edges.length!==w.length||new Set(w).size!==w.length||w.some(x=>x>=t)||
   w.reduce((s,v,i)=>s+(edges[i]?v:0n),0n)!==t)throw Error('integer extension mismatch');
 }
 return [sol,L.bits.length];
}
let seed=1174932;
function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let accepted=0,maxCols=0,assignments=0,positive=0;
for(let j=0;j<800;j++){
 const n=3+rng(7),O=Array.from({length:n},(_,i)=>i),T=O.map(()=>rng(2)),P={};
 for(let i=n-1;i>0;i--){const j=rng(i+1);[O[i],O[j]]=[O[j],O[i]];if(rng(3)===0)P[i]=rng(2);}
 const [s,K]=testLift(T,O,P);
 accepted+=s;positive+=s>0;maxCols=Math.max(maxCols,K);assignments+=2**n;
}
function mitm(w,t){
 const m=Math.floor(w.length/2),cache=new Map();
 function sums(a,b,s,visit){if(a===b){visit(s);return;}sums(a+1,b,s,visit);sums(a+1,b,s+w[a],visit);}
 sums(0,m,0n,s=>cache.set(s,(cache.get(s)||0)+1));
 let n=0;sums(m,w.length,0n,s=>{n+=cache.get(t-s)||0;});return n;
}
let exact=0,states=0,zeros=0;
for(const [T,P] of [
 [[0,1,0,1],{}], [[0,1,0,1],{1:1}], [[0,1,0,1],{1:0}],
 [[0,0,1],{}], [[0,0,1],{1:0}], [[0,0,1],{1:1}],
 [[1,0,1],{}], [[0,1,0],{}], [[0,1,1],{}], [[0,1,1],{2:1}],
 ]){
 const O=T.map((_,i)=>i),[s]=testLift(T,O,P),L=lift(T,O,P),[w,t]=numeric(L.bits,L.walk);
 if(w.length>32)throw Error('unexpected MITM load '+w.length);
 if(mitm(w,t)!==s)throw Error('unprofiled numerical count differs');
 exact++;zeros+=s===0;states+=2**Math.floor(w.length/2)+2**Math.ceil(w.length/2);
}
print({trials:800,assignments,accepted,positive,maxCols,exact,zeros,states});
~~~

</details>

## Alternating compilation with controlled treewidth

Let $G$ be the simple graph obtained by taking the union of the numerical path and the selection cycle on the original columns. One can choose the alternating compiler above so that its analogous graph $G'$ contains a subdivision of $G$ and satisfies
$$
\operatorname{tw}(G)\;\le\;\operatorname{tw}(G')\;\le\;
\max\{2\operatorname{tw}(G)+3,26\}.
$$
The reduction still uses at most $17N+8$ columns, subdivides one selection edge, and preserves each old solution and its carries. This compares the specified union graphs, not the exact cutwidth or the raw occurrence count.

**Disjoint routes in each template.** Use the preceding pins and two-bit wires, except replace the opposite odd pin by order $(1,0,4,8,2,5,6,7,3)$. For the alternating target starting at zero its only words are `0011111000` and `1101100011`, both with carry one in and out and with identical terminal selection bits. Its complement gives the other start as before. Also insert an even two-bit wire at unchanged alternating boundaries that do not have a prescribed carry. Thus each internal numerical gap has at least one template, with the same upper bound of sixteen columns in the gap.

Locally form the union of the numerical and selection paths. The following internal routes have the stated endpoints of their respective paths; the routes in a row are vertex-disjoint. The route may use edges from either local path since this is an assertion about the undirected union, not the arithmetic semantics.

| Template | Route from numerical start to end | Route between selection terminals |
|---|---|---|
| even pin | $(0,4,5)$ | $(1,2,3)$ |
| odd aligned pin | $(0,4,6)$ | $(1,2,3)$ |
| odd opposite pin (new) | $(0,4,8)$ | $(1,2,5,6,7,3)$ |
| even wire | $(0,5,6,1,7)$ | $(2,3,4)$ |
| odd wire | $(0,3,6,5,8)$ | $(1,2)$ |

Use the numerical routes to join consecutive old numerical vertices, and the selection routes through all the same blocks to join the two old endpoints of the subdivided selection edge. Between blocks these routes follow the corresponding inter-block edges. Prefix and suffix templates need only their selection routes. Leave the other old selection edges alone. This is a subdivision of the two systems of edges with disjoint internal vertices (if an old edge belongs to both systems, ignore one of its two routed copies). Thus $G$ is a minor of $G'$ and gives the lower bound. The replacement path preserves the exact local arithmetic table, so this graph argument does not weaken the solution bijection.

**Lift a supplied decomposition.** Write $v_0,\ldots,v_{N-1}$ for the old numerical order. Partition the expanded numerical list into cells: cell $i$ consists of $v_i$ and its following internal-gap templates, with any prefix in cell zero and all trailing templates in the last cell. The internal order of the new selection path is also the order of the cells. Let $s_i$ be the first selection vertex of the new template chain in cell $i$; every cell has one, because the last cell includes the closing even wire. Aside from old selection edges and the two edges attaching the new selection chain to the original endpoints $u,v$, the only inter-cell edges are between neighboring cells. For the crossing from cell $i$ to $i+1$, their right endpoints are $v_{i+1}$ for the numerical path and $s_{i+1}$ for the selection path.

Take a tree decomposition of $G$ of width $w$. In each old bag replace every column label $i$ by $\{v_i,s_i\}$, then add $u,v$ to all these core bags. For each nonfinal cell attach a new leaf bag to a core bag whose original bag contained $i,i+1$. The leaf contains every vertex of the cell and $v_{i+1},s_{i+1}$, plus $u$ if this is cell zero. Attach the final cell bag to a core bag originally containing $N-1$ and include $v$ for the last selection link. This covers all edges. A vertex occurring in more than one new leaf is a pair member or one of $u,v$, and the core bags connect its occurrences: the original column bags are connected and every leaf containing a repeated vertex attaches to a core bag containing it. The largest core bag has at most $2(w+1)+2$ vertices; cell zero has at most $1+7+16+2+1=27$ including its two lookahead vertices and attachment endpoint; the other cell bags are smaller. Thus the certificate has the stated width and can be constructed in polynomial time from the supplied decomposition.

**Checks.** Enumerated the accepted words for both start bits of all five routed templates. Checked explicit subdivisions and all tree decomposition axioms on 500 compiled instances with random source cycles, targets and subsets of prescribed carries, up to 5,184 output columns; the maximum local bag width was 26. Re-ran the original full numerical extension check with the new templates on 800 cases and 124,600 input subsets. All 170 valid original subsets extended to an exact integer sum. These are certificate checks, not estimates of optimal treewidth or independent peer review.

<details>
<summary>Executable minor and tree-decomposition checks</summary>

Use `oracle` from the preceding section. Use its `pinParts` and `lift` code with the following two changes: set `P9=[1,0,4,8,2,5,6,7,3]`, and replace `else if(odd)add({s:b,p:W9,pin:null});` by `else add({s:b,p:odd?W9:W8,pin:null});`. Then run the following.

~~~js
function linkage(P){
 const n=P.length,l=P[0],r=P[n-1];
 if([l,r].some(v=>v===0||v===n-1))return null;
 const A=P.map(()=>new Set());
 for(const Q of [P,Array.from({length:n},(_,i)=>i)])for(let i=1;i<n;i++){A[Q[i-1]].add(Q[i]);A[Q[i]].add(Q[i-1]);}
 function* paths(u,v,used){if(u===v){yield [v];return;}for(const w of A[u])if(!used.has(w))for(const q of paths(w,v,new Set([...used,w])))yield [u,...q];}
 for(const a of paths(0,n-1,new Set([0,l,r])))for(const b of paths(l,r,new Set([...a,l])))return [a,b];
 return null;
}

function graph(N,O){
 const a=Array.from({length:N},()=>new Set());
 function add(i,j){a[i].add(j);a[j].add(i);}
 for(let i=1;i<N;i++)add(i-1,i);
 O.forEach((v,j)=>add(v,O[(j+1)%N]));
 return a;
}
function greedy(A){
 const n=A.length,adj=A.map(q=>new Set(q)),bags=[],order=[],active=new Set(A.keys());
 while(active.size){
  let x=-1;for(const z of active)if(x<0||adj[z].size<adj[x].size)x=z;
  const N=[...adj[x]];bags.push([x,...N]);order.push(x);active.delete(x);
  for(const u of N){adj[u].delete(x);for(const v of N)if(u!==v)adj[u].add(v);}
 }
 const idx=new Map(order.map((v,i)=>[v,i]));
 return {bags,edges:bags.slice(0,-1).map(([v,...q],i)=>[i,Math.min(...q.map(u=>idx.get(u)))])};
}
function verifyTree(A,{bags,edges}){
 const D=bags.map(()=>[]),seen=A.map(()=>[]);
 if(edges.length!==bags.length-1)throw Error('wrong tree edge count');
 for(const [u,v] of edges){D[u].push(v);D[v].push(u);}
 function reaches(adj,root,good){
  const Q=[root],S=new Set(Q);for(const x of Q)for(const y of adj[x])if(!S.has(y)&&good(y)){Q.push(y);S.add(y);}
  return Q.length;
 }
 if(reaches(D,0,()=>true)!==D.length)throw Error('tree disconnected');
 for(let i=0;i<bags.length;i++)for(const x of bags[i])seen[x].push(i);
 let width=0;
 for(const B of bags)width=Math.max(width,B.length-1);
 for(let v=0;v<A.length;v++){
  const S=new Set(seen[v]);
  if(!S.size||reaches(D,seen[v][0],u=>S.has(u))!==S.size)throw Error('running intersection');
  for(const u of A[v])if(!seen[u].some(i=>S.has(i)))throw Error('edge uncovered');
 }
 return width;
}
const templates=new Map();
for(const p of [P6,P7,P9,W8,W9]){
 const r=linkage(p);if(!r)throw Error('no disjoint routing');templates.set(p,r);
 for(let s=0;s<2;s++){
  const U=p.reduce((a,_,i)=>a+((s^(i&1))<<i),0),q=oracle(p,U).words,n=(p===W8||p===W9)?4:2;
  const c0=p===P9?1-s:s;
  if(q.length!==n||q.some(([c,d,l,r])=>c!==d||l!==r||n===2&&c!==c0)||new Set(q.map(([c,d,l])=>2*c+l)).size!==n)throw Error('incorrect path signature');
 }
}
function topology(L,O){
 const M=L.bits.length,N=O.length,p=L.index,A=graph(M,L.walk),paths=[];
 for(let i=0;i<N-1;i++){
  const q=L.blocks.filter(({o})=>p[i]<o&&o<p[i+1]);
  if(!q.length)throw Error('empty gap');
  paths.push([p[i],...q.flatMap(({o,p})=>templates.get(p)[0].map(j=>o+j)),p[i+1]]);
 }
 for(let i=0;i<N-1;i++)paths.push([p[O[i]],p[O[i+1]]]);
 paths.push([p[O[N-1]],...L.blocks.flatMap(({o,p})=>templates.get(p)[1].map(j=>o+j)),p[O[0]]]);
 const S=new Set(p);
 for(const q of paths)for(let i=1;i<q.length;i++){
  if(!A[q[i-1]].has(q[i]))throw Error('bad routed edge');
  if(i<q.length-1){if(S.has(q[i]))throw Error('overlapping inner path');S.add(q[i]);}
 }
 return A;
}
function certificate(L,O,B){
 const N=O.length,p=L.index,M=L.bits.length,cell=[],portal=[];
 const first=p[O[N-1]],last=p[O[0]];
 for(let i=0;i<N;i++){
  const a=i?p[i]:0,b=i+1<N?p[i+1]:M;
  cell.push(Array.from({length:b-a},(_,j)=>a+j));
  const R=L.blocks.find(({o})=>a<=o&&o<b);if(!R)throw Error('cell has no block');
  portal.push(R.o+R.p[0]);
 }
 const bags=B.bags.map(q=>[...new Set(q.flatMap(i=>[p[i],portal[i]]).concat([first,last]))]),edges=B.edges.slice();
 for(let i=0;i<N;i++){
  const x=bags.length,t=i+1<N,
   base=B.bags.findIndex(q=>q.includes(i)&&(!t||q.includes(i+1)));
  if(base<0)throw Error('no base bag');
  bags.push([...new Set(cell[i].concat(t?[p[i+1],portal[i+1]]:[],i===0?[first]:[],t?[]:[last]))]);
  edges.push([x,base]);
 }
 return {bags,edges};
}
let state=133147;
function random(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n;}
let ntest=0,Mmax=0,localMax=0;
for(let k=0;k<500;k++){
 const n=k===499?511:3+random(29),O=Array.from({length:n},(_,i)=>i),T=O.map(()=>random(2)),P={};
 for(let i=n-1;i>0;i--){const j=random(i+1);[O[i],O[j]]=[O[j],O[i]];if(random(2))P[i]=random(2);}
 const L=lift(T,O,P),source=graph(n,O),A=topology(L,O);
 const B=greedy(source),w=verifyTree(source,B),U=certificate(L,O,B),w1=verifyTree(A,U);
 if(w1>Math.max(2*w+3,26))throw Error('width bound');
 ntest++;Mmax=Math.max(Mmax,L.bits.length);localMax=Math.max(localMax,...U.bags.slice(B.bags.length).map(q=>q.length-1));
}
print({ntest,Mmax,localMax,routes:[...templates.values()]});
~~~

</details>
