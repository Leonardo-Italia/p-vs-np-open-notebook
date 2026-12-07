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

## Reproduction

`count_by_runs` in [run_counting.py](../run_counting.py) takes the target bits least significant first, the cyclic list of columns, and an optional run order. The default is bit order. Run `python verify.py` from the repository root. It compares the resulting counts with exact integer subset search on all 440 simple cycle and target cases with three to five columns up to cycle rotation and reversal, and on 240 further seeded instances with up to twelve columns. Each case uses bit order and a seeded permutation of the runs.
