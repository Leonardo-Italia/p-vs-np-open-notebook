# Local cut ranks after packet elimination

Developed against
[72fad3128bb19e5504a43f5419a291a4a5834f9e](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/72fad3128bb19e5504a43f5419a291a4a5834f9e).
All claims concern existence.

**Theorem.** Starting from the two-set-bit weights of
[Note 19](19-residue-packets.md), keep that note's exact preprocessing,
local additive test and full-image eliminations. From the remaining
packet spans one can compute an order and a number \(w\) in polynomial
time. If those tests succeed, decision takes
\(3^w\operatorname{poly}(N)\) time and space, with at most \(3^w\)
distinct sums at any one step. Always \(w\le k\), where \(k\) is the
global defect of Note 19. No decomposition is part of the input.

For every even \(r\ge6\) there are both feasible and infeasible
planar, bipartite, subcubic instances with one selector cycle,
alternating target and common edges forming a matching, on which

* the field relaxation and even the normalized field marginals pass,
* the residual column matroid is connected, \(k=r+1\) and \(w=3\),
* three is the minimum cut width over **all** packet orders,
* one placement on the feasible side gives at least \(2^{r/2}\)
  genuinely distinguishable prefixes in the reader's initial order.

A second realization with the same residual parameters has unbounded
treewidth of the packet-factor incidence graph before linear elimination.
The recovered width stays three if one permutes the
equations, renames the signals or changes the placement of the ports
within any equation, with their signs carried along.

The rank function and the use of trellises are classical. See
[N. Kashyap, *Matroid Pathwidth and Code Trellis Complexity*, §2.2](https://arxiv.org/pdf/0705.1384#page=4)
for the convention without an added one
([published version](https://doi.org/10.1137/070691152)).
Here packet choices can be arbitrary subsets of their spans, and all
coordinates of a packet must be taken together. We give the argument
for this setting and specify how an order is actually found from the
weights. The proved separation concerns this notebook's decision
procedures and their parameters.

**Independent scope check.** Once the oriented incidence system of the
sparse prism is exposed, its nonzero charges make every ternary
vertex constraint an ordinary integer balance. Substituting
\(z=2x-1\) gives integral flow with unit capacities, so that exposed
system already admits a polynomial decision algorithm. The
second construction projects to the same edge constraints. The
separation here is between the specific weight-only procedures
and budgets being compared, not a hardness claim about the prism.

## 1. What the algorithm sees

The input consists of \(N\) weights, as integers or pairs of set-bit
positions, with target \(2(2^N-1)/3\) for even \(N\). Use the deterministic
[reader](parity/residue_weights.py) and
[algebra](parity/residue.py) of Note 19, Sections 1–3. They orient the
cycle canonically, read the optional outer layers, form exact finite
tables with a polynomial work bound, group signals of identical incidence
and prune unsupported states. The exact-one entrance of Section 3 is
unchanged. An empty table gives immediate failure of feasibility.
In the other cases require successful local exactness. This means that
on the remaining domains the learned ternary additive identities cut
out precisely each allowed table. The reader or the exactness test
can reject the input shape, in which case the procedure is incomplete.

Write \(C_j(a)\) for the vector of contributions to these identities
of state \(a\in D_j\), with the first state contributing zero. Denote
the target vector by \(h\). Selecting a state of every packet must
give total \(h\). Remove a singleton or pair whose image in the current
quotient fills its span. Keep exactly the search order of Note 19 and
record preimages. At every stage the erased packets realize their
entire joint subspace \(H\). Indeed every value of a newly accepted
image has a preimage modulo the old \(H\), and the old packets supply
every correction in that space. We therefore work in the quotient
with target \(b=h\bmod H\), residual packet set \(J\) and
\[
 S_j=\{C_j(a)\bmod H:a\in D_j\},\qquad W_j=\langle S_j\rangle,\qquad
 P_A=\sum_{j\in A} W_j,\qquad
 k=\sum_{j\in J}\dim W_j-\dim P_J .
\]
Only \(S_j\) is used to make a decision at packet \(j\).
If \(b\notin P_J\) there is no solution. Otherwise Note 19 can
enumerate \(3^k\) linear decompositions of \(b\) and test each for
membership in the respective sets.

### A trellis on actual sums

For a prefix \(A\) of any packet order let \(B=J\setminus A\) and
\[
 \lambda(A)=\dim(P_A\cap P_B)=
          \dim P_A+\dim P_B-\dim P_J .
\]
Store the distinct elements of
\[
 F_A=\left(\sum_{j\in A}S_j\right)\cap(b-P_B).
\]
The sum over no packets is the singleton zero. The containing set
\(P_A\cap(b-P_B)\) is empty or a translate of \(P_A\cap P_B\).
Hence \(|F_A|\le3^{\lambda(A)}\).

Start with zero after the field check. When adding packet \(j\)
try every \(s\in S_j\) at every retained sum \(x\). Keep \(x+s\)
exactly when \(b-x-s\in P_{B\setminus\{j\}}\). Conversely, any sum in
the next required set has a decomposition \(x+s\), and
\(b-x\in W_j+P_{B\setminus\{j\}}\). Its predecessor was retained.
Thus this recurrence computes the stated sets exactly. Two histories
with equal sum have the same possible suffixes. A single backpointer
and state suffice per sum. In the last layer only \(b\) can survive.
Recover packet states, then undo the full-image eliminations in
reverse with their stored preimages. This also handles \(J=\varnothing\).
An empty layer is an exact refutation by replay.

Compute suffix bases and prefix ranks by elimination. Each transition
tries only polynomially many states per retained sum. The reader,
tables, domains, vector dimensions and rank operations have polynomial
cost in \(N\) by Note 19. Ordered dictionaries or sorting suffice for
deduplication, since the bit length of a key is polynomial.
Taking \(w\) to be the maximum cut dimension along the computed order
gives the claimed bound. In particular \(w=O(\log N)\) suffices.
One explicit polynomial recognition test is \(3^w\le1+\sum_j|D_j|\)
with the sum over **all** pruned packets, as in the optional budget of
Note 19. Compute this test even for an inconsistent target to define
structural membership. The implementation may report infeasibility
earlier if the field check fails.

### What the local rank counts

Take one basis per \(W_j\), and let \(K\) be the kernel of addition
from their external direct sum to \(P_J\). Its dimension is \(k\).
The map taking a kernel word to the sum of its contributions on \(A\)
is onto \(P_A\cap P_B\), since a vector there can be represented on
\(A\) and its negative on \(B\). Its kernel is the direct sum of
the two kernels supported entirely on either side. Thus
\[
 \lambda(A)= k-\dim K_A-\dim K_B\le k ,
 \qquad K_U=\{z\in K:\operatorname{supp}_{\rm packets}(z)\subseteq U\}.
\]
If \(q\) independent kernel words are known and just \(t\) of their
packet supports meet both sides, then \(\lambda(A)\le k-q+t\).
This is a bound on the linear ambient dimension. Realizable states
require a separate argument, given for one adverse order in Section 4.

## 2. Recovering an order

The following deterministic rule is implemented in
[trellis.py](parity/trellis.py). We do not assume that it optimizes
arbitrary inputs.

1. In the concatenation of the echelon bases of the \(W_j\), find
   a basis for the span of all kernel words of Hamming weight at most
   four. Here weight counts individual basis columns. Retain original
   independent words, with their original packet supports, before any
   row reductions. Call their number \(q\) and put \(g=k-q\).
2. Build the intersection graph of those \(q\) supports. Process
   components separately. Follow a path from an endpoint or traverse
   a cycle once. On any other connected piece first try deleting one
   vertex, then two, to leave components each at most half the size of
   the piece. Recurse on those components and put the deleted vertices
   last. If neither works use index order on that piece. Use least
   indices to break ties and lexicographic order on candidate separators.
3. Introduce each packet at the first support containing it. Within
   that group sort by increasing last support position, then packet
   index. Append unused packets in index order. Also try plain packet
   index order. Compute all actual cut ranks of both orders. Keep the
   smaller maximum, preferring the support order on ties.

For step 1 it suffices to enumerate single columns and two-column
sums with relative coefficients \(1,-1\). Normalize each nonzero sum
to have first nonzero entry one, scaling its coefficients with it.
Equal normalized sums on disjoint indices give dependencies by
subtraction. Zero sums give dependencies directly. Every word of
weight at most four splits into two groups of size at most two.
Nonzero group sums then coincide up to scale. If both are zero the
word is already spanned by the group dependencies. This proves
completeness for the short-word span. The code inserts singles first,
then pairs in lexicographic order, checking both relative coefficients
and all earlier collisions in insertion order. It tests independence
by elimination. All three steps take polynomial time, even enumerating
all colliding pairs of pairs.

**A sufficient condition beyond cycles.** If no recursive piece needs
the fallback, the computed width is at most
\[
        g+2\lceil\log_2(\max(1,q))\rceil+3 .
\]
At a packet cut during the introduction of a support, earlier
supports are complete. A later support can be split only if it touches
a support already visited or the current support. Different components
cannot interact except through postponed separator vertices. At most
two such vertices per recursive level can contribute, with the size
halving at each descent. During the postponed vertices of a piece
only those vertices in that piece can still be split. On a path or
cycle there are at most the current vertex, the next one and the
wraparound vertex. Unused packets do not split any listed support.
Apply the last bound of Section 1 and then the comparison with plain
order. This gives another recognizable polynomial regime when
\(g=O(\log N)\). The exact scan remains valid if a fallback occurs.

## 3. The connected family

Let \(r\ge6\) be even. Take two directed \(r\)-cycles with edges
\(a_i,d_i\) from column \(i\) to \(i+1\) on the top and bottom,
and rungs \(c_i\) from top to bottom, with indices modulo \(r\).
At every edge use a variable \(z_e\in\{-1,1\}\). At each vertex
prescribe a nonzero charge \(b_v\in\{-1,1\}\) and require
\[
 a_i-a_{i-1}+c_i=b_{T_i},\qquad
 d_i-d_{i-1}-c_i=b_{B_i}\qquad\text{over }\mathbb F_3 ,
\]
where edge letters stand for their \(z\) values. Write \(A\) for the
oriented incidence matrix with plus at the tail. For the physical
realization use \(z_e=2x_e-1\), \(x_e\in\{0,1\}\), so the binary
equations are \(Ax=h\) with \(h=(b+A\mathbf1)/2\).

Each vertex table on bits consists of three affinely independent
points. In the signed coordinates of its three incidents, a charge
of \(1\) requires two plus signs and one minus sign, and a charge
of \(-1\) reverses this. The integer sums possible are
\(-3,-1,1,3\), so a nonzero charge also fixes the ordinary integer
sum. Independent flips and a change from signs to bits take the
three points to the unit vectors. In particular every individual
bit projects onto both values, and the learned local identities
span precisely the displayed equation. Mirrored copies of a row
may repeat an identity. Repetition and nonzero rescaling of rows
preserve the column kernel and all column ranks.

**Two charge choices.** Use the following controls.

* For YES let \(b_{T_i}=(-1)^i\) and \(b_{B_i}=-b_{T_i}\).
  Constant rails and \(c_i=(-1)^i\) work.
* For NO give both vertices in each of the first \(r/2\) columns
  charge \(1\), and the rest charge \(-1\). Summing ordinary integer
  balances in the first half gives \(r\). Internal edges cancel.
  Only four rail edges cross the cut, each contributing at most one.
  This is impossible.

Both charge sums vanish. Over the field the left kernel of \(A\)
consists of constant vectors, since adjacent entries must agree
and the graph is connected. Thus the rank is \(2r-1\) and both
field systems are consistent. Every field solution gives normalized
field marginals in the sense of Note 19, Section 5. At each vertex
express its three incident field bits as an affine combination
of the three local rows. The coefficients sum to one and their
marginal at state one of each bit equals its field value. All
occurrences agree, including mirrors, and pinned bits contribute
their singleton marginal. Hence even the negative case has no
additive NO certificate of that language.

### Cut ranks without a drawing

Section 5 shows how the weights yield exactly these residual
columns. Each column is nonzero and no two are parallel because
the endpoints distinguish the edges of this simple graph.
A single binary choice gives two values in a line. A pair gives
four values in dimension two. Neither fills its span. Thus there
are \(3r\) residual lines and \(k=3r-(2r-1)=r+1\).

A nonzero kernel word cannot have degree one anywhere on its
edge support. A nonempty support on at most four edges must
therefore contain a cycle. There are no triangles, and the only
four-cycles are the \(r\) squares between consecutive columns.
Indeed a cycle using no rung has length \(r\), and four edges
with rungs require two rungs and a rail edge on each side.
On a square all circulations are proportional and a nonzero
circulation uses every edge. Each square has its own top edge,
so these \(r\) words are independent. Step 1 recovers exactly
their supports and \(g=1\). Their intersection graph is a cycle,
with one shared rung per consecutive pair. Every edge is covered.

In particular no partition into independent summands is possible.
A partition of the columns into two nonempty parts must split
some square since the squares cover all edges and overlap
connectedly. The partial sum of its circulation on one side is
nonzero by minimality of the cycle and lies in the intersection
of the two spans. Thus every nontrivial cut has positive rank
intersection. This proves connectedness of the residual matroid
even after all full choices have disappeared.

Traverse the recovered cycle. In the first square, insert both
private edges before the two shared edges. Before the second
shared edge is inserted there can be at most one split neighbor,
and after it the square is complete. At any intermediate square
the preceding rung is present and its two private edges are
introduced before its one fresh rung. Until that last insertion
only the current square and the wraparound square can be split.
After it the current square is complete. At the last square
both rungs are present. This is exactly the first-use and last-use
rule of Section 2. Hence at most two listed words are split at
every cut, and \(w\le1+2=3\).

**Optimality for the rank parameter.** Any three edges are
independent. If their removal leaves a connected graph, the
other columns have full rank and the cut after the first three
edges has \(\lambda=3\). Otherwise the three edges must form
a vertex star. To see this, any nontrivial vertex cut of size
at most three has a constant side assignment on at least one
rail, since a varying rail uses at least two cut edges. If
both rails are constant and different, all \(r\) rungs cross.
If one varies, at most one rung crosses, isolating a singleton.
This proves the star claim and excludes smaller disconnecting sets.

After removing a star the nonisolated part consists of an intact
cycle and a path joined to it at every path vertex. Every surviving
edge lies on a cycle, so deleting one further edge leaves this
part connected. Its rank is \(2r-2\), by the same incidence
argument on each component. The first four edges are independent
because adding one edge to a star could create only a triangle.
The cut now has \(\lambda=4+(2r-2)-(2r-1)=3\).
Thus every order has width at least three. This is an optimum
for the field cut dimension. The argument does not assert that
27 actual states are necessary.

## 4. An order with exponentially many different completion sets

In the YES example take all top edges and rungs first, leaving
all bottom edges for the suffix. The prefix is connected and spans
all vertices. The suffix has rank \(r-1\). Hence the cut has
\(\lambda=r-1\). The following realizability argument is stronger
than this rank calculation alone.

Start with \(a_{r-1}=-1\). In each successive pair of columns
\(2i,2i+1\) choose independently either
\[
      (a_{2i},a_{2i+1})=(-1,-1)
        \quad\text{or}\quad (+1,-1).
\]
In the first case the top row equations require rung pair \((+1,-1)\),
in the second \((-1,+1)\). Every pair ends with the prescribed
incoming sign for the next pair, including at closure. Each prefix
extends by \(d_j=-a_j\) for all \(j\). A fixed bottom assignment
determines every rung by its own row. Hence distinct choices yield
nonempty and pairwise disjoint suffix sets. There are \(2^{r/2}\)
such prefixes. They give distinct sums in the trellis since equal
sums would have the same suffixes.

This cut actually occurs in the plain packet order for the sparse
placement of Section 5 with the top equations built first.
The conclusion concerns algorithms identifying prefixes by their
exact residual languages at this prescribed cut. It supplies no
lower bound against other orders or algorithms that only return
one decision bit. In particular the recovered order avoids it.

## 5. From signed rows to final weights and back

Use the linear option of the
[Note 19 builder](parity/residue_build.py), now allowing its zero
filter also on the second bit of a linear difference. Here are
the precise conditions for this use. All equations have three
distinct signed names, every name occurs in at least two equations,
and the sets of incident equation indices of different names are
different. A name has value \(u=x-y\) for two bits. Some names are
restricted to \(y=0\), so \(u=x\).

For each equation use the two opposite five-gate mixers of Note 19,
Section 4. On a positive occurrence take \(x\) at the output and
\(y\) at the input, reversing this on a negative occurrence.
On the mirrored mixer interchange the two roles and negate the
right side. The mixer identity gives exactly the intended signed
row on the differences, twice. Each occurrence contributes one
source and one sink for each of its two bits. Join like signals
with the equality rings of Note 19, using one equality block per
source-sink pair. There are at least two blocks in each ring.
Insert the zero filter on one link of each restricted \(y\).
No control block is needed.

Keep the numerical pins after every elementary block, the crossed
swaps joining selector cycles, the crossing disks, terminal cap and
matching expansion of Note 19. All required input conditions for
those arguments hold. Each elementary selector path runs from even
to odd. Mixer pairs have combined length 96, equality and filter
blocks have length six, pins and swaps have length twelve. There
are no extra internal links in a block. The two-block equality ring
uses distinct paths in distinct blocks, and every mixer channel
end meets an external link. The existing induced-overlap audit covers
every block used here. Thus the drawing and inverse proof of
[Note 19, Section 4](19-residue-packets.md#4-physical-families-beyond-the-cubic-core)
applies, including the filter audit of Section 5. The resulting
list has distinct strict two-bit weights, one selector cycle, an
alternating target, a planar bipartite subcubic union with the
numerical path, and common edges forming a matching. With \(m\)
signed triples its length is \(O(m^2)\). This bound follows from
linear size before drawing, at most quadratic crossings, and
bounded expansion at each step.

After erasing the outer layers and aliasing, each unrestricted
equality wire has a common name. The filter additionally gives a
unary zero condition. The individual two-path gates have no equal
terminal columns. Their private links occur exactly twice. Each
external bit occurs in at least four gate tables across the two
orientations of its incident rows, counting table indices even for
identical scopes. Thus the private joins recover each mixer
separately, with seven internal links and six outer bits, and the
unary filters separately. The largest cell has at most twelve
columns and at most fifteen incident edges counting internal
edges once. All these sizes satisfy the reader's \(2^q\le N^4\)
test. The unary filters select the ordinary private join.
Before domains are pruned the gates impose no extra wire aliases.

The two bits of an unrestricted name have identical incidence and
form one packet. The unary table separates a restricted \(y\)
from its \(x\), giving a singleton and a binary packet. Distinct
names stay separate by the incidence hypothesis. In the sparse
construction each name is an edge, has two distinct endpoints
and is restricted. The row projections of Section 3 leave all
binary domains full. Thus the only initial removals are zero
singletons, and the learned system has exactly the column ranks
and kernel just proved. The packet-factor incidence graph is
connected even with the filter leaves. For the adverse placement,
all top mixers precede all bottom mixers, which precede the
filters, equality rings and final swaps. For each signal the least
edge identifier in its equality class has an endpoint in its
earliest mixer pair, with pins included. Indeed a copy touches
that pair and all copies elsewhere are in later pairs or the
later wiring. Swaps only transmit the original signals. The reader
uses the minimum edge identifier under aliasing and then sorts
by it, using the smaller endpoint first. Removing the singletons
therefore leaves all top edges and rungs before any bottom edge.

Here \(N=O(r^2)\) and the budget is \(1+9r\), while
\(3^w=27\le1+9r<3^{r+1}\). The published optional routine
returns UNKNOWN for both charge choices because they pass the
field test. Its unbounded fiber search would have \(3^{r+1}\)
candidates, all of which must be checked on the negative example
by that enumeration. On a feasible input the search can stop early.

## 6. A realization with large incidence width

Work on the binary equations \(Ax=h\) of Section 3. Add the sum
of **all** bottom equations to each top equation, keeping the
bottom equations. This row operation is invertible by subtraction.
It changes the top equation at \(i\) to
\[
      x_{a_i}-x_{a_{i-1}}-\sum_{j\ne i}x_{c_j}
          =h_{T_i}+\sum_j h_{B_j} .
\]
The bottom rail contributions telescope and exactly one rung
cancels. Split this list of \(r+1\) signed terms into triples
by replacing the first two with their sum in a fresh unrestricted
difference \(u=x-y\), adding the corresponding defining triple
with right side zero, and repeating until three terms remain.
Keep the original edge names restricted as before. This uses
\(r-2\) unrestricted differences per top equation and
\(r^2\) triples altogether. The size after drawing is \(O(r^4)\).

Every auxiliary is used in two consecutive triples of its own
chain. Different auxiliaries have distinct index pairs. Each top
rail variable is used in the first triples of two different chains,
each bottom rail variable in two adjacent bottom rows, and a rung
is in its own bottom row and every chain except its own. The
hypotheses of Section 5 hold. After packet formation each auxiliary
has a four-word domain mapping onto all three residues. In a chain
every row contains one or two unrestricted differences and at
least one restricted bit. All projections are full on these
domains. With one unrestricted difference this follows because
two signed bits attain every residue as their sum.

**Why there are no additional learned equations.** In any additive
identity the function on a full difference descends to its residue,
since two codes for the same residue are interchangeable.
For one full difference and two bits, vary the bits independently.
The mixed second difference of the full function must vanish.
After complementing negative bits and absorbing constants, this
is \(f(t)-2f(t+1)+f(t+2)=0\) for some \(t\), which implies
affineness over the three-element field. With two full differences
and one bit, absorb the signs and fix the bit in turn. For two
distinct totals \(s,t\), the expressions \(f(u)+g(s-u)\) and
\(f(u)+g(t-u)\) must each be constant in \(u\). Their subtraction
gives a constant increment of \(g\) on a generator of the field.
Both functions are affine with common slope. In either case,
varying each bit forces its coefficient to be the same multiple
of the signed equation. Constants are fixed by grounding.
The displayed equation itself cuts out the exact local support.
Bottom rows were treated in Section 3.

Thus every unrestricted difference contributes a whole line,
and the full-image step removes all of them and the singleton
pins. To identify the quotient, a combination of edge columns
vanishes modulo the auxiliary columns precisely when the
homogeneous chain equations admit auxiliary values. Substituting
successive partial sums gives exactly the transformed homogeneous
system, equivalent to \(Ax=0\). This proves equality of column
kernels on the same edge coordinates, hence of all restricted
ranks by rank-nullity. It also rules out any premature removal
of a binary packet. Its column stays nonzero even modulo **all**
auxiliaries, and the algorithm exhausts singletons before pairs.
For the inhomogeneous problem the same substitution preserves
every field or binary solution on the edges. Full differences
can realize every required partial sum. Again \(k=r+1\), \(w=3\)
and both targets pass the field check. Normalized field marginals
exist here too. Grounded additive identities are exactly the
affine equations of the table in state indicators. For an auxiliary
with required field value choose a single representative word
and its point mass. Use the field bits as in Section 3. These
incident marginal vectors satisfy every such affine equation,
so they lie in the affine hull of the row indicators. Expressing
each as an affine combination supplies the required row weights.
Equivalently, the full identity basis and the field solution
exclude the additive certificate by the alternative of Note 19.

For the incidence graph keep one copy of each mixer relation.
Contract each top chain, using its private auxiliary packets,
to a single vertex. It meets every rung packet except its own.
The first half of the chains and the second half of the rungs
give \(K_{r/2,r/2}\) as a minor. Contracting \(r/2-1\) disjoint
edges there gives a clique on \(r/2+1\) vertices. Connected bags
preserve a tree decomposition under contraction and pairwise
intersecting subtrees of a tree have a common vertex, as in
Note 19, Section 4. Hence the incidence treewidth before linear
elimination is at least \(r/2\). The graph is connected, since
the chains share rungs, the rails attach to the chains or bottom
rows, and each filter meets its signal. This statement concerns
the decoded factor graph. It makes no assertion of large width
for every equivalent description of the problem.

The budget is now \(1+9r+4r(r-2)\). For \(r\ge6\) this still lies
between \(27\) and \(3^{r+1}\), strictly below the latter since
the quadratic grows by a factor less than three per increment.
Both realizations have \(k/\log N\) unbounded.

## 7. A limit of this particular order finder

The distinction between the width found and the minimum width is
necessary. Let \(r\ge12\) be divisible by four. In the sparse family
change only the bottom rail to edges from \(i\) to \(i+2\).
Use the top-first placement. The graph is still simple and
connected, and all the physical and column arguments of Section 5
still apply. Give the top the repeated charge pattern \((+,+,-,-)\)
and the bottom its negative.

Both bottom cycles have length \(r/2\ge6\). No cycle through
rungs can have at most four edges. A four-cycle would need two
rungs with endpoints adjacent on both levels, which requires
difference one and difference two simultaneously up to sign.
The rungs themselves form a matching. There is no triangle.
Consequently the four-column list is empty. We have \(g=k=r+1\)
and both computed orders are the initial one. After all top edges
and rungs the prefix is connected and spans all vertices. The
bottom suffix has rank \(r-2\) from its two cycles, giving
\(\lambda=r-2\). The polynomial budget rejects the order.

Moreover this cut really has at least \(2^{r/4}\) distinct
completable sums. Independently in each block of four columns,
choose either row of the following table of signs.

| Top outgoing edges | Bottom outgoing edges | Rungs |
|---|---|---|
| \((-,-,-,-)\) | \((+,+,+,+)\) | \((+,+,-,-)\) |
| \((+,+,-,-)\) | \((-,+,+,+)\) | \((-,+,+,-)\) |

The last top sign is always minus, and the last two bottom signs
are plus. Substitution into the balances, using \(d_i-d_{i-2}\)
on the bottom, verifies each row across arbitrary block boundaries.
Every bottom suffix again determines the rungs. Thus even the
unlimited version of this specific scan encounters exponentially
many actual states.

In contrast, an order processing the two outgoing edges and rung
of each column together has width at most eight. After any number
of whole columns, only the first and next top vertices and the first
two and next two bottom vertices can be incident to edges on both
sides, with indices taken cyclically. The intersection of the two
incidence spans is supported on those at most six vertices.
Each of the first two insertions within a group can increase the
intersection dimension by at most one. This is an existence bound
for a better order and a counterexample to uniform near-optimality
of the implemented search. No such auxiliary order enters the
positive theorem.

There is a specific way to recover locality again on this example.
The length-five circuits are exactly the \(r\) cycles consisting
of two successive top edges, one bottom edge and two rungs.
Indeed a five-cycle with rungs uses just two of them. Two bottom
steps cannot span one top step, whereas two top steps span exactly
one bottom step. Each five-cycle has a private bottom edge.
Their intersection graph has adjacency at cyclic distances one
and two. Adjacent vertices of distance one have two common
neighbors and those of distance two have one, recovering the
underlying cycle without labels. Enumerating five-column circuits
and testing this graph is polynomial. Traverse the recovered cycle
and introduce packets on first use. At most the current support,
two next supports and the two wraparound supports can be split,
so the resulting width is at most six by Section 1. This last
five-column extension is a proof for the example. The supplied
solver deliberately tests only four columns, making its failure
reproducible.

## 8. Reproduction and scope

Apply the patch to a clean copy of the linked base. It adds this
note, [the solver](parity/trellis.py) and
[the checks](parity/trellis_checks.py). It factors the original
contribution, projection and lifting loops into shared helpers
and allows a filter in the linear test builder. The original
budget, row learning and search decisions remain unchanged.
The solver does not use any instance generator.

Use Python 3.10 or later with assertions. The full physical test
uses NetworkX. The runs below used Python 3.12.14 and NetworkX 3.7.
Run sequentially from the repository root. The last command
takes several minutes and used about 3 GiB in the test environment.

~~~sh
python3 research/parity/residue_checks.py
python3 research/parity/residue_boundary.py
python3 research/parity/trellis_checks.py --all-charges
python3 research/parity/trellis_checks.py --physical
~~~

The ordinary trellis checks also run without the optional
all-charge loop by omitting its flag. A file for the command line
starts with \(N\), followed by one hexadecimal integer with prefix
0x or two bit positions per line.

~~~sh
python3 research/parity/trellis.py weights.txt
python3 research/parity/trellis.py weights.txt --unlimited
python3 research/parity/residue_weights.py weights.txt --defect
~~~

The first command uses the polynomial budget of Section 1.
The second removes only that budget. The original reader and
local exactness requirements still apply. YES carries packet
states checked directly against the tables. INFEASIBLE is checked
by recomputing the field or trellis test. EMPTY denotes an empty
local table. UNKNOWN gives no decision. The output includes
cut dimensions, state counts for layers actually visited and
the comparison with plain order where applicable.

### Executable evidence

* Direct products on 1,200 random additive systems gave 565 YES,
  380 failures of the field test and 255 empty trellises with
  feasible field equations. All agreed with exhaustive search
  and with the full Note 19 enumeration. On 160 small matrices
  the checks explicitly enumerate both span intersections at
  every chosen cut and the span of short kernel words.
* At \(r=6\) before the drawing, the reader takes shuffled integer
  weights. Exhausting all \(2^{18}\) assignments of the free
  packets gives 20 packet solutions and 17 distinct completable
  sums at the top-first cut for YES, and zero solutions for NO.
  Independently, all edge orientations determine the set of
  achievable nonzero charge patterns. Testing all \(2^{12}\)
  patterns on the **abstract vertex tables** gives 2,730 field
  failures, 448 failures after the field test and 918 feasible
  patterns, in agreement with that set.
* Scrambled rows, names, row positions and weights before drawing
  were tested for both charges at \(r=6,8,12,20\) and for the
  transformed systems at \(r=6,8\). The measured widths were
  three throughout. At \(r=20\) the scrambled plain order had
  width 13, with \(k=21\). The dense examples had 14,280 and
  25,188 pre-drawing columns. Only the sparse examples below
  were run through the full physical pipeline.

* In the step-two example at 12 columns per level the four-column
  rule finds width 11 at defect 13 and returns UNKNOWN. Removing
  the budget gives YES with 77 retained sums at the adverse cut.
  This control uses the weights before the drawing.

**Final weights.** The input to both entry points is the size
and a fresh stream of pairs of set-bit positions, traversed
in reverse order with a shifted start. The drawing, the original
system and any routing information are withheld. The checks
independently test the layout including two-page nesting, the
field marginal system, the original budget and the unrestricted
Note 19 enumeration on the decoded tables.

| \(r=6\) | Before drawing | Final \(N\) | Note 19 with defect budget | Note 19, cap lifted | Trellis | Peak sums |
|---|---:|---:|---|---|---|---:|
| Alternating charges | 5,064 | 12,299,118 | UNKNOWN | YES | YES | 17 |
| Half positive | 5,064 | 12,299,118 | UNKNOWN | EXHAUSTED | INFEASIBLE | 15 |

Both give \(k=7\), \(g=1\), plain width six and recovered width
three. The budget is 55 against 2,187 linear decompositions.
On the negative instance the twelfth packet leaves zero sums.
On the positive instance the reader's own inverse choices expand
the assignment to 4,458,718 selected weights. The test compares
the recovered cycle with the input and checks both packed integer
addition and the parity-plus-guards equations.

The untransformed example also admits its own interpretation
as prescribed edge orientations. The point here is the blind
rank computation after exact packet reduction, including when
the displayed tables have high incidence width. Finding a good
order for arbitrary residual spaces is outside the guarantee.
An informative next test would be a connected family with small
cut rank but few short dependencies, where the support rule has
little information. These are proofs in prose with executable
checks. They do not establish a counting algorithm, formal Lean
verification, a general lower bound, or a resolution of P versus NP.
