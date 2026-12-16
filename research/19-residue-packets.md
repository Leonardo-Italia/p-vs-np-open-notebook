# Learning additive constraints on groups of wires

Working proof and executable checks against
[2160de7dca65aa88ec6857febbbc389b5eb070ae](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/2160de7dca65aa88ec6857febbbc389b5eb070ae).

**Theorem.** There is a polynomially recognizable class of weight
lists, defined below by exact table operations and a subspace test,
on which one can decide existence in deterministic polynomial time.
It contains the explicit Tseitin image specified in
[Note 18](18-blind-mod-three.md), including the fixed-degree family
of [Note 16](16-polynomial-calculus.md). It also contains physical
realizations of arbitrary signed three-variable equations over
\(\mathbb F_3\) under simple occurrence conditions. These can have
arbitrarily many occurrences per variable, unbounded incidence width
and nonlinear representations of the residues.

In particular there are planar, bipartite, subcubic, alternating,
single-cycle instances with common edges forming a matching such that

* the cubic decoder of Note 18 fails before it reaches any triples,
* the exact projected factors used here have **full affine hull on
  their individual bits** over \(\mathbb F_3\),
* the inconsistency needs every one of a growing number of those
  factors, and a modular certificate using all of them is recovered
  from the weights.

Section 5 proves a boundary for this method. A single filter can
destroy every additive refutation while exact lifting still decides
the instance. With unrestricted filters, even local exactness and
consistent field marginals together leave an NP-hard problem.

Changing one charge gives feasible controls. The full-hull statement
is about those particular projections. A method keeping extra wires
or using different regions can have more information.

Only the list of \(N\) integers is input. Each has two set bits, the
selector cycle goes through \(0,\ldots,N-1\) and the target is
\(2(2^N-1)/3\) with \(N\) even. The two bit positions of an integer
are an equivalent sparse input. The algebra needs no drawing, source
codebook, variable names or grouping instructions. We first give the
algebra, then the deterministic map from the weights to its input.

## 1. Learn the values of whole groups

Consider a conjunction of explicit Boolean relations, each with a
scope of distinct bits. Partition the bits by equality of their sets
of incident relation indices. Call one group a *packet*. Every
relation sees every bit or no bit of a packet. Its values are words
in a fixed bit order. This partition is entirely observable.

Keep the possible words of a packet as its domain. Repeatedly remove
a word missing from a projection of an incident table, and remove
rows using a deleted word. A solution survives each deletion. An
empty table certifies infeasibility. Write \(D_j\) for the remaining
domains and \(R_i\) for the remaining tables on packet sets \(J_i\).

For each \(i\) compute a basis of all identities
\[
             \sum_{j\in J_i} f_{ij}(a_j)=h_i,\qquad a\in R_i,
             \qquad f_{ij}:D_j\longrightarrow\mathbb F_3 .
\]
Each function takes value zero on the first word in its domain.
This normalization costs only a change of constant. Use one column
per other word of each packet, containing its indicator, and a final
column of ones. The kernel vectors give the function values and
\(-h_i\). A basis usually has several identities per factor.

**Local exactness test.** Require the common solutions of the basis
on \(\prod_{j\in J_i} D_j\) to be exactly \(R_i\). Check by scanning
the product. It is bounded by the Boolean cube of the original
scope. When all domain sizes are one or three, first try the simpler
basis of functions linear in the enumeration \(0,1,2\) of each
three-element domain. If this fails the same exactness test,
try the full function spaces. Singletons need no column.

Put every resulting identity in its own global coordinate. Write
\(h\) for the vector of right sides and \(C_j(a)\) for the vector
of contributions of word \(a\) of packet \(j\), padded by zero
where absent. Define \(S_j=C_j(D_j)\). Each contains zero. The
original question is now exactly
\[
                       h\in S_1+\cdots+S_m .                 \tag{1}
\]
In general the right side is only a set sum. Replacing it by its
linear span can change the answer.

### A structural test for exact lifting

Start with subspace \(H=0\) and all packets active. Try single
packets first, then pairs, in index order. For a candidate \(B\)
compute the set of values
\[
         U_B=\left\{\sum_{j\in B} C_j(a_j)\bmod H\right\}
                          \subseteq V/H ,
\]
where \(V\) is the space of all identity coordinates. Use ordinary
reduction against a fixed echelon basis of \(H\). Test whether
\[
                        |U_B|=3^{\operatorname{rank}(U_B)} .
\]
If so, the image is its whole span. Store a preimage for each
value, enlarge \(H\) by this span, remove \(B\), and restart.
Use the first successful candidate. There is no search for an
optimal sequence.

When no candidate works, require the remaining packet spans
\(W_j=\langle S_j\bmod H\rangle\) to form a **direct sum**.
Check that the sum of their ranks equals the joint rank. This
is the final structural condition. It includes an empty remainder.
The test concerns the actual contribution sets, independently of
whether the particular \(h\) causes a contradiction.

**Proof.** Inductively \(H\) is exactly the set sum of the erased
packets. Every coset in an accepted image has a packet preimage,
and all differences within that coset are attainable by the
previous packets. Thus the enlarged subspace is exact. At the end,
if \(h\) is outside the joint span, elimination gives a linear
separator. Otherwise each remaining packet has a unique required
component modulo \(H\). Project along the other summands and check
membership in its actual set. Failure of that test proves NO.
On success subtract the chosen contributions. The residual is in
\(H\). Undo each enlargement in reverse, choosing the saved preimage
for its coset, leaving a residual in the previous subspace. This
ends at zero. Local exactness gives a simultaneous solution.

The pair step is useful even for two single bits with the same
nonzero direction after a quotient. Their two sets of two elements
sum to a line. Full images of individual packets already suffice
for the two main families proved below.

### Certificates

For the linear-separator case choose a row vector \(y\) vanishing
on all \(S_j\) with \(yh=1\). The certificate combines the identities
of each table using its own entries of \(y\). It gives one function
\(g_{ij}\) per incidence in the original domain order. Check only

1. on each \(R_i\) the sum of its functions is a constant \(c_i\),
2. at every packet, for every word \(a\), \(\sum_i g_{ij}(a)=0\),
3. \(\sum_i c_i=1\).

A global solution would give zero and one for the same sum.
These tests need neither a basis of identities nor confidence in
the lifting criterion. They use the exact physical preprocessing
and domain pruning. For YES, supply one word per packet and check
each table directly. The preprocessing admits constructive extension
by undoing its projections. EMPTY records a local contradiction.
For the possible failure of membership in a direct summand, BLOCKED
names that packet and the verifier recomputes the test. Only NO is
the additive certificate above. Failure of recognition yields
UNKNOWN. A valid NO can also be found before checking the final
structural condition, which is only needed for completeness.

### Why an unknown encoding can be recovered

Suppose packet \(j\) has a hidden surjection \(\pi_j:D_j\to
\mathbb F_3^d\). Suppose each table on at least three distinct
packets tests
\[
                   \sum_{j\in J_i} A_{ij}\pi_j(a_j)=b_i
\]
with each \(A_{ij}\) invertible. The maps, multiplicities of codes
and matrices can all be unknown. Every local projection is full.

Take any learned identity. Two words representing the same value
can replace one another while the other words are fixed, so its
functions descend to the vector spaces. Absorb the invertible maps
into the local coordinates. Increasing one input by \(t\) and
decreasing another by \(t\) preserves the table. Their two starting
values are arbitrary, as a third input can complete the sum.
Consequently each increment in a function depends only on \(t\)
and is common to all positions. Successive increments add. Over
the prime field this makes the common increment linear. Each
learned function is therefore affine in the corresponding hidden
value. Conversely the coordinate equations themselves occur in
the span. This proves local exactness and implies that every
\(S_j\) is a linear image of a full vector space translated to
contain zero. All packets lift. For three states every enumeration
is affine in the true residue since the six maps \(x\mapsto ax+b\),
\(a\ne0\), exhaust the permutations. The scalar shortcut works
also for unary and binary affine constraints in that case.

This argument establishes a sufficient family. The algorithm never
takes such hidden maps as input and can succeed on other tables.

## 2. The observable class of integers

[residue_weights.py](parity/residue_weights.py) implements the
following fixed preprocessing. Its checks specify the class together
with Section 1. Use the smaller neighbor of zero to orient the
cycle, so permuting the input weights does not affect the names.

**Optional physical inverses.** Check a simple cycle, opposite
parities, range and exclusion of the highest numerical pair.
Try to read both bottom-to-top selector arcs as forward 16/22
paths covering consecutive numerical intervals between the two
singletons. Require complete tiling, correct phases and a simple
alternating contracted cycle. On failure keep the original cycle.
If the last 12 columns are the induced phase-zero cap, erase it.
Scan for disjoint induced 18-column crossings in numerical order
and erase them, preserving the surviving selector order. Recheck
a simple even alternating cycle. An induced test checks the whole
path or path pair and that each path end has an external neighbor.

These operations are exact on every successful match. The
[Note 12 tile tables](12-subcubic-alternating.md#planar-hardness-with-a-shared-matching)
use inputs flipped by \(1-t\) and outputs by \(t\) for old phase
\(t\). The tiling starts in phase one. Adjacent old phases are
opposite on both kinds of wire and the singletons remain unflipped.
The [Note 11 crossing](11-planar-bipartite-alternating.md#a-bipartite-crossover)
passes the two bits independently in either phase. The cap
transmits the selector and imposes the ordinary final zero carry.
Erased widths are even. The arithmetic therefore gives both
projection and lifting, irrespective of how the matches arose.
Uniqueness on the old compiler image is the induced-pattern argument
of [Note 17](17-decoding-the-compiler.md). No old numerical core
pattern is required by this step.

**Zero boundaries and cells.** Scan even positions for disjoint
induced P and S blocks of [Note 10](10-bipartite-alternating.md#two-small-blocks).
These force zero carries at both ends. Treat every such interval
and every intervening nonempty gap as a cell. Its numerical
boundaries, including any outside ends, are zero. Compute its
exact Boolean table on the selector edges leaving it. For an
interval \([l,h)\) the weight of a selector edge within the cell
is the sum of \(2^{j-l}\) over its endpoints there. The selected
local contributions must add to \(2(2^{h-l}-1)/3\). Enumerate
internal subset sums and retain precisely the boundary words with a
complementary sum. This is ordinary integer addition with zero
outside carries. Every edge crossing cells names the same bit
at both ends. The internal edges of different cells are disjoint.

**Aliases and projection.** Identify two signals whenever their
columns in any one cell's support table are identical. Take the
transitive closure. Enforce all the identifications, delete
inconsistent rows and omit tables that are now full products.
Only equalities obeyed by every solution have been imposed.
Dropping a full product loses no condition. An unused class can
be set arbitrarily.

For the usual entrance, join tables connected through variables
that each occur in exactly two remaining tables. Within each
connected component project away all variables occurring at most
twice, including private leaves. Keep every variable of higher
occurrence. Each projected variable belongs to just one component,
so its extension is independent once the kept variables are fixed.
This is the input to the packet partition of Section 1. When all
nontrivial tables are positive exact-one triples, use the separate
simplification of Section 3 before this join.

**Size and recognition.** At any cell count its incident edges,
internal edges included once. At a component count the distinct
Boolean variables before projection. For either count \(q\) require
\(2^q\le N^4\). The code also checks the cell length, at most its
edge count. This is a work budget for materializing exact local
relations. The algebraic condition is global and is not implied by
the budget. A direct join with duplicate removal uses polynomial
space and time, even scanning two lists of at most \(N^4\) rows
per step. The optional witness trace retains full assignments to
the component's distinct bits. The domain products in Section 1
never exceed the pre-projection cubes. There are polynomially many
domains, table entries, indicator columns and identities. The
subspace algorithm makes at most one removal per packet plus a
final scan, checking at most quadratically many singleton or
pair candidates per scan. Every candidate set has polynomial
size. Rank and kernel calculations use ordinary elimination over
a field of three elements. Reading the integers is polynomial in
their actual bit length.

Thus the structural class is recognizable in polynomial time.
Include inputs where exact preprocessing empties a table. Otherwise
require successful preprocessing, local exactness and the direct
sum test after the specified removals. The routine
[member](parity/residue.py) tests the latter conditions with
the right side set to zero after the identities have been learned.
Zero lies in every contribution set, so this executes the structural
checks even when the actual instance has a linear contradiction.
The class can be intersected with the graph promises in the question.
The algorithm does not use a planarity oracle.

## 3. Inclusion of the earlier compiler image

This part supplies a second entrance to the same packet algorithm.
It does not invoke the signed-clause decoder, charge recovery or
refutation procedure of Note 18. We spell out the correctness
conditions because recognizing an apparent verifier without
accounting for its auxiliary rows could be unsound on SAT tests.

Suppose all surviving tables are ternary exact-one, written
\(E(x,y,z)\). Apply [residue_stars.py](parity/residue_stars.py).

1. In the initial triples identify distinct third names of rows
   sharing a pair. Subtraction of the exact row sums proves the
   equality. Then simplify by pins and equalities or complementary
   equalities until stable. For a row with at most two distinct free
   bits, enumerate the restricted table and replace it exactly by
   a pin, aliases, both or no constraint. Reject the shape if no
   such replacement works. Remove duplicate signed triples.
2. In the remaining triples eliminate private variables. A triple
   with one private position projects to the condition that the
   other two signed literals are not both true. Require every
   triple to have zero or one private position. Require the triples
   with none to be pairwise disjoint on their variables. Call them
   centers. Each projected pair must join a center variable to
   a noncenter variable.
3. Project each center with its incident pairs onto its outside
   neighbors, requiring at most three distinct such neighbors.
   This costs a constant amount of enumeration. Only outside
   neighbors can be shared between these stars. Apply the
   two-occurrence join of Section 2 to the resulting tables and
   intersect tables of equal scope.
4. Build packets and prune as before. In this entrance the code
   additionally identifies bijections on two domains by transporting
   one domain along the bijection, enforcing agreement on repeated
   entries, and pruning again. It applies disjoint identifications
   in factor order until stable. Each round removes a packet.
   A bijection can be undone uniquely. The resulting packet names
   refer to surviving representatives.

These are exact substitutions, intersections and existential
projections. A failed shape check can return UNKNOWN safely.

### Why this succeeds on the specified image

Use the full-scope forbidden tuples of Note 16, including all five
invalid words of each indicator triple. As in Note 18, the edge
and vertex predicates may omit invalid-domain tuples if they still
exclude every disallowed tuple of valid ports. Use a nonempty
loopless graph without isolated vertices, the ordinary private
chains, and the explicit [Note 13](13-guarded-parity.md) maps.

After the outer inverses, each two-column core gap has two equal
even-column selectors carrying a common bit to the odd column,
where it and the other two selectors are exact-one. No other
selector positions in this gap are equal on its full local support.
The P and S tables simply identify the transmitted bits. Thus the
first alias step yields precisely the cubic triples.

Here is a check that the star simplification retains exactly the
necessary constraints. Use the occurrence notation of
[Note 13](13-guarded-parity.md#a-parsimonious-cubic-source-with-12c-clauses).
The overlapping nonidentical pairs share \((a_p,b_p)\) or
\((z_j,w_j)\). Retained copy triples are disjoint and every other
row touches at most one copy. The three side rows at each step
are mutually disjoint, also across steps, and use at most one
element of each private pair. The exceptional \(t_C\) occurrence
row uses a private pair at the first step and the side row
containing \(t_C\) is at the last step, with \(C>1\). The other
comparisons meet in at most one name outside the indicated pairs.
Duplicate rows at singleton cycles give no new identification.
The shared-pair operation therefore recovers the old variables
and joins the chain bits to the true copy.

The repeated false name in the first retained triple forces
\(F=0,T=1\), hence all \(t_j=1\) and \(z_j=w_j=0\).
Then \(a_1=b_3=0\), \(b_1=1-x_1\), \(a_3=1-x_3\),
\(b_2=x_1\) and \(a_2=x_3\). Each follows by a one- or two-bit
simplification. The remaining middle occurrence row becomes a
duplicate of the retained triple. This eliminates the entire
verifier by forced substitutions. In particular no row is
discarded merely because it looks auxiliary.

The companion pairs now become complementary literals. Each
choice bit occurs in its center and in at least one additional
row. Every original bit occurs at least five times before chain
splitting and every private link twice, with both occurrences
retained in the choice constraints. The only private positions
are the slacks. Eliminating them leaves one disjoint star per
width-three clause. A central choice is possible exactly when
its literal is true and all earlier ones are false. Projecting
the star thus gives the clause without ever determining its literal
order. All original clauses here have width at least three on
distinct coordinates.

The two-occurrence join eliminates exactly the links. Projecting
\((A\lor t)\land(\neg t\lor B)\) gives \(A\lor B\), so a chain
recovers the forbidden word. A width-\(w\) clause has \(2w-3\)
distinct coordinates including links. At degree \(d\) at least
\(2\cdot3^{d-1}\) forbidden valid-port words are present.
Consequently \(2^{6d-3}\le N^4\) using the cubic size
\(12(1+n_{\rm CNF}+7m_{\rm CNF})\le N\). The width-six and
width-three cases are covered even for one edge.

After intersection, the three bits of a directed port have
identical incidence. Different ports are distinguished by their
own three-bit domain scopes, even at degree one. Each packet has
three valid words, possibly restricted by a unary charge. Domain
pruning corresponds to projection of affine relations in their
true trit coordinates. Starting with full or singleton domains,
each nonempty unary projection is full or a singleton. Every
bijection collapsed by the code is affine in the current trit
coordinates, as is any renaming. This remains true after each
identification and intersection. The scalar test of Section 1
therefore succeeds, and every individual contribution set fills
its span. Inconsistent components are detected even when the
whole graph has total charge zero. This proves inclusion for the
specified image without an assumption that the candidate proof
of Note 18 is correct.

## 4. Physical families beyond the cubic core

The following realization shows why the learned functions matter.
Take equations
\[
                     \sum_{j\in J_i} s_{ij} z_j=b_i ,
       \qquad |J_i|=3,\quad s_{ij}\in\{1,-1\}
\]
over \(\mathbb F_3\) on distinct names per row. Assume each
variable occurs in at least three rows and distinct variables
have distinct sets of incident row indices. There is no upper
bound on the incidence degree. In particular a column can have
three positive entries. The construction below uses \(O(m^2)\)
physical positions for \(m\) equations.

### Arithmetic blocks

Use the two-path \(+,0,-\) blocks of
[Note 14](14-decision-frontiers.md) at zero boundary carries.
The selector output weight minus the selector input weight
means the difference of their Hamming weights. It is respectively
\(1,0,-1\) modulo three, with every such pair of words supported.
On three channels apply five gates on channel pairs
\[
                  01,\ 02,\ 01,\ 02,\ 01 .
\]
Use \(+,+,0,-\) followed by \(-,0,+\) for right side \(0,1,2\)
respectively. The exact result is all pairs of triples of output
minus input weight \(b\) modulo three. The three supports have
22, 21 and 21 rows.

Two more zero-carry blocks use the following local paths in order.

| Block | Paths |
|---|---|
| Equality | \(4,5,2,1\ /\ 0,3\) |
| Control | \(6,1,10,3\ /\ 2,7\ /\ 8,5,0,11,4,9\) |

The first enforces equality of all four terminals. For the second
the complete support, in input to output order, is
\[
  000\to111,\quad 001\to010,\quad 010\to001,\quad
  010\to100,\quad 100\to100,\quad 111\to111.
\]
Thus with inputs \((x,y,u)\) and outputs \((x,v,y)\) its exact
effect is \(u=v=[x=y]\).

These are finite identities with short exhaustive proofs.
[The construction checker](parity/residue_build.py) uses the
integer subset calculation in [sharp.py](decision/sharp.py)
on each block and composes the five gates by sets of reachable
word pairs. For the control row, fix the two transmitted bits
as indicated and test the sixteen possible quadruples.
No block requires uniqueness of internal choices.

### Wiring and recognition

Use two three-channel mixers per equation, one with the indicated
signs and charge, the other with all signs and charge negated.
For each variable occurrence add one control. On the mixer where
its sign is positive take that channel's output as \(x\) and
its input from the control output \(v\). On the opposite mixer
take the input as \(x\) and send the output to the control input
\(u\). The remaining two through-signals of the control are the
same \(x\) and a second bit \(y\) of this variable. This gives the
single intended relation with
\[
      z=f(x,y)=x-[x=y],\qquad (f(00),f(01),f(10),f(11))=(2,0,1,0).
\]
Both mixers impose it, so every legal tuple lifts. All three
residues have representatives.

To identify many terminals carrying one bit, pair the source
terminals arbitrarily with the same number of destination terminals.
Insert the first path of one equality block in each link.
Connect their second paths in a directed cycle. This enforces one
common bit and permits either value. The source and destination
counts balance separately for \(x\) and \(y\) by the opposite
mixers and the through ports of each control.

In numerical order put a P after every elementary block, splicing
its path after the block's first path. All required carries are
now zero. The selector paths run from even to odd and their
links from odd to even. Join the resulting cycles by appending
S blocks numerically. For two links in distinct cycles exchange
their destinations and insert one S path per exchanged link.
The crossed equality table preserves the original two values.
Iteration produces one cycle. No path in any elementary block
has an additional internal link to a terminal of that same block.
In particular the equality rings use distinct blocks. All P
and S occurrences are induced. The length before planarization
is divisible by six. The two opposite mixers have combined
length 96 whether their final gates are two minus
gates or a zero and a plus gate. More directly, each mixer has
a common prefix of length 38 and the suffix lengths are
10, 12 or 8. Opposite suffix lengths sum to 20.

Apply the drawing, crossing disks, final cap and matching
replacement of [Notes 11](11-planar-bipartite-alternating.md)
and [13](13-guarded-parity.md#transfer-to-all-promises-at-once).
These stages require an alternating bipartite selector cycle
with a numerical order, independent of its origin. Start its
traversal just after the highest column. The terminal cap makes
the highest pair nonadjacent. There are \(O(m)\) columns before
the drawing, at most quadratically many crossings and bounded
expansion per remaining column. The result has one simple cycle,
strict distinct weights, even alternating target, planar bipartite
subcubic union and exactly the matching overlaps.

For unambiguous erasure the checker performs 1,074 offset tests including the filter below.
Compare X, P, S and the cap against each other and every elementary
block, and compare the two matching paths with one another,
skipping identical placements. Required selector edges either
exceed degree two or violate a required induced edge set on
the overlap. Thus no spurious X can meet a true X or the cap.
If it met neither, its interval would persist after erasure
unless the two path ends were joined. That would form a separate
cycle on 18 vertices. In the original order the long interval
would meet a P or S because all gaps have length at most 12.
The overlap tests exclude this. A false P or S would meet a
true one or a listed elementary block, also excluded. This is
the induced-edge argument of Note 17 with the additional
patterns checked. Conversely the first gap is the eight-column
plus block. The decoder in Note 18 expects
a P at position two and cannot parse the result.

After aliasing, the equality blocks identify all intended copies.
The gate and control tables have no coinciding columns before
aliasing. The two \(u,v\) links at a control remain private since
aliases are taken **once** before restricting the tables.
The private incidence graph per equation connects its two
mixers through the controls. The only signals shared across
equations are the \(x,y\) bits. Each has more than two uses.
The cluster has six outside bits, fourteen links inside the two
mixers and six links to the controls. These 26 bits fit the stated
budget. Thus each projected table is precisely the six-bit relation
displayed above. Packet incidence distinguishes the variables and
groups the two bits of each. Every packet projects onto all its
four states. Section 1 proves exact recovery for all such systems.

For unbounded incidence width, use rows
\(z_i+w_j+t=b_{ij}\) for every \(1\le i,j\le r\), \(r\ge3\).
The packet-factor incidence graph contains a subdivision of
\(K_{r,r}\) after dropping \(t\). In particular there is no bounded
treewidth assumption on this algebraic problem. To see the width
claim directly contract the subdivided edges and then \(r-1\)
disjoint bipartite edges to obtain a clique of size \(r+1\).
Contraction cannot increase treewidth by the connected-bag rule,
and pairwise intersecting connected subtrees of a tree meet in
one node (root the tree and take a deepest subtree top).

### A strict loss of information on single bits

The mixed difference \(f(00)+f(11)-f(01)-f(10)=1\) in
\(\mathbb F_3\) is nonzero. Any affine identity on the six
individual bits is an additive identity on the three packets.
By the increment proof in Section 1 its summands must be common
scalar multiples of the signed \(f\), up to constants.
Their mixed differences force that scalar to zero. The individual
bit coefficients must then all vanish since each packet is full.
Every local six-bit table has full affine hull. Even intersecting
all those bitwise hulls gives no obstruction.

For \(n\ge4\), \(3\nmid n\), use the cyclic equations
\[
                    z_i+z_{i+1}+z_{i+2}=b_i .
\]
They satisfy both occurrence conditions. A dependence of rows
satisfies the same recurrence backwards. Subtract consecutive
recurrences to see that the coefficients have period three,
hence are constant. The all-ones dependence works. Thus the
rank is \(n-1\), every proper subset of rows has full row rank,
and feasibility is equivalent to \(\sum_i b_i=0\). Since every
state has a representative, these statements also hold on the
packet tables. Every additive refutation must use every row.
The raw divisibility test on physical size passes in both cases.
This separation concerns affine summaries on **these projected
bits** and the specified cubic parser. It is independent of any
complexity hypothesis.

## 5. Where additive proofs and exact lifting part company

### A complete alternative for the certificate language

Fix the packet domains and the projected tables. Allow **any**
function of one packet per incidence in an additive certificate,
including functions outside the particular basis used in a run.
Exactly one of the following systems is feasible over \(\mathbb F_3\).

* There is an additive NO certificate of Section 1.
* Each table has row weights \(\lambda_{ir}\) summing to one.
  The induced marginal at each state of a packet is the same
  at every incident table. These are field coefficients, which
  may include \(2=-1\).

Indeed, introduce common unknowns \(m_{ja}\) for the marginals.
The second system has equations
\[
 \sum_{r\in R_i}\lambda_{ir}=1,\qquad
 \sum_{r\in R_i:r_j=a}\lambda_{ir}-m_{ja}=0
       \quad(j\in J_i,\ a\in D_j).
\]
If it is inconsistent, elimination combines its equations to
\(0=1\). Let \(c_i\) be the multiplier of the normalization
and \(-g_{ij}(a)\) that of the marginal equation. Vanishing of
the coefficients of the row weights gives the local constant
identities. Vanishing of the coefficients of the common marginals
gives cancellation packet by packet. The right side gives
\(\sum c_i=1\). The same calculation in reverse proves exclusion.
This alternative works even on tables failing the local
exactness test. The direct marginal calculation in
[residue_boundary.py](parity/residue_boundary.py) is independent
of the search for function identities.

### A single missing residue

On any chosen variable \(j\) in Section 4 insert the Note 14 zero
filter \((4,1,2,3,0,5)\) into a link carrying \(y_j\), followed
numerically by a P as usual. The zero-carry table transmits only
zero. Include the filter in the overlap audit. It contributes a
unary table on \(y_j\) after aliasing, so this name separates
from \(x_j\) in the packet partition. The unary domain prunes to
zero. Now \(f(0,0)=2\) and \(f(1,0)=1\). The possible residues
have lost precisely zero. This remains an exact table projection,
with the original physical promises. The filter is a selector
constraint inside this construction. The public carry-pin extensions
of Note 17 still require a matched cubic core.

Take the cyclic system of Section 4 for \(3\nmid n,\ n\ge4\).
Reverse the sign of \(z_0\) in row zero alone, and impose the
filter on \(y_0\) alone. Let row zero have right side \(b\)
and every other row have zero. Summation gives
\(-2z_0=b\), so \(z_0=b\). The homogeneous kernel of the original
cyclic matrix consists of constants by the same period-three
argument. Thus all residues must equal \(b\). For \(b=0\) the
filter forbids the unique field solution. For \(b=1\) it is
realizable.

**No additive NO certificate exists for the negative case.**
Every incident equation has at least two unrestricted trits.
A constant identity on that table descends to functions of the
residues by replacement within each fiber. Absorb the signs.
With a restricted trit, the two full inputs can have either of
two distinct sums. If \(g(u)+h(v)\) is constant separately at
\(u+v=s\) and \(u+v=t\), subtracting the two equations at the
same \(u\) makes \(h(v+t-s)-h(v)\) independent of \(v\).
Since \(t-s\) generates \(\mathbb F_3\), \(h\) is affine, and
so is \(g\) with the same slope. The restricted function then
has the same affine formula on both its values. Singleton bits
contribute constants. This also proves local exactness, since
the original trit equation belongs to the learned span.

Extend every restricted function by that affine formula to zero.
Its sum over incident factors vanishes also at zero whenever it
vanishes at both allowed values. The local identities continue
to hold at the all-zero trit solution. Evaluating there would
force the sum of the constants to vanish, ruling out NO.
In contrast, the unrestricted packets have full linear images
and after their removal only one restricted packet can remain.
The direct-sum test passes and exact membership returns BLOCKED.
This distinction would be invisible in an algorithm that only
tested whether a linear contradiction exists.

### A parameter for dependent residual packets

After the full-image removals define
\[
 k=\sum_j\dim W_j-\dim\left(\sum_j W_j\right).
\]
For each remaining packet take a basis of its projected span.
The linear map from the external direct sum of these coordinate
spaces into \(V/H\) has nullity \(k\). An attainable field
target has exactly \(3^k\) decompositions in the spans. Find
one by elimination, add each kernel vector, and test whether
every component has an actual state preimage. On success lift
as in Section 1. Otherwise the list certifies impossibility by
recomputation. This gives a \(3^k\operatorname{poly}(N)\) decision
algorithm whenever the preprocessing and local exactness tests
succeed. It is polynomial for \(k=O(\log N)\). The default
direct-sum test is the case \(k=0\). The optional implementation
allows \(3^k\le 1+\sum_j|D_j|\) and reports EXHAUSTED for a
nonempty linear fiber with no realizable decomposition. This is
a global rank parameter.

Here is an example at \(k=1\). Filter all six variables. Use
every triple formed by a pair from \(1,2,3\) and one name
from \(4,5\), each with right side one. Add three copies of
\((4,5,6)\) with right side \(h\). All signs are positive.
Write \(X_j=z_j-1\in\{0,1\}\). A triple of right side one
is exact-one, and a triple of right side two is exact-two.
The six initial equations imply \(X_1=X_2=X_3=a\) and
\(X_4=X_5=1+a\) in the field. The last equation gives
\(X_6=h-2+a\). The first five bits require \(a=0\) for
a Boolean solution. Thus \(h=1\) fails and \(h=2\) succeeds.
Both have a full affine line of field solutions. All six columns
are nonzero and pairwise nonproportional by their distinct
incidences. Their rank is five. No initial single bit or pair
fills its span. The direct test returns UNKNOWN on both cases
and the three-point fiber test decides both.

### Hardness with unboundedly many filters

**Theorem.** Decision remains NP-hard on physical inputs passing
the exact preprocessing and local additive tests, even when the
normalized marginal system is feasible. This is a promise about
the tables and certificates specified here. It also gives an
NP-complete restricted language if membership in the promise is
tested first, since those checks take polynomial time and a subset
is an NP witness.

We prove the additional promise, as ordinary hardness would not
give it. Start from a signed 3-CNF instance as in Note 13. Replace
the repeated-name constant triple in the positive reduction by
\[
 E(T,p,q),\quad E(T,p,r),\quad E(T,q,r),\quad E(T,F,s)
\]
with fresh \(p,q,r,s\). Over bits \(T=0\) would require three
pairwise unequal bits, so \(T=1,F=0\). Retain the companion rows
and the first-true gadgets of Note 13. All triples have distinct
names and Boolean feasibility is precisely that of the formula.
For clarity, a chosen literal must be true by its companion row
with the choice, and all preceding literals must be false by the
other rows incident to the choice. Conversely the first true
literal fixes a valid choice and all slacks.

Irrespective of satisfiability, the **field** row-sum equations
are consistent. Use the same constants, choose any input bits
with their complements, select the first position in every
clause and set each private slack to one minus the two prescribed
entries in the field. Each slack is used just once. To give
each existing name \(x\) a distinct incidence set and at least
three occurrences, add three copies of each of
\[
 E(x,a,b),\quad E(x,a,c),\quad E(x,b,d)
\]
on four auxiliaries private to \(x\). Set \(a=d=1-x,\ b=c=0\),
valid for both domains. The five incidence signatures on these
rows are distinct, nonempty, and separated from the other
groups. Size stays linear.

Apply Section 4 to all these triples with positive signs,
right side one and **every** second bit filtered. Each residual
bit \(X_j=z_j-1\) takes values zero and one, so the resulting
physical list has a witness exactly when the original formula
does. The projected factors are exact-one on the three free
bits, with singleton coordinates for the filters. Every free
bit has full local projection. These are exact Boolean zeros
of additive equations. For a field solution \(X\), give the
three one-hot rows of a factor coefficients \(X_i,X_j,X_l\)
in their corresponding positions. They sum to one, and every
occurrence of a bit has marginal \(X_j\) at one, \(1-X_j\) at
zero. The singleton factors agree as well. The alternative
above excludes **every** additive NO certificate on these
tables, including on the unsatisfiable outputs. All columns on
free bits are pairwise nonproportional, and the constant vector
is in the kernel because each row has three entries. Thus
the direct-sum criterion does not cover this reduction.

This identifies a limit of a particular certificate language
and a source of hardness when lifting is unrestricted. The
reduction gives no unconditional separation of complexity
classes. Neither adaptive case analysis nor identities on
larger joint scopes are excluded by the marginal obstruction.

## 6. Reproduction and limits

The new code is contained in this note and the six files
whose names begin with `residue` in the parity directory. It uses the
existing arithmetic blocks. Only the test generator imports the
earlier compiler and decoder for comparison. From the repository
root, use Python 3.10 or later with assertions enabled. The ordinary
checks need the standard library. The large drawing checks used
Python 3.12.14 with NetworkX 3.7.

~~~sh
python3 research/parity/residue_checks.py
python3 research/parity/residue_checks.py --full
python3 research/parity/residue_build.py --physical
python3 research/parity/residue_build.py --old-physical
python3 research/parity/residue_boundary.py --physical
~~~

The second command includes the first. The last four commands can
take several minutes and several GB of RAM. Run them sequentially.
On a weight file beginning with the list length, followed by one
hexadecimal integer with a 0x prefix or two bit positions per line,
use the following commands. Run the second after successful search.

~~~sh
python3 research/parity/residue_weights.py weights.txt > certificate.json
python3 research/parity/residue_weights.py weights.txt --verify certificate.json
python3 research/parity/residue_weights.py weights.txt --defect
~~~

[The independent small oracles](parity/residue_checks.py) include
the following tests.

* Direct integer meet-in-the-middle on 902 alternating bipartite
  cycles through ten columns, two positive. These small controls
  need no assumption of planarity. Of 400 random Boolean table
  systems, 147 emptied under pruning, 126 gave YES and 127
  returned UNKNOWN. All decided cases agreed with exhaustive
  assignments. A triangle of disequalities exercises BLOCKED.
* Direct enumeration on 2,000 random set-sum inputs to the lifting
  stage gave agreement for all 424 YES, 751 NO and 243 BLOCKED
  results. The other 582 inputs returned UNKNOWN.
* Independently permuted nine-word domains on six edges with
  two-dimensional hidden coordinates, four local vector equations
  and eight recovered scalar laws. One balanced and one inconsistent
  right side gave YES and NO. These are algebra tests.
* Twelve nonlinear systems on four, five or seven packets, six
  feasible. The test shuffles actual integer weights at the
  pre-planarization stage, compares both packet and trit brute
  force, checks full bitwise affine rank, and corrupts the
  certificates. Two further systems use linear differences in
  place of the nonlinear control.
* The exact-one entrance on separately permuted cubic triples.
  For the full forbidden-word encoding of the complete graph on
  four vertices, both cases had 1,469,556 rows. For the version
  excluding only wrong valid ports beyond the domains, both had
  66,396. In each case there were six ternary representatives and
  four nine-row tables after bijection elimination. Adding one to
  a single charge changed YES to a modular NO. Other controls
  include parallel edges and disconnected components with total
  charge zero.

**Full nonlinear test.** Use the four cyclic equations above
with charges \((0,1,2,b)\). The first column below is the charge
choice. The widths depend on the chosen rotation.

| \(b\) | Before planarization | Crossings | Final columns | Result |
|---:|---:|---:|---:|---|
| 0 | 2,172 | 11,995 | 3,922,914 | YES |
| 1 | 2,172 | 11,994 | 3,922,626 | NO |

The solver sees only the number of edges and the final set-bit
pairs, rotated and reversed. The earlier decoder rejected both
structures. The pin decision procedure from commit 2160de7 also
returned UNKNOWN for each. The existing layout test checks the physical promises,
including a two-page planarity certificate. In the YES case the
packet assignment was lifted using local choices recorded by the
reader, without supplying the original charges or wiring. The
cycle was compared to the input and 1,420,084 selected weights
were checked by packed integer addition and by the guards.
In the NO case all twelve incidence functions were the same
vector \((0,2,1,1)\) in the reader's four-word order. Each packet
is incident three times. The four table constants were \(0,1,2,1\)
in equation order, whose sum is one in the field. Altering one
entry failed verification. This is a short certificate for an
instance passing the simple size congruence.

**Old physical controls.** The old physical check reuses only the
forward generator of Note 18 for its one-edge example. The two
widths were 63,009,966 and 63,007,398. The new procedure returned
YES and EMPTY respectively. This example already has an empty
joint local support on the negative side. The nonlinear example
above is the test of a genuinely global sum.

**Filter boundary.** The one-filter test checks the two right sides
for sizes 4, 5 and 7 and the six-filter pair before planarization.
It also compares 1,200 residual systems to direct enumeration
and tests the padding and field assignment on three signed inputs.
On the final four-variable one-filter instances, 3,988,278 columns
gave BLOCKED and 3,987,906 gave YES with a checked integer witness
of 1,444,063 selected weights. In both cases the normalized field
marginals were feasible. The original cubic reader and the two
pinned readers of Note 17 rejected both structures. The later
guarded and adaptive cubic searches in Note 18 require a recovered
core and address a different family. No inclusion is asserted for
all their optional controls.

The theorems concern existence. Different codes of a residue can
have different multiplicities and local projections need not be
unique. Neither the lifting criterion nor the affine-hull separation
gives a counting theorem, a general time lower bound, or a solution
of P versus NP. These are proofs in prose with executable checks.
No Lean verification or independent human review is claimed.
