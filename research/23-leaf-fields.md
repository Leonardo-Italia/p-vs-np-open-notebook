# When can distant leaf fields change a planar decision?

Based on [0da8bd61abdc4b48ef9f72560d7130be8354df85](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/0da8bd61abdc4b48ef9f72560d7130be8354df85).
The [reproduction](parity/leaf_fields.py) uses the public reader.

## 1. A charge boundary for decision

Use the specific systematic basis of [Note 21](21-signed-windows.md)
after the full-image projections of Notes 19–20. Reject an empty
factor table or a target outside the residual column span over
$\mathbb F_3$ before forming the loss. Throughout, the reader
has recognized the binary representation and this consistency
check has passed. Assume every pivot test has three distinct
arguments. Write it as

$$
a+b+c+z=h\pmod 3
$$

with literals on free bits, its own binary pivot $z$, and charge
$h\in\{0,1,2\}$. The loss $U$ counts, over the integers, how many
pivots would equal 2. Thus the decision question is whether its minimum
is zero. Variables or whole scopes may recur in different tests.
Write $s_i=(-1)^{x_i}$. A **field** is a nonzero linear coefficient
in the multilinear spin expansion of $U$. The pair graph consists of
the nonzero quadratic coefficients, with no reference vertex.
The raw graph joins any two free bits in a common test.

The distinction matters for [Note 22](22-planar-energy.md). Its
one-reference algorithm checks planarity **after** joining a common
vertex to all bits with fields. The theorem below requires
planarity only of the pair graph.

**Theorem 1.** Suppose all cubic coefficients vanish and the pair
graph is planar. For any fixed nonempty allowed set of charges the
following classification holds.

| Allowed charges | Decision |
|---|---|
| Only 2 | Polynomial by Note 22 |
| Any nonempty subset of {0, 1} | Polynomial even without pair planarity |
| 2 and at least one of 0 and 1 | NP-complete |

For the last row, both graphs can be connected and planar. The pair
graph can be bipartite of maximum degree three, with the fields
**exactly** at leaves. In $2U$ every nonzero field and coupling has
absolute value one. Each free bit occurs at most 20 times. For any
fixed $0<\alpha<1$, both girth and minimum distance between marked
leaves can be at least $k^\alpha$ for $k$ free bits. These distances
are in the pair graph. The minimum field-face cover over **all**
embeddings is computed below for the reduction.

**Theorem 2.** For charges in $\{0,1\}$, two distinct forbidden sets
on every used scope suffice for polynomial time. With just charge 0
and pairwise disjoint surviving cubic supports, decision is already
NP-complete. The raw and pair graphs can again be connected and planar.

Both statements transfer to the weight inputs in Section 6. The
restrictions refer to the recovered tests. Failure of the reader or
a promise is outside the result. We use many-one reductions
for existence. No counting transfer is needed.

[Barahona](https://doi.org/10.1088/0305-4470/15/10/028) already
established the contrast between planar Ising optimization with and
without a field. Here the threshold is fixed by **zero violations of
actual ternary windows**. We must realize the energy and its threshold
together. The earlier hardness for a planar exact-one quotient in
[Note 17](17-decoding-the-compiler.md) gives no such control over this
energy. [Sections 24–29 of Note 22](22-planar-energy.md) cover the
few-face algorithm and particular weighted or transfer examples.
The constructions below use general overlapping triples, and do not
settle the physical count of its fixed grid.

## 2. The polynomial sides

Complementing all three literals and the pivot sends $h$ to
$1-h\pmod3$ and preserves the forbidden set. It interchanges 0 and 1.
For charge 2 the free literals must be not all equal, denoted
$N(a,b,c)$. In literal spins $A,B,C$,

$$
4[N\text{ fails}]=1+AB+AC+BC .
$$

There are no fields, so the planar matching algorithm in
[Note 22, Section 1](22-planar-energy.md) applies directly.

Write $R(a,b,c)$ for charge 0. This forbids Hamming weight one.
On a fixed ordered scope its forbidden words are the three neighbors
of a center $p$ in the three-cube. The center is the mask of
complemented literals, after converting charge 1 if necessary.
The forbidden words occupy one parity class except for the antipode $\bar p$.
The cubic coefficient in $8U$ from this row is three times the
common spin product of the forbidden words. Cancellation occurs
separately on each support. When all charges are 0 or 1, every used
support with cancellation therefore has centers of both parities.

* Two opposite-parity centers $p,q$ leave exactly
  $\{\bar p,\bar q\}$. Distance one fixes two bits. Distance three
  gives equalities up to complementation.
* Two distinct centers of the same parity leave exactly one whole
  parity class. The two missing antipodes are different.

Additional tests on the same triple either leave the two-word set
unchanged, shrink it to one or zero words, or, in the single-parity
case, keep the same parity class. When both parities occur, start with an opposite
pair. All resulting nonempty relations
are affine over the **binary** field. Enumerate the eight words per
scope, reject empty intersections and solve the resulting equations
by Gaussian elimination. To obtain these equations one can list
the binary linear forms on the triple that are constant on the
allowed set and prescribe their constant values. Their common
solution set is the affine hull, hence the allowed set itself.
This proves both polynomial claims. Identical tests alone do not
qualify as two distinct forbidden sets.

## 3. Building a quadratic instance with isolated fields

Use [Moore and Robson, Sections 3.1–3.2](https://arxiv.org/pdf/math/0003039)
for NP-completeness of cubic planar monotone one-in-three SAT. Let
$q\ge 1$ be its number of clauses, also its number of variables by
regularity. Let $c$ be its number of connected components. Each
clause uses three distinct names. Take an even length $L\ge2$.

### Local identities

Each construction below contributes to $2U$. Copies always have
different pivots.

1. Two copies of one NAE test give a triangle of cost
   $1+AB+BC+CA$. Each edge term $J s_u s_v$ prefers product
   $-J$. A triangle has an odd number of unmet preferences,
   exactly one for NAE.
2. An equality wire from $u$ to $v$ starts with
   $N(u,\neg v,t),N(u,\neg v,\neg t)$ and two copies of
   $N(u,v,t)$ for a fresh $t$. Its cost is
   $2+s_us_t+s_vs_t$. Zero means $u=v=1-t$.
3. Make a pin with leaves $a,b$ and root $t$. Use two copies
   **of each** of $R(a,b,t),R(a,b,\neg t),N(a,b,t)$.
   Four times the sum of the two single R losses is
   $3+s_a+s_b-s_as_b$, since it vanishes precisely at
   $a=b=1$ and is one otherwise before scaling. The full pin costs

   $$
   4+s_a+s_b+s_as_t+s_bs_t .
   $$

   It forces $a=b=1,t=0$. Only the two leaves have fields.
4. Subdivide a term $Js_us_v$, $J=\pm1$, by adding two copies
   of $N(\ell_u,v,w)$ with fresh $w$ and literal spin
   $-Js_u$ for $\ell_u$. The old term plus the new costs is

   $$
   1-Js_us_w+s_vs_w .
   $$

   Minimizing over $w$ gives precisely the old term. In window
   language the two extra rows always admit an extension.

Replace each original triangle edge and each pin arm by a path of
length $L$. The wire already has length two. To obtain the uniform
length start its first split with the two special wire tests and two
NAE copies from item 2, then apply item 4 as needed. On a given
edge, after each split continue on only one new segment. Retire
the left endpoint first, then the right, alternating thereafter.
Thus each endpoint participates in at most two further splits on
that path. New vertices have no other uses. The raw graph keeps
the subdivided chords, but each split stacks a triangle on the
current segment in a narrow strip along that edge. One can draw
the chain on a fixed side of the initial edge, placing each next
triangle on the exposed boundary. In a pin the raw graph also
retains the edge between its leaves. Draw it inside the pin disk
before adding the subdivision triangles along the arms. This
preserves raw planarity.

### Wiring a clause

Make one vertex per source variable. At a clause with neighbors
$v_0,v_1,v_2$ take three central terminals $F_i$ forming an
all-positive NAE triangle. Add three more triangles
$N(U_i,W_i,\neg Z_i)$, with indices cyclic modulo three. Add one
pin with root $t_i$ for each of these outer triangles. Use two
junctions $A_i,B_i$ and the six equality wires per index

$$
v_i A_i,\quad A_i B_i,\quad B_i F_i,\quad A_i U_i,
\quad B_{i+1} W_i,\quad t_i Z_i .
$$

At zero loss the central triangle requires NAE of the three input
bits. Each outer triangle sees $(v_i,v_{i+1},1)$, excluding two
simultaneous ones. Together they require exactly one. Conversely
every valid clause assignment extends, including through every
subdivision.

For a drawing, contract the triangles, merge $A_i,B_i$ to $S_i$
and set the pin branches aside. The resulting clause disk is a
$K_4$ with center the central triangle and rim $S_0,S_1,S_2$.
Each rim edge has one subdivision vertex for its outer triangle.
The external wires enter at the three rim corners. Either order of
the corners up to rotation is possible. At a corner the external
wire and the outgoing rim edge are consecutive, permitting the split
into $A_i,B_i$. Expand the center inside its disk and draw each
outer triangle with its pin in the adjacent exterior sector of
the rim. This construction respects the source embedding.

Join multiple components in a chain. Choose one $t_iZ_i$ wire
in each component and insert one junction on it per required
connection, splitting it into equality wires. Use one extra equality
wire between the corresponding junctions of consecutive components.
Every such junction carries zero at a solution. The wires can be
joined through a common outer face by exposing the chosen pin
branches. These connections are bridges in the pair graph before
path expansion. The same edge strips give a planar raw drawing.
This step avoids any connected-source assumption.

### Parameters and the zero threshold

Before length expansion the skeleton has $28q+2(c-1)$ vertices
and $e=36q+3(c-1)$ edges. Per clause the edges are twelve
triangle sides, six pin arms and eighteen wires. After expansion
there are

$$
k=eL-8q-(c-1)\quad\text{free bits},\qquad
m=2eL-10q\quad\text{windows}.
$$

Indeed each triangle uses two rows initially, each pin six,
and each wire two before counting its first subdivision. Every
extra edge of path length adds two rows. All non-leaf skeleton
vertices have degree three. Its uniform subdivision is bipartite
and has girth $3L$. The $6q$ fields are exactly the leaves,
mutually at distance at least $2L$. For any fixed $0<\alpha<1$
choose $L=2(40q)^j$ with a fixed integer
$j\ge\alpha/(1-\alpha)$. Since $k\le40qL$, the stated
spacing follows with polynomial size. The long paths are
subdivisions and can be compressed. No robustness to such
preprocessing is asserted.

Let $D$ count unmet pair preferences and unmet unary preferences
(each leaf prefers 1). The identities give

$$
2U=eL-2q+\sum_{uv}J_{uv}s_us_v+\sum_{a\text{ leaf}}s_a,
\qquad U=D-4q .
$$

To see the offset, every one of the $eL+6q$ preferences
contributes $-1$ when met and $+1$ otherwise. Each of the
$4q$ vertex-disjoint expanded triangles needs at
least one unmet edge, since subdivision preserves the product of
preferences along its path. Hence $U=0$ precisely when this
edge bound is attained and all fields are satisfied. This is
a hardness result at a specified lower bound. No threshold oracle
or adjustable real coefficient is part of the reduction.

**Without unary preferences, the bound is always attained.**
Join the three variable neighbors of each original clause as a
triangle in its clause disk, using parallel tracks and suppressing
duplicate edges. The resulting variable graph is planar.
By the [four color theorem](https://thomas.math.gatech.edu/FC/fourcolor.html)
group its four colors into two pairs. Every clause uses three
distinct colors and is therefore NAE in the grouped bits. The
outer triangles can now choose their third bit independently
to satisfy NAE, since each root is free with its arms extended
accordingly. Complement the entire assignment of each source
component if needed so its one chosen connection root is zero.
All connecting wires extend. Thus even when a ground state of
the unmarked pair model is available by planar matching, deciding
whether **some** ground state obeys all requested leaf values is
NP-complete. This corollary also makes sense directly on the
signed graph, where optimality without marks is checkable in
polynomial time.

## 4. Exactly how many faces are needed?

The minimum number of faces covering all fields, minimizing over
plane embeddings of the mixed construction, is

$$
q+c+1 .
$$

Here the figure concerns the graph after cancellation, before any
additional variable elimination. In particular changing the embedding
alone cannot bring the construction within a constant face budget.

First take one connected source component with $p$ clauses.
A connected cubic bipartite graph has no bridge. Across a cut the
difference between the numbers of outgoing incidences of its two
colors is a multiple of three by counting degrees on the cut side,
which rules out a single cut edge. Deleting a degree-three vertex
therefore leaves the remainder connected, since otherwise one
component would have just one incident edge to the deleted vertex.

In any plane drawing contract each clause to the subdivided $K_4$
of Section 3, keeping each pin as a pendant branch at the
corresponding rim subdivision vertex. Suppress the degree-two paths.
These operations cannot increase the number of faces needed in
this particular drawing. Contract non-loop edges while retaining the
marked leaves and delete the resulting loops. Faces persist or merge.
In the reduced graph both leaves of a pin see the same face.
On deleting that pendant tree, record a demand on one side of the
rim edge at its subdivision vertex, called a socket. A cover must
reach each socket on at least one of its two sides.

The graph exterior to any one clause, including its three incoming
wires up to the corners, approaches that clause through a single
face of its local $K_4$, by connectedness after clause deletion.
That face contains all three corners and so is the rim face.
The other three faces are internal to that clause and each sees
just one socket. Each socket also sees one external face.
There are $p+2$ external faces. Indeed the graph with sockets
and without pendants has $8p$ vertices and $12p$ edges, hence
$4p+2$ faces in all. Every external face has a socket, since
the central spokes have internal faces on both sides and the
incoming wires alone form disjoint stars with no closed facial
boundary. Equivalently, on reaching a corner from a variable
the boundary must continue along the rim.

Group sockets by external face. Every group needs a distinct
covering face since its alternative internal faces serve no other
group. Conversely put each pendant on its external side in the
expanded drawing of Section 3. Expanding each outer triangle with
its third terminal on that side keeps the pendant incident to the
intended face. Use all $p+2$ external faces.

Finally reconnect the $c$ components. Each joining path merges one
face from each side. In any drawing a cover on the joined graph
induces covers on the separate drawings with total size increasing
by at most one per join. Conversely the selected branches can
all be placed on their components' outer faces, which belong to
the displayed covers. The joins merge these faces. The optimum
is therefore $q+2c-(c-1)$, as claimed. This linear dependence
on source size does not prove a running-time lower bound in the
face parameter.

## 5. Removing charge 2 but allowing disjoint cubics

Use the same planar source. The following identities involve only
charge 0, with a fresh name where indicated.

* $R(u,v,w)$ and $R(\neg u,\neg v,\neg w)$ enforce
  $u=v=w$. Use this wire with a fresh $w$.
* For a binary test on literals of $a,b$, take a fresh pin $p$
  and helper $d$. The pair $R(p,a,d),R(p,\neg a,d)$
  forces $p=d=1$ independently of $a$. Now $R(a,b,p)$
  implements OR and $R(\neg a,\neg b,p)$ implements NAND.
* For OR of three bits $x,y,z$, take $R(x,y,l)$, wire
  $l$ to a fresh $r$, and use binary OR on $r,z$.
  If both first inputs vanish then $l=0$. Otherwise
  $l=1$ is always available, giving exactly the desired
  existential projection.

Use the same corners $A_i,B_i$, central terminals $F_i$,
and wires from the source variables as before. Use the ternary
OR gadget on the three central terminals. On each rim edge use
a binary NAND with its own terminals attached to the appropriate
corners by equality wires. Together these tests give exactly one.
For disconnected sources choose one rim pin per component and
connect consecutive chosen pins by the new equality wires. All
such pins have value one.

The ternary OR replaces the central triangle by two triangles joined
by a wire, with all three input terminals accessible in a disk.
Each equality helper sits beside its wire, and each binary helper
beside the edge from its pin to the first argument. Thus every
raw edge fits the drawing. The linear and quadratic terms of
$8[R\text{ fails}]$ in the literal spins are
$A+B+C-AB-BC-CA$, and the cubic is $-3ABC$.
Each equality pair retains its three pair edges. Each helper pin
pair retains the edge $pd$. The single R tests retain all their
edges because none of these pairs is shared with another single
test or a surviving helper edge. Hence even the pair graph is
connected. All paired cubics cancel. There are exactly $5q$
single tests, two at the center and three on the rim per clause.
Their supports are disjoint by the use of distinct terminals and
the wire between $l$ and $r$. This proves Theorem 2. In
particular, maximum incidence one for the surviving cubic terms
does not replace a bound on the number of pins used to hit them.

## 6. Transfer to the final weights

For every test use the [Note 21, Section 2](21-signed-windows.md)
realization. If the underlying free bits are $x,y,w$, the literal
signs are $s_1,s_2,s_3\in\{1,-1\}$, and $b$ signs are negative,
use a new full trit $t$ and binary pivot $z$. Compile once
and twice, respectively,

$$
s_1x+s_2y-t=0,\qquad t+s_3w+z=h-b \pmod3 .
$$

All indices of rows and pivots are separate even for copies.

Here is the incidence audit needed for this use of the compiler.
Each free bit has a distinct set of incident windows of size at
least two, and at least three uses in the displayed triples counting
the repeated second row.

* In the mixed construction, examine the original triangle, pin
  and first wire tests. Triangle terminals have their own external
  wires, and wire junctions are distinguished by their sets of
  wires. A first wire subdivision sees only its own wire among
  these tests. Pin roots have an external wire. The two leaves
  of each pin are distinguished by the first subdivision on
  their respective arms. All other new names are distinguished
  by their first appearance, one new name per subdivision.
  A new name with only two occurrences is third in both, so
  receives four uses. Each original vertex has at most six
  initial pin or triangle tests, at most six initial wire tests,
  and at most four additional occurrences on each incident path.
  More precisely, a root has six pin tests, two wire tests
  and at most twelve extra occurrences. A junction has at most
  six wire tests and twelve extra occurrences. A triangle terminal
  has two triangle tests, two wire tests and at most twelve extra
  occurrences. A leaf has six pin tests and at most four extra.
  A path interior has at most four introducing tests and at most
  four subsequent occurrences. This gives the bound 20.
* For charge zero alone, an equality helper is identified by its
  one wire and a pin helper by its own two pin rows. Each is
  third twice. Every other name either meets several distinct
  wires or occurs both in a single test and in its own pin pair
  or wire. The two endpoints of a wire are distinguished by the
  remaining tests. Within each binary gadget its first argument
  has an external wire, separating it from the pin. Component
  joins use distinct additional wire indices.

Distinct window sets distinguish the corresponding free names
also at mixer level. Each private trit meets the two kinds of row
within just its window, and each pivot meets just its own two
copies of the second row. Thus [Note 20, Section 5](20-packet-trellis.md)
applies. Every triple has two bits and one full trit, so all local
values project. As in Note 21 an additive identity descends to a
function of the trit whose second difference vanishes. It is
affine and supplies only the given equation up to scale. Full
trit elimination substitutes the first row into the second.
The residual binary matrix has one unit column per pivot and the
free columns have distinct supports of size at least two. There
are no zero or proportional columns. Independence modulo the full
trit span also rules out any earlier parallel pair. Each pivot
has four mixer incidences, each original free bit at least six.
The systematic reader therefore takes exactly the private pivots.
The field equations themselves are consistent, since arbitrary
free values determine the remaining field values.

This gives $O(m^2)$ final strict two-bit weights by Notes 19–21,
one selector cycle, alternating target $2(2^N-1)/3$, planar
bipartite subcubic union and shared edges a matching. The residual
matroid is connected because the fundamental circuits of the
free columns contain their incident pivots and overlap connectedly.
The decoder receives no reduction map. Complementing the convention
for a bit only switches spin signs, and complementing a pivot
interchanges charges 0 and 1 when all its literals are complemented
as well. One can choose charge 0 throughout the R family in this
notation. The classification is by permitted window representations.
All constructions have polynomial size for the fixed exponent above.
Membership in NP follows by checking a selected subset or a binary
assignment. The numerical claims are on the stated promises.

## 7. Reproduction and limits

Run these commands from the repository root with assertions enabled.
The tests used Python 3.12.14 and NetworkX 3.7.

~~~sh
python3 research/parity/leaf_fields.py --all-six
python3 research/parity/leaf_fields_projection.py
python3 research/parity/leaf_fields.py --source-weights
python3 research/parity/leaf_fields.py --physical both
python3 research/parity/leaf_fields.py --physical both --pure
~~~

The last two commands can take several minutes each. To run just
one physical control, use `yes` or `no` in place of `both`.

**At the test level.** The checker verifies the local tables, the
64 opposite-sign pairs of R descriptions, and affine closure for
all 247 subsets of at least two distinct R forbidden sets on one
triple. It compares direct enumeration of source assignments with
a separate finite-domain search on the actual windows, grouping
equal scopes and propagating table projections. The latter gets
no wiring map or optimal cost. Both constructions agreed on all
60 planar members of the six-variable corpus generated from
distinct triples with cubic occurrences. They are all positive.
Additional checks include the following. Dimensions and costs
refer to the mixed reduction. The unmarked optimum counts unmet
edge preferences. The face column uses the reduced socket graph.

| Source | $L$ | Free bits | Tests | Minimum faces | Unmarked optimum | Source solutions |
|---|---:|---:|---:|---:|---:|---:|
| Cube | 2 | 256 | 536 | 6 | 16 | 0 |
| Hexagonal prism | 2 | 384 | 804 | 8 | 24 | 3 |
| Cube | 8 | 1,120 | 2,264 | 6 | 16 | 0 |
| Hexagonal prism | 8 | 1,680 | 3,396 | 8 | 24 | 3 |
| Connected twelve-variable control from Note 17 | 2 | 768 | 1,608 | 14 | 48 | 0 |
| Two prisms joined | 2 | 773 | 1,620 | 15 | 48 | 9 |
| Prism, cube and prism joined | 2 | 1,034 | 2,168 | 20 | 64 | 0 |

For example the automatic embedding on the six-variable prism
gave 18 marked faces. The optimal drawing needs eight. Section 4
proves optimality over all embeddings.

**Checking the full relation on source bits.** An
[independent check](parity/leaf_fields_projection.py) shares only
the two generators with the first script. It tries both values of
each private pivot in the defining equation, then eliminates all
internal free bits by joining Boolean tables and projecting one
variable at a time. This leaves an explicit test for whether a
specified source assignment extends. On nine source systems with
4 to 14 variables, it compares that test with direct one-in-three
evaluation for every assignment, using the pure construction and
the mixed construction at $L=2,4,6$. All 136,512 comparisons across
36 instances agreed. The check knows the source variable indices.
Its largest intermediate join used ten bits on this sample. This
is a finite audit of the reductions, with no width claim on
arbitrary inputs.

**Full reductions before planar drawing.** The option
`--source-weights` compiles the entire cube and hexagonal prism
examples of both reductions through the inner numerical construction.
The reader receives a shifted, reversed stream of pairs. For an
independent check of the elimination, group the decoded tables by
their unique four-state trit, retaining the fixed singleton values.
There are six tables per trit. Each has two binary arguments and
each group sees four distinct binary packets in all. Exactly one
of those four occurs only four times globally, all in this group.
It is the private pivot. Enumerate the at most 64 choices for
those four bits and the trit code, project away that pivot and
the trit, and match the allowed triple against the literal truth
tables. This is exact because both eliminated packets are private.
This test bypasses global Gaussian elimination. It compares the
multiset of absolute Walsh coefficients by degree and solves the
recovered windows by the separate table search.

| Source | Charges | Pre-drawing weights | Free bits | Tests | Result |
|---|---|---:|---:|---:|---|
| Cube | Pure | 213,324 | 168 | 180 | UNSAT |
| Cube | Mixed | 624,996 | 256 | 536 | UNSAT |
| Hexagonal prism | Pure | 319,992 | 252 | 270 | SAT |
| Hexagonal prism | Mixed | 937,500 | 384 | 804 | SAT |

**At the final weight level.** The four physical tests use smaller
controls for the two restrictions. The full source reductions above were
tested up to the stage preceding the final drawing. On free bits
0 through 3 write a test as (scope, mask, charge), with the high
mask bit first. For the
mixed positive case take (012,0,0), (012,1,0), (013,1,2),
(023,2,2). For the negative case change the last mask to 0
and insert (012,1,2), (012,3,2) after the first two tests.
Both pair graphs are paths with fields at their endpoints.
For the charge-zero controls use (013,0,0), (013,1,0), (023,0,0),
(023,7,0), (012,m,0) with $m=0$ or $3$. Only one
cubic survives.

The reader sees the length and a reversed, shifted stream of final
set-bit pairs. All four controls pass the normalized field marginal check.
A separate oracle tries every assignment to the decoded binary
packets and intersects the actual trit code sets. The mixed cases
use Note 22 matching. The pure cases use Note 21's frontier. Positive
answers are lifted and checked by exact packed addition. The
matching pattern and two-page nesting are checked on each final
selector. The last column counts selected weights in one witness.

| Control | Before drawing | Final weights | Feasible binary choices | Packet assignments | Selected |
|---|---:|---:|---:|---:|---:|
| Mixed SAT | 4,740 | 11,268,414 | 1 | 2 | 4,088,715 |
| Mixed UNSAT | 7,032 | 23,251,950 | 0 | 0 | — |
| Pure SAT | 5,886 | 16,709,070 | 1 | 1 | 6,061,074 |
| Pure UNSAT | 5,886 | 16,700,718 | 0 | 0 | — |

**Why the initial consistency check matters.** Before drawing,
take each of the two positive controls. In the first window,
increase the right side of just the second copy of the second
equation by one modulo three. The two copies now contradict each
other. The systematic computation still produces four free bits
and one assignment making every displayed pivot test pass, but
reports that the target is outside the column span. The direct
packet oracle finds zero solutions. Both Note 21 and Note 22
reject before optimizing. The `field_guard` regression in the
first command checks both cases.

The counts of binary choices and packet assignments concern
only the decoded tables. No general counting theorem, conditional
time bound in the number of fields, Lean formalization or separation
of P and NP is claimed.
