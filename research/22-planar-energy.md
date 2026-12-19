# Deciding signed windows by cancellation and planar matching

Based on
[ab72c2727744bfbb6e00a3b29c362d2d0211b4b5](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/ab72c2727744bfbb6e00a3b29c362d2d0211b4b5).

**Question and scope.** The consecutive triples on one cycle in
[Note 21](21-signed-windows.md) already give width four. We keep
its signed ternary window equation and private binary pivot, allowing
**arbitrary overlap of triples**. The answer concerns existence only.

**Theorem.** The test in Section 1 recognizes a polynomial-time decision
class from the final weights. It includes systems of signed not-all-equal
(NAE) windows whose graph of pair interactions is planar **after algebraic
cancellation**. The graph of pairs occurring together can be nonplanar.
There are connected positive and negative examples with all the physical
promises of Note 21, parameter \(r\) unbounded, \(N=O(r^4)\) final weights,
and defect \(k=2r^2+4r+5\). On this family:

* The pre-cancellation graph has a \(K_{\sqrt r,\sqrt r}\) minor even
  on a minimally inconsistent subsystem of the negative example.
* The widths of Notes 20 and 21 are \(\Omega(r)\) for **every** column
  order and, in Note 21, every systematic basis. In the recovered free
  variables of the positive example every order has a cut with
  \(2^{\Omega(r)}\) distinct nonempty suffix languages.
* The projected 2-CNF and unit-arc flow representations specified below
  fail on the positive side. To use the support-two branching rule of
  Note 17 after any systematic elimination requires fixing
  \(\Omega(r^2)\) free coordinates.

The planar optimization is classical. The claims here concern the
observable cancellation criterion, its physical realization and the
simultaneous separations. Planarity of the physical column graph alone
does not imply the criterion.

## 1. An observable test

Use the exact reader and full-image projections of
[Note 19](19-residue-packets.md) and the deterministic binary
parametrization [systematic](parity/window_decide.py) of Note 21.
It returns free bits \(x\) and one affine expression
\(z_p=b_p-\sum_j a_{pj}x_j\) over \(\mathbb F_3\) for each pivot.
Inconsistent field equations and empty tables are immediate negative
cases. Require at most three free bits per expression. Failed recognition
yields UNKNOWN.

Let \(U(x)\) count pivots evaluating to 2, as an ordinary integer.
Expand **eight times** each such indicator in spins \(s_j=(-1)^{x_j}\).
For a forbidden tuple \(v\) on \(D\), add
\[
       2^{3-|D|}\prod_{j\in D}(1+(-1)^{v_j}s_j).
\]
Summing over the forbidden tuples gives the exact expansion, including
constant rows. Collect coefficients globally. Require all cubic terms
to vanish. Replace each linear term \(c_i s_i\) by \(c_i s_i s_*\) with
one common reference spin. A global flip lets us set \(s_*=1\).
Retain an edge for each **nonzero** pair coefficient \(J_e\).
Require the resulting graph to be planar, including the reference.
All these checks and an embedding are computable in polynomial time.

An edge prefers bit XOR \(\beta_e=[J_e>0]\). With \(C\) the constant
coefficient, we have
\[
 8U=C-\sum_e |J_e|+2\sum_e |J_e|[x_i\mathbin\oplus x_j\ne\beta_e].
\]
Minimize the last sum separately on each connected component.
In a plane embedding mark the faces where the preferred XORs sum
to one modulo two around the boundary, including the outside face.
Bridges count twice. The edges whose preferences are reversed
must have exactly these odd vertices in the dual. Conversely this
condition makes the adjusted XORs sum to zero on every face, hence
on every simple cycle by adding the enclosed face boundaries.
Integrating on a spanning tree therefore gives consistent bits.

Pair the odd vertices by a minimum-weight perfect matching in their
shortest-path metric in the dual. Take the symmetric difference of
the paths. Its cost is at most the matching cost. Any feasible edge
set decomposes into trails pairing the odd vertices and closed trails
by pairing edge ends at each vertex except one end at each odd vertex.
Thus it costs at least the matching optimum. Dual loops can be ignored
and only a lightest parallel edge is needed. An empty odd set costs zero.

The answer is YES exactly when the resulting minimum of \(U\) is zero.
Recover the pivot choices and undo the lifts of Notes 19–21, checking
the packet tables. The solver checks the energy identity too.
A negative decision is verifiable by replay. For \(k\) free bits there
are at most \(k+1\) vertices, linearly many edges and faces in the
simplified plane graph, and \(O(k^2)\) metric entries. The graph phase
takes \(O((k+1)^3)\) arithmetic operations with ordinary shortest paths
and a [cubic weighted matching implementation](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.matching.max_weight_matching.html), in addition to polynomial
preprocessing. The weights are polynomially bounded integers.

For context see [Moret on planar NAE3SAT](https://doi.org/10.1145/49097.49099)
and [Barahona, Section 3](https://doi.org/10.1088/0305-4470/15/10/028).
The algorithm uses the planar Ising ground-state argument above.
Primary algorithm references include
[Chiba et al. on embedding](https://doi.org/10.1016/0022-0000(85)90004-2)
and [Edmonds and Johnson, Section 3 on odd vertices and matching](https://web.eecs.umich.edu/~pettie/matching/Edmonds-Johnson-chinese-postman.pdf).

## 2. Windows, realization and a six-row control

Write \(N(a,b,c)\) for the constraint that the three indicated literals
are not all equal. Take one fresh binary \(z\) per constraint and set
\[
                        a+b+c+z=2\pmod 3.
\]
Since the integer total is between zero and four, it must equal two.
Consequently \(z\) is unique when the triple is NAE. The violation
indicator on literal spins \(A,B,C'\) is
\((1+AB+BC'+C'A)/4\). The graph test of Section 1 automatically accounts
for opposite signs on a shared pair.

**From and back to weights.** For each ordered triple with underlying
variables \(x,y,w\), signs \(s_i\in\{1,-1\}\), and \(b\) negative
signs, use one unrestricted trit \(t\). Use the first row once and
the second twice, as in Note 21,
\[
 s_1x+s_2y-t=0,\qquad t+s_3w+z=2-b \quad(\bmod 3).
\]
Use filtered linear differences for bits and an unfiltered difference
for \(t\). The construction uses triples on distinct names and
pairwise distinct incidence signatures. Each original variable appears
at least twice and has at least three uses counting the repeated row.
Each \(z\) has two uses, each \(t\) three. In the lists below the
signatures can also be checked as follows. Each private \(t\) sees
both rows of its own window, each \(z\) only the repeated row.
Two original names could coincide in incidence only if always
paired in the first two positions. The displayed lists exclude that
case, including at the grid boundary.

These are the hypotheses of [Note 20, Section 5](20-packet-trellis.md)
and the local proof of Note 21, Section 2, which do not require a cyclic
overlap pattern. In brief, the two opposite mixers give separate
tables and double the use counts. The full difference covers every
residue, so every local bit and trit code survives. An identity on
each triple descends to a function of the trit. The mixed second
difference on the two bits forces that function to be affine,
recovering precisely the indicated row up to scaling. Quotienting the
full trit lines is substitution of the first rows into the second.
Singleton pins contribute zero. The resulting \(z\) columns form
an identity matrix. The other columns have distinct incident window
sets and at least two entries, so no proportional pair or zero column
is removed. The \(z\) bits have four mixer incidences each, the
others at least six. The reader therefore picks exactly the \(z\)'s
as pivots. Field consistency is automatic. All the width claims
below concern this residual representation before a further algorithm
is chosen.

The drawing, induced-pattern inverses and matching expansion are
unchanged. For \(m\) windows we have \(O(m)\) positions before drawing
and \(N=O(m^2)\) afterwards, with distinct strict two-bit weights,
one selector cycle, alternating target \(2(2^N-1)/3\), and a planar
bipartite subcubic union with common edges a matching. Neither a
drawing nor a list of triples enters the reader.

**Control.** Use the ordered scopes below, in order. A mask complements
the positions indicated by its three bits, high bit first.

| Scope | 012 | 013 | 014 | 023 | 024 | 134 |
|---|---:|---:|---:|---:|---:|---:|
| Positive | 0 | 0 | 0 | 3 | 3 | 0 |
| Negative | 0 | 2 | 2 | 3 | 3 | 0 |

Both pair graphs are \(K_5\). After summing coefficients they have
eight and six edges respectively. Enumerating the 32 words gives
eight solutions and none. Deleting any negative row gives a solution.
For later use split variable 0 into two ports, using a separate name
5 only in the first row. Equal ports restore the table above.
Unequal ports give eight and six solutions respectively, by enumerating
64 words. With the edge \(05\) added the simplified graphs are
subgraphs of the union of the cliques on \(0125\) and \(1234\)
along edge \(12\). They admit a plane drawing with 0 and 5 on a
common face. These finite claims are checked in the accompanying code.

## 3. A connected family with a nonplanar obstruction

Let \(h\ge2\) be even and \(r=h^2\). Take an \((r+1)\)-by-\((r+1)\)
grid of bits \(g_{ij}\) indexed from zero. Use these windows.

1. In each square let \(A,B,C,D\) be the top left, top right, bottom
   right and bottom left corners. Introduce its own center bit \(t\)
   and use the three windows
   \[
                N(t,A,B),\quad N(t,B,D),\quad N(t,D,A).
   \]
   They are equivalent to \(t\) being the complement of the majority
   of the rim \(A,B,D\). In every square except the last row of
   squares, also use \(N(B,C,D)\).
2. For each \(0\le j<r\), write \(L=g_{r,j},R=g_{r,j+1}\) and
   \(d=g_{0,j\bmod h}\). With fresh \(a,b\) use
   \[
    N(L,a,b),\quad N(\neg R,a,d),\quad
    N(R,\neg b,d),\quad N(\neg a,b,d).
   \]
3. Use the six split control windows of Section 2 with port 0 at
   \(g_{r,0}\), port 5 at \(g_{r,r}\), and four fresh bits 1 through 4.

There are \(n=2r^2+4r+5\) free bits and \(m=4r^2+3r+6\) pivots.
All triple scopes are distinct. Each rim name in a wheel appears
once in the third position and once in the second, and each center
meets three different rim pairs. The only corner outside all wheels
is the bottom right, used twice in a link and once in the control.
The lists also distinguish the link and control names. This verifies
the occurrence conditions of Section 2. The window graph is connected.
Each nonpivot and the incident
pivots form a minimal dependence of the residual column matrix.
Those supports cover all columns and overlap connectedly,
so the residual matroid itself is connected. Its nullity is \(n\).

**Cancellation.** Four times the sum of the four link violations is
\[
               4+(s_L-s_R)(s_a+s_b).
\]
Thus the link enforces \(L\ne R,\ a=b=R\), with \(d\) arbitrary.
The interactions with \(d\) disappear exactly. The graph left
from each link consists of two length-two paths parallel to the
bottom edge. The square interactions fit in the two triangles
separated by \(BD\), with \(t\) in the first triangle. Embed the
split control outside along the two bottom endpoints using Section 2.
Hence the energy graph is planar in both cases.

The bottom row alternates and its endpoints agree. The negative
control fails. On the positive side assign the upper \(r\) rows as
follows. Color their grid vertices by \(i-j\bmod 3\).
Each of \(A,B,D\) and \(B,C,D\) has all three colors.
Choose one color arbitrarily variable, setting the two others
constantly to opposite bits. Each variable-color vertex can be
set **independently**. All required \(N(B,C,D)\) hold and all
centers extend uniquely. The bottom links allow every top assignment.
Either common port value is possible by complement symmetry.

**A large minimal negative subsystem.** Keep just the \(4r\) link
windows and the six negative control windows. Deleting a control row
permits equal ports. Deleting any single link window permits equal
ends in that link, with some choice of \(d\), by the 32-entry
link truth table. All other links ignore that value. One equality
instead of an inequality makes the ports different, which the split
control accepts. Complementation supplies either orientation. This
proves minimality at the window level, without counting replicated
physical triples as separate demands.

Even this subsystem's graph of pairs contains a \(K_{h,h}\) minor.
Use the \(h\) distinct top bits \(d\) on one side. On the other
side group the first \(r\) bottom vertices by consecutive blocks
of \(h\), adjoining to each vertex its outgoing link's \(a\).
Within each block these sets connect through the links.
Each block touches every \(d\) via the second window of a link.
The branch sets are disjoint. This also gives unbounded treewidth
by contracting \(h-1\) independent edges of the complete bipartite
minor to obtain a clique of size \(h+1\). In particular this use of
planar matching does not assume planarity of the input triple graph.
Each link is individually simplifiable. The separation below uses
the two-dimensional part that survives those simplifications.

## 4. Where the earlier explanations fail

### Actual suffixes, and basis-independent width

On the positive side order all observable coordinates (free bits and
pivots) arbitrarily. Put \(s=r-2\). Cut immediately after half of the \(s^2\)
grid bits with \(0\le i,j<s\) have appeared. At least \(s/2\)
horizontal or vertical edges of this inner grid cross. Indeed each
mixed row gives a crossing, and if fewer than half the rows are mixed,
there is both a full prefix row and a full suffix row, so every
column gives a crossing.

Each crossing edge belongs to a wheel whose entire rim lies above
the alternating bottom row by the choice of the inner grid. Mark the endpoint on the
side opposite the center \(t\) of that wheel. It exists uniquely for
the edge since its ends are separated. At most four edges mark one
vertex. Keep distinct marks in the most frequent of the three colors,
at least \(s/24\) vertices. For any assignment on these vertices
use the coloring construction of Section 3, fixing all other bits
of their color arbitrarily. In each selected wheel the other two
rim bits are opposite constants. Thus the center across the cut
must be the complement of the marked bit. Each word extends, while
splicing the prefix for one word to the suffix for a different word
violates a wheel. The same argument works with all pivots projected
away in the recovered free coordinates. Consequently every such order
has at least \(2^{s/24}\) distinct nonempty suffix languages at a cut.
This bounds explicit states distinguishing completions. It is not
a time lower bound for a decision algorithm.

For the field rank width of Note 20, prefixes having the same residual
sum have identical suffix languages. At this cut there are at most
\(3^\lambda\) linearly completable sums, where \(\lambda\) is the
intersection dimension of the two column spans. Thus the maximum
rank width of any order is at least \(s/(24\log_2 3)\).
The negative system changes only coefficients in the six control
rows. For a fixed partition, deleting these rows can reduce the rank
of each part by at most six. The total rank stays \(m\) on both
systems. Hence the negative width loses at most twelve.

Now use **any** systematic choice of pivot columns and any order of
its free coordinates, of frontier width \(u\) in the sense of Note 21.
Order the full columns by inserting constant pivots first and each
other pivot immediately after its last free argument. The fundamental
kernel vectors, one per free coordinate with its induced pivot
changes, form a basis. At any cut, only vectors of the previous live
coordinates and possibly the currently inserted free bit can be
split. Future coordinates have no pivot already inserted. The sum
map on one side of the kernel is onto the two-span intersection and
annihilates unsplit vectors. Thus \(\lambda\le u+1\) everywhere in
this induced order. Both signs therefore require \(u=\Omega(r)\)
even with optimized elimination and order.

### Support two after branching

The following addresses exactly the affine filtering rule of
[Note 17](17-decoding-the-compiler.md). Suppose one fixes \(b\)
free coordinates of any systematic parametrization so that every
pivot has at most two remaining arguments. The \(n-b\) remaining
homogeneous kernel basis vectors have total Hamming weight at most
\(2(n+m)\), by counting at each coordinate. We give a lower bound
in the original coordinates of the same kernel.

Let \(I\) be the \((r-2)^2\) grid vertices with both indices from
1 to \(r-2\). A word nonzero at \(v\in I\) has weight at least nine.
The three incident wheels pair the six distinct neighbors around
\(v\). For a pair \(a,b'\) and its center \(t\), count the nonzero
entries among the center and its three pivot changes, up to signs,
\[
                  t,\quad t+v+a,\quad t+v+b',\quad t+a+b'.
\]
If \(c\) of the two neighbors are nonzero, the count is at least
\(2-c/2\). With zero or one nonzero neighbor, no value among
\(0,v+a,v+b',a+b'\) occurs three times. With two, the four cannot
all coincide since \(v\ne0\) in characteristic three.
The three other triangles incident to \(v\) pair the same neighbors
in the other direction. With \(s\) nonzero neighbors they supply
at least \(\max(0,3-s)\) nonzero pivots. Including the neighbors
and \(v\) gives at least \(1+s+6-s/2+\max(0,3-s)\), rounded up.

A word zero throughout \(I\) but nonzero at any center with its rim
in \(I\) has weight at least four. All other words under consideration
lie in a subspace of dimension at most
\(D=n-|I|-(r-3)^2=14r-8\), since the original free coordinates
determine all pivots. At least \(|I|-b\) of the remaining vectors
are nonzero somewhere in \(I\), by projecting the full kernel basis
onto \(I\) and deleting \(b\) vectors. At most \(D\) independent
vectors can escape both estimates. Hence
\[
 2(n+m)\ \ge\ 4(n-b-D)+5(|I|-b),\qquad
             b\ \ge\ (r^2-74r+50)/9 .
\]
This asymptotic bound allows arbitrary pivot choice. It concerns
support reduction by fixing free coordinates, prior to any
additional logical inferences.

### Projections of the feasible relation

In the top left wheel the corner \(A=g_{00}\) is used in no
\(N(B,C,D)\) triangle. Bits \(B,D\) have distinct colors and can
take any prescribed pair by making one color variable and fixing
the other appropriately. Then set \(A\) independently, updating
its center and any affected link choices. Thus every rim word occurs.
The projection on \(t,A,B\) is exactly NAE. The majority of
\(100,010,001\) is forbidden, whereas every 2-CNF is closed under
majority (two falsified literals would be simultaneously false
in at least one input). Projection preserves this property.

Fixing \(t=0\), the three private pivots on the wheel project to
\(000,011,101,110\), the even-parity relation. It cannot be an
integer-flow projection with one unit arc per designated bit, even
allowing hidden arcs with finite integral bounds, fixed vertex
balances, relabeling and complements as in Note 21. Pinning an arc
just fixes its bounds. At a lift of \(000\), draw an arrow \(i\to j\)
when hidden residual arcs lead from the head of designated arc \(i\)
to the tail of \(j\). Each feasible pair gives a residual circulation
by subtracting the baseline. Decomposing it into simple cycles must
put both arcs in one cycle, since a singleton is forbidden. Thus both
directions exist for every pair. Follow the three arrows around a
triangle and concatenate their paths with the designated arcs.
Split the resulting walk at repeated vertices. Its three visible
arcs must either include a singleton cycle in the visible projection
or lie together on one simple cycle. Augmenting that cycle gives
forbidden weight one or three. This excludes the specified model,
including direct balances. It does not exclude other reductions to
flows or satisfiability.

## 5. Reproduction and limits

The [decision procedure](parity/planar_energy.py) and [tests](parity/planar_energy_checks.py)
are included. Run from the repository root. The original runs used Python
3.12.14 and NetworkX 3.7 with assertions. The physical tests can take
several minutes each.

~~~sh
python3 research/parity/planar_energy_checks.py --grid-weights
python3 research/parity/planar_energy_checks.py --physical both
~~~

The first Python command includes the finite tests. Omit its flag
to skip the two pre-drawing grid reads. Run the second with yes or
no in place of both to generate a single control. For another list
use the ordinary Note 21 file format, with \(N\) on the first line
and one hexadecimal integer with prefix 0x or two bit positions per
line, then run

~~~sh
python3 research/parity/planar_energy.py weights.txt
~~~

**Finite evidence.** On 800 small systems the checks compared every
assignment's violation count with its expansion. The accepted minima
agreed with exhaustive search, with 366 zeros and 277 positive minima.
The other 157 systems had a cubic term or a nonplanar interaction graph.
The checks also cover link truth tables, the local ternary weight bound,
40 tests of distinct completions under random orders and the split
control embeddings. At \(r=16\) the 581-bit grid with 1,078 tests
gave minima zero and one. At \(r=4\) shuffled names and triples
gave 96,186 positions before drawing on each side. The reader
recovered 53 free bits, 82 pivot rows and Note 21 width 26.
Both signs gave the expected decision.

**Final physical evidence.** These are the two six-window controls
of Section 2, with 7,074 columns each before drawing. Only the length
and a reversed, shifted stream of final set-bit pairs enter the reader.
The test independently checks the matching and two-page nesting on
the final cycle, field marginals, and all \(2^{11}\) choices of the
binary packets by intersecting available trit codes in the decoded
tables. The last two columns count distinct feasible binary choices
and assignments of the decoded packet tables, respectively.

| Control | Final \(N\) | Pair edges before / after | Minimum \(U\) | Binary | Packets |
|---|---:|---:|---:|---:|---:|
| Positive | 23,408,526 | 10 / 8 | 0 | 8 | 30 |
| Negative | 23,398,254 | 10 / 6 | 1 | 0 | 0 |

The positive assignment lifts to 8,505,983 selected weights and passes
exact packed addition. Even on this small control, fixing the sixth
pivot to zero and projecting onto bit 0 and the fourth and fifth
pivots gives the odd-parity relation, equivalent by complementation
to the flow obstruction above. The large grids were not run through
the final drawing. Their inclusion follows from the construction.
In an independent review, exhaustive optimization agreed on 720 additional signed planar graphs, including bridges, repeated weights and frustrated cycles. Exhaustive enumeration of the 39,366 local field words confirmed the minimum Hamming weight of nine in Section 4.

The known constructions are separation examples, not evidence that typical unrecovered instances have a planar energy graph. This algorithm does not count physical subsets. No general decision
bound for all signed windows, separation of complexity classes,
or Lean verification is claimed.

## 6. Positive penalties enlarge the planar class

The equal sum in Section 1 is not compulsory for **decision**. Give pivot
test \(j\) a positive rational weight \(w_j\) and minimize
\(U_w(x)=\sum_j w_j[\text{pivot }j\text{ is }2]\). Its zero set is exactly
the old zero set, even when the positive minima differ. Apply the same
Walsh expansion to each weighted summand and clear denominators before
matching.

For a **fixed** candidate planar graph \(H\) on the free bits and the
reference, let \(M\) contain the coefficient rows for all cubic terms
and all quadratic or homogenized linear terms outside \(H\). A suitable
positive weighting exists exactly when
\[
                          M w=0,qquad w_j\ge1
\]
is feasible. To pass from \(w>0\), divide by its
smallest coordinate. Exact rational linear feasibility is polynomial
([Khachiyan](https://www.mathnet.ru/eng/dan42319)); it supplies a
polynomial-bit-length feasible vector, so denominator clearing and
weighted matching remain polynomial in bit complexity. Trying any
polynomially enumerable list of candidate planar graphs also takes
polynomial time. This does not find an arbitrary planar support or
classify the instances for which none exists. With no certificate,
return UNKNOWN, not INFEASIBLE.

One cheap recognizable subcase changes just one **relative** weight.
If an active nonconstant monomial has current coefficient \(c\) and
row \(j\) contributes \(a\ne0\), cancellation requires
\(w_j=1-c/a\) when the other weights are one. Test each such positive
ratio, recompute *all* terms exactly, and check planarity. If the
equal-weight test already fails, at least one currently active term
must disappear for the modified test to pass: adding edges cannot make a
nonplanar graph planar, and an active cubic cannot otherwise disappear.
Thus the search is complete for changes to only one relative weight.
It is not a general LP implementation. The [checks](parity/planar_reweight_checks.py)
implement and replay this smaller search, including the negative controls.

**Strict examples.** Keep the same six ordered scopes from Section 2
but use masks \(2,0,0,0,0,0\). There are ten satisfying words. The
equal-energy graph is \(K_5\), with interaction \(01\) receiving
contributions \(-1,+1,+1\) in the normalization of Section 2. Doubling
the first penalty cancels \(01\) and keeps all other pairs nonzero,
leaving \(K_5-01\), a planar triangular bipyramid. For a negative
control use all ten lexicographically ordered triples of
\(0,1,2,3,4\), with masks \(1,0,3,1,3,2,0,3,0,3\).
The graph again goes from \(K_5\) to \(K_5-01\) by doubling the third
penalty. Exhausting the 32 assignments proves there are no zero-energy
words. Both controls were recovered from shuffled compiled numbers
before the final drawing; their weighted minima were zero and one.

For an unbounded strict family, attach a copy of the positive control
to a single grid vertex of the construction in Section 3, with four
new names. The original signed windows are unchanged. The control can
extend either shared bit by complement symmetry, so on the positive
instances every old solution still extends and the frontier lower
bound persists. The negative mesh is still negative. The raw
equal-weight graph contains \(K_5\) and the reweighted graph is a
one-vertex sum of two planar graphs. The occurrence and distinct
incidence conditions are inherited: only the shared vertex gains
incidences, while each of the four fresh columns has at least two
window incidences confined to the new part. Section 2 therefore still
applies. Grid evidence here is at the recovered-equation level: the two 585-bit
meshes had minima zero and one. No new final physical drawing was run.
On 600 small signed systems, 524 passed the equal-weight test, 40 more
passed the one-relative-weight search, and 36 received no certificate.
An independent literal-level enumeration matched every accepted minimum.

~~~sh
python3 research/parity/planar_reweight_checks.py
~~~


## 7. Finding the planar support at bounded cancellation rank

The graph in Section 6 need not be supplied by the caller if the
interaction rows that can cancel have small rational rank. For each
pair (including a reference edge for each linear term), write \(a_e\)
for its row of coefficients across the individual eight-scaled
indicators. Discard zero rows. Rows of a single sign give mandatory
edges: no strictly positive weighting can make their coefficient
zero. Call the remaining, mixed-sign rows \(A\), and set
\(r=\operatorname{rank}_{\mathbb Q}(A)\). Keep the cubic constraints
separate; their rank is not part of \(r\).

There is an exact deterministic \(2^{O(r^2)}\operatorname{poly}(N)\)
test for existence of a positive weighting with no cubic terms and
planar pair support. Here \(N\) is the original explicit input size;
the statement starts after the same polynomial reader and scope
checks as Section 1. In particular it does not search for a different
systematic basis. The following finite search proves the bound.

* For each indicator, a nonconstant character on \(d\le3\) bits takes
  each sign on half of the inputs. Its eight-scaled coefficient is
  \(2^{3-d}\) times the signed sum over the forbidden inputs, an
  integer between \(-4\) and \(4\). Reference edges preserve that
  bound. Choose \(r\) independent columns of \(A\). Restriction to
  these coordinates is injective on the row span, so there are at
  most \(9^r\) distinct mixed-sign rows. When deduplicating, keep
  the mapping from rows to **all** their corresponding graph edges.
* Enumerate sets \(B\) of at most \(r\) distinct mixed-sign rows,
  including the empty set. Delete every edge whose row is in
  \(\operatorname{span}_{\mathbb Q} B\); include every mandatory
  edge. Test planarity of the resulting graph. For a planar result
  test the LP of Section 6 with cubic equality rows and \(Bw=0\),
  \(w\ge1\). If feasible, compute the actual support of the
  solution and use planar matching.
* Soundness: the returned weight vector deletes at least those
  edges. Extra cancellations only take a subgraph. Completeness:
  given any valid weight vector, take a basis of its cancelled
  mixed-sign rows. Every row in that span vanishes at this vector,
  so this iteration deletes exactly the cancelled edges and its
  LP is feasible. There are at most \((r+1)9^{r^2}\) iterations;
  each uses only rational linear algebra, planarity and the
  polynomial LP from Section 6.

If no iteration works, the criterion fails, **not** necessarily the
signed-window instance. The result is a search bound for the
specified energy representation, not a practical guarantee at high
rank or a claim that the large families above have small rank.
An exact finite check of the coefficient expansion covered all 120
affine expressions on zero through three bits over the ternary field.
As a separate check of basis enumeration, all subsets and independent
subsets gave the same row closures on 180 small integer matrices.
These sanity checks do not substitute for the LP and planarity
arguments, and no new final-weight run is claimed.


## 8. Separate planar blocks unless the penalty variables link them

The exponent in Section 7 need not depend on the total cancellation
rank. Let the *potential graph* contain every pair with a nonzero
coefficient row, regardless of what happens at equal weights. Include
the reference vertex. Split this graph into its biconnected blocks,
treating bridges as single-edge blocks; see
[Tarjan's block algorithm](https://doi.org/10.1137/0201010).
Discard **planar blocks from the recognition constraints**, not from
the energy. For any choice of weights, planarity of the actual
support is equivalent to planarity of its intersection with every
original block. One direction is by subgraphs; the other follows by
gluing planar drawings at single vertices along the original
block-cut tree. Edge deletions may disconnect a drawing but cannot
create new intersections between blocks.

Build components of penalty variables as follows.

1. For each nonzero cubic row, join all variables in its support.
2. For each nonplanar original block, join all variables that occur
   anywhere in its mixed-sign edge rows. Keep this block and its
   fixed mandatory edges as a single planarity test. If it has no
   mixed-sign rows, reject the energy representation immediately.
   A mandatory edge needs no weight variables in this construction:
   positivity already guarantees its presence.

Each retained block and each cubic equation now belongs to a
single component. In each component, perform Section 7 on the union of
its retained mixed-sign rows and its cubic equations. In each
iteration test the remaining edge set **separately within each
retained block**. Components with only cubic equations require
just the positive LP; unused variables can be one. If every
component succeeds, concatenate the rational vectors, clear
denominators globally and minimize the full energy. Conversely
any valid global vector restricts to a valid vector in each
component. In particular a separate search per block *without*
the variable grouping would not be justified: algebraically,
two blocks each requiring their sole removable edge to vanish
could impose incompatible equations such as \(w_1=w_2\) and
\(w_1=2w_2\).

Let \(r_{\max}\) be the largest rank of the retained mixed-sign rows
in any component (zero when there are none). Recognition takes
\(2^{O(r_{\max}^2)}\operatorname{poly}(N)\): the searches are added,
not multiplied, because the weight variables are disjoint between
components. This bound uses only planarity within potential
blocks; it does not require the resulting minimization to
factor at the shared vertices.

**Strict rank separation at the recovered-equation level.**
Take \(q\) disjoint copies of the six-window positive control in
Section 6 and identify only their vertex \(0\). The potential
graph is a one-vertex sum of \(q\) copies of \(K_5\), with no
reference edges. In each copy the only mixed-sign row is the
one for edge \(01\): it is
\((-1,1,1,0,0,0)\) on that copy's penalties. There are no cubic
equations. Thus the global rank is \(q\), while \(r_{\max}=1\).
Doubling the first penalty in every block removes its edge
\(01\), so the combined support is planar even though equal
weights fail in every block. An independent direct check on
the five bits gave ten allowed words and verified all ten
pair rows, including the sole mixed-sign row and the nine
surviving edges. By complement symmetry, exactly five
solutions per copy have each common bit, so the glued system
has \(2\cdot 5^q\) distinct observable solutions. This is
not a count of physical subsets; no new final-weight run is
claimed.


## 9. Two shared terminals: planarity needs a boundary condition

Suppose the potential graph is supplied as edge-disjoint pieces
\(G_i\) whose vertex sets intersect only in the same terminals \(u,v\).
Include both terminals in every piece, even if isolated, and assign
the original pair \(uv\), if any, to just one piece. Use the actual
support \(H_i\subseteq G_i\) after cancellations. Define three local
predicates:

* **P:** \(H_i\) is planar.
* **C:** \(H_i+uv\) is planar (adding an already present edge does
  nothing). The added edge here is a planarity test, not an energy term.
* **D:** \(H_i\) is planar and \(u,v\) are disconnected in \(H_i\).

The union is planar exactly when **all pieces pass C**, or **one
designated piece passes P and all others pass D**. To see necessity,
if two or more pieces join the terminals by paths, for each piece
there is an external \(u\)-\(v\) path. In a planar drawing, retaining
that path and suppressing its internal vertices provides the extra
edge for C. If at most one piece connects the terminals, choose it
as the designated piece (or choose any if none connects). For
sufficiency of the first case, a planar drawing with an outer face
incident to the edge \(uv\) lets each piece be drawn in its own
closed disk touching the other disks only at the two terminals.
Keep only the original edges when gluing. In the second case, every
connected component of a nondesignated piece attaches at at most
one vertex, so ordinary one-vertex gluing suffices.

Separate planarity is not enough: \(K_5-uv\) is planar, as is a
length-two \(u\)-\(v\) path with new interior vertex, but together
they contain a subdivision of \(K_5\). Conversely \(K_5-uv\) can be
glued to any planar piece that does not connect the terminals; making
C compulsory everywhere would reject such examples.

**Exact recognition with local ranks.** In Section 8, group variables
by cubic-row supports and by the union of mixed-sign edge-row
supports *within each piece*, now including even originally planar
pieces: C or D can still impose constraints on them. A piece with
no mixed-sign rows is tested directly. For each of the at most
\(k+1\) choices of predicates (all C, or the designation of one of
\(k\) pieces) use Section 7's basis and positive LP search, separately
in each resulting variable component. Each predicate is preserved
by edge deletion, so the LP's additional cancellations are harmless;
the exact cancelled-row basis of any witness again proves
completeness. Shared algebraic variables still must be grouped even
if the geometrical pieces meet only at \(u,v\). With \(r_{\max}\) the
maximum local rank in this grouping, the cost is
\((k+1)2^{O(r_{\max}^2)}\operatorname{poly}(N)\). Reassemble the
positive rational weights before minimizing the full energy.

This handles one supplied family around a common pair, not
arbitrary interacting separators, and makes no claim that the
benchmark families admit this decomposition at bounded local rank.
A small control compared direct union planarity against the three
predicates on 1,225 ordered graph pairs and 480 seeded multipart
unions, including a direct terminal edge, disconnected pieces,
and the obstruction above. Both runs passed. These graph checks
do not assert new numerical subset or physical-geometry results.


## 10. A tree of two-terminal separators

Let a supplied tree decomposition of the potential graph have
adjacent bag intersections of size two. Assign every potential edge
to exactly one bag containing it. Bag sizes need not be bounded.
For a fixed actual support, label each directed tree edge
\(i\to j\) by one bit: whether the component on the \(i\)-side
contains a path between the two shared terminals. Label both
directions independently. In each bag form a graph from its owned
support and a virtual edge for every neighbor whose incoming bit is
one. The virtual edges are only tests. Then:

* The outgoing bit to neighbor \(j\) is the reachability of the
  shared pair in the bag graph when the virtual edge supplied by
  \(j\) is omitted. Even if several edges have the same endpoints,
  omit only this source, not a real edge or another neighbor's edge.
* The full support is planar if and only if all these augmented bag
  graphs are planar.

The bit rule follows by replacing the excursions of a path into
other components by their two-terminal edges. Conversely each
virtual edge can be replaced by an actual path; the resulting walk
witnesses reachability. These recurrences have a unique assignment:
each direction depends on the strict subcomponents on its own side.

For necessity of planarity, retain one witnessing path per incoming
virtual edge. The paths in distinct components are internally
disjoint and meet the bag only at their endpoints by running
intersection. Suppressing their internal vertices gives the
augmented bag (parallel edges do not affect planarity).
For sufficiency, remove a leaf. If its terminals are disconnected
inside it, its components attach separately at single vertices;
otherwise summarize it by an edge in the remaining tree, owned by
its former neighbor. This preserves the other augmented bag graphs
up to parallel edges, so induction gives a planar drawing of the
compressed remainder. If the remainder *before* compression already
connects the terminals, the leaf's augmented test includes the edge
and allows it to be inserted alongside the summary edge. If the
uncompressed remainder does not connect the terminals, delete the
summary bridge and glue the planar leaf to the two disconnected
sides at their respective vertices. This proves sufficiency without
requiring a planar leaf to have the two terminals cofacial when no
exterior path demands it.

**Bounded-degree recognition with bag-local weights.** Assume every
variable relevant to a cubic equality or mixed-sign pair row belongs
to just one bag, and every such row is local to that bag. Mandatory
pair rows need no weight restriction for their support. Let \(r\)
be the largest rank of a bag's mixed-sign rows and \(\Delta\) the
maximum degree of the decomposition tree. A bag with degree \(d\)
can test its \(4^d\) incident bit tuples independently, using
Section 7's enumeration of cancelled-row bases. This time the
support must be **exact**, because the tuple requires both
connectivity and disconnection. For a basis candidate, delete the
span and test the cubic and basis equalities with \(w\ge1\).
For each retained mixed row \(\ell\), check whether either
\(\ell w\ge1\) or \(\ell w\le-1\) is feasible with the same constraints.
Scaling positive weights shows that this is equivalent to being
nonzero somewhere on that feasible set. If every row has such a
witness, they can be made nonzero simultaneously: starting with a
feasible vector, interpolate toward the next witness, choosing a
rational point on the segment away from the finitely many parameter
values that would zero a row already secured or the new row. A grid
with more interior points than retained rows suffices at each step;
its rational bit cost is polynomial. Thus each feasible candidate
gives exactly the support that was tested; conversely the cancelled
basis of any witness is among those tried.

For each exact support, the bag accepts a tuple only if its full
augmented graph is planar and its leave-one-neighbor-out tests
produce the stipulated outgoing bits. A bottom-up tree DP keeps the
feasible pair of bits at each parent interface and enforces agreement
between neighbors. Combine the chosen local rational weights before
minimizing the full energy. The resulting recognition bound is
\(4^\Delta 2^{O(r^2)}\operatorname{poly}(N)\); no exponent on the
number of bags is needed. This is for supplied decompositions and
the stated bag-locality assumption, not arbitrary shared variables.
No bounded-degree/rank decomposition of the earlier large benchmark
families is claimed here.

The bit-table DP was compared with checking full unions directly on
360 seeded fixed-support and 200 seeded local-choice instances,
plus both outcomes of the \(K_5-uv\) obstruction. The local-choice
controls enumerate all combinations of explicitly supplied
supports, so they check the tree composition rather than the
rational LP. Two runs returned the same 215 and 183 acceptances in
the two seeded sets and passed both obstruction controls. No
physical corner count or numerical subset count is inferred.


## 11. Most links must cancel exactly in the grid benchmark

The grid of Section 3 gives a robustness obstruction for the
reweighting test, not just an example where cancellation works. Use
four arbitrary positive penalties \(w_{j,1},\dots,w_{j,4}\) for its
four link windows, separately for each \(j\). Call a link *active*
if its three last weights are not all equal. Hold neither the
square weights nor the control weights fixed.

In units of four times the weighted violation, the three coefficients
joining this link to its top vertex \(d\) are
\[
 J_{ad}=w_{j,2}-w_{j,4},\qquad
 J_{bd}=w_{j,4}-w_{j,3},\qquad
 J_{Rd}=w_{j,3}-w_{j,2}.
\]
The remaining coefficients incident to \(a,b\) include
\(J_{La}=J_{Lb}=w_{j,1}\), \(J_{Ra}=-w_{j,2}\), and
\(J_{Rb}=-w_{j,3}\). No other window uses these private \(a,b\).
Thus the four latter edges always survive. In every active link
at least one of \(ad,bd\) survives, regardless of any coefficient
on \(Rd\). These calculations use the signed NAE expansion of
Section 2, which has no cubic or linear terms.

Partition the \(h^2\) link indices into \(h\) consecutive blocks of
\(h\) links. For each block take a branch set consisting of all
its left endpoints \(L\) and its private vertices \(a,b\).
Consecutive left endpoints in the same block connect via the
earlier link's \(a\); every \(b\) attaches to its own \(L\).
The branch sets are therefore connected and disjoint. They also
avoid the \(h\) top vertices, used as singleton branch sets.
Delete all other vertices and all unwanted inter-set edges, then
contract each block and simplify parallel edges. An active link
at position \(i\) within block \(b\) gives the edge from \(b\) to
\(d_i=g_{0,i}\) in the resulting simple bipartite minor. Distinct
active links give distinct edges. Keeping only the specified
edges yields a minor with exactly one edge per active link.

If the full support is planar, so is this minor. A simple planar
bipartite graph on \(2h\ge4\) vertices has at most \(4h-4\) edges
(Euler's bound, also valid for disconnected graphs). In particular
**at least \(h^2-4h+4=(h-2)^2\) links must satisfy**
\(w_{j,2}=w_{j,3}=w_{j,4}\) **exactly**. For a fixed choice of these
links that is two independent linear equations per link on
disjoint coordinates. Hence the planar part of the positive
penalty space is contained in a finite union of linear subspaces
of codimension at least \(2(h-2)^2\). The bound is necessary, not
sufficient, and does not assert that every active link is fatal
or imply a lower bound for recognition time. It applies to both
control choices and to the specified weighted-window
representation, not to all representations of the same instances.

Finite cross-checks: all \(6^4\) positive integer link weight
tuples and all 32 local spin choices agreed with direct weighted
violation evaluation. On 400 weighted block fixtures at
\(h\in\{2,4,6,8\}\), the specified branch sets were connected and
the explicit block-to-top adjacency count equalled the number of
active links. These checks do not substitute for the minor proof,
and no new enumeration of physical subsets is claimed.


## 12. Private-bit elimination removes the grid's reweighting obstruction

Section 11 bounds the planar weights for the particular expansion
*before* any variable elimination. In the same benchmark one can
first minimize over each link's private \(a,b\), even when several
links share \(d\) or an endpoint. This gives another exact support
test, with a full-dimensional range of link weights for which the
raw expansion is nonplanar but the reduced expansion is planar.

Write \(F(L,R,d)\) for the minimum of the four weighted link
violations over \(a,b\). If \(L\ne R\), the choice \(a=b=R\)
satisfies all four windows for either \(d\), so \(F=0\). For
\(L=R\), use complement symmetry to set \(L=R=0\).
In the order \(ab=00,01,10,11\), the violated window numbers at
\(d=0\) are \(1,3,4,3\); at \(d=1\) they are \(1,4,2,2\).
Every entry is a single violation. Hence let
\[
 A=\min(w_1,w_3,w_4),\qquad B=\min(w_1,w_2,w_4).
\]
When \(L=R\), the cost is \(A\) if \(d=L\) and \(B\) otherwise.
The exact reduced expansion is
\[
 4F=(A+B)(1+s_Ls_R)+(A-B)(s_Ls_d+s_Rs_d).
\]
In particular if \(A=B\), the only edge left in this link is \(LR\).
The minimizing values of \(a,b\) can be kept in the elimination
table rather than inferred from the graph.

For every link take \(0<w_1<w_2<w_3<w_4\). Then \(A=B=w_1\)
but all links are active in Section 11. For the allowed \(h\ge4\)
this violates its planar bound \(4h-4<h^2\), for either choice of
control. Keep all non-link penalties at one. After elimination,
draw the new \(LR\) edge along one of the former length-two
link paths in the planar unit-weight drawing from Section 3.
No link-to-top edge remains, and the rest of the drawing is
unchanged. Thus the reduced energy is planar for a nonempty
open region of the \(4h^2\)-dimensional positive link-weight
space with the other weights fixed. This is a distinction between
two exact representations of the *same weighted objective*, not
a change of penalties or a new numerical subset family.

More generally, a supplied block of constantly many private bits
with at most three shared bits can be eliminated from a signed
NAE energy by enumerating its conditional minima. If the private
bits occur nowhere outside their block, the sum of these minima
is exact for each assignment of the shared bits. Simultaneously
complementing shared and private bits preserves all signed NAE
violations, so the resulting function on at most three spins is
even. Its Fourier expansion has only a constant and pair terms.
Sum those terms with the untouched energy before testing planarity;
the matching solution and the stored minimizers recover an optimal
assignment. The claim is for supplied privately eliminable blocks
and does not require the raw support to be planar. It is not a
general method for finding such blocks or handling larger boundaries.

Checks: all eight shared assignments for each of \(6^4\) positive
integer weight tuples matched the explicit minimum and spin formula;
every zero-cost assignment had a unique private minimizer. An
additional 1,600 conditional comparisons with two links sharing a
top vertex and an endpoint tested composition against joint
enumeration of their four private bits.


## 13. When two adjacent link reductions cannot remove the middle bit

The three-terminal rule in Section 12 does not extend automatically
to four terminals. Consider two consecutive links with distinct top
vertices \(d_1,d_2\), left and right endpoints \(L,R\), and common
bottom bit \(M\). Isolate their penalties for the calculation.
For each link \(i\), let \(A_i,B_i\) be the Section 12 costs when
its endpoints agree and its top bit respectively agrees and
disagrees with them. We can eliminate the four link-private bits
and ask whether the resulting two-link energy also permits
eliminating \(M\) without a term of degree four.

If \(L=R\), pick \(M\ne L\) for cost zero. If \(L\ne R\), exactly
one link has equal endpoints: the minimized cost is
\(\min(C_1,C_2)\), where \(C_1=A_1\) if \(d_1=L\) and \(B_1\)
otherwise, and \(C_2=A_2\) if \(d_2=R\) and \(B_2\) otherwise.
For the resulting four-terminal truth table let \(Q\) be the
coefficient of \(s_Ls_Rs_{d_1}s_{d_2}\). For each choice of the
two agreements there are two complementary assignments with
\(L\ne R\); the quartic monomial is \(+1\) if both agreements
match and \(-1\) otherwise. Therefore
\[
  8Q=\min(A_1,A_2)+\min(B_1,B_2)
       -\min(A_1,B_2)-\min(B_1,A_2).
\]
In this expression “both agreements match” means either both
are true or both are false.

This is the signed length of the intersection of the intervals
with endpoints \(A_i,B_i\). Indeed, write
\(\min(x,y)=\int_0^\infty [t\le x][t\le y]\,dt\) for nonnegative
\(x,y\). The difference above integrates the product of the
two differences \([t\le A_i]-[t\le B_i]\), each supported on its
interval with sign \(\operatorname{sgn}(A_i-B_i)\).
In particular, after conditioning on these four variables, the
two-link minimum is pair-only exactly when the intervals have
no positive-length overlap. There are no odd-degree terms by
complement symmetry; uniqueness of the spin expansion makes
a nonzero \(Q\) an obstruction to any exact pair-only
expression on these same four variables. This criterion does
not by itself assert planarity after contraction.

For example, choose \((w_1,w_2,w_3,w_4)=(4,1,4,4)\) in both
links. Then \(A_i=4,B_i=1\) and \(Q=3/8\); no auxiliary-free
pair expression can represent the exact conditional energy.
One bit does suffice: retain \(M\) and use the two
three-terminal functions of Section 12. Their support is
contained in the two triangles \(L,M,d_1\) and \(M,R,d_2\);
this piece is planar with all four terminals on its outer face
in order \(L,d_1,d_2,R\). That is a local drawing, not a claim
that every instance containing the piece remains planar.
To eliminate \(M\) from a larger energy by this computation,
it must occur in no other retained term, or those terms must
also be included in the block. The obstruction here concerns
exact weighted minima, not preservation of the zero-cost
relation alone.

Independent enumeration compared the formula with the minimum
over all five interior bits for all 16 terminal assignments and
all \(3^8\) choices of weights from \(\{1,2,3\}\). The quartic
coefficient matched the signed overlap in every case and was
nonzero for 268 of the weight tuples.


## 14. Whole link chains: compact minimum, potentially high spin degree

Consider an isolated segment of \(m\) consecutive links after the
private-bit elimination in Section 12. Its bottom bits are
\(x_0,\dots,x_m\). Condition on the endpoints and on the top bits
(the latter need not all be distinct). Internal bottom bits can be
eliminated by the rule below only if all their terms are included
in the segment. When \(x_m=x_0\mathbin\oplus(m\bmod 2)\), alternation
has cost zero. Otherwise the optimum is the minimum over the
\(m\) possible positions of a **single** nonalternating step.

For the proof put \(y_i=x_i\mathbin\oplus(i\bmod 2)\). An edge
pays a nonnegative cost exactly when \(y_i\ne y_{i+1}\), with its
charge determined by the direction of that flip and the fixed top
bit. If the conditioned endpoint phases differ, every walk must
contain a first flip in the direction from the initial phase to
the final phase. Its cost is at least the minimum charge in this
direction among the link positions. Conversely one may stay in
the initial phase up to a cheapest such position, flip there and
stay in the final phase thereafter. This attains the bound and
recovers a minimizing bottom assignment. It uses no assumption
that the two directions have equal costs.

In the incompatible-endpoint case, each possible flip position
offers two charges, selected by its top bit. For repeated top
bits, group the positions under their common bit and take the
minimum charge in that group separately for its two values.
The remaining function is the minimum of one two-valued
nonnegative cost per distinct top bit. This is a linear-size
description and is evaluable by a single scan; the minimizing
indices and the link tables recover the interior optimizer.

**Exact degree after fixing incompatible endpoints.** For each
distinct top bit let \(\ell_i,u_i\) be the smaller and larger
group charge. Put \(U=\min_i u_i\) and
\(D=\{i:\ell_i<U\}\). Then the degree in the remaining spins is
exactly \(|D|\) when \(D\) is nonempty, and the function is
constant otherwise. To see this, integrate the indicator
that the minimum cost is at least \(t\), from \(0\) to \(U\).
Above \(U\) the indicator vanishes except at irrelevant endpoints.
Below \(U\) it is a conjunction: for each \(i\) with
\(\ell_i<t\), the bit must choose its high charge, and the other
bits impose no condition. These active sets are nested as \(t\)
increases. The highest one is exactly \(D\) on a positive-length
interval just below \(U\). Its conjunction has a nonzero
coefficient on the product of the spins in \(D\); no smaller
active set contributes to that monomial. No higher term is
possible. This also gives a description as a sum of at most
one more conjunction than there are distinct top bits, and the
degree can be read from the two charges per bit.

For a concrete family, take one block of \(h\) consecutive links
of Section 3, with \(h\) distinct top bits, and use
\((4,1,4,4)\) as the window penalties of each link. With conditioned
incompatible endpoints, every bit has charges \(1,4\).
The result is the constant \(1\) plus \(3\) times the indicator
that all \(h\) bits choose the high charge.
Thus the exact auxiliary-free conditional degree can grow as
\(h\) even though the minimized energy has a small description.
This does not show high degree is needed to preserve the zero
set, nor that the minimizing chain is hard to compute. In the
full grid other windows may still use the bottom bits: the
calculation is a boundary summary for an isolated block, not
a license to remove those other terms.

Checks on 180 seeded chains of lengths 2 through 7, with both
distinct and repeated top bits, matched 20,880 conditional
minima against full enumeration of the internal bottom bits.
Direct spin transforms in the incompatible cases matched the
degree formula; 10,080 nonconstant-monomial coefficients were
checked.


## 15. Recognizing private bits that disappear from the zero set

Here is a separate, zero-cost projection test. Let a private bit
\(t\) occur only in signed NAE windows with two distinct other
bits. For each window and each \(v\in\{0,1\}\), record the
two-bit partial assignment \(P_v\) to its neighbors that makes
the window fail if \(t=v\): both neighbor literals must match
the value of the private literal at \(t=v\). These patterns
are read from the recovered signs, not from an oracle solution.

* Every assignment to the neighbors has a zero-cost extension
  exactly when no \(P_0\) from any window is compatible with a
  \(P_1\) from any window. Compatibility requires agreement on
  shared coordinates. If both patterns occur, both choices
  for \(t\) fail; conversely a failed extension witnesses such
  a pair. This is quadratic in the number of incident windows.
* Both choices of \(t\) extend precisely when every window's
  two neighbor literals differ. That is a system of signed XOR
  equations on the neighbors. It is inconsistent, or has
  \(2^c\) assignments, where \(c\) is the number of connected
  components of its constraint graph, including unconstrained
  neighbors if those are declared. To see the count, assign
  one seed bit per component and propagate the XORs; conflicting
  propagation is exactly inconsistency.

In particular the first test passing and the XOR system being
inconsistent certify a **unique** zero-cost extension for every
boundary assignment. The whole star can be removed then without
changing the conditional minimum (zero for every positive penalty
choice), the feasibility decision, or the number of feasible
assignments. Recover \(t\) by choosing the value opposite any
occurring forbidden pattern. If the XOR equations are consistent,
the first test alone still preserves feasibility, but counting
needs a multiplicity of two on the XOR solution set and one
elsewhere. This test assumes the windows described are all
occurrences of the private bit; it does not justify removing
interacting private stars simultaneously.

**Effect on the actual benchmark.** In Section 3, each wheel
center is such a uniquely eliminable bit. Its three neighbor
pairs form the rim triangle with all-positive literals. Two
pairs demanding opposite center values would require their
shared rim bit to have opposite values, so the first test
passes. Three pairwise inequalities around a triangle are
inconsistent, so extension is unique. All \(r^2\) wheels can
be removed together: they share rim variables but do not use
one another's private bits.

For the zero set, each bottom link also has exactly one private
extension when its endpoints alternate, for either top bit
(Section 12). Thus the bottom row is determined by one bit.
Since \(r=h^2\) is even, the control ports are equal and the
control reduces to the original five-bit system of Section 2.
The only remaining constraint on the upper grid is the
\(r^2-r\) windows \(N(B,C,D)\) from the nonbottom squares.
These windows use no bottom bits. Let \(Z_{\rm upper}\) count
their solutions over **all** upper grid bits, retaining even
those unused after projection. The number of feasible assignments
in the recovered coordinates is therefore \(8 Z_{\rm upper}\)
for the positive benchmark and zero for the negative one.
Each omitted window pivot is determined by its three bits,
so it adds no multiplicity in these coordinates. This factorization
does not compute \(Z_{\rm upper}\), count physical subsets, or
contradict lower bounds on the unreduced representations with
the wheel centers retained.

Exhaustive enumeration of the boundary bits on 800 seeded
signed stars (19,548 assignments) agreed with both recognition
tests and the double-extension counts. Of these, 238 were
universal and 111 had unique extension for every boundary
assignment. The grid factorization follows from the proof,
not from enumerating the full grid.


## 16. Exact polynomial-time observable count for the benchmark

On the upper rectangle of Section 15 let \(q=r(r-1)\) be the number
of retained triangles, \(n=r(r+1)\) the number of vertices, and
let \(G\) have just their pair edges. Keep isolated vertices.
The triangles are edge-disjoint: each supplies the square's right
edge, bottom edge and diagonal \(BD\), each from a distinct square.
The indicated drawing is planar. There are \(m=3q\) edges.
For a bit assignment \(s\) let \(k(s)\) be its number of edges
whose endpoint bits differ. A triangle contributes two to \(k\)
exactly when it is NAE, and otherwise contributes zero. Therefore
\[
  W(t)=\sum_s t^{k(s)},\qquad Z_{\rm upper}=[t^{2q}]W(t).
\]
In particular this coefficient counts assignments and not only
cuts modulo complement. There is no need to identify the faces
of the dual or impose a boundary condition on its exterior.

For an exact computation, use spins \(\sigma_u\in\{-1,1\}\).
The weight for an edge is
\((1+t)/2+(1-t)\sigma_u\sigma_v/2\): it is \(1\) if its
endpoints agree and \(t\) otherwise. Expanding the product and
summing over the spins removes all terms with an odd degree at
some vertex. With \(F\) ranging over the even edge sets, put
\[
 H(t)=\sum_{F\ {\rm even}}(1-t)^{|F|}(1+t)^{m-|F|},
 \qquad W(t)=2^{n-m}H(t).
\]
This derivation includes free boundary spins and isolated vertices.

Let \(K\) be indexed by directed edges of the straight-line drawing:
\(K_{ef}=\exp(i\,\operatorname{turn}(e,f)/2)\) for adjacent
non-backtracking directed edges and zero otherwise. The planar
Kac–Ward identity gives
\[
 H(t)^2=\det\big((1+t)I-(1-t)K\big).
\]
See the classical formula in [Cimasoni](https://arxiv.org/abs/1004.3158)
and [Chelkak, Cimasoni and Kassel](https://www.unige.ch/~cimasoni/Ising-Combinatorics.pdf).
The identity for a negative edge parameter \((1-t)/(1+t)\) follows
from the polynomial identity for positive weights, without a
physical interpretation or any numerical approximation.

One evaluation suffices. Take \(B=2^{n+1}\) and compute the
determinant at \(B\) exactly in the fixed field
\(\mathbb Q(\zeta_{16})\), since the turns are multiples of
\(\pi/4\). By the identity the result is an integer square. Its
positive square root is \(H(B)\) because \(W(B)>0\).
Rescale by \(2^{n-m}\). Every coefficient of \(W\) is at most
\(2^n<B\), so the base-\(B\) digit at position \(2q\) of
the resulting integer is the desired coefficient. The evaluated
matrix has \(2m\) rows and entries of \(O(n)\) bits in a fixed
integral basis. Exact determinant is polynomial in bit complexity
(e.g. fraction-free elimination over that fixed number field,
with intermediate minors bounded by Hadamard in each embedding).
The resulting integer and its square root have \(O(m(n+1)+n)\)
bits. No exponentially many evaluated points or spin assignments
are required.

For a numerical check, determinants were computed over primes
\(p\equiv1\bmod16\) with an order-16 root, then reconstructed by
CRT with modulus exceeding \(2^{2m(n+2)}\). This bound follows
from \(H(B)=2^{m-n}W(B)\le 2^m B^m\) since \(k(s)\le m\).
Square root, rescaling and digit extraction gave the same counts
as independent full spin enumeration on the following rectangles:

| Upper rectangle | \(Z_{\rm upper}\) |
| --- | ---: |
| 2 by 2 | 12 |
| 2 by 4 | 108 |
| 3 by 3 | 156 |
| 3 by 4 | 672 |
| 4 by 4 | 4104 |
| 4 by 5 | 24948 |

The smallest member \(h=2\), \(r=4\), thus has \(199584\)
positive feasible recovered assignments by Section 15 and none in
the negative case. This closes the observable counting question for
this benchmark family in polynomial time despite the earlier
representation-width obstructions. It is an application of planar
Ising counting, not a new general counting theorem. It does not
count physical subsets with potentially different realization
multiplicities or apply to arbitrary recovered nonplanar graphs.


## 17. Physical counting requires routing multiplicities

Here we count subsets of the final weights for the particular
**ordered compiler image** of Sections 2–3, not just assignments
in the projected problem. Use the rows as written, without the
optional random reorderings in the checker. A reordering inside
a mixer can affect multiplicity even though it preserves support.

For each two-channel gate write \(G(i,o)\) for the number of
internal subsets with incoming and outgoing words \(i,o\) and
zero carries. This is computed by enumerating the internal
selector edges in actual place values, using a count per sum
instead of the one representative in
[sharp.py](decision/sharp.py). With channel 0 the low bit, rows
and columns ordered by integer code, the matrices are
\[
 G_+=\begin{pmatrix}0&1&1&0\\0&0&0&1\\0&0&0&2\\1&0&0&0\end{pmatrix},
 \quad
 G_0=\begin{pmatrix}1&0&0&0\\0&1&2&0\\0&1&1&0\\0&0&0&1\end{pmatrix},
 \quad
 G_-=\begin{pmatrix}0&0&0&1\\2&0&0&0\\1&0&0&0\\0&1&1&0\end{pmatrix}.
\]
Tensor each gate into its pair of channels, leaving the third
unchanged, and multiply the five matrices in the order of
[mixer](parity/residue_build.py) to get \(M_b(i,o)\) for charge
\(b\). The opposite mixer exchanges the external words and
negates the charge, so the two-mixer row factor is
\(D_b(i,o)=M_b(i,o)M_{-b}(o,i)\). The input word takes the second
bit of each positively signed packet and the first bit of each
negatively signed packet; the output takes the other bits.

All equality fans and the zero filter have one internal
completion on each allowed boundary word (found by the same
integer subset enumeration). The fans identify all copies of
each signal. The pins and swaps are unique on allowed port
states and enforce zero boundary carries. Thus choices in the
arithmetic gates are independent after fixing signals, and
different routings are different selector subsets. The crossing,
cap and shared-matching replacement are bijections on those
subsets by [Note 11](11-planar-bipartite-alternating.md#compose-with-the-bipartite-compiler)
and [Note 13](13-guarded-parity.md), so do not add factors.

For a signed NAE window on \(x,y,w\), denote its local factor by
\(F(x,y,w)\). It is zero on an invalid assignment. Otherwise
fix the unique pivot \(z\), loop over the four private trit
codes \(00,01,10,11\), and sum
\[
 D_{\rm row\,1}(x,y,t)\,D_{\rm row\,2}(t,w,z)^2.
\]
Here the notation means the two-mixer factor at the row's
input/output words and charge, including its signs. The square
accounts for the repeated second row. The count of final subsets is
exactly the sum over observable assignments of the product of
these factors. The weights include both raw trit codes for
residue zero and also the internal gate choices. In particular
the all-positive window's counts at physical bit words
\((1,0,0)\) and \((0,0,1)\) are \(32\) and \(7488\), despite
each having one trit code and one pivot. Even the positive
six-window control has different physical lift counts for its
different observables: its eight assignments lift in total to
\(63230090890509811712\) subsets. The negative control gives
zero. Replacing the routing multiplicity by one per allowed
trit code instead recovers the \(30\) packet assignments of
Section 5.

**Physical count on the grid.** Condition on the alternating
bottom phase. Links still have only the observable extension
\(a=b=R\); their physical factors become unary weights on
the indicated top bits (multiply repeated factors). Sum the
four control bits against the fixed port phase, giving a
scalar. The uniquely determined wheel center gives a factor
on \(A,B,D\); multiply it by \(F(B,C,D)\) where present.
A square in the last row then contributes only a factor on
the two upper corners since its bottom corners are fixed.

An exact weighted transfer needs only \(O(r^2 2^r)\) integer
operations and \(O(2^r)\) integer slots. Starting with top-row
weights, sweep each pair of rows left-to-right. Temporarily
insert the first new bit. At square \(j\), choose the next new
bit, multiply the square factor on the four known corners,
and sum out old bit \(j\). The frontier stores all old bits
from \(j\) onward and the new bits through \(j\), at most
\(r+2\) bits; branching to the next bit adds only a constant
factor. Sum out the final old bit at the end of each row.
Finish with the last-row factors and the control scalar,
then add the two phases. All integers have \(O(r^2)\) bits:
only \(O(r^2)\) bounded local factors and Boolean variables
enter, and the outer maps add no multiplicities. In terms
of the number of windows this gives a subexponential algorithm
for this family, not a polynomial bound as in Section 16.

For \(r=4\), the left-to-right transfer and an independent
enumeration of the upper row words agree on the following
positive count (decimal digits, concatenate lines):
~~~
245959872166120343516903563948241979348662182006815521982337026802
398275246462546534196815864466949683238559995583584978314540235154
301063342683183057869226012465461905025882594853075072114240158195
632955255575485671105107961497066144283129386189396932682527891521
536
~~~
The negative grid again has zero. The checks use exact integers
and local subset enumeration, not a new expansion or enumeration
of the entire final cycle. This count cannot be read from
\(Z_{\rm upper}\) by assuming a uniform physical lift.

## 18. Keeping the wheel centers gives a planar weighted encoding

For the ordered physical count in Section 17, the all-positive
window table in integer code \(x+2y+4z\) is
\((0,32,64,784,7488,2592,5184,0)\). For any such positive-on-NAE
table, write \(f_i\) for the value with only bit \(i\) set and
\(f_{ij}\) for the value with just bits \(i,j\) set. The positive
rational unary/pair product
\[
 P(x)=\prod_i f_i^{x_i}
       \prod_{i<j}\left(\frac{f_{ij}}{f_i f_j}\right)^{x_i x_j}
\]
agrees with the table on all six allowed words. To enforce the
zeros, multiply it by \(t^{\#\{\text{disagreeing pairs}\}}\)
on the triangle. Take the coefficient of \(t^{2q}\) for \(q\)
windows: no triangle contributes more than two, so this retains
exactly the assignments satisfying every window. Each pair's
factor is rational times a monomial in \(t\), and no root extraction
is needed for this encoding.

After conditioning the alternating bottom phase, treat the links
and control exactly as in Section 17 (unary factors and a scalar).
Keep the wheel centers and apply the construction to the wheel
triangles and the retained \(BCD\) triangles. The union of these
pair edges, with bottom bits fixed, is planar by the square drawing
in Section 3. This represents the ordered physical count as two
coefficient extractions from planar pairwise models with unary
fields. Planarity alone does not remove these fields or justify
using Section 16's zero-field determinant.

**Eliminating a center does not in general preserve pairwise
weights.** Let \(W(A,B,D)\) be the wheel factor alone after summing
its center, with all three local constraints imposed. There is one
allowed center per rim word. Its value is the complement of the
rim majority. The three windows are cyclic in the rim, so \(W\)
depends only on rim Hamming weight \(k\). The values at
\(k=0,1,2,3\) are respectively
\(32768,\ 65028096,\ 2484338688,\ 139314069504\).
A product of arbitrary positive unary and pair factors on these
three bits has equal products over the even and odd rim words:
every fixed unary or pair argument occurs equally often in both
products. But here the even/odd quotient is
\[
 \frac{W_0 W_2^3}{W_1^3 W_3}
   =\left(\frac{F(0,1,0)F(0,0,1)}
                 {F(1,1,0)F(1,0,1)}\right)^3
   =(104/441)^3\ne1 .
\]
Thus exact center elimination has a nonzero cubic term in the log
weight, which cannot be removed by multiplying by arbitrary
positive unary or pair factors. It also cannot be removed by
complementing the encoding of any rim bit (which at most inverts
the quotient). A hard neighboring window can restrict the
allowed words, so this is a full-boundary obstruction for the
isolated wheel, not a proof against global transformations,
other auxiliary variables, or polynomial-time physical counting.

For a finite check, enumerate the eight rim words and both center
values. Direct products of the physical tables agreed for all
eight words with extracting \(t^6\) from the rational pair
encoding. Multiplying the eight resulting values by parity also
gave the quotient above using exact integers.

## 19. A common reference spin does not planarize these physical fields

This concerns the **local** encoding of Section 18: extend each
physical window by fixed positive unary and pair weights, and
use the indicated power of \(t\) for the hard constraint.
The spin fields of every such extension are forced on the six
allowed words. Indeed, put \(s_i=2x_i-1\) and write its log weight
as a constant, three fields \(h_i s_i\), and pair terms. Let \(R_i\)
be the weight at the word with only bit \(i\) set divided by
the weight at the complementary word. Even terms cancel, giving
\[
 \log R_i=2\left(h_i-\sum_{j\ne i}h_j\right).
\]
In particular \(e^{-4h_i}=R_j R_k\) for the two other indices
\(j,k\). Thus changing the values on the forbidden words by
choosing a different positive pairwise extension cannot change
any field. For the actual table, \(R_2=64/2592\),
\(R_3=7488/784\), and \(R_2R_3=104/441\). Each wheel
center occurs in the first position of exactly three windows,
and nowhere else. It therefore has field \(3h_1\ne0\) in
either bottom phase; bottom pinning affects only pair weights
incident to pinned bits and their neighboring fields. For the
interior wheels used below, none of their center's neighbors
is pinned.

In the formal pair graph, every unpinned edge in a window
triangle is present: the disagreement penalty contributes
a positive power of \(t\) to its disagreeing/agreeing weight
ratio, and any fixed pair weights contribute only a scalar
to the cross ratio. Combining windows cannot cancel that
power. This is a statement about the polynomial in \(t\),
not about accidental cancellations at an individual evaluation.

The usual way to absorb fields introduces a common spin \(u\)
and replaces \(h_i s_i\) by \(h_i s_i u\). For the polynomial
above, the resulting graph contains a \(K_5\) minor in every
benchmark \(r\ge4\), in both phases. Take the four singleton
branch sets of the wheel at square \((1,1)\): its center and
the three rims \((1,1),(1,2),(2,1)\). They induce \(K_4\).
The fifth branch set has \(u\), the center of the wheel at
\((0,0)\), and grid vertices \((0,0),(0,1),(0,2),(1,0),(2,0)\).
It is connected via the reference edge to that other center
and the indicated horizontal and vertical steps. It touches the
first center via its reference edge, and the three rims via
\((0,1),(0,2),(2,0)\), respectively. These sets avoid the pinned
bottom row. A direct scan of the smallest grid's pair edges
confirmed all ten branch adjacencies and connectedness.

Consequently this particular reference-spin graph cannot be
used as the planar zero-field input to Section 16, irrespective
of which fixed local unary/pair extensions are chosen. This
does not rule out a nonlocal reformulation, a change of state
space, or an exact algorithm for the physical count.

## 20. A bulk witness survives eliminating every private bit

For the positive ordered benchmark write \(D(g)\) for the physical
count conditional on the entire grid word \(g\), summing every
nongrid choice, including the control. This is the weight in
Section 17 before summing grid bits. There are grid words with
the same boundary for which the quotient \(D(g)/D(\bar g)\)
differs, where the bar complements all grid bits. In particular
the loss of spin-flip symmetry cannot be put into a multiplier
depending only on the boundary.

To see this, choose either alternating bottom phase. In the
upper rectangle color \((i,j)\) by \(i-j\bmod3\). On colors
1 and 2 put 0 and 1, respectively. On color 0 put 0 except
for the test vertex \((1,1)\), where the two words \(g_0,g_1\)
take values 0 and 1. Both words and their complements have
strictly positive weight: every retained upper triangle uses
all three colors, each wheel has a unique center, and either
bottom phase admits the positive control. The complement
changes phase, but the control and link factors cancel from the
double quotient below because none depends on the test vertex.

Exactly three wheels and three retained triangles use that
vertex, all with unpinned rim or triangle bits. Each affected
wheel goes from one to two ones as the test bit changes
from 0 to 1, while its complement goes from two to one.
The three affected retained triangles, in increasing order
of their squares \((0,0),(0,1),(1,0)\), have integer codes
\((1,2,4)\) at \(g_0\) and \((3,6,5)\) at \(g_1\).
Thus the multiset of their factors at \(g_0\) equals that at
\(\bar g_1\), and the multiset at \(g_1\) equals that at
\(\bar g_0\). All other factors cancel upon changing the test
bit within each phase. We obtain the exact invariant
\[
 \frac{D(g_1)D(\bar g_0)}{D(g_0)D(\bar g_1)}
       =\left(\frac{W_2}{W_1}\right)^6
         \left(\frac{F_3F_5F_6}{F_1F_2F_4}\right)^2
       =(1872/49)^6(35721/52)^2\ne1 ,
\]
where \(F_c\) is the Section 18 weight at integer code \(c\).
The three wheel ratios contribute the first factor; the three
retained triangles contribute the second. An earlier version
omitted the second factor in the displayed quotient. The
conclusion is unchanged. Direct integer enumeration verifies
the corrected value for \(r=4\), and the same six positions
and tables occur at the test vertex for all benchmark widths.

For example, there cannot be a representation
\(D(g)=B(g|_{\partial})\,H(g)\) with \(H(g)=H(\bar g)\)
and \(B\) any boundary-only factor, since the four boundary
values in the double quotient pair off. This also excludes
taking \(H\) to be the marginal of any globally spin-flip
invariant weight with freely summed extra spins and the same
visible spin coordinates: complementing every extra spin is a
bijection of the two marginal sums. The argument does not
exclude bulk fields, transformations that change the visible
coordinates, or algorithms that only compute the total without
preserving these conditional counts.

## 21. Exact row transfer has full rank at every width

There is nevertheless a useful factorization of the physical
transfer into \(2\)-by-\(2\) operators. Work in a pair of rows
with \(r\) nonbottom squares. Write \(x_0,\dots,x_r\) for the
old row and \(y_0,\dots,y_r\) for the new row. The entry
between them is
\[
  \prod_{j=0}^{r-1} W_{x_j+x_{j+1}+y_j}\,
                   F(x_{j+1},y_{j+1},y_j).
\]
Here \(W_k\) is the cyclic wheel weight in Section 18 and
\(F\) is the ordered all-positive window weight. Unlike a
temporary frontier with an extra bit, one may replace a bit
in place at each step. After step \(j\) the frontier is
\((y_0,\dots,y_j,x_{j+1},\dots,x_r)\). Include the wheel
factor at step \(j\) when \(j<r\) and the preceding square's
\(F\) factor when \(j>0\). Each factor enters exactly once;
for fixed endpoints there is exactly one trajectory of
frontiers. Thus their operator product is the original
transfer, with no approximations or additional assignments.

For fixed unchanged coordinates, the first step has block
\(W_{a+b+d}\), the interior steps
\(W_{a+b+d}F(a,d,\ell)\), and the last step
\(F(a,d,\ell)\), with output \(d\) and input \(a\).
The unchanged controls are \(b=x_{j+1}\) and
\(\ell=y_{j-1}\) wherever used. The exact determinants
(rows \(d=0,1\), columns \(a=0,1\)) are:

| Step | Controls | Determinant |
| --- | --- | ---: |
| First | \(b=0\) | -4147246459256832 |
| First | \(b=1\) | 2887389969163223040 |
| Interior | \(b=0,\ell=0\) | -8660281895700922368 |
| Interior | \(b=0,\ell=1\) | -56820109517693751656448 |
| Interior | \(b=1,\ell=0\) | -12640130491788413632512 |
| Interior | \(b=1,\ell=1\) | -82931896156623781842911232 |
| Last | \(\ell=0\) | -2048 |
| Last | \(\ell=1\) | -13436928 |

Every block is invertible over \(\mathbb Q\), so the row
transfer and any product of complete nonbottom row transfers
have rank \(2^{r+1}\). In particular no exact linear
factorization through fewer states preserves all their
conditional row-to-row weights. For evaluation the circuit
uses \(O(r2^r)\) integer operations per row pair and stays at
exactly \(r+1\) frontier bits. This is the same asymptotic
bound as Section 17, with a different factorization.
It does not bound the complexity of computing the scalar
count with its prescribed boundary, or the rank after
pinning and contracting the bottom row.

A direct check compared the unswept and swept products for
all \(21840\) pairs of row words at widths 1 through 6.
Independent modular elimination on the unswept matrices
gave full rank on those widths modulo 10007. The general
rank statement uses the exact local determinants, not the
finite modular experiment.

## 22. An exact polynomial-time control by complement pairing

The asymmetry can be removed in a controlled comparison, without
changing the solution support. This section uses a **modified
weight**, not the physical subset count of the ordered compiler.
Take a free-boundary rectangle of complete squares with all four
windows per square (three wheel windows and the \(BCD\) window).
Replace each local weight \(F(x)\) by \(F(x)F(\bar x)\). The
resulting count \(Z_{\rm pair}\) counts pairs of local routings
for complementary words on this planar patch. No assertion
is made that a single physical compiler instance realizes it.
In particular the bottom links and control are not included.

Let \(P_i\) be the paired weight of the word with singleton
literal at position \(i\). For the actual ordered all-positive
table the three integers are \(165888,165888,5870592\).
A triangle with a singleton has one agreeing edge, opposite
that singleton. Give edge \(jk\) weight \(P_i\) if its endpoint
literals agree, and weight \(t\) otherwise. Then the triangle
product is \(P_i t^2\) on the paired feasible word and the
constant \(P_1P_2P_3\) on the forbidden words. The coefficient
of \(t^{2q}\), where \(q\) is the number of triangles, therefore
gives \(Z_{\rm pair}\). Combining repeated edges multiplies
their two weights; the simple graph remains planar in the
square drawing. This construction needs no vertex fields.

For completeness let \(A_e(t),C_e(t)\) be the combined equal
and unequal weights, respectively, and \(a_e=A_e+C_e\),
\(b_e=A_e-C_e\). The high-temperature expansion for the
resulting spin sum \(Z(t)\) is
\[
  Z(t)=2^{n-m}\sum_{J\ {\rm even}}
         \prod_{e\in J}b_e(t)\prod_{e\notin J}a_e(t).
\]
Here \(m\) counts distinct edges and \(n\) all vertices. By
the planar Kac–Ward identity used in Section 16 the squared
sum is \(\det(D_a-D_bK)\); the diagonal entries of \(D_a,D_b\)
repeat each edge value on its two directions. This follows
by using \(b_e/a_e\) as the nonbacktracking step weight and
clearing the denominators. The identity is polynomial and
thus still holds for negative \(b_e\). Use
\(B=1+2^n(P_1P_2P_3)^q\) to exceed every coefficient of
\(Z(t)\). At \(B\), the determinant is evaluated exactly over
a fixed number field. For example, put each wheel center
at the barycenter of its unit rim triangle; there are only
finitely many rational segment directions independent of the
rectangle size. Their half-angle turn phases are fixed
algebraic numbers, so adjoining them to the rationals gives
a fixed extension. The positive
integer square root gives the even-edge sum, since
\(Z(B)>0\); rescale and extract the \(2q\)-th digit in base
\(B\). Degree and bit lengths are polynomial in the rectangle
size, including the integer square root and extraction.

Enumeration checked the full sums and target coefficients
on patches of one and four squares: respectively 12 and 156
feasible words, with paired counts
\[
 3955930780318366464737280
 \quad\text{and}\quad
 3487569872677004881832478732784591476007498031053920716679535837728938270107939142274344042889216 .
\]
This gives a polynomial-time comparison retaining some
nonuniform routing weights, unlike the observable count.
The product of complementary weights does not determine
their original asymmetric sum, so this is not an algorithm
for the physical count in Section 17.

## 23. The paired bulk can retain the original bottom phase and boundary weights

The positive ordered benchmark also has a polynomial-time
**hybrid** counting control. Pair only the windows in its
nonbottom squares as in Section 22. Leave the last row of
wheels, bottom links, and split control with their original
physical weights. This still changes the interior counting
problem, but keeps both bottom phases and their original
boundary weights. The trick is to locate every remaining
field on the outer face, and to replace the reference spin
by a planar loop of equal copies.

Condition on an alternating bottom phase. The old links
give just unary weights on top-row bits and the split control
gives a scalar, as in Section 17. Eliminate each last-row
wheel center. Its remaining weight is \(W_{a+b+d}\), with
\(a,b\) the upper edge and \(d\) the fixed bottom-left bit.
For \(d=0,1\), put \(s_d=\sqrt{W_{2+d}/W_d}\) (positive).
The exact factorization is
\[
  W_{a+b+d}
    = W_d\,s_d^{a+b}
          \left(\frac{W_{1+d}}{W_d s_d}\right)^{[a\ne b]}.
\]
It is verified at the three values of \(a+b\). This affects
only the bottom row of the remaining free rectangle. All
other windows have the paired, zero-field edge encoding
in Section 22. Consequently the only unary weights are
on the top and bottom outer rows. The only new algebraic
constants for the factorization are the two fixed square
roots.

Here is an explicit planar way to absorb those fields
without introducing new edge directions that grow with
the width. Draw a rectangular ring one grid unit outside
the free rectangle. Connect each top or bottom bit with
a unary weight \(U(0),U(1)\) to its projected point on
the ring by a perpendicular edge. Give that edge weight
\(U(0)\) for equal endpoints and \(U(1)\) for unequal
endpoints, and put weight \(1,0\) (equal, unequal) on
each ring segment. The ring bits must all have one
common value. When that value is 0 the original fields
are recovered; when it is 1, complementing every
interior bit bijects the configurations to the first
case with the same weights. Thus the enlarged zero-field
spin polynomial is exactly twice the phase polynomial
after the last-row factorization constants have been
restored. This construction needs no planarity assumption
on the original long links; they have already been summed.

All ring and spoke edges are axis-parallel. The square
interiors and barycenter directions belong to the same
fixed finite direction set as Section 22. The determinant
and square-root argument of that section therefore works
over a fixed number field also for the ring graph.
For coefficient extraction use an integer base larger than
the number of free assignments times a product of the
largest **integer** local weights in the original hybrid
description (including the factor of two if retained).
This bounds every coefficient, since each configuration
contributes a nonnegative integer times a monomial; the
intermediate irrational factors cancel in that polynomial.
Extract the coefficient that makes all paired triangles
NAE, then multiply by the phase control scalar if it was
left out and sum the two phases. All arithmetic has
polynomial bit complexity. If the control is inconsistent
the corresponding scalar is zero.

For a finite check on the encoding, enumerate the two
phases of a width-two patch with one complete paired row
above two unpaired bottom wheels. Use top unaries
\(1+x_{0,0}\) and \(2+x_{0,1}\) as test factors, without
claiming they are physical link values of a width-two
benchmark. Comparing the physical table product to the
marked paired-edge product checked 256 grid/center words
per phase. The two exact phase sums agree by both methods.
The last-row decomposition follows from its three values,
and the ring doubling from the spin-flip bijection. This
control does not remove any of the original bulk asymmetry
when that asymmetry is left unpaired.


## 24. A few faces of fields suffice even when the common reference is nonplanar

The cofacial restriction in Section 23 can be relaxed without pairing
any additional interactions. Suppose a connected plane pairwise
binary factor graph has unary weights on vertices covered by \(k\)
specified faces of its embedding. Factors have two nonnegative
integer polynomial weights (equal and unequal, or spin 0 and 1 for
a unary), with polynomial degree and encoding size. Then the exact
partition polynomial can be computed in \(2^{k-1}\operatorname{poly}(n,L)\)
bit operations for \(k\ge1\), where \(L\) includes all factor data.
For no fields use the usual zero-field calculation. Disconnected
graphs can be handled component by component. The given face cover
is a certificate, not a claim about finding a minimum cover.

Assign each unary to one incident face in the cover. In each used
face add a reference spin \(r_i\) and spokes with weights \(U(0)\)
on equality and \(U(1)\) on inequality. These stars can be drawn
inside their own faces, choosing one occurrence of each vertex on
the face boundary. Add no edges between references. Let \(W(s)\)
be the product of factors on this augmented plane graph with
spins in \(\{+1,-1\}\), where spin 0 in the original binary
notation corresponds to \(+1\). The desired sum fixes every
\(r_i=+1\). By global flip it is half the sum with all references
equal. Expanding their equality indicators gives
\[
  Z = 2^{-k}\!\!\sum_{S\subseteq\{2,\ldots,k\}}
     \ \sum_s W(s)\, r_1^{|S|}\prod_{i\in S}r_i .
\]
In each term let \(T\) be the even set of vertices in its spin
monomial. Write \(a_e=A_e+C_e,\ b_e=A_e-C_e\), using the equal
and unequal edge weights. Expanding the factors and summing spin
monomials gives that term as
\[
   2^{n'-m}\sum_{\partial J=T}
             \prod_{e\in J}b_e\prod_{e\notin J}a_e ,
\]
where \(n'\) includes the references and \(\partial J\) is the
set of odd-degree vertices. Pair \(T\) along paths in a spanning
tree and take their symmetric difference \(P\). The substitution
\(J=H\triangle P\) reduces the sum to an even-subgraph polynomial,
with \(a_e,b_e\) swapped exactly on \(P\). It divides by no edge
weight. The moments can be negative, so taking an unsigned
determinant square root here would be incorrect.

Here is an integer signed-Pfaffian implementation of that last sum.
Split a vertex of degree greater than three into a small embedded
tree of maximum degree three, with the old incident edges in their
original circular order and internal edges of weights \(a=b=1\).
An even assignment at the old vertex has a unique internal
extension: each tree cut forces the parity of the external edges on
one side. This preprocessing applies to the even-subgraph sum, not
to its earlier factor \(2^{n'-m}\). At each resulting vertex make
one terminal per incident edge; join the terminals within that
vertex (at most a triangle). For each old edge \(e\), its two
terminals are joined by an exterior edge of weight \(a_e\).
Assign a factor \(b_e\) to one terminal of \(e\) and 1 to the
other. Give an interior edge the product of its two terminal
factors. In the dimer matching, an exterior edge is used exactly
when the corresponding edge is absent from \(H\). The remaining
terminals number zero or two per vertex and have a unique matching.
Their products contribute precisely one \(b_e\) per edge of \(H\).
The terminal graph is planar. A planar Pfaffian orientation
therefore evaluates its signed-weight matching sum exactly; normalize
the single orientation sign using the matching consisting of all
exterior edges, considered combinatorially even if some weights
are zero. This uses the classical dimer method; see
[Chelkak, Cimasoni and Kassel, §2](https://doi.org/10.4171/aihpd/42)
for the relation between even subgraphs, terminal graphs and
Pfaffians. Polynomial evaluation and exact interpolation suffice;
the total degree and bit length are polynomial in the factor input.
No new identity about planar Ising correlations is claimed.

**Strict control.** Take a plane \(K_4\), and nonconstant unaries
on all four vertices. Two faces cover them, for instance \(012\)
and \(013\), assigning vertices \(0,1,2\) to the first and \(3\)
to the second. A single common reference gives \(K_5\), regardless
of the embedding. The two-reference calculation uses two even
sums on a plane graph. For a finite check, use \(K_4\) edges
\(01,02,03,12,13,23\), then spokes \(04,14,24,35\), adding
\(16,36\) in face \(123\) for the three-reference case (the
field factors at a vertex then multiply). For edge index \(i\)
starting at zero, seed \(j=0,\ldots,63\), give equality weight
\((j+3i)\bmod 7\) and inequality weight \((3j+2i+1)\bmod 7\).
Enumerating all spins and separately all even edge subsets after
the path swaps agrees on 384 moments and 128 pinned sums, including
119 negative and 27 zero moments. This checks the projection and
swaps, not a Pfaffian implementation.

**Decision application.** After a branch in the observable test
of Section 1, suppose the remaining expansion has quadratic and
linear terms only and its nonzero pairs admit the above face
certificate. For every unary or pair term \(f\), use weight
\(t^{f-\min f}\), with its minimum taken over its own local
arguments. Pair terms depend only on equality. If the expansion
of \(8U\) has constant \(C\), the coefficient at degree
\(-C-\sum_f\min f\) counts exact zero violations (an out-of-range
degree means zero). Thus this branch can pass even when the
unified reference fails planarity, with polynomial degrees here
because the observable coefficients are bounded by the input
number of forbidden tuples. Conditioning a specified set of
\(s\) bits that hits all surviving cubics costs at most \(2^s\)
such branch calculations: the method applies only if the
residual pair graph and fields meet the face criterion in each
branch. This is a sufficient certificate, not a general
algorithm for finding good conditioning bits or a solution for
the original physical grid with its many bulk fields.


## 25. Find a small field-face cover without trying every face tuple

Section 24 only needs a cover of the marked vertices (the nonzero
fields), not of the entire graph. On a given plane embedding one
can construct such a cover of size at most \(k\), or certify that
there is none for that embedding, in \(O(12^k\operatorname{poly}(n))\)
time. This search does not assume 3-connectivity or simple face
boundaries. It is an elementary bounded search for the marked
version of the known face-cover problem, not an improved general
parameterized result. See
[Alber et al., Fixed Parameter Algorithms for Planar Dominating Set and Related Problems](https://webdoc.sub.gwdg.de/ebook/serien/ah/UU-CS/2000-28.pdf)
for their stronger parameter dependence in the full-vertex version.

Use the plane incidence graph whose left vertices are the currently
uncovered marks and whose right vertices are face centers. Each
face has a star to its incident marks, with only one spoke per
distinct mark. Multiple occurrences of a mark on a face walk do not
require extra spokes. On each recursive call discard empty face
traces, and among faces with identical traces on the remaining
marks retain one representative. These operations only delete
vertices or edges of a planar incidence graph, and cannot change
the minimum number of faces needed for the remaining marks.

Here is the bound giving the branching rule. Write \(m\) for the
number of remaining marks, and \(d_2,d_3\) for the numbers of
retained traces of size exactly two and at least three. There
are at most \(m\) singleton traces. Suppress the degree-two face
vertices in the subgraph of marks and size-two traces. The result
is a simple planar graph, because duplicate pairs were removed, so
\(d_2\le3m-6\) for \(m\ge3\). On the subgraph with only the \(d_3\)
face vertices and the marks, the integer edge count \(E_3\) obeys
\(3d_3\le E_3\le2(m+d_3)-4\), by the simple bipartite planar
bound. Hence \(E_3\le6m-12\) (also valid when \(d_3=0\)).
Summing the degrees on the mark side therefore gives at most
\(m+2(3m-6)+(6m-12)=13m-24\). Some mark has degree at most 12.
For \(m=1,2\), the distinct nonempty traces give degree at most 2.
In the empty case return the empty cover.

Branch on a minimum-degree mark. If it has degree zero the
call fails. Otherwise try each of its incident faces, remove the
marks of that face and decrement the budget. A cover must choose
at least one such face; a representative may replace an identical
trace without hurting coverage. Thus the search is complete for
the supplied embedding and can return original face IDs.
Disconnected interaction graphs may be handled separately for the
factor calculation; the embedding and cover for each component
are sufficient. Repinning fields on the same component needs
no additional embedding search once the planar graph is given,
unless a different embedding is deliberately sought.

For a finite check, compare returned covers and infeasibility
with all face subsets for every marked set and every budget from
zero to the face count. On the \(4\)-by-\(3\) vertex grid
(including the exterior face), the tetrahedral \(K_4\), and a
five-vertex path (one face with a repeated boundary walk), this
gives \(32912\) checks. The matching of the two answers is exact;
these small graphs do not witness the worst branching factor.

**Observable decision corollary.** For a quadratic window
penalty with linear fields, after cancellation test the pair
graph for planarity, obtain one embedding, then search for its
field-face cover. Combining the search with the evaluation in
Section 24 gives an exact decision on accepted instances in
\(O(12^k\operatorname{poly}(n,L))\) time: search for one cover
first, then run its \(2^{k-1}\) moments, so the two costs add.
If the chosen embedding does not pass, return UNKNOWN, not a
negative answer. This is a wider test than insisting that the
single reference be planar in a particular embedding.

For cubic input there is also a bounded partial recognizer. Use
the supports of the nonzero cubics in the *unconditioned*
expansion; they are triples. Branch on the three vertices of a
remaining triple, remove all triples it hits, and stop a branch
when none remain or the budget \(s\) is exhausted. This search
has at most \(3^s\) leaves and reaches every inclusion-minimal
hitting set of size at most \(s\): at each chosen triple one
may follow an element of that set, and coverage cannot be
complete at a strict subset of it. For each leaf try all
assignments to its chosen bits. Substitution leaves only
quadratic and linear terms. If every residual branch passes
the planar face test, sum the zero-violation counts, or decide
whether any is nonzero. A recognized positive branch alone
suffices for YES; a negative answer requires coverage of all
assignments for some leaf. The worst-case bound is
\(O(6^s12^k\operatorname{poly}(n,L))\) for a per-component
face budget \(k\), with polynomially bounded coefficients as
in Section 24. This does not search arbitrary supersets of the
minimal hitting sets, nor all planar embeddings. Both are
potential sources of UNKNOWN, not mathematical obstructions
to the original instance.


## 26. A seven-bit control where neither cubic cancellation nor one reference suffices

This is a control at the output of the affine pivot parametrization
of Section 1. It tests the decision extension of Sections 24–25;
it does not assert that a specified list of physical weights yields
this parametrization. Each row below has its own binary pivot,
required to equal its right side over \(\mathbb F_3\). Multiple rows
with the same right side have different pivots. A forbidden value
is 2, and \(U\) counts forbidden rows.

Use seven free bits numbered 0 through 6. On every pair \(ij\) of
the tetrahedron on \(0,1,2,3\), and also on the bridge \(04\), use
the two right sides \(x_i-x_j\) and \(x_j-x_i\). Together they
contribute exactly \([x_i\ne x_j]\) to \(U\). At each tetrahedron
vertex \(i\) use two copies of \(2x_i\), contributing \(2x_i\)
as an integer penalty. Finally use \(x_4+x_5+x_6\), forbidden
exactly when two bits of that triple are 1. This is the positive
control. For the negative control add \(2x_0\) and \(2(1-x_0)\),
which add exactly 1 to \(U\), preserving **all** nonconstant terms.
In the positive control zero penalty forces \(x_0=\cdots=x_4=0\),
leaving the three choices other than \(11\) for \(x_5x_6\).
The negative control has none.

**Two independent failures of the old criterion.** The coefficient
on \(s_4s_5s_6\) in \(8U\) is \(+3\), since each of the three
forbidden words has even weight. It is the only cubic. Each
inclusion-minimal hitting set therefore pins exactly one of
\(4,5,6\). If the pin is 0 the remaining ternary penalty forbids
\(11\), giving pair coefficient \(+2\) in \(8U\). If it is 1
the penalty forbids unequal bits, giving pair coefficient \(-4\).
In every branch the tetrahedron edges survive. Each original
tetrahedron field coefficient is \(-8\); only the bridge, when
\(4\) is pinned, can change any of these, and then changes the
field of \(0\) by \(\pm4\). Thus **every** one-bit branch still
has a fully marked tetrahedron. A single common reference on
that component creates a \(K_5\) subgraph, not merely a bad choice
of embedding.

**Two faces suffice in each branch.** Choose face \(012\) as
the exterior and face \(013\) as another face of the tetrahedron.
If \(5\) or \(6\) is pinned, the bridge and remaining pair extend
from \(0\) as a pendant path in the exterior; both its vertices
are incident with that same face. If \(4\) is pinned, the remaining
pair is a separate component and needs at most one face. The
tetrahedron component needs at least two faces: any attached path
adds repeated steps to a face boundary but changes none of the
tetrahedron's facial triples. The two-face recognizer therefore
takes both signs of every possible minimal pin, whereas the
one-reference quadratic test cannot do so for any minimal pin.

**Exact finite check.** Enumerate the 128 free words for each
control using the right sides given above. Compute all Walsh
coefficients of \(8U\) by signed summation and reconstruct each
of the 256 energies. In the 12 restricted truth tables check
that there is no degree-three term, that the six tetrahedron
edges and its four fields survive separately, and that the only
other pairs are the indicated pendant path or disjoint edge.
The positive zero counts for pins \(4,5,6\), ordered by pin
value \((0,1)\), are respectively \((3,0),(2,1),(2,1)\).
All six negative branch counts are zero. This checks the
separation and branch counts by enumeration, not a new
implementation of the planar counting kernel.


## 27. An embedding-independent linear face cover, yet a four-sector transfer

The field-face parameter from Sections 24–25 can be large in
**every** plane embedding of a graph whose weighted count is
nevertheless easy. The following explicit family also shows why
blindly choosing the face projection is not a good solver policy.

Take a rim cycle \(v_0,\ldots,v_{r-1}\), \(r\ge3\), and two
apices \(a,b\), both joined to every rim vertex and not to each
other. Insert \(u_i\) into triangle \(a v_i v_{i+1}\) and
\(d_i\) into \(b v_i v_{i+1}\), joining each new vertex to
the three triangle corners. Indices are modulo \(r\). Mark
precisely the \(2r\) new vertices (the nonconstant fields);
they form an independent set. The simple connected graph has
\(3r+2\) vertices and \(9r=3(3r+2)-6\) edges. Each edge lies
in a triangle, so none is a bridge. In any plane embedding,
Euler's formula and the boundary-length sum force every face
to have length three. Each face can therefore cover at most
one mark, and taking one incident face per mark attains the
bound. Thus the exact field-face cover size is \(2r\), without
needing to identify or enumerate alternative embeddings.
This saturates \(3|I|\le 2n-4\) for independent sets \(I\) in
simple plane triangulations with \(n\ge4\): each mark meets
at least three faces, and each triangular face meets at most
one mark. This elementary incidence bound is not a complexity
lower bound on the weighted count.

**A different reduction.** Allow arbitrary nonnegative integer
edge weights on equality and inequality, and arbitrary unary
weights at the marked vertices. Pin both apex spins, in four
possible ways. Given the two rim bits \(x,y\) of cell \(i\),
its two marked spins can be summed out independently. Each
sum uses its unary and its three spokes (with the respective
apex bit pinned). Multiply these two sums by the rim-edge
weight on \(x,y\) and the weights on the two apex edges at
\(v_i\), evaluated at \(x\). This defines a \(2\times2\) matrix
\(T_i\). It accounts for every factor exactly once, including
the wraparound cell. Summing over the rim gives
\[
             \mathrm{tr}\bigl(T_0 T_1\cdots T_{r-1}\bigr).
\]
Sum the four traces. The cost is \(O(r)\) arithmetic operations
on the given weights; with polynomial-degree integer polynomial
weights it is polynomial bit complexity as well. A decision
instance may use the penalty-coefficient construction of
Section 24 with the same transfer. No divisions, positivity
assumption beyond nonnegativity, or equal cell weights are needed.

As a finite check, use \(r=3,4,5\) and compare the four-trace sum
with enumeration over all \(3r+2\) spins for 8, 8 and 2 choices
of integer weights respectively. Order the nine edges of cell
\(i\) as rim, \(av_i,bv_i\), the three \(u_i\) spokes
(to \(v_i,v_{i+1},a\)), then the three \(d_i\) spokes
(to \(v_i,v_{i+1},b\)). For edge index \(j\) and seed \(s\)
use \((7j+3s+js)\bmod5\) and \((3j+7s+1)\bmod5\).
For mark \(j\) (upper marks then lower marks) use
\((3j+s+2)\bmod5\) and \((5j+4s+1)\bmod5\).
The checks agree exactly, including zero and nonzero sums.
The displayed \(6r\) triangles also pass the test that each
edge is incident twice and each triangle contains one mark.
This family concerns residual weighted graphs, not a claim
that this family has been compiled into the physical reader.
It separates the **cost of the stated face expansion** (which
has \(2^{2r-1}\) moments here) from the cost of the same count
after exposing a two-spin conditioning set and a narrow rim.


## 28. Which two pins actually reduce the face cover in that drawing?

On the explicit plane graph in Section 27, fixing the two apex
spins is not interchangeable with fixing two arbitrary spins.
Assume each pair factor has strictly positive weights with
distinct equality and inequality values. Pinning substitutes
constants, absorbs incident factors into unaries and deletes the
pinned vertices. Keep the induced drawing of the remaining pair
graph, with no other reductions. The bounds below hold for
every choice of signs of the pins; remaining pair factors do
not change and some updated unaries may become constant.

A center is **untouched** if neither it nor any of its three
neighbors is pinned. Its original nonconstant unary is
unchanged. Its three original triangular incident faces
survive: their boundaries consist of retained edges, and
deleting anything elsewhere cannot join their interiors to
another face. No face incident with it can therefore cover
another center. So the number of untouched centers is a
lower bound on the number of faces needed.

* With no apices pinned, \(t\) non-apex pins spoil at most
  \(4t\) centers: a rim pin has four center neighbors and a
  center pin spoils only itself. The cover needs at least
  \(\max(0,2r-4t)\) faces.
* With exactly one apex pinned, the opposite side still
  has at least \(r-2t\) untouched centers after \(t\) more
  non-apex pins. A rim vertex touches only two centers on
  that side. The cover needs at least \(\max(0,r-2t)\).
* With exactly both apices pinned, the triangles around
  each apex merge into one face on its side. Its surviving
  boundary follows the alternating rim and center vertices
  on that side. These two faces cover all centers and all
  rim vertices, including any newly marked rim vertices.
  The cover needs at most two faces.

In particular, for \(r\ge6\), the apex pair is the **only**
choice of at most two pins giving a cover of size at most
two in the induced drawing. With two non-apex pins the
lower bound is \(2r-8\ge4\); with one apex and at most one
other pin it is \(r-2\ge4\). This is a distinction between
conditioning choices, not a hardness claim about searching
them on arbitrary graphs. It also does not constrain other
embeddings of the graph after deletion.

**Finite check.** For \(r=3,\ldots,9\), reconstruct the residual
face traces by unioning the two original faces of every edge
deleted by the pins, then listing the unpinned vertices in
each resulting face. For every set of up to two non-apex
pins, test the untouched count and verify that no resulting
face contains two untouched centers. That gives 1,330 cases
with no apex pinned and 2,660 with exactly one, counting both
choices. In seven additional cases with just the two apices
pinned, a pair of faces indeed covers every remaining vertex.
This only uses adjacency and the induced drawing; choosing
different positive weights cannot affect these geometric tests.


## 29. Independent bulk flips amplify the fixed-boundary asymmetry

Use the physical tables from Sections 17–18 and the three-color
assignment from Section 20. In the upper rows let \(S\) be the
color-zero vertices with \(1\le i\le r-2\), \(1\le j\le r-1\).
Here \(i\) is the row and \(j\) the column. Freeze the other
vertices and allow every bit in \(S\) to vary independently.
Each wheel rim and each retained triangle in the upper part
uses the three colors; the last row of wheels does not touch
\(S\). Thus every assignment stays supported and every factor
contains at most one varying bit. Links and the split control
do not involve \(S\), so their factors cancel when comparing
two words within a fixed phase, and likewise in the complement
phase. The two boundary words are fixed throughout.

For a subset \(J\subseteq S\), let \(g_J\) switch precisely those
bits to one relative to \(g_{\varnothing}\). Every selected
vertex sees the same ordered six local factors as in Section 20.
They are disjoint as factors, even if they share frozen
vertices. With \(R=(1872/49)^6(35721/52)^2\), this gives
\[
  \frac{D(g_J)D(\bar g_{\varnothing})}
       {D(g_{\varnothing})D(\bar g_J)}=R^{|J|}.
\]
In particular the spread of conditional flip ratios on this
fixed boundary is at least \(R^{|S|}\), with \(|S|=\Theta(r^2)\).
Even an approximation of **all these conditional weights**
within a multiplicative factor \(C\) by a positive boundary
factor times a spin-flip invariant weight needs
\(C\ge R^{|S|/4}\). In the double quotient the proposed boundary
factors and the invariant weights cancel; the four individual
multiplicative errors give a quotient of at most \(C^4\).
This does not bound approximations to the total count, nor
representations permitted to change visible coordinates.

**Independent check.** Compute the corrected one-site ratio
directly from the ordered integer tables, and evaluate the
whole weighted grid product for both alternating bottom
phases (omitting only factors constant within each boundary).
For widths \(4,5,6\) test all subsets of the \(2,4,7\) sites.
For widths \(7,8\) test the empty and full sets, all singletons,
and their complements. There are 400 exact big-integer ratio
comparisons, all supported. The intermediate widths are
checks of the local tables, not new physical compiler
instances outside the benchmark's width promise.
