# Distinguishable configurations on balanced cuts of the sharp banks

Working proof against [c9bbd27c963b600a6352bb2b5011cae57591a305](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/c9bbd27c963b600a6352bb2b5011cae57591a305).
All references to [Note 14](14-decision-frontiers.md) use that revision.
The question is existence of a subset with sum \(2(2^N-1)/3\).
The weights \(2^i+2^j\) are distinct and strictly below the target.
Their selector edges form a single cycle on all columns. Its simple
union with the numerical path is planar, bipartite and subcubic, with
the common edges forming a matching.

**The answer depends on the construction.** The published straight-line
drawing of the free banks forces exponentially many distinguishable
configurations on a cut of **every** binary decomposition into physical
pairs. Even a uniformly balanced separator of sublinear size cannot
avoid this. There is also a different drawing and placement, with the
same maximal boundary relation, whose physical pair scan has constant
width, including a variant at the same quadratic scale. Thus the
maximal relation on a specified cut alone cannot imply
a lower bound on the best decomposition.

## Statements and model

Use the two free banks of [Note 14, Theorem 3](14-decision-frontiers.md#theorem-3-a-sharp-bound-on-a-numerical-cut),
with \(k\) channels, either in the original order or with arbitrary
permutations of the register schedules as in its
[reordered construction](14-decision-frontiers.md#wide-annotated-scans-with-the-original-planar-seam).
For Theorems 1 and 2 use the original geometry, including the
straight segments and terminal tails. Each side has \(\Theta(k^2)\)
columns. The old numerical cut has \(2k+1\) wires and
\((2\cdot4^k+1)/3\) viable words. Both compilers are applied.

For reference, the old left paths take \(x_i\) to \(y_i\), the
right paths take \(y_i\) to \(x_{i+1\bmod k}\), and \(z\) is the
old inter-bank carry. On either side the boundary relation is
\(\sum_i(x_i-y_i)\equiv z\pmod 3\). Each channel has a data
path through a five-block program using two register bits shared
between stages. Every triple transition preserving Hamming weight
modulo three is supported. The two-bit registers run from \(00\)
to \(z0\) on the left and \(z0\) to \(00\) on the right. These
facts and the two transparent or bijective disk compilers are
the inputs from Notes 10–14. The tests below use an explicitly
specified subset of the available program transitions.

A physical pair is a contracted common edge \((2i-1,2i)\) of the
final graph. Count the two singletons separately or fix their
at most six settings. Use the two-part keys of
[Note 14, Theorem 1](14-decision-frontiers.md#theorem-1-a-join-bound-from-both-ends-of-a-wire).
At every receiver record the sum of the inputs from the other
side, including an individual bit when there is only one. A
**viable** key occurs in a full solution. Two local configurations
are distinguished when a completion accepts one and rejects the
other. Below the completions can actually be implemented by replacing
pairs on the other side with legal blocks, preserving the ports.
We also exhibit identity submatrices for Boolean joins
\[
             \mathrm{YES}(L,R)=
             \bigvee_{\ell=1}^t P_\ell(L)\land Q_\ell(R).
\]
Here \(L,R\) include their separate local choices of test blocks.
For each fixed cut the wiring between the two sides stays fixed.

**Theorem 1 (all trees).** Set \(q=\lfloor(k-1)/2\rfloor\ge2\).
There are \(q^2\) specified physical pairs. Every bipartition
placing at least a third of these pairs on each side has at least
\(2^{q-1}\) viable, mutually distinguishable grouped keys.
It admits a decision identity submatrix of that order. Thus every
binary pair-decomposition tree has such an edge. The bound is
\(2^{\Omega(\sqrt N)}\). With the endpoints guessed, at least
\(2^{q-1}/6\) keys survive for some one guess.

Even allowing a different balanced partition for each rectangle,
the minimum number of rectangles covering the projected decision
relation on the \(q^2\) test choices is exactly \(2^{q-1}\). This
last equality is for the projection, without a claim of equality
for all physical keys.

**Theorem 2 (uniform balance).** Fix any \(\alpha>0\).
Consider a bipartition with at least \(\alpha N\) columns' worth
of whole physical pairs on each side. If only \(o(N)\) expanded
18-column crossover disks are split, there are
\(2^{\Omega_\alpha(k)}\) viable distinguishable keys and a decision
identity submatrix of that order. In particular this holds for
uniformly balanced cuts of \(O(\sqrt N)\) wires. The proof also
works with a set of \(o(N)\) separator vertices between two
linearly large parts, regardless of the side to which the separator
is assigned. We give a counterexample to dropping the size
condition for arbitrary uniformly balanced bipartitions.

**Theorem 3 (saturation alone).** There are free banks with the same
sharp \(2k+1\)-wire interface and singleton tests, with \(N=\Theta(k)\)
and a constant-width physical pair order. One can also take
\(N=\Theta(k^2)\) by adding spacers. Their decision tables can
use a constant number of bits per key throughout a balanced tree.

These statements concern genuine local completions and representations.
The free instance by itself is YES. An algorithm that only needs
one answer may skip many feasible keys. In particular the joint
residue algorithm for annotated banks in Note 14 remains valid.
The results give no general time lower bound or separation of
complexity classes.

## Two bits inside a physical crossing

Use \(a,c,b,d\) for selector input, carry input, selector output and
carry output. A physical pair has the four rows
\[
                acbd\in\{0011,0100,1000,1101\}.
\]
Its internal choice on the common edge equals \(d\). The output
pair \((b,d)\) is a bijective function of \(a+c\). Consequently
two solutions with the same grouped key can be spliced by taking
each side's true outputs. Every receiver keeps its total input,
hence both outputs and its common choice. This works even across
a cut through the interior of a compiler disk. Singleton bits,
when present, can be kept explicitly. To use exactly the pair
keys alone one can fix the endpoints as discussed below.

Let \(c_*,s_*\) denote the carry and selector bit entering a
[Note 11 crossing](11-planar-bipartite-alternating.md#a-bipartite-crossover)
in the first compiler, with local target phase \(p\).
The two bits exit unchanged. For an old column of the crossing,
its replacement in the
[Note 12 compiler](12-subcubic-alternating.md#planar-hardness-with-a-shared-matching)
has 16 or 22 columns. Number both columns and pairs locally from
zero in **numerical** order. In the short replacement select pair
6, in the long one pair 10. Write \(e=0,1\) for short, long,
respectively, separately at each column. The selected pair satisfies

| Old local column | \(b\) | \(d\oplus e\) |
|---|---:|---|
| 1 | 0 | \(s_*\oplus p\) |
| 6 | 0 | \(c_*\oplus s_*\) |

Thus a whole disk lets one read either signal, and one physical
pair alone reads their XOR up to a fixed flip. Both statements
hold for either direction of the selector and for either allowed
replacement at each old column.

Here are the details of the small finite proof, also in
[xor_mesh.py](decision/xor_mesh.py). For each selector path of
length \(l\) in columns, enumerate all internal subsets with the
ordinary integer weights. At boundary \(C,D,A,B\) keep precisely
those of sum
\[
       U+2^lD-C-2^{\mathrm{first}}A-2^{\mathrm{last}}B,
\]
where \(U\) is the local alternating target. A forward addition
recovers the carries. For the 18-column path in either direction
the four supported settings are \((c_*,c_*,s_*,s_*)\), each unique.
At each old column with phase \(t\) and local row \(u,v,a,b\) in
carry-in, carry-out, selector-in, selector-out order, feed
\((u\oplus(1-t),v\oplus t,a\oplus(1-t),b\oplus t)\) to the
replacement. Its continuation is unique. Reading off the two
pairs gives the table. The largest enumeration uses \(2^{21}\)
subsets and constant extra space apart from the small output table.

### Two actual tests of equal length

At these selected pairs \(b=0\) in every solution. To impose a
specified physical \(d\), substitute seven pairs, traversing each
low-to-high in the following zero-based order. Masks list internal
selector edges with bit zero on the first edge. The block starts
with target one. The complete nonempty rows are

| Test | Pair order | \(acbd\) | Internal mask |
|---|---|---|---:|
| \(d=0\) | 0 3 6 5 4 2 1 | 0100, 1000 | 3264 for each |
| \(d=1\) | 0 6 2 5 4 3 1 | 1101 | 781 |

The same integer enumeration checks all sixteen settings. These are
exact restrictions of the original pair. In particular there is no
restriction on the order of the two inputs of sum one.

The two inputs are attached to the old low endpoint and the two
outputs to the high one. Thus after contraction the inputs are
consecutive in the port order, and so are the outputs. Both
substitutes admit both resulting orders up to reflection.
The script gives four sphere rotation certificates. Each attaches
the ports to a four-cycle with a hub and checks the neighbor lists
and Euler's formula by directed face walks. The connected internal
graph must be in the face of the wheel meeting all four rim
vertices. Removing the wheel gives the disk. Each order avoids a
forward succession of pair indices. No new common edge appears
between blocks, since coincidence would require an original
numerical adjacency that was also a selector adjacency between
different pairs. Pair parity, the unique cycle and the forbidden
top-edge condition are preserved. An insertion adds twelve columns,
so it preserves all external phases. All choices, including
inconsistent mixtures, give legal instances.

For clarity about distinguishability, suppose a list of full solutions
has local readouts \(L_i,R_i\) for which a mixed readout \(L_i,R_j\)
is impossible when \(i\ne j\). Equal grouped keys would allow that
splice. Moreover, replacing the specified pairs on the right by
the tests for \(R_j\) accepts the original left configuration for
\(i=j\) only. Replacing the specified pairs on both sides gives
a decision identity submatrix with no external pins. This argument
keeps the two side sizes fixed across the matrix because both test
blocks have the same length. Wire names refer to the original ports,
transported through substitution.

## An independent row signal in the program region

The spacer-to-filter mesh in Note 14 certifies structural width.
Our horizontal segments lie **inside the first plus block of each
program**. Its paths are \((6,5,2,7,4,1)\) on the data channel
and \((0,3)\) on the first register. Use the numerical gap from
local column 2 to 3. For a left channel \(j>0\), this joins
strip \(j\) to strip zero. Call its original carry \(r_j\).

Take any binary vector \(x\), put \(y=x\), \(z=0\) and keep the
left register at \(00\) between stages. There is a simultaneous
choice with \(r_j=1-x_j\) for every \(j\). The following rows give
the five successive output pairs in the program of Note 14 and
their internal masks, listing the first path's edges before the
second's in each block.

| Data bit | Output pairs | Masks |
|---|---|---|
| 0 | 10, 11, 10, 10, 00 | 6, 1, 833, 13, 248 |
| 1 | 11, 11, 11, 10, 10 | 1, 1, 647, 13, 13 |

Ordinary addition with zero boundary carries checks every block,
the asserted carry at the first gap and the return to \(00\).
The right bank accepts these data since its register sees total
increment \(\sum_i (y_i-x_{i+1})=0\). Both orders can be arbitrary.
The straight spacers, caps and closures have exactly the boundary
settings used in Note 14. In particular \(x_0=y_0=0\) fixes the
bottom and top data on their respective path-zero spacers, and
their local continuations are unique. We use this choice when
varying the other channels. More generally pigeonholing by the
six possible endpoint guesses costs at most a factor of six.

In the published left drawing, the two endpoints of the chosen
segment are above **all** entrance and exit filters, since the
programs follow them numerically and the height scale is
\(4n^3+1\) for \(n=144k+84\). It crosses both vertical terminal
tails in every strip \(1\le i<j\). The incoming tail carries \(x_i\)
and the outgoing tail \(y_i\). This applies in every register
order. Crossing insertions transmit each old signal through all
the intervening disks.

## Proof of Theorem 1

Take \(i=1,\ldots,q\) for the incoming tails and
\(j=q+1,\ldots,2q\) for program gaps. At every one of the
\(q^2\) contacts select the pair from old column 6. These are
distinct physical pairs. Correcting its known flip gives
\[
                      W_{ji}=r_j\oplus x_i .
\]
Every solution obeys this relation, since each disk on the same
old segment transmits the same bit. Conversely arbitrary row
and column bits occur simultaneously by the program construction,
as the channel index sets are disjoint. Thus the projection is
**exactly** the binary linear space
\[
     D_q=\{(u_j\oplus v_i)_{ji}:u,v\in\mathbb F_2^q\},
              \qquad \dim D_q=2q-1 .
\]
The choice of \(u,v\) is unique up to simultaneous complementation.
One equivalent membership test is zero XOR on each two-by-two
rectangle. Testing every specified pair by the seven-pair blocks
therefore implements the characteristic function of \(D_q\) on
a family of legal, equal-size decision instances, after fixed
complements.

### Exact compatibility across a partition

Color the entries red and blue for the two sides, and regard
entries as edges of \(K_{q,q}\). For a set \(F\) of edges write
\(c_F\) for the number of components including isolated vertices.
The projection to \(F\) has dimension \(d_F=2q-c_F\), since
assigning one common bit on each component is the kernel.
For red and blue sets \(F,G\) put
\[
               \lambda=d_F+d_G-(2q-1)=2q+1-c_F-c_G .
\]
The compatibility matrix of the two projections consists of
\(2^\lambda\) disjoint complete bipartite blocks after dropping
empty rows and columns. Indeed two red words share a blue
completion exactly when their difference, padded by blue zeros,
belongs to \(D_q\). This is a coset relation whose subspace has
dimension \(2q-1-d_G\). Within a coset all blue completion sets
agree, and across cosets they are disjoint. The same reasoning
on the blue side shows that each block has \(2^{2q-1-\lambda}\)
entries. Choosing one point of each block gives an identity
submatrix.

For any balanced coloring, \(\lambda\ge q-1\).

* If every row is split, take constant rows with the first row
  fixed at zero and every other row freely chosen. A splice
  between different choices has first row zero but some other
  row nonconstant. It cannot belong to \(D_q\). This gives
  \(2^{q-1}\) diagonal entries. The same applies to split columns.
* Otherwise there is a monochromatic row and a monochromatic
  column. They share a color, say blue. Blue is then connected
  spanning, so \(\lambda=d_F\). A red component with \(a\) row
  and \(b\) column vertices has at most \((a+b)^2/4\) edges.
  Writing \(r=a+b-1\), summing over nontrivial components gives
  \(|F|\le(d_F+1)^2/4\), since
  \((r+1)^2+(s+1)^2\le(r+s+1)^2\) for \(r,s\ge1\).
  Now \(|F|\ge q^2/3\) gives \(d_F\ge 2q/\sqrt3-1\).

Splitting by two nearly equal sets of whole rows attains \(q-1\),
since \(c_F+c_G=q+2\). Every balanced rectangle contained in
the relation has at most \(2^q\) entries, even if its own partition
is chosen separately. Covering \(2^{2q-1}\) words thus takes at
least \(2^{q-1}\) rectangles, attained by the whole-row split.
The test and splicing argument above transfers each fixed split's
identity to viable physical keys and to actual decision instances.

Finally put one unit of weight on each selected pair in any binary
decomposition tree. A weighted centroid has at most three incident
branches, each of weight at most half. One has weight at least a
third. Such a centroid is internal for \(q\ge2\), and exists by
moving into a heavier-than-half branch until none remains.
The incident tree edge gives the claimed cut.

### A consequence for Boolean representations

A decomposable negation normal form (DNNF) for the decision
function of the \(q^2\) block choices needs size at least
\(2^{q-1}\) by [Bova, Capelli, Mengel and Slivovsky, Theorem 6](https://www.ijcai.org/Proceedings/16/Papers/147.pdf#page=4).
Here is the relevant argument for binary gates. In a satisfying
certificate choose one child per OR and both per AND. Every
variable must occur, since flipping one entry leaves \(D_q\).
By disjoint supports at ANDs, descending the certificate skips
no support at an OR and splits it at an AND. Following the larger
child reaches a gate with between one third and two thirds of
the variables. All certificates visiting this gate give a
rectangle for its support versus the rest. A satisfying
subcertificate there can be exchanged with any other one,
since the context tests only outside variables. One such
rectangle per balanced gate covers the relation.

The same exponential obstruction holds for compiling **all subset
witnesses** of the unmodified free instance into DNNF over selector
bits. Existentially forget all except the specified common edges.
Replacing forgotten literals by true is exact by decomposability
and cannot increase the size. Complement the known coordinates.
The resulting function is \(D_q\). This consequence concerns a
representation of all solutions. Checking membership of a given
matrix itself only needs its first row, first column and the
two-by-two tests.

## Proof of Theorem 2

We continue with the published geometry, with arbitrary register
schedules and free filters. The original numerical intervals have
length \(n=144k+84\) each. A disk below includes all second-compiler
replacements of an 18-column crossing, hence contains between 144
and 198 physical pairs. Distinct disks are disjoint and connected.

**Where the area lies.** Apart from \(O(k)\) disks, each crossing is
on a selector segment carrying one of the \(2k\) named data bits
\(x_i,y_i\). Indeed in strip \(i>0\) retain the two terminal tails
and the two links between the filters and the program. A free
filter transmits its bit, so the incoming tail and entrance link
have the same value, as do the exit link and outgoing tail. On
the right the two labels are \(y_i,x_{i+1}\) with cyclic indexing.

For verification of the exception bound, a selector segment whose
endpoint column indices differ by \(d\) can meet at most \(d+2\)
numerical segments by vertical monotonicity, allowing also for the
terminal continuation. In each nonzero strip the discarded internal
segments lie within one filter or one program, each in a numerical
interval of bounded length. There are only constantly many per
strip. In strip zero the total absolute change of indices along
the path is \(O(k)\). The spacers traverse consecutive blocks in
numerical order and each register traverses successive programs
in numerical order, even after the channel permutation. Within a
block or program there are constantly many steps of bounded length.
There are only constantly many remaining joins of such runs,
visits to channel zero's own blocks, and terminal tails. This
proves the bound in both drawings. Each named bit appears on at
most four retained segments over both sides, each meeting at
most \(n+1\) numerical segments. Hence each bit accounts for
\(O(k)\) whole disks. Outside all crossing disks there are only
\(O(k)\) more physical pairs.

**From uniform area to split signals.** Call the two sides red
and blue. Omit split disks and exceptions. Each color retains
\(\Omega_\alpha(k^2)\) disks, since a disk has bounded size and
\(N=\Theta(k^2)\) with uniform constants. Thus each color sees
at least \(\delta k\) different labels for a constant
\(\delta=\delta(\alpha)>0\), for all sufficiently large \(k\).
Ignore channel zero, reducing \(\delta\) if needed. A label seen
on both sides is called split.

If there are at least \(\delta k/4\) split labels, select one per
distinct index, leaving at least \(\delta k/8\) of them. On each
side pick an intact disk for each. Reading its old column 1 recovers
the data bit after the known flips. Put \(x=y\), vary just those
indices and use the solutions already constructed. All choices
are possible. Any splice between different choices disagrees on
a transmitted data bit. This gives an identity of exponential order.

Otherwise each color has at least \(3\delta k/4\) labels exclusive
to it among the retained disks. For every \(j\) among the last
\(\lfloor\delta k/8\rfloor\) channels, each color still has at
least \(\delta k/2\) exclusive labels at indices \(1\le i<j\).
The left program gap of channel \(j\) crosses **both** tails at
every such index. Each intact disk there has to be the exclusive
color of the corresponding label. Failure to see both colors
on that gap therefore costs at least \(\delta k/2\) split disks.
The gaps are distinct, so only \(o(k)\) of them can fail. This
leaves \(\Omega_\alpha(k)\) gaps with intact disks of both colors.

On each such gap select one intact disk per color. Use both of its
readouts to recover the old carry \(r_j\). Vary the chosen \(x_j\)
independently with \(x=y\) and use the five masks above. The
selected carries are \(1-x_j\). Pinning both readouts of a disk
at their actual values forces its carry, even if the selector
signal also varies. Thus a splice of unequal choices is impossible.
The two cases prove the bound by the same test argument as in
Theorem 1. Here only \(O(k)\) substitutions per side suffice.

An edge cut of \(o(N)\) wires splits at most that many connected
disks. For a vertex separator of \(o(N)\) vertices, discard all
disks meeting it. All other connected disks lie on one side.
The readout tests occur strictly inside the two parts. Even with
a third set of separator variables left existentially free, the
opposite readouts cannot disagree. If individual columns are
allowed as separator vertices, discard also their incident
physical pairs. The same argument applies. This includes a
balanced planar separator with \(O(\sqrt N)\) vertices, and
also disconnected edge cuts with the stated size bound.

### Why uniform balance by itself needs a qualification

There are allowed choices of the local rotations for which an
arbitrary one-third/two-thirds split by number of pairs has only
one viable **grouped** key. This exception uses many cut wires.

Use the wheel rotation ROT in [xor_mesh.py](decision/xor_mesh.py)
for every crossing, reflecting the whole drawing when necessary.
At coincident arcs use the numerical arc first in the rotation
at the smaller endpoint and the reverse order at the other.
Reflection reverses the whole rotation including these parallel
arcs. The Note 12 table then fixes one of the following choices
of short (0) and long (1) disks in numerical order. Evaluate
the outgoing pair \((b,d)\) over all four settings of a crossing.

| Oriented crossing selector | Disk choices | Pairs with constant outputs | Total pairs |
|---|---|---:|---:|
| listed path | 001110000111000101 | 63 | 168 |
| reversed path | 100000110000011000 | 64 | 159 |

The script checks the rotation by face walks and the numbers by
the same integer enumeration for both phases. More than one
third of all pairs thus have fixed outputs for large \(k\), as
only \(O(k)\) pairs lie outside crossing disks. Put any
\(\lceil m/3\rceil\) such pairs on one side, where \(m\) is the
total number of physical pairs, and all remaining pairs and the
singletons on the other. Outgoing crossing bits from the first
side are fixed. At a receiver in that side the total input is
fixed by its outputs. Subtract its fixed internal inputs to see
that the crossing input sum is fixed too. This gives one grouped
key on the free instance. No claim of a small geometric separator
follows. By Theorem 2 such cuts necessarily split a linear number
of disks. By Theorem 1 they cannot yield a whole tree with few
viable keys at every edge.

## Proof of Theorem 3

We give a different physical realization to isolate what follows
from saturation alone. Start with the aligned uncompiled banks
of Note 14. The unit moved in numerical order is an old block
**together with its following spacer**. Keep the leading spacer,
and keep the right cap first and left cap last. Permute the units
into cells \(0,\ldots,k-1\) as follows.

* In cell 0 place the leading material, the two filters for channel
  zero, the register zero closure and the two swap units, then
  the five program units of channel zero.
* In each subsequent cell place its own entrance and exit filters,
  then its own five program units. Append the left cap where due.

Use this increasing cell order on both sides. Each cell has at
most 228 old columns. The selector traversal of **every old vertex**
is unchanged, including the old order through the spacers. Each
unit boundary carries zero, apart from the external ends dealt
with by the caps. The units have even lengths. The arithmetic
support, the unique input/output roles of the filters, and all
vertex parities are therefore unchanged in either direction.
In particular each side still has \(n=144k+84\) old columns, with
bottom and top in the respective first and last spacers on path
zero. The top pair remains forbidden. The filters can be free
or set to any specified data word.

**Drawing one side.** For old column \(u\) take horizontal
coordinate \(X=u+1\) and vertical coordinate
\[
                Y=(4n^3+1)\,\operatorname{pos}(u)+X^2,
\]
where \(\operatorname{pos}\) is one-based position in the
concatenation of the selector paths by channel, starting with
path zero. Connect consecutive old numerical columns and
consecutive vertices of each selector path by straight segments.
The numerical path is horizontally monotone. Each selector path
is vertically monotone in its own height interval. The same
area determinant as in Note 14 excludes three collinear old
points. Separate coincident edges locally.

Let \(H=(4n^3+1)(n+2)\). Extend every selector input from its
first vertex horizontally to the left, then vertically up to
\(H\). Use \(X=0\) for channel zero and \(X=X_{\min}-1/3\)
for any other cell, with \(X_{\min}\) its smallest old coordinate.
Extend each output vertically up to \(H\). Both ends of path
zero lie in cell zero. Every other path stays in its own cell
above the height range of path zero. Thus these tails do not
meet any other selector curve, and the ends on top are in
input-output order by channel.

On the left, extend the last numerical vertex horizontally to
\(X=n+1\), go down to height \(-1\), left to \(X=1/2\), then
vertically up to \(H\). On the right, start the numerical path
at \((-1,H)\), go down to height \(-1\), right to \(X=1\) and
vertically up to the first old numerical vertex. Neither path
meets itself. Crossings with the other layer are allowed. These
extensions give exactly the two seam orders of Note 14, including
the placement of the numerical wire between the two terminals
of path zero on the left. All bends can be separated from
unrelated edges by an arbitrarily small local perturbation. The
old endpoint conventions for the two disk compilers still apply,
including on the numerical extensions. The right side has no
numerical continuation beyond its top. Both layers therefore
compile as in Note 14, keeping the single selector cycle, matching,
planarity, bipartition, degree, weight bound, and exact cut
bijection. In particular the free case still saturates and
equal-word filters still give the identity tests.

**Width.** Use the vertical lines halfway between consecutive
cells. They can be perturbed to miss all crossings and vertices.
At most eight selector segments cross any such line on either
side, all on path zero. To check this, read its sequence of
cell indices.

1. Spacers attached to the filters are visited in increasing
   or decreasing channel order, starting and returning at zero.
2. Program spacers occur in increasing order followed by a
   return to zero.
3. Each of the two register traversals visits programs in
   increasing order and returns to zero. The extra cap or
   closure is at the corresponding extreme or at zero.

Each of the four excursions crosses a line at most twice.
The remaining visits are confined to zero. There are at most
two numerical crossings of a line, including the exterior return
segment. Consequently the number of crossings of the two layers
**inside a cell** is bounded by an absolute constant. For instance
there are at most \(2\cdot228+8+6\) selector pieces there, by
charging those with endpoints in the cell to the old vertices
and allowing for through segments and tails. There are at most
\(229+5\) numerical pieces. Straight pieces meet at most once
after separating coincident arcs. Thus the number of disks is
\(O(k)\) overall. Every disk is of bounded size in both compilers.

Place each complete disk in its cell. Process the two copies of
cell \(i\) together, in increasing order of \(i\). Each prefix
between cells cuts only constantly many wires: the two in-bank
cross sections meet constantly many arcs as above. Only the
consecutive and wraparound \(x\) links can add intercell seam
wires. The \(y\) links are within their cells, and so is the numerical
seam link at cell zero. A cut inside a cell adds only a constant
number of wires, since each cell contains boundedly many physical
pairs. This gives a bounded-width physical scan. A balanced binary
tree of intervals in this order has the same asymptotic bound
since any interval has two ends. This argument uses neither
the residue shortcut nor an elimination of the crossing disks.
The linear size here is optimal in order for \(2k\) distinct
selector edges on the seam. It is a different placement from
the one in Theorems 1 and 2.

**Matching the quadratic scale if desired.** One may also insert
\(k^2\) extra 12-column Note 10 zero-carry spacers on each side.
Place them immediately before the leading spacer, hence after the
right cap on the right. Traverse them in numerical block order
at the very start of path zero. They transmit its input unchanged.
The new first numerical column on the left still lies inside path
zero, and the last spacer on the right is unchanged. Allocate one
extra cell per spacer, including the right cap in the first such
cell. Use the same drawing on the longer intervals. These cells
precede the old cells. On a vertical cut in this new prefix,
path zero visits the prefix spacers in order, then has at most
one additional excursion to the right cap and back. Across old
cell boundaries the earlier excursion bound still holds.
The two input tails of channel zero now start at the first new
cell and its two output tails remain in the old cell zero.
This changes at most a constant number of intercell seam wires.
The width is still bounded. The size is now \(\Theta(k^2)\) on
both sides, just as for the original family. The specified
interface and its tests are unchanged.

## Reproduction and limits of the evidence

Run from the repository root. Use Python
3.10 or later with assertions enabled. Only the layout and lift commands
require NetworkX. The reported run used Python 3.12 and NetworkX 3.7.

~~~sh
python3 research/decision/xor_mesh.py
python3 research/decision/xor_layout.py
python3 research/decision/xor_lift.py --more
python3 research/decision/xor_review.py
~~~

* [xor_mesh.py](decision/xor_mesh.py) uses the path constants from
  the repository and an independent integer Gray-code enumeration
  for the local tables. It verifies the stage masks and the wheel
  rotations, including the exception to uniform balance. It examines
  every balanced coloring for \(q=2,3,4\), respectively 6, 420
  and 51,766 colorings. The minimum numbers of compatibility
  blocks are 2, 4 and 8.
* [xor_layout.py](decision/xor_layout.py) uses rational intersections
  and the old uncompiled path generator. It checks 1,632 selected
  contacts among 133,276 crossings in 40 original drawings, including
  reordered stages, and checks the compact construction through
  \(k=64\) and its padded version through \(k=24\). The scan
  statistics are for one bank before the final matching expansion.
  The observed maximum over the tested cell boundaries was 12 wires.
* [xor_lift.py](decision/xor_lift.py) checks free and fixed compact
  banks, and places the readouts in the original geometry using
  an independent contact calculation. It uses the published wheel
  check and final compiler routines, verifies the physical two-page
  layout, guarded arithmetic and exact integer subset sum, and inserts
  the actual test blocks. The two five-channel layouts have 737,202
  and 866,802 columns before the four substitutions, with 48 more
  afterwards. The padded three-channel lift has 397,980 columns.
  A single wrong matrix entry is also substituted and the structural
  promises rechecked. Its impossibility follows from the local
  inverse tables and the rectangle relation. The large instances
  were not exhaustively searched.
* [xor_review.py](decision/xor_review.py) independently checks 658 balanced
  splits through \(q=9\) by binary rank (and direct compatibility
  classes through \(q=6\)), and confirms 192 local boundary settings
  by a meet-in-the-middle exact integer subset-sum calculation.
* The arguments have not been formalized in Lean. The transfer from
  a projected relation to local decision tests depends on allowing
  the specified within-side substitutions. If possible completions
  are restricted to changing the original **data filters only**, the
  argument for those physical test submatrices no longer applies.
  The viable-key and splicing statements for the unmodified free
  instance remain valid.

A further question is whether one can recover a useful contraction
of the signal paths from the unannotated physical input. The
projection here is linear and easy to check despite the rectangle
bound. Finding and exploiting such structure without a supplied
construction is outside these results.

## An unannotated hard instance survives neighbor-pair affine closure

The high cut complexity above does not itself obstruct symbolic
elimination. We next tested one such elimination procedure on the
*full* planar shared-matching reduction, rather than on the annotated
free banks. The result is negative for this particular procedure.

Use the local affine-hull rule from [Note 12](12-subcubic-alternating.md#count-by-affine-closure-and-a-cover-of-the-nonlinear-columns).
In addition to each exact column relation, include the exact joint
relation of every two columns linked by a numerical carry or a selector
edge, including nonconsecutive selector neighbors. Keep both common
wires (the carry and selector bit) at a shared pair; the two bits are
independent variables despite parallel edges. Include the two end
columns and pin outside carries to zero.
Start with no restrictions other than these pins. At every pass restrict
each local relation to rows still compatible with the current global
affine space over the binary field, and intersect with the affine hull
of those rows on their wires. Continue to rank stability. No inspection
of the source compiler labels or gadget boundaries is made during
elimination. All true solutions are preserved, and an empty feasible
row set is a valid rejection. The strength being tested is whether this
procedure always rejects infeasible instances.

It does not. In the compiler of [Note 13](13-guarded-parity.md), use
the positive exact-one rows `(F,F,T)` and `(x,x,x)`. The first
forces `F=0,T=1`; the second demands `3x=1` for a bit and
has no solutions. The parsimonious compiler generates an alternating,
planar bipartite, degree-three, single-cycle, shared-matching instance on
118,854 columns. Running the closure on just its physical selector cycle
leaves rank 178,281 in 237,707 wire bits across 297,135 single-column
or joined scopes, so the consistent relaxation still has dimension 59,426. Replacing the second source row by
`(x,y,z)` gives exactly three witnesses and, under the same tool,
dimension 66,038 on 132,078 columns. The ranks are those of the affine
relaxations, not counts of subset-sum witnesses.

The checker builds the local rows from the integer column equations,
projects by sparse binary elimination, and terminates only after a pass
without any new independent equation. The source counts are also checked
before compilation, and the compiler verifies the final shared-matching
and two-page planarity promises. Run
`python research/parity/affine_probe.py` with NetworkX installed as in
Note 13.

This excludes a complete decision rule based only on this fixed point.
It does not exclude larger exact joins, global cancellation of quadratic
terms, failed-literal probing, or a parser that recognizes and composes
compiler gadgets. The obstruction is at the level of rejecting an
infeasible instance, not merely counting affine candidates.

### Completing the local degree-two equations

The residual-quadratic-span procedure of
[Note 12](12-subcubic-alternating.md#count-by-the-residual-quadratic-span)
takes one equation per column after parity substitution. On both
compiler outputs above, it gains no linear equation even when started
from the shared-pair hull. This does not measure what can be obtained
from the complete local space of quadratic equations.

For a shared pair let \(a,c\) be the incoming selector and carry, and
let \(b,d\) be their outputs. The internal wires are affine functions
of \(a,c,b\): the shared selector equals \(d=1+a+c\) and the
internal carry is \(d+b\). All expressions in this subsection are
over the binary field. The allowed triples \((a,c,b)\) are exactly
\((0,0,1),(0,1,0),(1,0,0),(1,1,0)\). Therefore the complete
local space of degree-at-most-two square-free equations, modulo
the affine hull, has the basis
\[
 ac+a+c+b+1=0,\qquad ab=0,\qquad bc=0.
\]
There are seven monomials through degree two, and evaluation at the
four rows has rank four already on the affine monomials. The three
displayed equations vanish there and have distinct leading quadratic
monomials. At the top singleton, exact-one together with imposed parity
gives a single quadratic constraint on the two free coordinates.
The bottom singleton is affine. This argument also applies if a global
affine substitution identifies external wire forms: substitute into this
basis before eliminating, retaining square-free Boolean products.

Starting from the shared-pair affine hull (the same fixed point as the
larger neighbor-pair hull on these two examples), we used sparse row
elimination with the quadratic monomials first. Each affine consequence
was propagated by substitution, followed by another elimination pass.
This gives:

| True witness count | Initial affine dimension | Dimensions after nonempty steps | Final quadratic rank |
|:--|--:|:--|--:|
| 0 | 59,426 | 26,144; 20,215; 20,007; 19,903; 19,799 | 59,398 |
| 3 | 66,038 | 29,120; 22,561; 22,317; 22,195; 22,073 | 66,220 |

Both fixed points remain consistent at the affine level. The stronger
degree-two basis eliminates about two-thirds of the free bits in both
examples, but still does not reject the infeasible one. The final rank
is not a count of witnesses or a running-time lower bound. Combining
quadratic rows without multiplying them is weaker than a full polynomial
ideal computation; the test does not rule out higher-degree reasoning
or quadratics from larger joined relations.

Reproduce both traces with `python research/parity/quadratic_probe.py`
and NetworkX as in Note 13. On 369 smaller shared-matching layouts
(269 two-page and 100 non-two-page), the exact relations and both
the initial and reduced affine spaces were cross-checked against
unrestricted integer subset-sum counts.
