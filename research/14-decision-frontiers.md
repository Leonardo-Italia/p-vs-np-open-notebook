# Decision at a cut of a planar alternating cycle

Working proof and executable certificates against [3b08aa947300e8695b636818555cdf506642460c](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/3b08aa947300e8695b636818555cdf506642460c).

The question here is **existence**. The target is \(T_N=2(2^N-1)/3\)
for even \(N\). Distinct weights \(2^i+2^j<T_N\) form a single simple
selector cycle through columns \(0,\ldots,N-1\). Its simple union with
the numerical path is planar, bipartite and subcubic, with common edges
forming a matching.

* For a supplied decomposition, Theorem 1 bounds the **join work**
  using the number of independent sets of paths and even cycles on
  the crossing wires. This can save an exponential factor.
* For a numerical sweep, Theorem 2 gives a different polynomial-time
  certificate of the maximum table size. A family with order \(4^h\)
  raw states needs only \(O(2^h)\) by this certificate.
* Theorem 3 determines exactly the largest possible number of viable
  words on a numerical cut of width \(2k+1\), including its carry.
  All \((2\cdot4^k+1)/3\) can occur together and can be distinguished by
  legal completions. This gives a sharp obstruction for Boolean joins
  that factor through independent predicates on the two sides.

These are results about the **chosen cuts**. The separator bound in
[Note 11](11-planar-bipartite-alternating.md), the hardness transfer
and polynomial-space selector scans in
[Note 12](12-subcubic-alternating.md) still apply. There is no new
worst-case exponent in \(N\), complexity assumption or claim about
P versus NP. The Boolean tables forget multiplicities.

## From the guards to a pair with interchangeable inputs

By [Note 12](12-subcubic-alternating.md#when-shared-edges-form-a-matching),
every interior column needs a common edge, and the top edge exceeds
the target. Thus \(N=2m+2\), with pairs \((2i-1,2i)\) for
\(1\le i\le m\). The two selector paths from bottom to top traverse each pair
from its lower endpoint to its higher endpoint, by bipartiteness.
The pairs themselves can occur out of numerical order. Denote the lists by
\(A,B\), allowing an empty list.

Use input bits \(a,c\) and output bits \(b,d\) in selector, carry order.
In [Note 13](13-guarded-parity.md#start-from-the-guarded-equations)
the parity equation gives \(d=1\oplus a\oplus c\), with \(b=s_i\)
and \(d=s_i\oplus h_i\). The guards give \(b=(1-a)d,\ h_i=ad\).
Thus the rows \(acbd\) are
\[
                0011,\quad0100,\quad1000,\quad1101.
\]
The common selector bit is \(d\), and the internal carry is \(ac\).
Two consequences will be used together.

1. The output depends only on the **ordinary sum** \(a+c\).
2. Every output satisfies \(b\le d\).

For the algorithms, try the at most six settings of the bottom bit
\(\beta\) and top bits \(u,v,\gamma\) with \(u+v+\gamma=1\).
The two first selectors and first carry equal \(\beta\). The final
selectors and final carry equal \(u,v,\gamma\) respectively. Check
an empty path by equating its terminal bit to \(\beta\).
Delete those singleton wires and keep their pins. The remaining
directed wires run from \(i\) to \(i+1\) numerically and between
successive pairs on either selector path. Contracting the shared
edges preserves planarity. Two wires cannot have the same source
and same destination, since that would give an extra common edge.

## Theorem 1. A join bound from both ends of a wire

Color the pairs by two or three parts of a partition. Form a graph
\(H\) on the wires crossing between parts. Insert the following edges.

* Join two crossing outputs of the same pair.
* Join two crossing inputs of the same pair **if their sources have
  the same color**. Call these two inputs a group.

Each type is a matching. Components are isolated vertices, paths and
even cycles. Let \(I(H)\) be the number of independent sets. With
\(F_0=0,F_1=1\), each path on \(l\) vertices contributes \(F_{l+2}\),
each cycle \(F_{l-1}+F_{l+1}\), and the factors multiply. This follows
by conditioning on one end of a path or one vertex of a cycle.

For a rooted binary tree whose leaves are the pairs, use the leaf
versus the rest at each leaf. At an internal node use the two
children \(X,Y\) and the rest \(Z\), possibly empty. Put
\[
                     C=\max_{\text{nodes}} I(H).
\]
**Decision takes \(O^*(C)\) time and space**, with polynomial factors
in \(N\) suppressed. In particular the bound includes combining the
tables, without squaring \(C\). Planarity of the decomposition is
unnecessary.

### Exact key universe for a relaxation

On each group retain only the sum of its two physical bits. Retain
other bits individually. Encode a selector by its bit and a carry by
its complement. Now \(b\le d\) forbids encoded \(11\) at a sender.
At a group the two settings of sum one have codes \(00,11\).
Use \(00\) for both. This normalization only clears bits, hence
preserves every sender prohibition. Groups are disjoint.

The canonical keys of words obeying just the crossing sender
inequalities are **exactly** the independent sets of \(H\). Indeed
each such set decodes to a word that already obeys the inequalities
and is in canonical form. The three codes \(01,00,10\) give sums
\(0,1,2\) respectively. Further constraints can shrink this universe.

### Gluing proof

Store one Boolean table per subtree, using its two-part cut. For a
key to be sound there must be a realization inside the subtree with
true outgoing bits and some incoming bits representing that key.
In particular an incoming group of sum one may be supplied in
either order without changing the outputs at its receiver. Require
completeness only for restrictions of globally feasible assignments.

At a leaf try its four rows subject to the pins and normalize. For a
join enumerate the independent sets of the three-part graph. For
each code restrict it to the cuts of \(X,Y,X\cup Y\) and normalize
again for each cut. A group in the three-part graph survives whole
or disappears whole. A two-part cut can additionally group wires
whose sources were formerly in different parts. Thus all three
projections are well-defined on keys. If both child entries are
present, set the parent entry to true.

To check soundness, choose the two actual child realizations. Retain
their true outputs. On each receiving pair in \(X\) or \(Y\), take
the actual incoming wires sent by the sibling, and supply the
incoming wires from \(Z\) according to the trial code. For each
receiver the total from the sibling is exactly its trial total.
Indeed any ambiguity in the sibling's outgoing key involved two
wires to this very receiver. The combined incoming total therefore
agrees with the child's demand, including when its two incoming
wires came from different parts. With just one cut input its bit
agrees individually. Interchanging two inputs of the same total
preserves the row's outputs. This realizes all internal wires. At
each receiver in \(Z\) the true totals from \(X\) and \(Y\) likewise
agree, so the resulting parent key is the projected one. No
canonical representative had to be a physical output word.

Conversely a global solution normalizes to an enumerated joint code.
Its two child projections are present by induction, so its parent
projection is present. The root has the empty key precisely on
success. Depth-first branching on whether to include the next
allowed vertex lists independent sets with polynomial delay. A
binary trie suffices for deterministic membership. Every projected
two-part graph is obtained by dropping vertices and possibly adding
group edges, so its independent-set count is bounded by the joint
count as well.

For any fixed leaf order an optimal **interval tree for this bound**
can be found in polynomial time. For each interval minimize over
its splits the maximum of the two child costs and the joint cost
for that split against the rest. There are \(O(m^3)\) candidate
splits, each with a polynomial-time weight computation. The
implementation is in [frontier.py](decision/frontier.py).

### A cut with an exponential saving

Concatenate \(r\ge1\) copies of the 12-column path \(B\) of
[Note 13](13-guarded-parity.md#a-family-on-12r6-columns) and close
the cycle. The same local alternating pages certify planarity.
Equivalently one chain is empty and the other consists of
\((5,4,3,2,1,6)\) translated by \(6j\), \(0\le j<r\), omitting the
final \(6r\). Color pairs by parity. All \(12r-4\) internal wires
cross. The key capacity is
\[
                         64\cdot18^{2r-2}
              \quad\text{versus}\quad 2^{12r-4}.
\]
Indeed label numerical wires by \(1,\ldots,6r-2\). Each selector
\(p\to q\) is a vertex between numerical vertices \(p,q-1\) in
\(H\), omitting an absent endpoint. For \(L=6j\), the descending
arcs link the triples \(L+1,L+3,L+5\) and \(L,L+2,L+4\) in steps
of two. The arcs \(L+1\to L+6\) and \(L+6\to L+11\) close the
first triple of this block and the second of the next when present.
This gives \(2r-2\) six-cycles and two four-vertex paths at the
ends. Even for the entire tree with this root split and arbitrary
further splits, the capacity never exceeds \(3^{6r-1}\). Each of
the \(6r-1\) senders contributes at most three choices on its zero,
one or two crossing outputs, and the group edges can only reduce
this bound. A different tree following the blocks can be much
cheaper.

## Theorem 2. Two three-state tests for a numerical sweep

After fixing the singleton setting, cut after numerical pair \(j\).
There are \(w_j\) internal selector wires across the cut and a carry.
For either side retain the pair rows and numerical chain, forget
the equalities on selector wires internal to that side and relax
its pins. Keep the crossing selector occurrences and the cut carry.
Write \(L_j,R_j\) for the two resulting numbers of distinct words.

**All bounds are computable in polynomial time. Decision takes**
\[
           O^*\left(\max_{0\le j\le m}\min(L_j,R_j)\right)
\]
**time and space.** At the two ends use the corresponding singleton
carry as cut carry, allowing both values in the relaxed test.

Read from the cut outwards, backwards on the left and forwards on
the right. Each crossing selector occurs exactly once on that side.
The symbol at a pair is the tuple of its exposed selector bits,
possibly empty. Start separately at each value of the cut carry.
A state is a nonempty subset of the two possible current carries.
For each symbol take the union of successor carries over all
compatible rows, discarding the empty set. There are three states.
A deterministic scan counts distinct words by propagating prefix
counts along these transitions. Different symbols reaching the
same subset still count separately. All integers have \(O(N)\)
bits.

For actual decision sweep in increasing numerical order, keeping
the carry and the true crossing bits. Try each compatible row,
consuming incident old wires and introducing new ones regardless
of their selector direction. Test the new word with the right
automaton before insertion, optionally retaining the future pins.
This only rejects words with no completion. The left relaxation
already accepts every stored word. Merging identical words is safe
since the unprocessed part sees exactly these bits. Constant
branching and polynomial work per candidate prove the bound.

A useful local estimate follows immediately. On \(t\ge1\) consecutive
pairs exposing both selector bits, the carry sequence determines
the entire word by
\[
                       a=[c=d],\qquad b=(1-c)d .
\]
There are \(2^{t+1}-1\) such selector words without endpoint pins.
A change \(c\ne d\) determines the direction of that change from
\(b\), and all the other carries follow from the \(a\)'s. Only
the two constant sequences collide.

### An explicit planar family

For \(h\ge1\) put \(m=3h+8\). Take an empty second chain. The first
starts with \(3,2,1\), appends
\[
                   (m-2i,m-2i-1,4+i),\qquad 0\le i<h
\]
in that order, then ends with \(h+8,h+7,\ldots,h+4\).
There is no forward numerical succession, including at either
singleton. The lists partition the pairs, so all restrictions
except planarity are immediate.

Index nonshared numerical chords by \(i\) for \((2i,2i+1)\),
\(0\le i\le m\). Their interlacing graph has the paths on
\(0,\ldots,3\) and \(h+3,\ldots,m\) in increasing order, together
with
\[
 (0,3),\ (h+3,h+8),\ (3,m),\ (3,m-2),\quad
 (3+j,m-2j),\ (3+j,m-2j-2)\quad(1\le j<h).
\]
For a direct endpoint check, the one-based positions of pair labels
\(1,2,3\) are \(3,2,1\). Those of the three labels in triple \(i\)
are \(4+3i,5+3i,6+3i\), and position of \(h+8-i\) in the final
run is \(4+3h+i\). With positions \(p_i\), set \(p_0=0,p_{m+1}=m+1\).
The endpoints to compare are \(2p_i,2p_{i+1}-1\). The displayed
edges are the strict alternations of these endpoints. Color
\(0,1,2\) by \(0,1,0\), use color one from 3 through \(h+3\),
then alternate. Drawing the two colors on opposite pages of the
cycle proves planarity.

At \(j=h+3\), \(w_j=2h+1\). Over the whole sweep the raw maximum
is \(\Theta(4^h)\) **in number of assignments**, whereas the
certified maximum is \(O(2^h)\). To see this, call the two high
labels of each triple a block and its last label a single. For
\(3\le j\le h+3\), the processed singles form a consecutive
numerical interval, each flanked by unprocessed labels. Apart
from their two incidences each, only constantly many wires cross.
For \(j>h+3\), all singles are processed. In selector order the
high blocks are first wholly unprocessed, then at most one partial
block, then wholly processed. Treat the final descending run as a
last block in this description. The singles flanked by two wholly
unprocessed blocks form a consecutive interval. All other crossings
are at the first block, at a transition or within or next to a
partial block, hence bounded by a constant. The first three cuts
are also bounded. The carry-sequence estimate on that interval,
times a constant for the remaining wires and cut carry, bounds
\(L_j\) uniformly. This compares two tables in the same order,
without an optimality claim against other orders or algorithms.

## Theorem 3. A sharp bound on a numerical cut

Here **include the singleton wires**, before the constant number of
endpoint guesses. Put the bottom singleton and the first \(j\) whole
pairs on the left, \(1\le j<m\), with the top singleton on the
right. The cycle crosses \(2k\) times, \(k\ge1\), and there is one
numerical carry. A word records the bits on these \(W=2k+1\)
labeled wires. Call it viable if some full solution uses it.

1. At most \(M_k=(2\cdot4^k+1)/3\) words are viable.
2. For every \(k\) there is a promised instance with exactly \(M_k\)
   viable words at such a cut. Both sides have \(\Theta(k^2)\)
   columns. A simple closed curve separates them, crossing just
   these wires once each. Both sides are connected.
3. With the same port order there are also legal left and right
   sides testing each individual word. For these sides, any decision
   rule at this interface of the form
   \[
       \operatorname{YES}(L,R)=
       \bigvee_{\lambda=1}^t
       \big(P_\lambda(L)\land Q_\lambda(R)\big)
   \]
   needs \(t\ge M_k\). The predicates may perform arbitrary local
   computation. Side sizes may vary within the stated bounds.

For the upper bound sum the identity
\(b+d-a-c=3b-1\) modulo three on the left. The bottom contributes
\(3\beta\), including a direct singleton edge if present. Internal
wires cancel. Thus the sum of outward bits minus inward bits is
\(-j\bmod3\). Complement the negatively signed bits. For \(W\)
bits the three residue counts of ordinary weight differ by at
most one. Adding one bit replaces each count by the sum of two
neighboring counts, preserving this property starting from
\((1,0,0)\). Hence the bound is \(\lceil 2^W/3\rceil=M_k\).
[Note 12](12-subcubic-alternating.md#a-modular-flow-relaxation-with-exponentially-many-false-positives)
already gives the local modular relaxation. The issue is attaining
its full **cut** capacity with the actual guards and planarity.

### A smallest interior example

For \(k=1\), take \(N=18\), \(A=(2,4)\),
\(B=(3,5,1,8,7,6)\), \(j=5\). In cycle order starting up \(A\),
with the carry last, the viable words are \(100,010,001\).
[The integer enumerator](decision/audit.py) checks this and excludes
smaller examples up to interchange of the two chains. For \(N<6\)
there are too few pairs for a strict interior cut. This minimality
is for simultaneous saturation, without asking for singleton tests
at that size.

### Construction before planarization

Use two consecutive numerical intervals of \(n=144k+84\) columns
each, starting in phase zero. Each has \(k\) disjoint directed
selector paths covering the interval, starting on even positions
and ending on odd positions. Join them in cyclic order
\(L_0,R_0,L_1,R_1,\ldots,L_{k-1},R_{k-1}\).
The incoming and outgoing bits of \(L_i\) are \(x_i,y_i\).
Those of \(R_i\) are \(y_i,x_{i+1\bmod k}\).
Write \(z\) for the carry from the left interval to the right.
Each side will allow exactly
\[
                       \sum_i x_i-\sum_i y_i\equiv z\pmod3.       \tag{1}
\]
There are \((4^k+2)/3\) settings for \(z=0\) and
\((4^k-1)/3\) for \(z=1\). Indeed appending one pair of bits
gives the three residue counts by adding their previous total
to each previous count. This proves the formulas by induction.

**Finite arithmetic certificates.** The paths in the next table
use local indices and are separated by a slash. For a block of
width \(l\) let \(c,d\) be the boundary carries, and \(u,v\)
the vectors of selector inputs and outputs in path order. For
every subset of the internal path edges form the sum of their
actual weights. A boundary setting is possible precisely if one
sum equals
\[
        T_l+2^l d-c-\sum_p
             (2^{\mathrm{first}(p)}u_p+2^{\mathrm{last}(p)}v_p).
\]
This criterion includes intermediate binary carries by ordinary
addition. The first six rows below specify support at \(c=d=0\)
only. Write \(\delta=|v|-|u|\) modulo three, using Hamming weight.
The last four rows specify their carry restrictions explicitly.

| Block | Path lists | Exact support under the stated conditions |
|---|---|---|
| \(+\) | 6 5 2 7 4 1 / 0 3 | \(\delta=1\) |
| \(0\) | 8 3 / 0 5 6 9 10 7 4 11 2 1 | \(\delta=0\) |
| \(-\) | 6 1 8 7 / 4 3 0 5 2 9 | \(\delta=-1\) |
| free | 0 5 2 1 4 3 | \(u=v\) |
| filter zero | 4 1 2 3 0 5 | \(u=v=0\) |
| filter one | 2 3 4 5 0 1 | \(u=v=1\) |
| left cap | 0 5 2 3 4 1 | given \(c=0\), \(u=d,\ v=0\) |
| right cap | 2 3 0 1 4 5 | given \(d=0\), \(u=0,\ v=c\) |
| spacer | 2 1 4 3 6 7 10 9 8 11 0 5 | \(c=d=0,\ u=v\) |
| swap | 2 1 4 3 10 9 / 6 7 8 11 0 5 | \(c=d=0,\ v=(u_2,u_1)\) |

The last two are the pin and crossing of
[Note 10](10-bipartite-alternating.md#two-small-blocks). A short exhaustive proof
for the table is [sharp.py](decision/sharp.py), functions
\(\mathrm{arithmetic}\) and \(\mathrm{audit}\). Starting from the
list containing zero, append a shifted copy for each internal
edge. Test membership by the formula above for every boundary
setting. There are at most \(2^{11}\) entries in any such list.

**A two-bit register.** On three channels numbered \(0,1,2\)
apply the following five blocks to the indicated two channels,
carrying the untouched channel through unchanged.
\[
                +_{01},\quad +_{02},\quad 0_{01},\quad
                -_{02},\quad -_{01}.
\]
Their product allows exactly the 22 pairs of triples with
equal weight modulo three. For a finite check start with the eight
diagonal pairs \((s,s)\). In each step replace the indicated two
coordinates of the second triple by every output in the table for
those inputs. The resulting output sets indexed by input residue
are
\[
       \{000,111\},\quad \{001,010,100\},\quad \{011,101,110\}.
\]
The same check appears in \(\mathrm{triples}\) in the script.

Repeat this program once per data path, using its data bit on
channel 0, and carrying the same two register channels 1 and 2
between stages. The left register starts at \(00\) and ends at
\(z0\). The right starts at \(z0\) and ends at \(00\). Each
stage updates the register residue by data input minus data output.
Every residue is representable by two bits, and the last transition
can use the specified ending representative. This gives exactly
(1) on both sides, including \(k=1\).

**Closing the register without adding a cycle.** Put the left
cap after the first register path on the left, the right cap before
it on the right. Put a filter zero after the second register path
on each side. Each register path now has one end forced to zero.
To equate its ends, insert on data path 0 the first path of a swap,
the entire register path just described, then the second path of
that swap. The swap enforces equality of the register ends and
transmits the data bit. Use two such insertions, one per register,
before the data stages. Put one free filter at the entrance and one
at the exit of each data channel, enclosing the swap insertions.
Replacing these by prescribed zero or one filters restricts the
external data exactly as desired.

**Numerical placement.** Put the right cap first on the right
and the left cap last on the left. On each side the other blocks
are the \(2k\) entrance and exit filters, the register zero filter,
two swaps and the \(5k\) program blocks, in that numerical order.
Allocate each entrance followed by its exit, in increasing channel
order on the left and decreasing order on the right. Separate
and bracket this list of \(7k+3\) blocks by \(7k+4\) spacers, all
traversed in numerical block order on path 0 before its entrance
filter. This forces precisely the zero carries used above without
any external prescriptions. A stage has width \(8+8+12+10+10=48\),
so a side has width \(60k+24+12+12(7k+4)=144k+84\).
All paths have the required endpoint parities. The global bottom
and top are internal to path 0 on their respective sides. The
highest two positions are nonadjacent along the last spacer.

### Preserving the cut through both compilers

We give the drawing details because unrestricted planarization
could increase the width of the chosen cut.

On each side assign \(x=1,\dots,n\) by concatenating its paths.
Place local column \(i\) at
\[
        (x,(4n^3+1)i+x^2)
\]
on the left and use \(n-1-i\) in place of \(i\) on the right.
Draw straight segments. The numerical path is vertically monotone,
each selector path horizontally monotone in its own strip. Continue
both ends of each selector path vertically to a common top line
above all points. Extend the numerical path at its cut end to that
line at \(x=3/2\) on the left and \(x=1/2\) on the right. The
continuation is above the highest point except at its start.
No three old points are collinear. In the area determinant the
coefficient of \(4n^3+1\) is integral and the remaining term is a
nonzero product of three coordinate differences of magnitude below
\(n^3\). Separate coincident wires locally. There are no crossings
within a layer. The terminal orders are
\[
  L_0^{in},\ \mathrm{num},\ L_0^{out},\ L_1^{in},\ L_1^{out},\ldots
  \quad\text{and}\quad
  \mathrm{num},\ R_0^{in},\ R_0^{out},\ R_1^{in},\ R_1^{out},\ldots
\]
on the two disks. Under the specified connections the orders
agree up to a rotation, with reflection of a disk available.
Thus they glue across a single separating curve.

Each side has \(O(k^2)\) crossings and also \(\Omega(k^2)\) in
this drawing. For data channel \(j=2,\ldots,k-1\), the numerical
edge from the preceding spacer to its entrance filter goes from
strip 0 to strip \(j\). It crosses both vertical tails of each
strip \(i=1,\ldots,j-1\). Both edge endpoints are above those
tails' starting points by the order of the filters and the reversed
vertical order on the right. This gives at least
\((k-1)(k-2)\) crossings on each side.

At each crossing insert the transparent 18-column disk of
[Note 11](11-planar-bipartite-alternating.md#a-bipartite-crossover)
in the orders along the two curves. Use the numerical gap phase
and orient the disk selector from parity opposite to the preceding
selector vertex to that vertex's parity. This applies on terminal
tails as well, treating their external predecessor as odd at an
input. The disk preserves both bits. Each side still has width
divisible by six. The old highest pair stays nonadjacent if its
gap is empty. If disks intervene, the last disk's numerical top
is internal to its selector path (the disk selector endpoints are
14 and 1), so there is still no forbidden top edge. No terminal
pin is needed.

Finally use the 16- and 22-column disks of
[Note 12](12-subcubic-alternating.md#planar-hardness-with-a-shared-matching)
according to the four-port rotation at each vertex other than the
global bottom and top. Orient selector arcs from bottom to top.
At old target bit \(t\) the new numerical and selector inputs
are the old ones XOR \(1-t\), the outputs XOR \(t\).
The local tables work in both directions. Consecutive encodings
agree because every wire changes parity. The internal common edges
are exactly the designated pairs, with no new common edge between
disks, by the endpoint check in Note 12. Its disk argument gives
planarity, bipartiteness, maximum simple degree three, a single
selector cycle and strict distinct weights. The two retained
singletons are on opposite sides. Each side's width is now
\(1+4(-1)\equiv3\pmod6\), since both disk widths are 4 modulo 6.
The cut therefore falls between whole pairs, and the final
\(N=\Theta(k^2)\).

In the original cyclic traversal, \(y_0\) alone crosses on the
forward bottom-to-top arc. All other crossing selector edges are
on the reversed arc. Their traversal sources are odd, even after
the 18-column insertions. Hence the new cut bits, in traversal
order starting at the exit of \(L_0\), are
\[
               1-y_0,\ x_1,\ y_1,\ x_2,\ \ldots,\
               y_{k-1},\ x_0
\]
with indices cyclic (for \(k=1\), \(1-y_0,x_0\)). The numerical
cut bit is \(1-z\). In particular this is a **fixed bijection**
independent of the filter choices on either side. No disk crosses
the separating curve, and each side still contains its numerical
path. All promises and the labeled cut survive independently
on the two sides.

### What this rules out

With free filters the two sides realize all \(M_k\) words. A filter
for each data input and output fixes \(x,y\), hence fixes \(z\) by
(1) for an allowed word. For each such word use this construction
on either side. Gluing a left test to a right test gives YES exactly
for equal words. Mixed tests obey the same structural promises.
The decision matrix thus contains an identity submatrix of order
\(M_k\). A product of two Boolean predicates covering two diagonal
entries would also cover an off-diagonal zero. This proves the
claimed lower bound. On these interfaces testing the words one
at a time gives the matching upper bound. If both side lengths
must be fixed, pigeonholing their \(O(k^4)\) possible length pairs
still leaves \(M_k/O(k^4)\) diagonal entries.

Guessing the singleton settings in advance cannot change this
exponential rate. For every diagonal choose one full solution and
partition the diagonals by its at most six settings. In the largest
part at least \(\lceil M_k/6\rceil\) diagonal entries remain positive
with that setting fixed. The off-diagonals remain negative. The
bottom and top are internal to their own sides, so no cut wire
is removed by those guesses. The same pigeonhole argument on the
free instance retains at least that many viable words for one
setting.

The obstruction concerns the number of alternative **join labels**.
It gives neither a lower bound of \(M_k\) bits for a symbolic
description nor a running-time lower bound for unrestricted
decision. Another cut or a different joint computation can evade
it. The next test is to optimize the decomposition on these same
instances and measure whether every balanced cut still has many
distinguishable states. Saturating one chosen cut does not settle
that question.

## Lean coverage

[CutResidues](../lean/OpenNotebook/CutResidues.lean) verifies the
following parts in Lean 4, without `sorry` or new axioms.

* On the four rows \(acbd=0011,0100,1000,1101\) of a pair
  (`GuardedRows.Row`), `row_output` proves that the output depends only
  on the ordinary sum \(a+c\), `row_le` that \(b\le d\), and `row_flow`
  the integer identity \(b+d-a-c=3b-1\). `row_of_carries` proves that
  the two carries determine the row by \(a=[c=d]\), \(b=(1-c)d\).
* For Theorem 1, `path_count` and `cycle_count` count independent sets,
  with \(F_0=0,F_1=1\): \(F_{l+2}\) for a path on \(l\ge0\) vertices and
  \(F_{l-1}+F_{l+1}\) for a cycle on \(l\ge2\) vertices. The component
  structure of \(H\), the product over components, the tables and the
  bound \(O^*(C)\) are not formalized.
* For the local estimate of Theorem 2, `selWord_eq_iff` proves that two
  carry sequences of the same length \(t+1\ge1\) give the same selector
  word exactly when they are equal or both constant, and
  `selWords_count` that there are exactly \(2^{t+1}-1\) selector words.
  The automata, the sweep and the planar family are not formalized.
* For part 1 of Theorem 3, nodes and directed wires with bits model the
  instance. `cut_flow` proves that over any set of nodes the outgoing
  minus incoming bits add up to the bits leaving the set minus those
  entering it. `residue_counts` proves that for \(W\) signed bits the
  three residue classes of the signed sum modulo three have sizes adding
  up to \(2^W\) and differing pairwise by at most one, so `cnt_le` bounds
  each by \(\lceil 2^W/3\rceil\). `viable_bound` assumes a left side made
  of a bottom node whose outgoing minus incoming bits are \(\equiv0\)
  and \(j\) pair nodes with \(\equiv-1\) modulo three, in every solution.
  Then every list of distinct viable words at the cut has at most
  \(\lceil 2^W/3\rceil\) entries, where \(W\) is the number of crossing
  wires. `viable_bound_odd` gives \(M_k=(2\cdot4^k+1)/3\) for
  \(W=2k+1\). `pair_balanced` derives the residue of a pair whose
  incoming bits are \(a,c\) and outgoing bits \(b,d\) on one of the
  rows, and `bottom_balanced` that of a bottom singleton sending
  \(\beta\) on three outgoing wires and receiving nothing.
* For part 3 of Theorem 3, `join_lower_bound` proves the final step:
  if left sides \(L_i\) and right sides \(R_j\), \(i,j<M\), give YES
  exactly when \(i=j\), then every rule
  \(\bigvee_{\lambda<t}(P_\lambda(L)\land Q_\lambda(R))\) equal to YES has
  \(t\ge M\), for arbitrary predicates. `pigeonhole_labels` proves that
  if each of \(M\) diagonal entries has one of \(s\ge1\) labels, some
  label is carried by at least \(\lceil M/s\rceil\) of them, as used
  for the at most six singleton settings.

* For part 2 of Theorem 3, [SharpCut](../lean/OpenNotebook/SharpCut.lean)
  checks the finite arithmetic certificates. A block is a list of
  paths in local indices, and `supports` is the criterion of the note:
  some set of internal edges has sum
  \(T_l+2^ld-c-\sum_p(2^{\mathrm{first}(p)}u_p+2^{\mathrm{last}(p)}v_p)\).
  `blocks_wellFormed` proves that the paths of every block partition
  its columns, have even length and alternate in parity from an even
  column. `plus_rows`, `zero_rows`, `minus_rows`, `free_rows`,
  `filterZero_rows`, `filterOne_rows`, `leftCap_rows`, `rightCap_rows`,
  `spacer_rows` and `swap_rows` prove the ten rows of the table, each
  under its stated carry conditions. `register_iff` proves that the
  program \(+_{01},+_{02},0_{01},-_{02},-_{01}\) allows exactly the pairs
  of triples of equal weight modulo three, `register_count` that there
  are 22, and `register_outputs` lists the three output sets. For a
  nonempty sequence of stages, each the register program with its data
  bit on channel 0, `chain_iff` proves that the stages join the
  register states \(s\) and \(e\) exactly when
  \(|s|+\sum\text{inputs}\equiv|e|+\sum\text{outputs}\pmod 3\).
  Hence `left_side`, with the register from \(00\) to \(z0\), and
  `right_side`, from \(z0\) to \(00\) with outputs
  \(x_{i+1\bmod k}\), both allow exactly (1), for every \(k\ge1\).
  `residue_counts_pairs` proves the counts \((4^k+2)/3\) for \(z=0\) and
  \((4^k-1)/3\) for \(z=1\), which sum to \(M_k\).

* For the [smallest interior example](#a-smallest-interior-example),
  [SmallSharpCut](../lean/OpenNotebook/SmallSharpCut.lean) builds the
  instance with \(N=18\), \(A=(2,4)\) and \(B=(3,5,1,8,7,6)\) in the
  carry model of [Note 02](02-counting-and-parameters.md#lean-coverage).
  `cut_edges` identifies the two selector wires crossing the cut after
  \(j=5\) pairs. `viable_iff` proves that, in cycle order starting up
  \(A\) with the carry last, the viable words are exactly
  \(100,010,001\), and `solution_total` that there are five solutions.
  `weights_distinct`, `weights_below`, `common_pairs`, `bipartite`,
  `subcubic` and `pages` check the promises at this size: distinct
  weights below the target, common edges exactly the pairs, the parity
  coloring, at most three neighbors, and the numerical chords on two
  pages without same-page interlacing. The proof enumerates the admissible
  carry vectors and recovers each selection from its degrees and closing
  bit (`CarryProfiles.eq_propagate`).

Not formalized: in part 2 of Theorem 3, the closing of the registers
by caps, filters and swap insertions, the numerical placement and the
forced zero carries, the width \(144k+84\), planarity, connectedness
and the separating curve; the test sides of part 3, with the lifting
through the compilers; the minimality of the example at \(N=18\); and
the later sections.

## Reproduction and scope of the evidence

Run from the checkout root after applying the patch, with Python
3.10 or newer and assertions enabled. The last three commands
need NetworkX (tested with 3.7 under Python 3.12).

~~~sh
python3 research/decision/audit.py
python3 research/decision/sharp.py
python3 research/decision/lift.py 1
python3 research/decision/lift.py 2
python3 research/decision/review.py
~~~

* [audit.py](decision/audit.py) enumerates permutations and splits
  up to reversal, testing the matching, parity and strict weights.
  Planarity is equivalent to two-colorability of interlacing chords.
  The selector cycle separates the sphere into two pages, and
  conversely noninterlacing chords on a page can be drawn disjointly.
  On all 390 legal layouts from 6 through 18 columns the Boolean
  solvers agree with unrestricted integer meet-in-the-middle search.
  The numbers of layouts in increasing even widths are
  \(0,2,0,7,29,71,281\). The script also checks a seeded three-way
  partition per layout by raw word enumeration and the two automata
  at every cut by full carry-sequence enumeration. It compares
  several decomposition trees and includes three negative and
  two positive controls at 30 columns plus one of each at 36
  columns verified by integer search.
* The structural checks go through \(r=30\) and \(h=80\), with
  actual numerical sweeps through \(h=12\). For \(h=12\) the peak
  raw universe is 134,217,728, the certified peak is 65,528 and
  the largest stored table in this run is 673. The last number
  depends on the search order and early success.
* [sharp.py](decision/sharp.py) enumerates the local subsets and
  every interface word for \(1\le k\le7\). The supported counts are
  \(3,11,43,171,683,2731,10923\).
* [lift.py](decision/lift.py) builds the two disks independently
  using exact rational intersections and checks each port order
  with a wheel. It reuses the [Note 13 checks](parity/integration.py)
  for the final matching, two-page embedding, guarded equations and
  full integer sum. All 3 and 11 free words respectively lift at
  \(N=138210\) and \(257070\). For the first two words at each size
  it also tests left filters, right filters and both together.
  These large checks verify constructed solutions. Exclusion of
  unwanted words uses the local tables and the inverse construction,
  without enumerating all subsets of the large instances.

An independent review checked the join invariant, the one-sided
projection bounds, and the cut construction in both directions. The
additional [review.py](decision/review.py) compares both algorithms against
raw integer subset search on 123 fresh instances and checks 832 free or
pinned bank settings at widths 228 and 372. The bank check uses raw
column addition, without the local signature tables or the generated
witnesses. It tests exclusion as well as existence before planarization;
the inverse disk argument supplies exclusion after the two compilers.
Apart from the parts listed under [Lean coverage](#lean-coverage), the
results are not formalized in Lean.

## The sharp family also forces wide decompositions

The two-bank construction of Theorem 3 has large **structural** width,
not just a wide numerical frontier. Put \(t=\lfloor k/3\rfloor\) and
\(q=\lfloor 2\(k-1\)/3\rfloor\); assume \(q\ge2\). The graph after contracting
the designated common pairs has treewidth \(\Omega\(k\)=\Omega(\sqrt N)\).
Moreover, for every binary pair-decomposition tree, the particular
independent-set capacity \(C\) in Theorem 1 is at least
\(2^{\lceil q/6\rceil}\). This bounds its relaxed key universe, not the
number of feasible or distinguishable keys on every decomposition.

**A mesh in one bank.** Work in the left drawing, and number the strips
from \(0\) to \(k-1\). Take the two terminal tails in each of strips
\(1,\ldots,t\). For each \(j=t+1,\ldots,k-1\), take the numerical segment
from the spacer immediately preceding the entrance filter of channel
\(j\) into that filter. The spacer lies in strip zero and the filter in
strip \(j\). Both endpoints of the segment are higher than both ends of
the original selector path in each intermediate strip \(1,\ldots,t\).
This follows from the numerical entrance-then-exit order of the filters
and the scale factor \(4n^3+1\) in the drawing. Thus each chosen segment
crosses each chosen tail at a distinct interior point.

After planarization, take the connected set of full crossover disks
on each chosen segment, and likewise on each chosen tail. Consecutive
disks along a numerical segment join by a numerical edge; consecutive
disks on a tail join by a selector edge. A disk belongs to just one
numerical segment and one selector segment, so the sets of the first
kind are mutually disjoint, as are the sets of the second kind. For
each chosen segment and tail, their sets intersect in the disk at their
crossing. Under the second compiler include all the replacement vertices
of these disks. This preserves connectedness, same-kind disjointness and
the intersections. Contraction of the designated common pairs also
preserves them: each contracted pair is entirely within one replacement
disk of the second compiler. No endpoint singleton is used.

Keep \(q=\min(2t,k-1-t)\) sets of each kind, writing them as \(H_i,V_j\).
Assign unit weight to one vertex in each \(H_i\cap V_j\), giving total
weight \(q^2\); the chosen vertices are distinct. These facts apply
also to the banks with pinned filters. Only the arrangement of the
filters in their strips and the spacers is used.

**Treewidth and weighted separation.** The connected crosses \(H_i\cup V_j\) meet pairwise. A set of fewer than \(q\) vertices misses an entire
row and an entire column, hence misses their cross. In a tree
decomposition the bags meeting each connected cross form a subtree;
these subtrees meet pairwise and therefore have a common bag by the
Helly property for trees. That bag has at least \(q\) vertices. This is
the usual easy direction of [Seymour and Thomas's bramble theorem](https://doi.org/10.1006/jctb.1993.1027);
the new point here is the mesh preserved by this particular compiler.

If fewer than \(q/3\) vertices, or fewer than \(q/3\) edges, are removed,
more than \(2q/3\) rows remain untouched and at least one column remains
untouched. Here an edge touches a set if both its endpoints belong to
that set. The untouched column connects all untouched rows, and their
\(q\) representatives apiece survive. A component therefore has more
than two thirds of the original weight. Thus every separator balanced
for these specified weights needs at least \(\lceil q/3\rceil\) vertices
or edges, respectively. No claim is made for uniform weights over all
columns.

**Consequence for the capacity certificate.** Place those weights on
the leaves of an arbitrary binary pair-decomposition tree. Some tree
edge splits the weight into two parts each at least \(q^2/3\): take a
weighted centroid, whose at most three incident branches weigh at most
half. The centroid is internal since no leaf has more than one unit;
one branch weighs at least a third. The corresponding cut crosses at
least \(\lceil q/3\rceil\) wires, since deleting the crossing wires is
a balanced edge separator. The two-part graph of Theorem 1 on those
wires is bipartite, so every subset of its larger color class contributes
an independent set. Its capacity is at least \(2^{\lceil q/6\rceil}\),
and is no greater than the three-part join capacity at the split's
parent. In particular changing the tree alone cannot make this
**unpruned capacity bound** subexponential in \(k\) on this family. This
leaves open whether the realizable-state relations can be represented
or decided more efficiently across all such cuts.

[mesh.py](decision/mesh.py) checks the selected contacts in exact
arithmetic against the layout generator: 54,756 contacts in 228 left-bank layouts
(\(3\le k\le40\)), with and without fixed filters and with both carry
values. Use the same NetworkX installation as for lift.py and run
`python3 research/decision/mesh.py` from the checkout root. The test
checks the geometric premises on finite cases, not the width of
arbitrary graphs.

## A compact join on the same annotated banks

Large structural width and many independent join labels do not force
enumeration when the two banks can be processed together. Consider the
two banks of Theorem 3, **given their filter masks in the original wire
labels**, with arbitrary free or fixed data pins and a free or fixed cut
carry. This is not a recognition algorithm for an unannotated graph.

The left bank sees \((x_i,y_i)\), while the right bank sees inputs \(y_i\)
and outputs \(x_{i+1}\) (indices modulo \(k\)). Translate the right masks
into the same \(x,y\) coordinates as the left and intersect them. A
conflict, including at the carry, rejects the instance. The two bank
equations are the same after this permutation, namely (1). The
compiler's fixed bijection transports the answer to the compiled cut.

Set all free bits to zero, except that each free \(y_i\) is represented
by its complement \(b_i=1-y_i\), and set those new bits to zero as
well. In these coordinates the residue is \(s+\sum b_i\bmod 3\),
where \(s\) is the sum of fixed \(x\) bits minus the sum of fixed \(y\)
bits minus the number of free \(y\) bits, and the sum runs over all
\(m\) free bits in the new coordinates. With \(m=0\) the only residue is
\(s\bmod3\); with \(m=1\) there are two consecutive residues; with
\(m\ge2\) all three residues are attainable. This gives linear-time
decision in \(k\) with constant auxiliary space for the decision
(stream the masks, retaining the shift modulo three and a free count
capped at two). In particular a compatible setting with a free carry
and at least one free data bit is always YES. To recover a cut witness,
keep the output bits, choose an allowed carry and set at most two of
the new free bits to one so that the required residue is attained.

The number of common **cut words** can also be found without listing
them. Write \(A_m(r)\) for the number of assignments to \(m\) free bits
with sum congruent to \(r\bmod3\). Then
\[
 A_0=(1,0,0),\qquad A_{m+1}(r)=A_m(r)+A_m(r-1).
\]
The three-component correction \(3A_m-2^m(1,1,1)\) follows the same
recurrence. Starting at \((2,-1,-1)\), six iterations return to the
start. Thus each \(A_m(r)\) is \(2^m/3\) plus one of six bounded
corrections divided by three. Sum \(A_m(z-s)\) for the allowed carries
\(z\), with indices modulo three. Each accepted data assignment has
exactly one allowed carry, so this counts cut words, **not** necessarily
full subset-sum witnesses. The formula needs only the streamed mask
summary and a constant number of operations on integers of \(O(k)\)
bits for the count.

[masked-join.mjs](decision/masked-join.mjs) compares the formula to
literal bit enumeration on 66,429 merged masks (\(1\le k\le5\)),
and compares it to explicit intersections of boundary word sets on
538,083 left/right mask pairs (\(1\le k\le3\)), including both pinned
carry choices. Run with Node.js using
`node research/decision/masked-join.mjs`.
The test does not re-check physical compilation. The identity
submatrix still forces exponentially many alternative labels for the
one-sided rectangle model. The same examples exhibit why that lower
bound insight cannot be transferred to a symbolic joint computation.

## Counting full subsets with the two banks interleaved

The previous count is for interface words. Full subsets can have
different multiplicities even at the same carry. For the same
**annotated** sharp construction, including optional pins on either
bank, one can also count full subsets using a 32-entry transfer
vector. This uses the shared order of the data channels and the
known register implementation, not just the supported residue equation.

**Local weights.** In the arithmetic certificate for a block, count
how many internal subsets have the required sum instead of testing
membership. Contract the five two-channel blocks of a stage, keeping
the unused channel unchanged at each step. Write \(A_{a,s;b,t}\)
for the resulting \(8\)-by-\(8\) integer matrix, where \(a,b\) are
the input/output data bits and \(s,t\) are the two-bit register
states. For example, \(A_{0,00;0,00}=9\) and
\(A_{0,00;1,11}=2\). The spacer, matching swap for closing a
register, caps and zero closure each have one completion at the
required boundary settings. A free data filter has 2 completions
at bit 0 and 1 at bit 1. The filter pinned to 0 has 1 completion
at 0, and the filter pinned to 1 has 2 completions at 1; each
has no completions at the other bit. Thus a pin changes the
physical block, not just the allowed event set.

**Joint transfer.** Fix the cut carry \(z\) and the first bit
\(x_0\). At channel \(i\) keep the state \((s_i,t_i,x_i)\) of the
left and right registers and the next left input. Guess \(y_i\)
and \(x_{i+1}\) and the new registers. Multiply the two entries
\[
 A_{x_i,s_i;y_i,s_{i+1}}
 A_{y_i,t_i;x_{i+1},t_{i+1}}
\]
by the four filter weights at these ports: left input \(x_i\),
left output \(y_i\), right input \(y_i\), right output \(x_{i+1}\).
Sum over transitions in ordinary integer arithmetic. Start at
\((00,z0,x_0)\), and require \((z0,00,x_0)\) after the last stage.
Sum the two starting-bit counts and the allowed carry counts.

Indeed, for each fixed transfer trajectory the enumerated local
choices occur on disjoint internal edges, and their shared boundary
bits are fixed consistently. They can be combined independently.
Conversely any full solution uniquely recovers the binary carries,
the data and register states, and a local subset in each block. The
permitted numerical carries and register closures are exactly those
in Theorem 3. Both compilers have a unique extension and inverse for
these interfaces, so the count is unchanged for the corresponding
compiled instance. Nothing in the algorithm attempts to recover
the annotation from the compiled graph.

This is a constant-width contraction in the annotated description
(the general finite-sum method is standard; cf. [Markov and Shi](https://arxiv.org/abs/quant-ph/0511069)).
It takes \(O(k)\) arithmetic operations and a constant number of
integer registers; integers can have \(O(k)\) bits, because even
before compilation only \(O(k)\) selector edges are chosen. The
known high width of the physical graph and the fixed-cut label
lower bound remain valid: neither constrains this contraction of the
annotated description.

[bank-count.mjs](decision/bank-count.mjs) compares the transfer against
a separate raw column-addition counter on the precompiler layouts.
It checks all 81 combinations of the four filters at \(k=1\), and
33 free or mixed-filter instances at \(k=2\), for each fixed carry
(228 comparisons, 135 zeros). For free banks the counts by carry are
\((1297,8)\) at \(k=1\) and \((1685377,14544)\) at \(k=2\).
Run `node research/decision/bank-count.mjs`. The test does
not enumerate the large compiled instances; the two parsimonious
maps give that equality.

## Which wiring makes the interleaving cheap?

Consider the **annotated precompiler banks**, retaining the same local
registers but allowing port permutations. Let \(p(i)\) be the right
input fed by left output \(i\), and \(q(j)\) the left input fed by right
output \(j\). Their selector paths form one cycle precisely when
\(q\circ p\) is a \(k\)-cycle. The unpinned feasible words still obey
the same residue equation: permutations preserve the two sums. This
does not determine the multiplicity of a word or the total number of
full subsets.

After processing the first \(i\) stages on each side, write \(S_i\)
for that prefix of channel indices. The number of live data bits is
\[
 b_i=|S_i\triangle p^{-1}(S_i)|+
     |S_i\triangle q^{-1}(S_i)|.
\]
Indeed a left-output wire is live when exactly one of its left and
right endpoints has been processed, and likewise for a right-output
wire. Condition on \(z\) and retain only those bits and the two
two-bit registers. At the next paired stage assign its at most four
port bits, respecting old assignments and equality at ports wired
within the pair. Multiply the same two local kernels and four filter
weights as before, and discard each wire whose second endpoint has
now been processed. This counts all assignments once: the
invariant is that a table entry sums exactly the contributions of
the processed stages with its specified live bits and registers.
There are at most \(16\,2^{b_i}\) entries at cut \(i\). With an
indexed table of compact live keys the arithmetic-operation bound
is \(O(k\,2^{\max_i b_i})\); a mask-based implementation also has
key-handling costs.

For the original join \(p(i)=i,\ q(j)=j+1\bmod k\),
\(b_i=2\) at each proper nonempty prefix. Conditioning on \(x_0\)
in the previous implementation accounts for one of those two bits.
In contrast, for \(k=2r+1\), setting \(p\) to the identity and \(q\)
to the shift by \(r\) still gives a single selector cycle, since
\(\gcd(r,2r+1)=1\). Yet \(b_r=2r\). This only shows that the
synchronized scan can have many live wires, not that it needs that
many reachable entries or that all scan orders do.

**The fixed planar seam is more restrictive than the selector-cycle
condition.** Pin the carry port on both boundary circles. Reading
from it, the left order is
\(L_0^{out},L_1^{in},L_1^{out},\ldots,L_0^{in}\);
the right order is
\(R_0^{in},R_0^{out},R_1^{in},\ldots,R_{k-1}^{out}\).
If the port wires meet the separating curve once each and the two
disk orders are preserved, they must match in cyclic order up to
reflection. Equivalently cut an annular collar at the carry: two
arcs with inverted endpoints on the resulting opposite intervals
would cross. Anchoring the carry removes rotations, and reversing
the right order would first match an output with an output. The
remaining order forces \(p(i)=i,\ q(j)=j+1\bmod k\). Thus the cheap
scan is consistent with the fixed drawing for a reason stronger than
having one selector cycle. This does not exclude other drawings,
port orders, or planarizations with more cut wires.

For a small counterexample to multiplicity invariance, take \(k=2\),
\(z=1\) and all filters free. The original wiring gives 14,544
full subsets, whereas \(p=(1,0),q=(0,1)\) gives 11,472.
Both have a single selector cycle and the same feasible words in
left coordinates. These are counts of precompiler banks with the
stated wire constraints, not a claim that the second wiring fits
the original planar seam. The checker in
[bank-count.mjs](decision/bank-count.mjs) compares the general
contraction to full enumeration of interface bits for every pair
of permutations at \(1\le k\le4\), two carries, and three filter
settings per width (3,702 comparisons). Its independent bank sums
use raw column addition at \(k\le2\) and separate register
products at \(k=3,4\). It also checks the fixed-seam indexing for
both orientations at these sizes.

## Reordering stages rescues some permutations, but not all

Still work in the **annotated precompiler contraction**, with \(p\)
the identity and \(q(j)=j+s\bmod k\). Pair \(L_i\) and \(R_i\) by
summing over the common \(y_i\) locally. The graph of paired factors
has a path through the \(k\) indices (four register bits between
consecutive stages) and the shift edges \(\{j,j+s\}\) (one data bit
each, retaining their individual identities). At arbitrary stage
order, keep the assignments to the crossing wires, with the
two-bit register links treated as two binary indices. Multiply the
local tensor when visiting its vertex and sum over each wire once
its second endpoint is processed. The initial and final register
conditions are local to the corresponding factors; the carry \(z\)
can be fixed throughout and summed at the end if free. If the
maximum number of live bits is \(w\), the scan takes
\(O(k\,2^w)\) arithmetic operations, with at most \(2^w\) table keys.
This differs from the synchronized scan, which assumes just two
live register values.

**A large shift with a small scan.** Let \(k=2r+1\) and \(s=r\). The
synchronized scan has at least \(2r\) live data bits at its cut
after \(r\) stages. Instead visit the indices \(0,r,2r,\ldots\bmod k\).
This is a permutation since \(\gcd(r,k)=1\). In the new coordinates
a data edge steps by one modulo \(k\); a register edge steps by
minus two, since \(-2r\equiv1\bmod k\). A contiguous prefix of the
new circular order has at most two crossing edges of step one and
four of step two. The register path omits one edge of the step-two
cycle. Thus there are at most \(2+4\cdot4=18\) live bits and
linear arithmetic time. Large width in numerical order alone
was not an obstruction.

**A family wide in every stage order.** Take \(k=m^2+1,\ s=m\).
Again \(\gcd(s,k)=1\). On indices \(am+b\), \(0\le a,b<m\), keep
the path edges within rows and the shift edges to the next row.
These are an \(m\)-by-\(m\) grid subgraph on the paired factors,
ignoring additional edges. Even before pairing, contracting the
\(y_i\) links yields that grid as a minor. The connected
row-plus-column crosses form a bramble of hitting number at
least \(m\): fewer than \(m\) vertices leave a row and a column
untouched. Thus the original factor graph has treewidth at least
\(m-1\). For any order, a path decomposition can keep the visited
vertices incident to live wires plus the next vertex; the number
of such visited vertices is bounded by the number of live bits.
Consequently every stage order, paired or not, has a cut with at
least \(m-1\) live bits. The natural paired order has width at most
\(2m+4\): at most \(m\) nonwrapping and \(m\) wrapping data edges
cross, plus the four register bits. The best **structural live-bit
width** is therefore \(\Theta(\sqrt{k})\) on this family. This is
not a lower bound on the number of reachable table entries,
a different symbolic representation, or arbitrary counting
algorithms. It does not assert that the original disks of
Theorem 3 admit these shifts on their fixed planar seam.

[bank-order.mjs](decision/bank-order.mjs) checks the reordering
bound on \(1\le r\le200\), the grid contacts and upper bound on
\(2\le m\le45\), and computes the exact best paired width for
eight small instances by dynamic programming over all processed
vertex subsets. These are geometry-independent checks of the
annotated wire graph, not benchmarks of the counting code.

## Wide annotated scans with the original planar seam

The previous wide shift was an abstract change of wiring. There is
also a wide family **without changing the original planar seam**:
keep the port pairing, but permute the order in which the right
register visits its data channels.

**Reordering inside a disk.** Give either bank an arbitrary
permutation of the \(k\) data-channel labels. Put the five-block
programs in that order in the numerical layout, continuing each
register from one program to the next. At the same time attach
each program's data path to the entrance and exit filters of its
own original channel. Leave the filters, spacers, caps, swaps and
closures in their original positions relative to the program
region, and leave the register closures on path zero. The residue
proof is unchanged: it adds one input-minus-output contribution
per channel, independent of order. It also gives the inverse
exclusion for fixed filters. Each truth-table transition is the
same arithmetic certificate as before.

Every program has the same block widths, all even; a program
moving to a different stage still has the same position parities,
and all connections between the alternating path pieces keep
their parities. The global terminal paths and the last spacer
are unchanged in their roles, so the endpoint and forbidden-top-edge
checks are the same. Draw the new paths by their **channel** strips,
not by the numerical program order. The selector segments remain
horizontally monotone within each strip and the numerical segments
vertically monotone. The outer terminal order is unchanged, and
the disk construction of Theorem 3 and both compilers still apply.
The entrance-filter crossings used for the quadratic lower bound
are unchanged by reordering the programs: the filter endpoints
are in the same strips and the spacers are still on path zero.
The instance size is again \(N=\Theta(k^2)\). The cut still has
\(2k+1\) wires, the same complement/permutation map, and with free
filters the same \(M_k\) viable words.

**A grid in the contracted stage graph.** Let \(k=m^2\).
Use row-major order on the left and snake through the columns on
the right, going down the first column and alternating direction
at each following column. When each \(y_i\) is contracted, the
two chains of registers include every horizontal and vertical
grid edge on indices \(am+b\), \(0\le a,b<m\). The grid is a
minor of the original annotated stage graph even when its left
and right stages are kept separate. The bramble and
frontier argument above therefore forces at least \(m-1\) live
bits for any order of these stages. Conversely scan the paired
stages in row-major order. The left registers cost at most two
live bits and the \(x\) cycle at most two. The right chain has
at most \(m\) active edges (one vertical crossing per column;
the horizontal connectors can cross only within a partial
first or last row, where at least one vertical crossing is
absent). Thus the width is at most \(2m+4\).

This gives \(\Theta(\sqrt{k})=\Theta(N^{1/4})\) optimal
structural live-bit width for this **annotated factorization
of actual compiled instances**. It does not imply a comparable
lower bound on exact counting time, reachable states or other
factorizations. The distinction from the uncompiled shift is
that the planar gluing and cut word bijection are now certified.

[stage-order.py](decision/stage-order.py) checks 26,256 residue conditions, 264 concrete placements and
79 column-snake grid layouts.
The optional flag --full certifies the original separating
disk order with the exterior wheels and verifies the expanded
guarded arithmetic, selector cycle and cut mapping on two
nontrivial orders. Run it from the checkout root with
`python3 research/decision/stage-order.py --full` (NetworkX).

## The exact interleaving needs only ten or eleven linear states

Return to the aligned, interleaved two-bank construction, not the
column-snake order. For fixed carry \(z\) and starting data bit
\(x_0\), keep the same state \((s,t,x)\) as the 32-entry transfer,
where \(s,t\) are the two registers and \(x\) is the next left
input. Write \(|s|\) for the Hamming weight of its two bits.
The support of a paired step with label \((x,y,x')\) gives
\[
 |s'|-|s|\equiv x-y,\qquad
 |t'|-|t|\equiv y-x'\pmod3.
\]
Therefore \(x+|s|+|t|\equiv x_0+z\pmod3\) at every step.
The two register weights have residue multiplicities \((1,2,1)\);
their sum has cyclic multiplicities \((5,5,6)\). Accounting for
\(x=0,1\) gives the following exact state-space sizes:
\[
\begin{array}{c|cc}
     & x_0=0 & x_0=1\\\hline
 z=0 & 11 & 10\\
 z=1 & 10 & 11
\end{array}
\]
Restrict every transfer to its invariant class. The start and end
states lie in the same class. The four weight factors from filters
multiply a transition as before and cannot add support. In
particular this is an exact count with free or pinned filters,
not a deletion of small weights. The single-bank Boolean
residue test was already smaller; this reduction concerns counts.

**A matching linear lower bound.** Omit the known filter factors
and keep the triples as a visible alphabet. Fix \(z,x_0\); the
series \(F(w)\) is the integer multiplicity assigned to a word
of triples, starting at \((00,z0,x_0)\) and ending at
\((z0,00,x_0)\). Inconsistent successive triples automatically
give zero. If any \(d\)-dimensional rational linear representation
reads one triple at a time, its Hankel matrix
\(H(u,v)=F(uv)\) factors through a row of length \(d\) at prefix
\(u\) and a column of length \(d\) at suffix \(v\). Thus every
nonzero \(j\)-by-\(j\) minor requires \(d\ge j\).

[The exact checker](decision/bank-count.mjs) records four short
prefix/suffix certificates with determinants, in order
\((z,x_0)=(0,0),(0,1),(1,0),(1,1)\):
\[
\begin{split}
 &11577567507380938580287165562880,\quad -155267279694122742448128,\\
 &103027913975594533996940230656,\quad -364791569817010176.
\end{split}
\]
All prefixes in the certificates have at least one triple, so the
bound does not depend on a convention for an empty complete bank.
These certify the dimensions in the table for representations of
the **labeled multiplicity series**, not for an algorithm that only
returns the aggregate count. For instance, knowing a specific
pin pattern in advance, choosing a different stage order,
or using non-linear symbolic methods is outside this bound.
For comparison, a single bank with endpoints \(00\) has a
four-by-four Hankel minor of determinant \(5184\).
Thus its three Boolean residue classes cannot by themselves be
reused as a linear count state.

The checker computes the integer minors from the arithmetic
kernel and compares the compressed count with the original
32-entry count on 240 instances, including mixed filters and both
carry choices, for \(1\le k\le24\).

## Free banks favor one carry exponentially in full subset count

Cut words and solutions induce very different distributions on the
same cut. Keep the **original aligned construction** with all four
data filters free at every step. Write \(A_z(k)\) for the number of
full subsets with old carry \(z\) (the compiled carry is \(1-z\)).
Summing the labeled transfer at a step gives one nonnegative
matrix \(T_C\) for each invariant residue \(C=x_0+z\bmod3\).

More explicitly let \(M_C(x,y,x')\) be that step's restricted
matrix without filter factors. Set \(w(0)=2,w(1)=1\) and use
\[
 T_C=\sum_{x,y,x'\in\{0,1\}}
           w(x)w(y)^2w(x')\,M_C(x,y,x').
\]
The two terms for \(A_0(k)\) are entries of \(T_0^k,T_1^k\),
and those for \(A_1(k)\) are entries of \(T_1^k,T_2^k\).
The endpoints in each term are exactly those of the preceding
section. In particular the first terms for \(k=1,2,3\) are
\[
 A_0: 1297,\ 1685377,\ 2190574849;\qquad
 A_1: 8,\ 14544,\ 14962328.
\]

**The carry bias is exponential.** The checker verifies that
each directed support graph is strongly connected with a
self-loop, so \(T_C\) is primitive. It also gives certified
brackets for the Perron roots:
\[
1300.017<\rho_0<1300.018,\quad
782.883<\rho_1<782.884,\quad
455.431<\rho_2<455.432.
\]
For these brackets take the positive integer vector \(v=T_C^{256}\mathbf{1}\)
and check \(l v<T_Cv<hv\) entry by entry with the indicated rational
\(l,h\). Taking the inner product with a positive left Perron
vector proves the strict bounds. Positive left and right Perron
vectors and the strict spectral gaps then give
\(A_0(k)\sim a\,\rho_0^k\) and \(A_1(k)\sim b\,\rho_1^k\) for
positive constants \(a,b\). Thus the fraction of full subsets with
\(z=1\) is asymptotic to \((b/a)(\rho_1/\rho_0)^k\), with base
about \(0.602210\). In contrast, the fraction of **viable cut
words** with \(z=1\) is \((4^k-1)/(2\cdot4^k+1)\), which tends
to one half. This comparison transfers to the physical instances
by the parsimonious compilers. It does not concern other schedules
or the distribution of witnesses returned by a search heuristic.

**Exact recurrence order for the free counts.** The characteristic
polynomials of \(T_C\) are \(X^{d_C-8}P_C(X)\), where the \(P_C\)
are monic of degree 8 with nonzero constant term and
\((d_0,d_1,d_2)=(11,10,11)\). Cayley–Hamilton gives the scalar
recurrence with characteristic polynomial \(P_z P_{z+1}\) for
the tail \(k\ge3\). The rank of the scalar tail is exactly 16:
the determinant of \([A_z(3+i+j)]_{0\le i,j<16}\) is nonzero
modulo \(1,000,000,007\), with residues \(599781803\) and
\(340957446\) respectively. No shorter constant-coefficient
rational recurrence can hold on that tail. In fact no such
recurrence can start later either: multiply by a power of the
shift to account for a later start and use a Bézout identity with
\(P_z P_{z+1}\), which is coprime to that shift. This excludes
a reduction of the two aggregate sequences to a smaller
stationary linear recurrence, not a faster general algorithm.

[bank-count.mjs](decision/bank-count.mjs) constructs the integer
matrices, certifies the root brackets and characteristic
polynomials, checks exact recurrence instances, and reproduces
the two nonzero scalar minors. It also cross-checks both carries
against the original full-subset transfer through \(k=8\).

## The carry bias survives every common positive filter tilt

The separation above is not caused solely by the free filters
favoring zero. Keep the same aligned register kernel but give
each data port weight \(a\) at zero and \(b\) at one, with
\(a,b>0\). This defines a weighted sum, not a claim that every
choice is implemented by a new physical filter. Each complete
data assignment with \(h\) ones among its \(2k\) data bits
has its original register multiplicity multiplied by
\(a^{4k-2h}b^{2h}\), since each shared data bit appears at two
ports. The physical free filters give \((a,b)=(2,1)\);
\((1,1)\) removes all preference from the filters.

Denote the three transfer matrices and their Perron roots by
\(T_C(a,b)\) and \(\rho_C(a,b)\). For every common positive
choice,
\[
   \rho_1(a,b)<0.916\,\rho_0(a,b),
   \qquad
   \rho_2(a,b)<0.793\,\rho_1(a,b).
\]
In particular the full-subset partition sums still favor \(z=0\)
exponentially. For each fixed pair \((a,b)\), the proportion of
weight with \(z=1\) is asymptotic to a positive constant times
\((\rho_1/\rho_0)^k\); the bound on the base is uniform but the
asymptotic prefactor is not claimed to be uniform. At equal
weights the roots are about \(85.327419,61.114136,41.664695\),
with base about \(0.716231\), rather than about \(0.602210\)
for the physical filters. Thus the stage multiplicities already
create the effect. The physical filters strengthen it relative
to equal weights in this example.

**Finite certificates over the whole parameter interval.**
Scaling \(a,b\) scales each transfer by degree four, so use
\((1,t)\) or \((t,1)\) with \(0\le t\le1\). Each matrix entry
is a polynomial in \(t\) with nonnegative integer coefficients.
On each of the 64 intervals \([i/64,(i+1)/64]\) in a panel,
monotonicity bounds each spectral radius between its values at
the endpoints. At the left endpoint the checker finds a nonzero
nonnegative integer vector \(v\) with \(T_Cv\ge L_Cv\).
This gives a lower bound (restrict to the support of \(v\)
and use the positive-vector bound there). At the right endpoint
it finds a strictly positive integer vector \(u\) with
\(T_Cu\le U_Cu\) for the upper bound. These tests are valid even
at the reducible endpoint \(t=0\). Vector generation may use
rounded power iterations: what matters is the exact certificate
inequality, using downward rounding for \(L_C\) and upward
rounding for \(U_C\).

On all 128 intervals the largest certified upper bounds for
\(U_1/L_0\) and \(U_2/L_1\) are \(0.915752723\) and
\(0.792149402\), respectively. The implementation uses
integers with a common \(64^4\) scale in the transfer and
checks the ratios by rational inequalities; no floating-point
root search is needed. With \(a,b>0\) the directed supports
are unchanged from the preceding section, hence primitive,
so the carry asymptotics apply. This says nothing about
distinct weights at different channels, asymmetric filters
on the two banks, or a different register order.
