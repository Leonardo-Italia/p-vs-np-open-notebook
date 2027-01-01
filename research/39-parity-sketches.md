# Adaptive queries with a common space of global parities

Note 39. Base [2e201dee72446ce4dc2c96d8b1adf9aeb20a91e2](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/2e201dee72446ce4dc2c96d8b1adf9aeb20a91e2).
[Character checks](parity/flow_characters.py) and
[conditional sampling checks](parity/sketch_replay.py).

## 1. Parities chosen after seeing all the data

A parity of all address bits can cost a linear number of
ordinary queries. We extend the lower bound of
[Note 38](38-masked-routes.md) to a polynomial number of
such parities **chosen as a function of the raw data**.
There is one common dimension budget, with unrestricted
reuse, linear combinations and adaptive access.

Use precisely the [model of Note 38, Section 1](38-masked-routes.md#model).
The four-cell lift has size $\Theta(n)$ for a translation
and shear source on $n$ vertices, a square of a power of
two. Each clause has four raw words and a two-bit address.
Write $X$ for all raw data and $A$ for all addresses,
evaluating original gates honestly. In explicit polynomial
calculus with resolution over $K=\mathbb F_4$ count the
union of distinct formal monomials as $S$, including used
axioms. Use linear combinations and multiplication by one
variable, with conclusion 1. Keep input violations separate
from the true initial identities, which hold on the entire
original cube with names evaluated. The latter have bounded
monomial length and arbitrarily many terms.

Keep all basic symbols of Note 38, including arbitrary
tables of $X$, field tables on cliques of one bounded-degree
address graph and Boolean names of bounded address degree
at fixed $X$. Include original bits and complements, the
Boolean, complement and fourth-power equations and the
occurrence links as there. Allow arbitrarily many extra
Boolean names on both inputs. Let $r\ge1$ bound their
number per used true identity and let $h$ bound the
tree-depth of the graph joining all extra names in each
such identity. Count complements with their names. Height
counts vertices. Derived lines have no such restrictions.

For each fixed $X$, let

$$
                 m_X(A)=M_X A+c_X\in\mathbb F_2^g
$$

be any affine map. Think of its value as a sketch available
to every extra answer. Its rows can be dense, and neither
the matrix nor the offset has to be fixed across data arrays.

**Theorem 1.** Suppose that at fixed $X$ and fixed sketch,
after setting the extra bits in any used true identity,
its failure set **within the fiber** is a union of
restrictions fixing at most $w\ge1$ individual address
bits apiece. For fixed $0<\epsilon<1$, if

$$
             (1+g)\,w^2 4^h\le n^{1-\epsilon},
$$

then for large $n$,

$$
 \log_2 S=\Omega_\epsilon\left(
                    \frac{\log^2 n}{\log\log n}\right). \tag{1}
$$

The constants also depend on the fixed basic bounds.
For example if $g\le n^\alpha$ for fixed $0<\alpha<1$
and $w=n^{o(1)}$, polynomial proofs require
$h\ge((1-\alpha)/2-o(1))\log_2 n$. Height $O(\log n)$
still suffices by the written gates of Note 38, even
without using the sketch. This determines the order
of the minimum height in this regime.

Here is the more general response version. For each
$X$ and each sketch value $a$ allow a separate ordinary
decision tree for each extra bit. It reads at most $T\ge1$
individual address bits. Its full description may depend
on $X,a$ and the proof. Require the answers together to
validate all used true identities whenever $m_X(A)=a$,
keeping basic values honest. This need not recover the
declared answers. Use arbitrary default trees on empty
fibers and extend the trees to all addresses.

**Theorem 2.** Under this response hypothesis (1) holds if

$$
     T u\le n^{1-\epsilon},
     \qquad u=\max\{g,\min(T,r)\}. \tag{2}
$$

For instance $T=g=\lfloor n^{0.49}\rfloor$ is allowed
even for unrestricted identity arity.

**Deriving Theorem 1.** At fixed $X,a$ the address domain
is affine if nonempty. Use the proof of
[Note 37, Proposition 3](37-factored-promises.md#4-sharp-order-for-affine-tests)
on this domain. Elimination at depth $i$ gives each
value a failure union of restrictions fixing at most
$d_i=w2^{h-i}$ bits. At any reached prefix the opposing
failure unions are disjoint in the current affine domain.
Query a restriction from one union by its defining
coordinate bits. If missed, every surviving opposing
restriction loses at least one relative codimension.
Indeed the two separately consistent affine systems
were jointly inconsistent, so a nonzero form in both
row spans had opposite values. The queried bits fix it.
The domain remains affine. This costs at most $d_i^2$
queries per level, choosing an allowed value immediately
when a failure union is empty. Common ancestor choices
are used in all children. Totality follows from the
declared meanings on the fiber. Thus
$T\le\max(1,w^2(4^h-1)/3)$ and one may use
$r=\max(1,h)=O(1+\log n)$. Apply (2) with $\epsilon/2$.

### Why the data dependence matters

Here is a separation of response hypotheses with all
basic values kept fixed. Write $v=\Theta(n)$ for the
number of address bits and $g=\lfloor n^{1/4}\rfloor$.
Use $g$ basic Boolean names for the sketch bits $m_i$.
Normally partition the address bits into $g$ nonempty
blocks and take their separate parities. Also let the
data select any $g$-subset of the address bits, in
which case the sketch reads those individual bits
in sorted order instead. These modes fit in the
available raw bits since $\log\binom vg=o(n)$.
Include the true identities

$$
             Y_i=Y_{i-1}m_i\qquad (1\le i\le g),\qquad
             Y_0=1
$$

with $Y_0$ a constant. These force the last answer.
The path has height at most $\lceil\log_2(g+1)\rceil$
by bisection. The tests on a fiber need no additional
bits, so $w=1$ suffices and Theorem 1 applies for
the displayed scopes. Without the sketch an ordinary
tree needs $v$ queries on any input with every block
parity 1, since changing any bit changes the answer.

Moreover, suppose a message depending **only** on $A$
lets the last answer on each message class have
address degree less than $g$, with a separate polynomial
allowed for every $X$. On any such class every degree-$g$
squarefree monomial then agrees with a polynomial of
smaller degree, by selecting its subset. Multiplying
these relations and reducing repeatedly shows that
monomials of degree below $g$ span all functions on
the class. Its size is at most
$\sum_{j<g}\binom vj=2^{o(v)}$. Hence even a nonlinear
address-only message for this purpose needs at least
$v-o(v)$ bits. This example concerns the forced answers
to a list of identities. It gives no separation of
minimum proof sizes between systems.

### Why conditioning needs work

A union bound over $2^g$ possible trees per name would
lose the result. Instead we sample **one** sketch and
replay short local transcripts conditioned on it.
Two corrections are important.

* A flow with one defective vertex may report that defect
  to a global query. We first choose representatives
  of local characters modulo the vertex equations.
* A few queries can expose a dependency in the sketch.
  We reserve independent binary changes along short
  closed walks. Combinations poorly served by those
  changes will be fixed on a small set of variables.
  The remaining changes can absorb the conditioning
  even after a short transcript is exposed.

The proof below works with one fixed $X$ after the
first projection. In particular no random independence
between $M_X$ and that projection is assumed.

## 2. Two graphs and the character representatives

Assume (2) and $\log_2 S\le c\log^2 n/\log\log n$,
for $c>0$ sufficiently small. Logs are base two.
Take a square of a power of two $N=\Theta(u n^{\epsilon/2})$.
Thus

$$
 n^{\epsilon/2}\lesssim N\lesssim n^{1-\epsilon/2},
 \qquad NT/n=O(n^{-\epsilon/2}).
$$

Write $q=\lfloor a_0\log n/\log\log n\rfloor$ with
$a_0>0$ small, chosen before $c$. Any fixed power of
$\log n$ times $u$ is $o(N)$.

Use [Note 38, Section 2](38-masked-routes.md#2-two-scales-of-projection).
The first draw fixes the data and the active sites,
leaving inactive addresses arbitrary. An active word
reads a bounded set of edge residues $Y$ of a middle
graph $G$ on $m=\Theta(n)$ vertices. Each middle edge
is consulted by only boundedly many sites. Indeed the
constant-size patches of
[Note 33, Section 3](33-four-cells.md#3-routing-a-sparse-mod-three-flow-inside-the-given-graph)
use only the local stars and neighboring patches,
with boundedly many sites in each patch. Write $U$
for all inactive bits.

The smaller graph $H$ has $N$ vertices. Both graphs
have maximum degree eight, edge expansion at least
$\gamma>0$ and unit charge at the origin, denoted
by $b_G,b_H$. Use divergence $\partial$ positive
at tails over $\mathbb F_3$. Independently place
the vertices of $H$ uniformly by $\pi$ in $G$,
route each edge by a conditioned lazy walk and write
$R$ for the matrix of signed traversals. Then
$\partial R=\pi_*\partial$ with addition over fibers.
Independently given the placements and routes choose
$B_0$ uniformly with divergence $b_G-\pi_*b_H$.
The middle assignment will be

$$
       Y=B_0+Ry+\sum_i \tau_i C_i , \tag{3}
$$

where $y$ are smaller residues, $C_i$ are selected
circulations in $G$ and $\tau_i$ are independent
Boolean variables embedded as 0 or 1 in $\mathbb F_3$.
We specify their selection below. Encode $y$ by
one-hot triples $x$ with invalid triples decoded as
zero. Write $z$ for open inactive words, sampled as
in Note 38 with opening probability $\rho=N/n$
at candidates. Other inactive words use independent
uniform fixed values.

Recall from [Note 38, (5)](38-masked-routes.md#22-random-routes-inside-the-middle-graph)
that for a fixed set $B$ of middle edges the probability
that $s$ or more small routes meet $B$ is at most

$$
 15\left(\frac{C N\log n\,|B|}{n j}\right)^j,
 \qquad j=\lceil s/15\rceil . \tag{4}
$$

Each middle edge sees boundedly many routes and each
middle vertex has boundedly many preimages with
probability $1-o(1)$. The same proofs apply to the
larger range of $N$ here, using $N/n=O(n^{-\epsilon/2})$
in the singleton and placement estimates, with fixed
load bounds depending on $\epsilon$.

As in Note 38 write $Q\equiv0$ in degree at most
$D=\Theta(N)$ if each specialization of $z,\tau$
belongs to the smaller degree-$D$ polynomial calculus
consequence space $C_D$ from
[Note 31, Section 5](31-joint-tables.md#5-one-family-at-every-scale).
Use the binary version and its scalar extension to
$K$ as appropriate. It excludes 1 and allows
multiplication within degree. Because (3) adds only
circulations, all middle star equations hold whenever
the smaller stars at their preimages hold with valid
encodings. Any bounded local function vanishing under
a bounded set of such equations is zero modulo this
space, by expanding on the involved bits in assignment
indicators. In particular this covers the lifted
violations by the first substitution. We will also
ensure that only boundedly many selected circulations
affect any one active word, so the degrees here are
bounded on the full cube.

### Reducing the sketch

After the first draw the sketch is an affine function
of $U$ plus a sum of vector-valued local functions of
$Y$. Expand the latter in characters
$\chi_l(Y)=\omega^{l\cdot Y}$, where $\omega$ has order
three in $K$. This is a basis on ternary inputs by
orthogonality. Every label has support at most a fixed
$d_0$. Among **all distinct labels combined** each
middle edge occurs only boundedly often, since each
active word contributes boundedly many possible labels
regardless of $g$.

Group labels modulo gradients $\partial^T p$, including
zero among the candidates. Use one of the original
labels per class, with zero representing its own class.
Take opposite representatives for opposite classes,
including conjugate terms in the expansion. If
$l-l'=\partial^T p$, choose the potential zero on the
giant component left after deleting the at most $2d_0$
edges of the difference. It exists since potentials
are constant on these components. By expansion the
other components together have bounded size. This
normalization is unique and negates under reversal.
Replace $\chi_l$ by $\omega^{p\cdot b_G}\chi_{l'}$.
Their difference is zero given the middle equations
on the support of $p$.

The collected sketch has the form

$$
 M^*(Y,U)=b+L_U U+
     \sum_{l\in\mathcal L} b_l\chi_l(Y), \tag{5}
$$

where nonzero labels are distinct modulo gradients
and have the same bounded incidence property. The
coefficients of opposite labels are squares of one
another and the constant is binary, so (5) takes binary
values on every input. With (3) each coordinate has
bounded degree and

$$
                M^*(Y,U)+m_X(A)\equiv0 . \tag{6}
$$

This follows term by term by the local implication
above, without requiring that the middle equations
be jointly satisfiable. Later the sampling uses (5)
as an actual function of $Y,U$ and the proof uses
(6) to restore the original sketch.

## 3. Binary changes along closed walks

We construct a list of circulations before placing
$H$. Some will become the additional variables of (3).
Here a circulation is a signed walk vector modulo three.

**Lemma 3.** There is a list of $O(n\log n)$ closed
walks of length $O(\log n)$ on $G$, with each edge in
$O(\log^2 n)$ walks, such that for every nongradient $l$
supported on at most $2d_0$ edges, some walk vector $C$
has $l\cdot C\ne0$.

**Proof.** Choose a uniform anchor vertex. For each
vertex $i$ independently given the anchor, take a bridge
$P_i$ from $i$ to the anchor by the lazy walk conditioned
on its endpoints, of the mixing length in
[Note 38, Section 2.2](38-masked-routes.md#22-random-routes-inside-the-middle-graph).
Choose one uniform edge $ij$ with its given orientation
and use the vector $ij+P_j-P_i$. For fixed paths, if
every such vector paired to zero, $l$ would be the
gradient of the potential $i\mapsto l\cdot P_i$.
Thus each nongradient has probability at least
$1/|E(G)|$ of detection. Each endpoint distribution
of the sampled edge is dominated by a constant times
uniform, and the anchor is independent. By the bridge
bound of Note 38 the probability of using any specified
edge is $O(\log n/n)$ including the direct step.

Repeat independently $C_* n\log n$ times. A union bound
over $n^{O(d_0)}$ labels gives detection with high
probability for $C_*$ large enough. A binomial upper
tail and a union bound give the load assertion. Fix
such a list, omitting zero vectors.

### Selecting the changes

Index the walks by $i\ge1$, reserving $B_0$ for the
offset. The support of a walk here consists of edges
where its signed vector $C_i$ is nonzero modulo three.
Define $B_i$ as this support together with the supports
of all labels of (5) touching it.
Then $|B_i|=O(\log n)$ and each edge belongs
to $O(\log^2 n)$ such sets. Declare two walks in
conflict if their sets intersect. The conflict degree
is $O(\log^3 n)$. Exclude any walk with $B_i$ met by
a route of $H$. This removes $O(N\log^3 n)$ candidates
since all routes together have length $O(N\log n)$.
Give every walk an independent coin of probability

$$
                 p_*=\frac N{n\log n}.
$$

Select an eligible walk if its coin succeeds and all
conflicting coins fail. These choices do not use
$B_0$. With probability $1-o(1)$ there are $O(N)$
selected walks. Their vector supports are disjoint
and no label in (5) is touched by two selected walks.
Thus each active word uses boundedly many new variables.
The contribution of flipping the bit of a selected walk
$i$ to (5) is the binary column

$$
        d_i=M^*(B_0+C_i,0)+M^*(B_0,0).
$$

It is independent of $y$ and of the other bits since
all labels affected by the change avoid their supports.
Consequently with $s$ the bits of $z,\tau$ together,
the projected (5) has the form

$$
                        P(x)+D_s s. \tag{7}
$$

The other columns are the coefficients of the open
bits in $L_U$. No lower bound on their rank is needed.

### Dense combinations have many useful changes

For $\lambda\in\mathbb F_2^g$ put
$\mathcal L_\lambda=\{l:\lambda^T b_l\ne0\}$ and
$J=\lfloor n/\log^6 n\rfloor$. Call $\lambda$ dense
if $|\mathcal L_\lambda|\ge J$. Only its character
part counts here.

**Lemma 4.** With probability $1-o(1)$ every dense
$\lambda$ has more than $(q+b_0)g$ nonzero columns
in $\lambda^T D_s$, for any fixed batch bound $b_0$.

**Proof.** Fix the placements and routes. Each label
of the combination is detected by Lemma 3. One walk
touches at most $O(\log n)$ labels. After exclusions,
at least $\Omega(n/\log^7 n)$ eligible walks still
detect a label of this combination, by the bound
$N/n=O(n^{-\epsilon/2})$.

For each such $i$, as a function of $B_0$ the bit
$\lambda^T d_i$ is a sum of $1\le k_i=O(\log n)$
characters with nonzero coefficients. Indeed each
surviving coefficient acquires the nonzero factor
$\chi_l(C_i)+1$. For each pair of those labels choose
one auxiliary walk from Lemma 3 detecting their
difference. This uses at most $O(\log^2 n)$ auxiliary
walks, with no eligibility requirement. Under shifts
by arbitrary ternary multiples of these walks the
characters remain distinct as functions of the shift
parameters. For **every** starting $B_0$, the resulting
sum is nonzero somewhere and is 1 with probability at
least $1/k_i$ under uniform parameters. To see the
last assertion, the translates of a nonzero sum of
$k_i$ characters span a space of dimension at most
$k_i$. The supports of a basis chosen among the translates
cover the domain since every point belongs to some
translate. All translates have the same weight. In the
one-character case no auxiliary shift is necessary.

For independence take a subset of the eligible witnesses
at mutual distance greater than four in the full conflict
graph. Greedy packing retains $\Omega(n/\log^{19} n)$
of them. Every auxiliary walk for $i$ touches $B_i$,
so is $i$ itself or a neighbor. The private shifts
for one retained witness have no effect on the bit of
another. Generate the uniform mask by first sampling
a uniform mask of the prescribed divergence, then
adding all these independent uniform ternary shifts.
The law is unchanged. Conditional on the starting
mask the resulting witness bits are independent.
Their selection coins and the coins of their neighbors
are disjoint between witnesses and independent of the
shifts. Each witness is selected and gives 1 with
probability at least $\Omega(p_*/\log n)$, since
$p_*\log^3 n=o(1)$.

The sum has mean at least $\Omega(N/\log^{21} n)$,
much larger than $(q+b_0)g$. Its lower tail below
that threshold is $\exp(-\Omega(N/\log^{21} n))$,
by the independent Bernoulli bound. We may analyze
each $\lambda$ by its own representation of the
same mask law. A union bound over $2^g$ combinations
proves the lemma since $g\le u=O(N n^{-\epsilon/2})$.

## 4. Separating the few dependent directions

Call a projection good for now if the loads and counts
above hold, Lemma 4 holds and, for every nondense
$\lambda$, fewer than $\lceil N/\log^3 n\rceil$
small routes meet the union of supports of
$\mathcal L_\lambda$. The last condition holds with
probability $1-o(1)$ by (4) and a union bound over
$2^g$ choices. Indeed the middle set has size at most
$d_0 J$, so the base is $O(1/\log^2 n)$. The labels
were fixed before drawing the routes.

Put $b_0$ large enough to bound the number of items
needed for a single address bit. Items are individual
small edge residues and single bits of $s$. To read
an active bit, expose all routes traversing its bounded
middle edge list, even if traversals cancel. For the
selected closed walks expose only those bits whose
vectors have nonzero support on that list. To read
an open bit expose that bit. Everything else is fixed.
Count distinct items, caching answers. Set $l_0=q+b_0$.

Starting with no deleted columns and no rows chosen,
repeat the following on (7). Whenever a row combination
$\lambda$ independent of those chosen has at most
$l_0$ nonzero columns outside the deleted set, choose
it and delete those columns too. Let $W$ be the span
of the chosen combinations and $I$ the deleted bit
indices, with $|I|\le gl_0$. Make all tie breaking
deterministic. Two facts follow.

1. For each $\lambda\in W$ the support of
   $\lambda^T D_s$ lies in $I$. Thus all of $W$
   is nondense by Lemma 4. Let $E_0$ be the union
   over $W$ of the small routes touched by the label
   supports of each combination. Its size is at most
   $2\lceil N/\log^3 n\rceil$. Indeed for every
   route in the union choose a witnessing label.
   A uniform element of $W$ keeps that label with
   probability at least $1/2$ by linearity. Compare
   the expected number of touched routes to the
   bound for each nondense combination. Consequently
   all sketch values on $W$ are determined by
   $y|_{E_0}$ and $s|_I$.
2. Complete a basis of $W$ to a basis of all row
   combinations. The complementary rows of $D_s$
   have full row rank outside $I$, even after
   deleting **any further** $l_0$ columns. A
   dependence there would have enabled another step.
   Thus after fixing the items in part 1, every
   consistent prescription of the complementary
   sketch bits can be met for every remaining $y$,
   even after specifying any $l_0$ more bits of $s$.

All these choices concern the projection, before
sampling the actual smaller residues or the values
of $s$. This order matters. Deleting only the support
of the first short combination could make other
combinations short.

## 5. Sampling and replay with the sketch fixed

Draw a uniform vertex $v$ of $H$, then a uniform
solution of

$$
                 \partial y=b_H-\mathbf 1_v, \tag{8}
$$

and independent uniform bits $s$. Here $\mathbf 1_v$
is unit charge at $v$. Use the actual addresses of
(3), but run the original query trees with the
**reported sketch** $a=M^*(Y,U)$ from (5). They
are defined everywhere. Their answers need not yet
validate any identities on this sample.

**Unconditional estimate.** As in
[Note 38, Lemma 3](38-masked-routes.md#3-what-an-adaptive-tree-can-see),
conditional on the first substitution, $v$ and
$\pi(v)$, the middle assignment is uniform with
divergence $b_G-\mathbf 1_{\pi(v)}$, independently
of the routes and selection coins. Indeed for any
fixed placements, routes, selected walks, $y$ and
$\tau$, translating the uniform offset in (3) gives
exactly that law. Inactive bits are uniform independently
of their opening coins. This uses the sampling **before**
conditioning on any good event involving $B_0$. The
original query sequence, including the choice of tree
from the reported sketch, is a function only of $Y,U$
given the first substitution.

For one answer consider the event of ever reaching
$q$ distinct items. The sequence reads at most $T$
individual bits and consults a fixed set of $O(T)$
middle edges once we condition on the visible values.
If $q$ items are exposed then at least $q/3$ are
of one of the following three types.

* For routes, omit the at most eight incident to $v$
  and use (4) on the rest as in Note 38.
* For open bits, at least $q/6$ distinct sites have
  opened among at most $T$ sites, each with a necessary
  independent coin of probability $\rho$.
* For selected walks there are $O(T\log^2 n)$ possible
  walks by Lemma 3. Each selected walk needs its own
  independent successful coin of probability $p_*$.

By $NT/n=O(n^{-\epsilon/2})$, (4) and the binomial
tails, the probability for a tree is at most
$n^{-\Omega_\epsilon(q)}$. There are $O(S+S^2)$
relevant names by bounded initial length and the
multiplication pairs as in Note 38. We have counted
**one sampled tree per name**, without summing over
$a$. The probability of any crossing on the sample
is $o(4^{-l_0})$ by taking $c$ small enough after
$a_0,\epsilon$.

### Conditioning on the items in Section 4

Now fix a good projection. A set of $o(N)$ edges
deleted from $H$ leaves a component larger than
$N/2$ by expansion, called the giant. The other
components together have $O(1)$ times the number
of deleted edges in vertices. For a prescription of
edge values, subtract their divergence from $b_H$
and delete those edges. Call the prescription balanced
off the giant if the residual charge sums to zero
on every other component. Equivalently it extends to
(8) for every $v$ in the giant, since zero total
demand in a connected graph suffices by a spanning
tree calculation.

Restrict to the event that $v$ is in the giant after
deleting $E_0$. This has probability $1-o(1)$.
Record the pins and the report

$$
            t=(y|_{E_0},s|_I),\qquad a=M^*(Y,U).
$$

For any record of positive probability under this
event, the conditional law has the following description.

* The vertex is uniform in that giant. Given the
  vertex, $y$ is uniform among solutions of (8)
  respecting its pins.
* Given $y$, any up to $l_0$ bits of $s$ outside
  $I$ are uniform independent bits.

Indeed the image of the projection of (8) to $E_0$
is the same for every such $v$, namely the prescriptions
balanced off the giant. Every image value has the
same probability by linearity. For the sketch, its
coordinates on $W$ are already fixed by $t$. The
remaining coordinates have full row rank on the
other bits even after the indicated additional
fixings. The cost in probability of their prescribed
values is exactly $2^{-(g-\dim W)}$, independently
of $y$ and those fixings. This proves both assertions.

Fix the trees for the reported $a$. Consider any
possible transcript up through the first batch reaching
$q$ items, hence using at most $l_0$. Suppose it respects
the pins and its joint edge prescription with the pins
is balanced off the new giant. The new giant lies in
the old one and contains at least half the old giant.
For every vertex there, the required extra edge values
have conditional probability at least $3^{-k}$ for
$k$ extra edges, by linear projection on the solution
space with pins. The specified extra binary answers
cost a factor $1/2$ each. Thus the conditional chance
to replay this transcript is at least

$$
                       \tfrac12\,4^{-l_0}. \tag{9}
$$

All adaptivity is respected because the exposed items
fix the ordinary answers in order and the tree uses
the same $a$.

By averaging, except for probability $o(1)$ over good
projections and records with the old giant event, **no**
tree for the record has such a crossing. Otherwise
(9) would contradict the unconditional bound. This
uses no lower bound on the probability of a particular
record. We may impose any additional projection
properties holding with probability $1-o(1)$, as in
Section 7.

## 6. A nonzero multiplier for the record

Take a projection and a record as above. Write $I_t$
for the product of one-hot literals for the specified
residues on $E_0$ and binary indicators on $I$.
For edge pins use the single bit $x_{e,t_e}$ for
each edge. This represents that pin on valid triples.
In arguments on the whole cube we may instead use
the exact triple indicator, since the difference is
a bounded-degree one-hot consequence per edge. Use
exact triples in what follows. Define

$$
 G_* = I_t\prod_{j=1}^g(1+a_j+M^*_j),\qquad
 G_a = I_t\prod_{j=1}^g(1+a_j+m_X(A)_j).
$$

Both have degree $O(|E_0|+|I|+g)=o(N/\log n)$.
They are equivalent modulo $C_D$ by (6) and
telescoping. The following two verifications avoid
assuming that genuine full solutions exist.

**Edge indicators.** For any $o(N)$ fixed edges,
the indicator of a prescription unbalanced on
some nongiant component belongs to $C_D$. That
component has size at most the number of fixed
edges divided by $\gamma$. Enumerate the fixed
triples and all incident triples of this component.
Each matching assignment violates some one-hot or
star clause, so expansion in assignment indicators
gives the claim in degree linear in the number of
fixed edges plus one. This includes prescriptions
expressed by the default decoding if needed.

Conversely, for a prescription balanced off the
giant, the exact edge indicator lies outside $C_D$.
The sum of all exact prescription indicators is 1
modulo the one-hot equations within the budget,
by multiplying the separate validity indicators.
Thus some balanced prescription survives. All
balanced prescriptions are related by a circulation.
Extend any two at the same vertex of the giant
using (8) and subtract. Translation by that
circulation permutes the bits within each triple,
preserves all one-hot and star axioms as sets
and preserves degree. It carries the two indicators
into one another and preserves $C_D$. This proves
survival for each.

**Survival of the record.** Specialize the pinned
bits of $s$ correctly. For the complementary rows
in Section 4 choose $g-\dim W$ pivot columns outside
$I$, fix every remaining unpinned bit arbitrarily
and sum $G_*$ over the pivot bits in characteristic
two. On the exact edge pins, the equations on $W$
are satisfied by the sampled record, and exactly
one pivot assignment satisfies the rest by (7).
Off the pins the indicator is zero. Thus the sum
equals the surviving edge indicator, including when
there are no pivots. It follows that

$$
                 G_a\equiv G_*\not\equiv0. \tag{10}
$$

Here equivalence concerns the difference. Using
the unreduced sketch for the sample itself would
not have justified this pivot argument.

### Truncated answers

Use the trees for $a$, stopping with answer zero
at the first batch reaching $q$ items, complementing
as needed. A leaf indicator has degree at most $3l_0$
by direct expansion with the fixed default decoding.
For every stopped leaf its indicator times $I_t$
is equivalent to zero. Indeed its items either disagree
with the pins or give an unbalanced nongiant component
by Section 5, so the first edge argument applies.
In particular its indicator times $G_a$ is equivalent
to zero.

Let $P$ evaluate any used true identity after truncation.
Then $\deg P=O(q+1)$ and

$$
                         G_a P\equiv0. \tag{11}
$$

If $r\le T$, partition by the joint leaves of the
at most $r$ truncated trees involved. On a leaf with
no cutoff and $G_a=1$, the original sketch equals $a$
so the answers satisfy the identity. The other leaves
use the stopped indicators above. The degree cost
$O(rl_0)+\deg G_a+O(q+1)$ is $o(N)$.
If $T<r$, the full trees for $a$ have degree $O(T)$
and the identity before truncation vanishes on
$G_a=1$. The change of each answer times $G_a$
is equivalent to zero by partitioning on its own
stopped leaves. Telescope one bounded-length monomial
at a time, within degree $O(T+q)+\deg G_a=o(N)$.
This proves (11). Input violations also satisfy it
by the local implications in Section 2.

## 7. Transfer to explicit PCR

We detail the changes to
[Note 38, Sections 5–6](38-masked-routes.md#5-retaining-enough-free-words-for-field-tables).
The dictionary consists of 1 and the products $V_M$
of basic field table factors in formal monomials $M$,
of size at most $S+1$. The graphs and address factors
of this dictionary are fixed **before** the projections.

Use the same far threshold $\lfloor\delta n/\log n\rfloor$
for a sufficiently small constant $\delta>0$. As there,
replace zeros of address factors by ones and omit
the data coefficients to compare unit ratios by
essential address support. Terms with too many sites
in cliques with zeros die with high probability. Far
surviving pairs have $\Omega(N/\log n)$ nonproportional
open factors. Both conclusions use only trials on
inactive sites with fixed neighbors, unchanged by (3).
In particular no open word has an active neighbor.
For the essential sites of each near ratio and the
bad sites of each surviving term, (4) still bounds
the routes involved by $\xi N$ per set with high
probability, for $\xi$ as small as needed. The sets
are fixed before routing, their middle lists have
size $O(\delta n/\log n)$, and (4) gives an exponential
tail in $N$ as in Note 38. These events and the count
of open words are the additional events used in Section 5.

Write a surviving term as
$a_j(x,\tau)\prod_i v_{ji}(z_i)$ and use units
$U_j(x,\tau)$ omitting the open factors, as there.
The bounds on the degrees of $U_j/U_k$ and $a_j/U_k$
for a near pair hold **in $x$ at every fixed $\tau$**,
at most $3\xi N$ and $6\xi N$. This suffices. For each
fixed $\tau$ impose the linear tests of Note 38 using
only $z$ for contraction. The same open differences
and near relation work at every specialization.
Terms vanishing at a specialization can be retained
with zero coefficient. With $W_s$ now denoting the
span of the $V_M$ times polynomials of degree at most
$s$ in all remaining bits, the resulting tests on
$W_L$, $L=\Theta(N/\log n)$, have the following
properties by that section.

* Passing is preserved from $W_s$ by a polynomial
  multiplier of degree at most $L-s$.
* For degree at most $L$, $Q\equiv0$ makes every
  $V_M Q$ pass, and $Q\not\equiv0$ makes $Q$ fail.

Indeed the two properties follow pointwise in $\tau$,
using a failing specialization for the last assertion.
No sum of probabilities over settings of $\tau$ occurs.

**Relative approximation.** As in
[Note 35, Section 5](35-address-messages.md#5-proof-of-theorem-3)
apply [Pang, Theorem 4.3, v2](https://arxiv.org/pdf/2610.00837v2#page=8)
over $\mathbb F_2$ to the space

$$
 \mathcal I=\{P:\deg P\le D-\deg G_a,\quad G_aP\equiv0\}.
$$

Use ordinary input degree and evaluate products on
the cube. This space, taken as axioms at that budget,
is closed under the required operations, contains
the Boolean equations and excludes 1 by (10).
There are $v'=\Theta(N)$ bits and the individual
Boolean answers $b_Y$ and basic table multipliers
have degree at most $d=C_0(q+1)$ for fixed $C_0$.
Put $b_Y=1$ for tables. Use

$$
 k=\lfloor L/8\rfloor,\quad t'=\lfloor L/(8d)\rfloor,\quad
 \eta=\frac{\sum_{i=0}^{k-d}\binom{v'}i}
                {2\sum_{i=0}^{k}\binom{v'}i}.
$$

Here $\deg G_a=o(L)$,
$k+2t'd+2d\le D-\deg G_a$,
$\deg G_a+k+t'd+d\le L$ and $d\le k/2\le v'/2$.
The ratio is at least
$\tfrac12((k-d+1)/(v'+1))^d=2^{-O(d\log\log n)}$.
Choosing $a_0$ sufficiently small gives
$t'\eta\ge n^{\epsilon/4}$, hence $S(1-\eta)^{t'}<1$.

Use the lists of $1-b_Y$ for the factors of each $M$,
padding an empty list with zero. This supplies $F$
outside $\mathcal I$ of degree at most $k$ and
approximants $P_M$ of degree at most $t'd$, exact
Boolean products on lists of length at most $t'$.
With $J_0=G_a F$ one gets

$$
 J_0\not\equiv0,\qquad
 J_0(P_{MY}-b_YP_M)\equiv0
$$

for every multiplication pair. Indeed each approximant
is a product of one minus linear combinations of its
failures, which satisfy $FP_M(1-b_Y)\in\mathcal I$
for factors in $M$. Compare both products to
$FP_{MY}P_M b_Y$ modulo $\mathcal I$ by telescoping
and Booleanity, within the displayed budget.

Map $M$ linearly to $J_0 P_M V_M$. Each initial line
maps to its truncated evaluation times $J_0$ by exactness
on short lists and passes by (11) and the constant
dictionary term. Linear combinations preserve passing.
At multiplication by $Y$ first multiply the previous
image by its chosen factor, within $L$. For each term
the discrepancy $V_{MY}J_0(P_{MY}-b_Y P_M)$ passes
by the second test property. All required pairs occur
by injectivity of formal multiplication. The last line
maps to $J_0$ and fails. This contradiction proves
Theorem 2.

**Scope.** The dimension bound concerns all dense
parities used for the responses together at a given
$X$. Taking one unrelated space per answer could make
the total rank linear. Basic bounded-degree Boolean
names are still free as in Note 38. The argument does
not prove a logarithmic height threshold for arbitrary
affine restrictions or general bounded-degree tests,
and it does not resolve P versus NP.

## 8. Reproduction

Run from the root with Python 3.10 or later and
assertions enabled. Both programs use the standard
library and the graph generator of Note 38 is reused
in the first program.

```sh
python3 -B research/parity/flow_characters.py
python3 -B research/parity/sketch_replay.py
```

[Character checks](parity/flow_characters.py) use
the actual graph modulo two with 12 directed edges.
Nine anchored closed walks detect 9,966 nongradients
among labels of support at most four. The remaining
three are gradients, including zero. For labels of
support at most two, six distinct equivalent pairs
have their phase relations checked by enumeration.
For all 512 binary functions on a selected pair of
ternary edges, the program verifies inversion and
13,608 nonzero derivative tests with starting offsets,
including the support bound under auxiliary shifts.

The origin example splits its signed star expression
as $L-R$. The bit $[L=0]+[R=2]$ is zero on all 27
legal rows because $L-R=1$. It differs from this
reduced value on 36 rows, including the all-zero
flow with its only defect at the origin. This is
why sampling the unreduced sketch can be misleading.

[Conditional sampling checks](parity/sketch_replay.py)
test the class size argument of Section 1 on every
nonempty subset of the four-bit cube for $g=1,2,3,4$.
They also examine every binary matrix of shape
$3\times5$ with deletion budget two per step. There
are 94,033 image checks after further erasures, and
10,500 matrices where iterating deletes more columns
than taking all initially short combinations once.

On a separate five-cycle with a ten-bit auxiliary
vector and a four-bit sketch, enumeration of all
one-defect inputs gives 96 records. The program checks
13,920 conditional uniformity statements, 5,376
balanced replay events and 23,328 pivot sums. These
tests exercise separate parts of the argument. They
do not establish the asymptotic probability estimates
or constitute a formal verification of the full proof.
