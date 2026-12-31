# Hiding a smaller flow from adaptive address queries

Note 38. Base [fa4eb3da7e274f6bf7894b2b7ee4434e7eefda22](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/fa4eb3da7e274f6bf7894b2b7ee4434e7eefda22).
[Routing checks](parity/masked_routes.py) and
[truncation checks](parity/truncated_probes.py).

## 1. Logarithmic height for local tests

On the four-cell lifts, [Note 37](37-factored-promises.md)
shows that polynomial proofs with extra Boolean outputs
require interaction tree-depth $\Omega(\log\log n)$.
For identities tested locally in the addresses we now get
**$\Theta(\log n)$**. The lower bound even allows all the
raw data to guide adaptive queries. We keep the original
field tables, including the shifts of individual bits.

### Model

Use [Note 36, Section 1](36-output-identities.md#1-count-interactions-in-the-identities).
Here are the conventions needed below.

* The source is the one-hot mod-three system on the
  translation and shear graph of
  [Note 31, Section 5](31-joint-tables.md#5-one-family-at-every-scale)
  on $n$ vertices, the square of a power of two. Use its
  width-three four-cell lift of size $\Theta(n)$. For each
  source clause a two-bit address selects a raw word that
  must satisfy the clause. Consecutive selected occurrences
  must agree. Write $X$ for all raw data and $A$ for the
  addresses. Evaluate original gates honestly.
* Use explicit PCR over $K=\mathbb F_4$, with linear
  combinations, multiplication by one variable, and
  conclusion 1. Count the union of formal monomials after
  collection in all lines, including used axioms, as $S$.
  Include input clause violations, Boolean, complement and
  fourth-power equations, and arbitrary true initial
  identities of bounded monomial length with any number
  of terms. True identities hold on the entire original
  cube with all names evaluated. The clause violations
  are separate premises.
* Basic symbols include the original bits, their
  complements, Boolean names of bounded address degree
  for each fixed $X$, arbitrary field tables of all $X$,
  and field tables on cliques of one bounded-degree graph
  on address sites. Include the bounded-degree occurrence
  links in this graph. The original single-bit shifts are
  then covered. Basic and extra symbols are classified in
  advance.
* Allow arbitrarily many **extra Boolean** names, even of
  both $X,A$ together. Each used true initial identity
  joins all its extra names in one clique, identifying
  complementary names. Let $h$ bound the tree-depth of
  this graph, measured in vertices. Let $r\ge1$ bound the
  number of different extra names per identity. One may
  take $r=\max(1,h)$. Neither bound restricts derived lines.

At each fixed $X$, regard the extra bits as unknowns,
keeping all basics at their given evaluations. We call
the tests **local of width $w$** if, after any fixing of
an identity's extra bits, its failure set in $A$ is a
union of subcubes each fixing at most $w$ address bits.
This includes the case of at most $w$ address bits read
per identity. For a field equation use its full failure
set. Locality for each binary coordinate separately
also suffices, since the two failure sets are united.
There is no locality condition on the data. Identities
without extra bits already hold.

**Theorem 1.** Fix $0<\epsilon<1$. Suppose the tests
are local of width $w$. If

$$
 w^2 4^h\le n^{1-\epsilon},\qquad w\ge1,
$$

then for sufficiently large $n$,

$$
 \log_2 S=\Omega_\epsilon\left(
       \frac{\log^2 n}{\log\log n}\right). \tag{1}
$$

The constants also depend on the fixed basic bounds.
In particular for $w=n^{o(1)}$, polynomial proofs require
$h\ge(1/2-o(1))\log_2 n$. Conversely, at constant $w$
there are polynomial proofs of height $O(\log n)$, even
with written gate definitions alone.

A second formulation gives the result independent of a
particular representation by identities. Suppose that for
each fixed $X$ there are **simultaneous** answers validating
all used true identities for every $A$, each answer
obtainable by a deterministic decision tree of depth at
most $T\ge1$ querying individual address bits. The trees
may depend on $X$ and the proof, with no bound on their
size. Declared truth tables need not be recovered.

**Theorem 2.** Under this response hypothesis, (1) holds if

$$
 T\min(T,r)\le n^{1-\epsilon}. \tag{2}
$$

No locality hypothesis on the tests is needed here.
For example $T\le n^{1/2-\delta}$ suffices at arbitrary
arity, and $T\le n^{1-\delta}$ suffices at bounded arity,
for fixed positive $\delta$ in the respective ranges.

**Deriving Theorem 1.** In
[Note 37, Proposition 3](37-factored-promises.md#4-sharp-order-for-affine-tests)
use coordinate subcubes throughout. Intersections retain
this form. Querying the defining bits of one forbidden
subcube fixes at least one of the opposing bits of every
surviving incompatible subcube. Thus the proof there
actually gives ordinary decision trees with
$T\le\max(1,w^2(4^h-1)/3)$, rounded down, simultaneous
because the same decisions are used on common ancestor
paths. Totality comes from the declared evaluations.
Now $r=O(1+\log n)$, so (2) holds with $\epsilon/2$.
For the upper bound use the private running sums for
successive swaps in
[Note 36, Section 5.2](36-output-identities.md#52-bounded-pathwidth-using-written-gates-only).
Every gate there uses a bounded number of state bits
and selected inputs. Each selected input reads one
address word at fixed $X$. All comparisons between
the different sums are derived. This gives bounded
$w,r$ and the stated height. The same construction has
$T=O(n)$ by reading the whole address array.

## 2. Two scales of projection

A direct substitution of depth-$T$ trees could cost
degree $T$, already too much for the common multiplier
in Note 36. We will make all the trees shallow modulo
low-degree consequences. There are two difficulties.

1. The proof knows $X$. We hide a second, smaller source
   **after** $X$ is fixed. Adding a uniform flow of
   prescribed divergence prevents an adaptive tree from
   following the hidden routes on suitable test inputs.
2. There is no legal input to the smaller source. We
   sample inputs with one defect, and separately prove
   that prefixes invisible to all these samples have
   low-degree contradictions. The defect location need
   not be fixed in advance.

Assume (2) and suppose $\log_2 S\le c\log^2 n/\log\log n$
for a sufficiently small constant $c>0$. Logs are base
two. Set $u=\min(T,r)$, and choose a square of a power
of two $N=\Theta(u n^{\epsilon/2})$. Then

$$
 \Omega(n^{\epsilon/2})\le N=O(\sqrt n),\qquad
 NT/n=O(n^{-\epsilon/2}). \tag{3}
$$

Indeed $u^2\le uT$. Put
$q=\lfloor a\log n/\log\log n\rfloor$ with $a>0$
sufficiently small, chosen before $c$. In particular
$uq=o(N)$.

### 2.1. From the lift to the middle graph

Use the random substitution of
[Note 33, Sections 2–3](33-four-cells.md#2-strategy-and-the-required-substitution)
at its original **constant** patch side. Call the resulting
source graph the middle graph $G$, on $m=\Theta(n)$
vertices. We use these properties.

* The first draw fixes $X$. Each active address reads
  a bounded list of middle edge residues via their one-hot
  bits. Inactive addresses are arbitrary. Every original
  violation vanishes given the local legality of a bounded
  list of middle stars and edges, independently of the
  inactive addresses.
* Each closed neighborhood in the basic address graph
  has probability at least $1/2$ of being entirely inactive.
  The activity indicators depend on boundedly many
  independent switches, with bounded reuse of each switch.

Mark sites independently with probability $1/2$, and sample
an independent uniform word per site. A candidate is a marked
site whose closed neighborhood is inactive and whose
neighbors are unmarked. Open each candidate independently
with probability $\rho=N/n$, leaving its own word free.
All other inactive sites are fixed to their samples. Denote
the open words by $z$. With probability $1-o(1)$ there
are $O(N)$ of them by binomial domination. They are
independent sites of the address graph without active
neighbors. Section 5 explains the choice of $\rho$.

### 2.2. Random routes inside the middle graph

Let $H$ be the same graph family on $N$ vertices. Both
graphs have maximum degree eight, counting incidence,
no loops, and edge expansion at least a constant
$\gamma>0$ by [Note 31, Section 5](31-joint-tables.md#5-one-family-at-every-scale).
Write $\partial$ for divergence over $\mathbb F_3$,
positive at tails. Write $b_G,b_H$ for the unit charges
at the two origins.

Send each vertex of $H$ independently and uniformly to
a vertex of $G$ by a map $\pi$. Collisions are allowed.
For each directed edge of $H$, independently given $\pi$,
take a lazy random walk of length $\ell=O(\log n)$ on
the undirected multigraph $G$, conditioned to go from the
image of its tail to the image of its head. Cross a
particular incident edge with probability $1/16$, and
otherwise stay, assigning the remaining probability to
holding. The transition matrix $P$ is symmetric. We take
$\ell$ large enough that $P^\ell(i,j)\ge1/(2m)$ for
every $i,j$.

Here is a verification of this mixing estimate. For
nonnegative $f$ supported on at most half the vertices,
integrate the edge boundaries of the superlevel sets of
$f^2$. This gives
$\sum_{ij\in E}|f_i^2-f_j^2|\ge\gamma\sum_i f_i^2$.
By Cauchy–Schwarz and $\sum_{ij\in E}(f_i+f_j)^2\le
16\sum_i f_i^2$, the edge energy
$\sum_{ij\in E}(f_i-f_j)^2$ is at least
$(\gamma^2/16)\sum_i f_i^2$. For mean-zero vectors
subtract a median and use the two parts of opposite
sign. Their energies sum to at most the original energy,
and their squared norms sum to at least the original
squared norm. Thus $I-P$ has gap at least $\gamma^2/256$.
All eigenvalues of $P$ are nonnegative by laziness.
Decay on the mean-zero space gives the estimate.

A single route, averaged over its uniform independent
ends, has probability at most twice that of the stationary
walk for any event, by the density ratio
$1/(mP^\ell(i,j))$. In particular, for a set $B$ of
middle edges,

$$
 \Pr[\text{one route meets }B]\le C\ell |B|/m. \tag{4}
$$

Routes for edges forming a matching of $H$ are independent.
A greedy coloring partitions $E(H)$ into at most 15
matchings, also with parallel edges. Consequently for
any fixed $B$ and integer $s\ge1$, the probability that
at least $s$ distinct routed edges meet $B$ is at most

$$
 15\left(\frac{C N\ell |B|}{m j}\right)^j,
 \qquad j=\lceil s/15\rceil . \tag{5}
$$

This follows by choosing $j$ edges in a matching and
using (4), enlarging the constant. With probability
$1-o(1)$ every middle edge sees only boundedly many
distinct routes, by (3), (5) with singleton $B$, and a
union bound. Each middle vertex has boundedly many
preimages as well, by the same union bound using
independent placements. Fix large constant bounds for
these two loads, but do not condition on them yet.

### 2.3. Masking the routes

Write $R$ for the linear routing matrix, one column per
edge of $H$, counting signed traversals modulo three.
Self-intersections, holding and cancellation are allowed.
Write $\pi_*$ for addition over fibers. Telescoping gives
$\partial R=\pi_*\partial$. Independently given the
placements and routes choose a uniform offset $B_0$
among middle flows with

$$
 \partial B_0=b_G-\pi_* b_H .
$$

This affine space is nonempty since the sum is zero
and $G$ is connected, as can be seen by routing on
a spanning tree. For small edge residues $y$, put

$$
 Y=B_0+Ry . \tag{6}
$$

Use $Y$ as the middle residues for the active addresses.
Encode $y$ by three bits per edge, denoted collectively
by $x$, decoding invalid triples to residue zero.
Under the load bounds each active word has bounded degree
in $x$. Local legality in $G$ follows from the equations
of $H$ at the preimages by (6). In particular each
original violation vanishes under a bounded collection
of small one-hot and star constraints, since both loads
are bounded. This suffices even where multiple routes
overlap.

## 3. What an adaptive tree can see

Fix the first draw up through the choice of candidates,
before opening them or sampling their values. Choose the
simultaneous response trees for this $X$. They are fixed
before all the randomness of the second projection. Each
tree has depth at most $T$. To answer one question, expose

* for an active site, the residues of all small edges
  whose routes meet the bounded middle edge list of
  that site, even if a coefficient cancels,
* for an open site, its word,
* nothing new at other sites.

Record only distinct items, meaning small edge residues
and open words. The projected tree can use a fixed order
inside each batch and cache old answers. Under the load
bounds one batch has at most a constant $b_0$ items.

Call a partial transcript **extendible** if the small
residues it records are consistent with some full $y$
satisfying

$$
 \partial y=b_H-\mathbf 1_v \tag{7}
$$

for some vertex $v$ of $H$, where $\mathbf 1_v$ is unit
charge at $v$. Open words are unrestricted. Repeated
queries always use their cached values.

**Lemma 3.** With probability $1-o(1)$ the load bounds
hold and no response tree has an extendible transcript
reaching $q$ items.

**Proof.** First fix $v$ and sample $y$ uniformly from
(7), independently of the placement and routes. Sample
the open words uniformly. Given $\pi,R,y$, translation
by $Ry$ maps the entire affine space for $B_0$
bijectively onto the space of middle flows with divergence

$$
 b_G-\mathbf 1_{\pi(v)} .
$$

Thus conditional on $\pi(v)$ the middle flow $Y$ is
independent of the placements of all other vertices and
of the routes. All inactive address values are uniform,
independent of the opening coins. In particular, conditional
on $\pi(v)$, the **actual query sequence** on this sample
reveals no further information about the routes or coins.
This refers to queries in the original response tree,
which sees only address answers. The auxiliary list of
items exposed to evaluate them is private to the analysis.

The query sequence determines a set of $O(T)$ middle
edges and at most $T$ candidate sites. The chance of
opening at least $q/2$ of these sites is at most
$(C T\rho/\lceil q/2\rceil)^{\lceil q/2\rceil}$.
For at least $q/2$ distinct routes to be seen we may
ignore up to eight edges incident to $v$ and apply (5)
to the rest, since their endpoints are still independent
and uniform given $\pi(v)$. By (3), $N\ell T/m$ is
$O(n^{-\epsilon/2}\log n)$. The probability of reaching
$q$ items on the sampled input is therefore at most
$n^{-\Omega_\epsilon(q)}$. No union bound over the
possible answer strings of length $T$ is involved.

Now fix a projection with the load bounds. If there is
an extendible first crossing of $q$ items, choose a
witness $v$. The entire prefix through the crossing
uses at most $q+b_0$ items. Under (7) the probability
of matching its specified edge residues is at least
$3^{-k}$ for $k$ such residues, by uniformity on an
affine space and linear projection. The specified open
words each cost a factor $1/4$. Thus the chance of
replaying the prefix with this $v$ is at least
$4^{-(q+b_0)}$. The bound for the existence of a
crossing on a good-load projection is at most

$$
 N\,4^{q+b_0} n^{-\Omega_\epsilon(q)}
$$

per tree, by averaging and summing over $v$. This step
charges only the **first** crossing.

There are at most $O(S+S^2)$ relevant extra names.
Used initial monomials have bounded length, multiplication
on nonzero lines has at most $S^2$ different monomial
pairs, and a linear combination introduces no new
monomial. A name absent from the true identities may
also simply be answered by zero with the corresponding
complement. The union bound succeeds by choosing $c$
sufficiently small relative to $a,\epsilon$. This proves
the lemma.

## 4. Paying for the discarded branches

Let $C_D$ be the binary degree-$D$ polynomial calculus
consequence space of the one-hot system on $H$, extended
to $K$ when needed. Take $D=\Theta(N)$ below refutation
degree by [Note 31, Section 5](31-joint-tables.md#5-one-family-at-every-scale).
In particular $1\notin C_D$. Use multilinear polynomials
on the Boolean cube, with multiplication within the
degree budget. Write $Q\equiv0$ if $\deg Q\le D$ and
$Q(x,z_0)\in C_D$ for every setting $z_0$ of the open
words. This condition is closed under addition and
multiplication within degree. By Section 2 all projected
input violations satisfy it. Indeed a function vanishing
under a bounded collection of local clauses on boundedly
many bits can be expanded in assignment indicators, each
nonzero summand a multiple of a violated clause.

**Lemma 4.** A transcript fixing $k=o(N)$ small edge
residues that is not extendible has an indicator in
$C_D$, with a derivation using degree $O(k+1)$.
Extra conditions on open words preserve $\equiv0$
within degree.

**Proof.** Delete the fixed edges of $H$ and subtract
their divergence from the required charges. In each
remaining component the only obstruction to solving the
unfixed edge equations is the sum of residual charges,
by the spanning tree calculation. There is a component
larger than $N/2$. Otherwise expansion summed over
components gives $\gamma N\le 2k$. Every other component
has at most $k/\gamma$ vertices by its boundary. If all
these smaller components had zero residual sum, the
remaining total 1 could be removed at any vertex $v$
of the large component, giving (7). Thus some small
component has nonzero residual sum.

Enumerate the bits on all edges incident to that component
and on the fixed edges, in total $O(k+1)$ bits. Every
assignment matching the transcript under our decoding
violates a one-hot clause or a star clause there, including
the one-hot tests on all fixed edges. Expand the indicator
on these bits in complete assignment indicators. Each
summand follows by multiplying a violated clause by
the missing literals, within the stated degree. This
also handles the default decoding of invalid triples.

**Truncate.** Stop a tree just after the first batch
reaching $q$ items and return zero there, complementing
as needed. Return its original answer if it finishes
earlier. On the full $x,z$ cube each resulting Boolean
answer has degree at most $3(q+b_0)$ by expansion in
leaf indicators. Lemmas 3 and 4 say that every stopped
leaf has indicator equivalent to zero. This last assertion
alone would not justify substituting the answers into
arbitrarily large identities. We use the two cases in (2).

* If $r\le T$, take one used true identity after
  substitution. Its polynomial $P$ has degree $O(q+1)$
  since monomial length is bounded, all individual basic
  factors have bounded degree after projection, and
  complements are respected. Partition by running the
  truncated trees for all its extra names. A joint leaf
  has indicator of degree $O(r(q+b_0))=o(N)$. If no tree
  stopped early, $P$ vanishes there by the response
  hypothesis on the full address cube. Otherwise the
  indicator is a product including a stopped indicator.
  In both cases its product with $P$ satisfies $\equiv0$.
  Sum over the partition.
* If $T<r$, even the full projected trees have degree
  $O(T)$ since every query uses a bounded batch.
  Each answer changes by a polynomial equivalent to
  zero, as seen by expanding the change on the stopped
  leaves and multiplying by the full answer. Telescope
  separately in each bounded-length monomial. The total
  degree used is $O(T+q)=o(N)$ and there is no arity
  cost. The untruncated evaluations satisfy every
  identity exactly.

Thus every used true identity now satisfies $\equiv0$
in degree $O(q+1)$, possibly via consequences computed
using a higher degree below $D$. It need no longer
vanish identically. This is sufficient in Section 6.

## 5. Retaining enough free words for field tables

For each formal monomial $M$ put the product $V_M$ of
its basic field table factors in a dictionary, and add 1.
There are at most $S+1$ entries. Each has the form
$d(X)\prod_Q f_Q(A_Q)$ for cliques $Q$ of the basic
address graph. We verify the parameters for the tests of
[Note 33, Sections 4–5](33-four-cells.md#4-isolating-address-sites-for-products-of-local-functions).
Using a threshold proportional just to $N$ in the
original address space could leave too few differences
after opening with probability $\rho$.

Fix a small $\xi>0$. We will bound degrees of ratios
by $6\xi N$, and choose $20\xi N\le D$. Put

$$
 J=\lfloor\delta n/\log n\rfloor
$$

for a sufficiently small constant $\delta>0$ depending
on $\xi$. For a dictionary term $j$ let $Z_j$ be the
union of cliques of factors having a zero entry. Replace
zeros by ones and omit $d(X)$ to get a unit $V_j^*$ on
the original addresses. A pair is far if $V_j^*/V_k^*$
depends essentially on at least $J$ sites. All these
sets and pairs are determined **before** the projections.

With probability $1-o(1)$ all the following hold.

1. Every surviving term has $|Z_j|<J/4$.
2. Each surviving far pair has projectively different
   factors on at least $m_*=\lfloor\beta N/\log n\rfloor$
   open words for a constant $\beta>0$.
3. For each nonfar pair the sites of essential dependence
   of its ratio, and for each term with $|Z_j|<J/4$
   its set $Z_j$, individually involve fewer than
   $\xi N$ small edge variables through their active sites.

For part 1 use a linear number in $J$ of disjoint local
trials as in Note 33. A factor with a zero has probability
bounded below of its clique being entirely inactive,
unmarked, and sampled at that zero. Take distinct cliques,
of which there are $\Omega(J)$ if $|Z_j|\ge J/4$.
Bounded address degree and bounded switch reuse let us
greedily retain a constant fraction with disjoint
underlying random choices. The probability of survival
is $\exp(-\Omega(J))$.

For part 2 take at least $J/2$ essential sites outside
the two bad sets. At each such site choose values of
the neighbors witnessing a nonconstant ratio as the site
varies. Such a witness depends only on the neighbors,
since factors not involving the site cancel when comparing
two values there. With probability at least a constant
times $\rho$ the site is a candidate, the neighbors have
these sampled values, and the site is open. The two
resulting single-word factors are nonproportional for
surviving terms. Again a constant fraction of the trials
can be taken independent. The lower tail is
$\exp(-\Omega(J\rho))$ for sufficiently small $\beta$,
for example by applying Markov's inequality to $2^{-Z}$
for the success count $Z$.

For part 3 condition just on the first substitution.
Each specified set of at most $J$ sites consults
$O(J)$ middle edges through its active sites. Apply
(5) with $s=\lceil\xi N\rceil$ to those middle edges.
The base in (5) is $O(\delta/\xi)$, which can be made
less than $1/2$. This gives failure probability
$\exp(-\Omega_\xi(N))$. All three estimates allow the
union bound over the dictionary and its pairs. They
hold simultaneously with the load bounds, the open
word count and Lemma 3. Fix such a projection.

Write a surviving term as

$$
 V_j=a_j(x)\prod_{i\ {\rm open}} v_{ji}(z_i).
$$

All open factors are nonzero vectors. Define $U_j(x)$
to be the product of the modified address factors meeting
no open site, after substitution. Each $U_j$ is a unit.
For nonfar $j,k$, setting open words to constants in
$V_j^*/V_k^*$ gives $U_j/U_k$ up to a nonzero scalar,
since open sites have no active neighbors. Restoring
zeros for $a_j$ costs only functions on $Z_j$ and
the data coefficient is scalar. Each small edge uses
three bits, so part 3 yields

$$
 \deg(U_j/U_k)\le 3\xi N,\qquad
 \deg(a_j/U_k)\le 6\xi N. \tag{8}
$$

### Linear tests

Let $W_s$ be the span of dictionary terms with polynomial
coefficients of degree at most $s$ on $x,z$. Take
$r_0=\lfloor m_*/128\rfloor$, $L=\lfloor r_0/64\rfloor$.
Thus $L=\Theta(N/\log n)$. The following properties are
the ones needed from Note 33.

* There is a linear test condition on $W_L$. If $P\in W_s$
  passes, then $BP$ passes whenever $s+\deg B\le L$
  for a polynomial multiplier $B$.
* For $\deg Q\le L$ with $Q\equiv0$, each $V_j Q$ passes.
  For $\deg Q\le L$ with $Q\not\equiv0$, $Q$ itself fails.

For clarity, impose $\phi(P)/U_k\in C_D$ for product
functionals $\phi$ on open words hitting at least one
member of each far pair in at least $r_0$ positions,
for each center $k$ hit in at most $L$ positions.
A local hit means annihilating the term's vector there.
Only centers can contribute. Such functionals span, and
changing at most $L$ positions in a test with center $k$
gives a linear combination of tests with every new
center nonfar from $k$. This is
[Note 30, Lemma 2](30-unlimited-switches.md#4-restoring-product-tests)
with its difference parameter $m=8m_*$. Its tail bounds
are $\exp(-\Omega(m_*))$ and $\log S=o(m_*)$.

Thus a multiplier monomial changes at most its degree
many local functionals. After restoring the tests one
can change denominators by (8), as in
[Note 33, Section 5.1](33-four-cells.md#51-test-spaces).
The degree sum is at most $9\xi N+2L\le D$. This proves
preservation. Contracting $V_j Q$ directly gives the
second assertion for $Q\equiv0$, again by (8).
Conversely, if a specialization of $Q$ lies outside
$C_D$, spanning gives such a contraction, and its
nonzero value makes the constant term a center since
$\deg Q\le L$. This proves the test properties.

## 6. The monomial count

Use the Boolean approximation of
[Note 36, Section 4.2](36-output-identities.md#42-applying-the-four-cell-tests)
with the truncated values. Write $b_Y$ for the Boolean
answer to a Boolean symbol and 1 for a field table.
All $b_Y$ and all individual basic table multipliers
have degree at most $d=C_0(q+1)$ for a sufficiently
large fixed integer $C_0$. The total number of bits
$v$ of $x,z$ is $\Theta(N)$. Set

$$
 k=\lfloor L/8\rfloor,\quad t=\lfloor L/(8d)\rfloor,\quad
 \lambda=\frac{\sum_{i=0}^{k-d}\binom vi}
                   {2\sum_{i=0}^{k}\binom vi}.
$$

We have $d\le k/2$, $k\le v$, $k+2td+2d\le D$ and
$k+td+d\le L$. Now

$$
 \lambda\ge\tfrac12((k-d+1)/(v+1))^d
 \ge 2^{-O(d\log\log n)}.
$$

By (3), choosing $a$ sufficiently small makes
$t\lambda\ge n^{\epsilon/4}$ for large $n$. Therefore
$S(1-\lambda)^t<1$. This explains the scale of $q$
and why we reduced the number of open words.

Apply [Pang, Theorem 4.3, v2](https://arxiv.org/pdf/2610.00837v2#page=8)
over $\mathbb F_2$ with the degree-$D$ space specified
by $\equiv0$, before scalar extension. As in Note 36,
one may take all members of this space before Boolean
reduction as degree-bounded axioms, since it is closed
under the required operations and excludes 1. Use one
list of Boolean failures $1-b_Y$ per monomial $M$,
padding an empty list with zero. This supplies a common
$F\not\equiv0$ of degree at most $k$ and approximants
$P_M$ of degree at most $td$ such that

$$
 FP_M(1-b_Y)\equiv0\quad(Y\text{ in }M),\qquad
 F(P_{MY}-b_Y P_M)\equiv0
$$

for every multiplication pair. For the second assertion
each approximant is a product of $t$ factors one minus
a linear combination of its failures. Compare both
sides to $FP_{MY}P_M b_Y$ by telescoping the products,
using the first assertion and Booleanity within degree
$k+2td+2d$. Take exact Boolean products on short lists,
including $P_1=1$, since they fit by padding with ones.

Map each formal $M$ linearly to $FP_M V_M$. Initial
lines map to $F$ times their evaluations since $t$
exceeds the initial length bound. By Sections 2 and 4
those evaluations are equivalent to zero and have
degree $O(q+1)$. Their products with $F$ therefore pass
by the test for the constant dictionary term. Linear
combinations preserve passing. For multiplication by $Y$
first multiply the old image by its chosen value, of
degree at most $d$, within $L$. The discrepancy for
each monomial is

$$
 V_{MY}\,F(P_{MY}-b_Y P_M),
$$

which passes by the other dictionary tests. All the
required pairs occur by injectivity of formal monomial
multiplication. The conclusion maps to $F$ and fails.
This proves Theorem 2.

**Scope.** The new step uses queries to individual
address bits. A global address parity is one affine
question but may require all these queries. In particular
the general bounded-degree tests of Note 37 need not
satisfy the local hypothesis. The gap for unrestricted
true identities remains. Even in the local case the
leading constant in the height threshold is undetermined,
and (1) is superpolynomial without being exponential in
$n$. These are results about a specified proof system
and do not resolve P versus NP.

## 7. Reproduction

Run from the root with Python 3.10 or later and assertions
enabled. Only the standard library is needed.

```sh
python3 -B research/parity/masked_routes.py
python3 -B research/parity/truncated_probes.py
```

[Routing checks](parity/masked_routes.py) compute exact
conditioned probabilities of hitting each individual
edge on the actual graphs of orders 4 and 16. The first
lengths meeting the mixing test are 4 and 9 respectively.
A separate toy example routes a triangle into a triangle
with an extra parallel edge. It allows coincidences of
endpoints, reverse paths and signed cancellations.
The script checks divergence on all small assignments
and 15,552 uniform flow laws for one-defect inputs.
Using only the first available offset instead produces
nine distinct lists of adaptive answers even at defect
image zero.

[Truncation checks](parity/truncated_probes.py) compare
the residual sums criterion to exhaustive completion
on all 4,096 partial assignments on $K_4$. Of these
2,034 have no one-defect completion. In the triangle
example, across 1,944 projections and a particular
adaptive tree with threshold three, 708 projections
have no extendible crossing. In 42 of these some
branches still get truncated. For identity routes
and zero offset, take two names with complementary
answers and truncate each independently to zero at
the threshold. The equation that they sum to one
then fails on 192 of 2,048 Boolean rows, all covered
by violated clauses. This tests the distinction
between equality on the whole cube and equality
modulo consequences.

The small enumerations test the ingredients separately.
They do not construct the full asymptotic projection,
prove the probability bounds or check a complete PCR
refutation on the lifts.
