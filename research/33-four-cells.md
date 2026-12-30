# Four cells defeat data-only reconstruction

Note 33. Base [dffb742d08f214294f3f89294a75eba1ae4c9144](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/dffb742d08f214294f3f89294a75eba1ae4c9144).
[Flow and row checks](parity/four_rows.py),
[grid routing](parity/patch_routes.py) and
[isolation checks](parity/isolated_checks.py).

## 1. A separation on the same sources

[Note 32](32-data-only.md) gives cubic-size, bounded-degree
refutations on the two-cell lift using only Boolean gates on
the data. What happens when we double the number of cells?
On the same mod-three sources we get an exponential lower bound,
even if the data functions are supplied for free.

Take the graph of [Note 31, Section 5](31-joint-tables.md#5-one-family-at-every-scale)
on $n=m^2$ vertices, $m$ a power of two, and its one-hot ternary
edge indicators and forbidden star clauses. Use precisely its
four-cell lift, of width at most three and size $\Theta(n)$.
Each source clause is a **site** with a two-bit address and
four raw words. The selected word, before signs, must satisfy
the clause after signs are applied. Consecutive occurrences of
one indicator in the source must agree at the selected positions.
The lift has separate circuits for address indicators and pair
flags on one side and the signed ORs within cells on the other.
There are no mixed gate outputs. Write $X$ for all raw bits and
$A$ for all address bits.

**Theorem 1.** Over $K=\mathbb F_4$, explicit PCR requires
$2^{\Omega(n)}$ distinct monomials on this family, with all
the following permissions together.

* Allow arbitrary field-valued tables of **all of $X$**.
* Allow arbitrary field-valued tables of the addresses in any
  clique of one graph $G$ of fixed maximum degree on the sites.
  The proof may choose $G$. No geometric locality is required.
* Allow the shifts $x+\omega$ on **every** original bit, with
  $\omega^2+\omega+1=0$. Allow arbitrary Boolean names of bounded
  degree on original bits. Even arbitrary Boolean tables whose
  degree in $A$ is bounded for each fixed $X$ are allowed.
* Allow any bounded-monomial-length initial identities on these
  symbols true on the whole original cube under their declared
  meanings. Their number of terms is unrestricted. In particular
  all data-only bounded-fan-in Boolean circuits can be named
  gate by gate, with their ordinary definitions.

The estimate is uniform for fixed degree and length bounds.
We can include in $G$ all pairs of sites joined by occurrence
links, increasing its degree only by a constant since the
source width is at most eight. Each original shift is then a
data function or a clique function on honest gate values.
Boolean names can in particular give the actual selected bits.
The restriction concerns field-valued tables.

As in Note 31, take Boolean and formal complement equations,
falsifying monomials of clauses and fourth-power equations over
$K$. Use linear combinations and multiplication by one variable
at a time in the ordinary polynomial ring, with no restrictions
on degree, switching or sharing. Derive 1. Count the union of
formal monomials after collection, including used axioms.
Symbols are fixed functions of the original bits even if an
identity defining them is unused. We count neither the description
length of the free tables nor the cost of checking true identities.
The lower bound holds already for the monomial count.

**A quantitative statement.** Evaluate on independent $X,A$
with all original gates filled honestly. Classify each symbol
once as either a Boolean factor of bounded address degree for
fixed data, or a table. Take all original bits in the first
class. The next assertion permits *arbitrary* tables in the
second class. For a table function $V$ put

$$
 R_G(V)=\min\left\{s:\quad
 V(X,A)=\sum_{j=1}^s d_j(X)\prod_Q f_{j,Q}(A_Q)
 \right\}, \tag{1}
$$

where $Q$ ranges over cliques of $G$. The factors are arbitrary
$K$-valued functions of the indicated inputs alone. For a proof
monomial $M$ let $V_M$ be the product of its table factors,
with multiplicities. Let $B$ be the maximum of 1, all $R_G(V_M)$
and the ranks of all used individual table symbols. If $S$ is
the monomial count then

$$
 \log_2 S+\log_2 B=\Omega(n). \tag{2}
$$

Here and below count multipliers used on nonzero lines, omitting
vacuous products with zero. Each such multiplier divides some
occurring monomial. If necessary include the number of distinct
multipliers in the dictionary count. It is at most $S^2$ by
formal multiplication pairs.

For instance allow additional arbitrary tables of the data and
subsets of address sites. If the union of these subsets within
each single monomial has size at most $k$, then $B\le4^k$ by
expanding on those addresses. Thus $\log_2 S+k=\Omega(n)$.
Section 6 gives polynomial proofs using $O(n)$ such tables,
each reading just one site and one raw bit.

The lower bound does not cover **both** completely unrestricted
address tables and completely unrestricted data tables. For a
short proof with both, (2) forces exponential complexity in (1)
on the address side for every fixed degree bound, even after
the graph is chosen to help the proof. This is a result about
proof systems, with no separation of P and NP.

## 2. Strategy and the required substitution

We put a smaller copy of the mod-three system inside the given
graph. In the lower bound we **fix the whole raw array**.
This makes every data-only table a scalar. The main difficulty
is that the addresses themselves can carry phases. The array
will admit many different ways of hiding the smaller system,
as the array varies. We choose it after seeing the proof.

Let $L_0$ be a sufficiently large constant power of two, fixed
below. Write $t=m/L_0$, $n_0=t^2$ and take $m$ large enough
that $t\ge2$. Use the graph of Note 31 modulo $t$ as the coarse
source. Let $x$ be its one-hot bits and $C_D$ the space of
degree-$D$ polynomial-calculus consequences over $\mathbb F_2$,
extended to $K$. Use the multilinear convention of
[Note 30, Section 2](30-unlimited-switches.md#2-a-two-cell-lift).
By the character and expansion proofs of Note 31, there is
$D=\Theta(n_0)$ with $1\notin C_D$. In particular multiplication
of an element by another polynomial is safe when the sum of
degrees stays within $D$.

We will construct a random choice of data and a set of active
address sites with the following properties. Put $\Delta=\max\deg G$,
after adjoining any desired occurrence links.

1. For each outcome, each active address is assigned a Boolean
   function of at most $d_0$ coarse bits, for a constant $d_0$.
   Every inactive address can be left completely arbitrary.
   Compute all original gates honestly.
2. Every lifted violation after this substitution depends on
   boundedly many coarse bits and is zero whenever a bounded
   list of corresponding coarse clauses holds, irrespective
   of inactive addresses. For every fixed setting of the inactive
   addresses it therefore belongs to $C_D$.
   For this last implication expand in assignment indicators
   on the union of the supports including the premises. Each
   nonzero indicator is a multiple of a violated coarse clause.
3. For each set of at most $\Delta+1$ sites, with probability
   at least $1/2$ **all are inactive**. The activity events
   are functions of independent random choices. Each event
   uses a bounded number of choices and each choice enters
   only boundedly many such events. These bounds may depend
   on $\Delta$ but not on $t$.

All three requirements concern the same distribution. Properties
1 and 2 alone would suffice for a degree argument. Property 3 lets
us compare products of arbitrarily many overlapping local tables.

## 3. Routing a sparse mod-three flow inside the given graph

Orient incidence positively at tails. In this construction a wire
carries 0 or 1 in its designated direction. A unit going against
a physical edge orientation contributes residue $-1$ on that edge.
We describe local assignments on legal coarse stars. The rules
will be made total on all inputs. There is no assumption of a
globally satisfying assignment.

### 3.1. A trivalent network for one coarse star

Represent a coarse edge by two wires, one forward for residue 1
and one backward for residue 2. At a coarse vertex of charge
$q_v\in\{0,1\}$, introduce a conceptual bit $s_u$ for each legal
tuple $u$ at the star. The actual tuple selects exactly one bit.
For each nonzero digit of $u$ make a port carrying $s_u$, signed
according to the direction of that digit wire at this vertex.
When $q_v=1$ include also an incoming port carrying $s_u$.
Thus for each $u$ the list of port signs $\gamma_j\in\{1,-1\}$
sums to zero modulo three.

Realize each such list by a path of vertices with one external
port per vertex. After port $j$ the signed flow on the link
to the next vertex is

$$
 h_j s_u,\qquad h_j=-\sum_{i\le j}\gamma_i\pmod3 .
$$

Omit zero links, orient a coefficient 2 backwards, and omit
an empty list. Since $h_0=h_{\rm last}=0$, each vertex has
degree at most three, net flow zero and at most two local states.
The construction only needs the assignment for $s_u=0,1$.
It need not force all disconnected pieces of a list to agree.

For each incidence and each nonzero digit aggregate the ports
for that digit by a binary tree, reversing the tree for inputs.
The possible child pairs are $00,10,01$ since the tuples are
disjoint. The parent carries their sum. For the charge-one star
use an extra tree splitting a single unit among the selected
tuple ports. Its supply vertex of degree one has net flow 1.
The degree of a coarse star is at least four, so both nonzero
digits occur at each incidence. A one-leaf tree can be a wire.
Use private intermediate vertices on wires if needed to keep
endpoints distinct. This is a bounded network per patch with
at most three local states per vertex, and only the supply
vertex has nonzero charge.

On a legal star the external digit wires have exactly their
required values. Both ends of a coarse edge give the same pair
whenever the edge is one-hot and the endpoint stars are legal.
All signals are tables of a bounded number of coarse bits.

### 3.2. Independently switched copies

Choose an integer $p\ge4(\Delta+1)$. For every vertex of the
trivalent network make $p$ copies. Independently and uniformly
select one copy per vertex. Replace each directed wire $v\to w$
by $p^2$ possible connections from copies of $v$ to copies of $w$.
At each copy's port use a private binary tree with $p$ leaves
to distribute to the opposite copies or to collect from them.
The resulting graph still has degree at most three. For every
external coarse edge there are now $M=2p^2$ connections between
patches. The choice of copies **never changes the layout**.

Only the connection between the two selected copies can carry
the old bit. Activate the paths to this connection in the
two port trees and use zero elsewhere. A selected copy retains
its old states. On a used port-tree path only the zero state and
one specified through state are needed for fixed choices. A
copy, a tree vertex, or a wire segment is used with probability
at most $1/p$, because using it requires a specified copy at
one endpoint. Count a possible through path as used even when
its bit happens to be zero. The charge is now at the selected
copy of the supply. We move it back in Section 3.4.

### 3.3. Physical layout

Here are explicit routing details. They matter since changing the
graph or adding crossover constraints could change the formulas.
Write every fine point as

$$
 (L_0 x+a,L_0 y+b),\qquad 0\le a,b<L_0 .
$$

One square patch corresponds to each coarse point $(x,y)$.
The four coarse maps are the translations in each coordinate
and the shears $(x+3y,y)$ and $(x,y+3x)$.
Only nonloop coarse arcs need connections. Keep parallel arcs
and generators separate. Internal grid segments use fine
translation edges. For each nonloop coarse arc use the
following $M$ terminals, $1\le s\le M$, in patch coordinates.
A segment may be traversed backwards.

* Across the horizontal seam use the step from $(L_0-1,10M+s)$
  to $(0,10M+s)$ in the next patch. Continue horizontally
  to columns $L_0-3-s$ and $2+s$ on the respective sides.
* Across the vertical seam use column $2M+3s$. Continue down
  from the top of the tail patch. In the head patch move one
  step right at height 0, then up.
* For the first shear take $(6M+s,5M)$ to $(21M+s,5M)$
  in the target patch.
* For the other shear take $(9M+3s,6M)$ to
  $(9M+3s,6M+3(9M+3s))$ in the target patch. Move the
  lower endpoint one step right before going up.

The shear formulas follow by substituting the fine coordinates.
No offset wraps into another patch. The terminal columns used
for vertical runs are all distinct. Place the local network
vertices at height $50M$, centers in columns $30M+4j$ for
consecutive positive integers $j$. For their at most three
ports go up in the center column and in its two neighboring
columns, using one horizontal step at the center height for
each side port. These columns are private and avoid all terminal
columns for large enough $L_0$.

Each remaining connection within a patch now joins two such
vertical runs. Assign it a private horizontal row above $51M$,
join on that row and stop both runs there. A top terminal runs
down to its row. All other terminals and ports run up. If $P$
and $W$ bound the vertex and within-patch connection counts
after copying, $L_0>100M+4P+W+10$ suffices. These are constants
since the original degree, truth tables and $p$ are fixed.
The same $L_0$ works at all coarse sizes and near deleted loops.

No two wires share a grid edge. At a crossing there are only
two through signals. Indeed the vertical columns are private,
the long horizontal rows are private or distinct seam stubs on
opposite sides, and the short stubs at a common height are
disjoint. No through wire passes a network vertex. This allows
even a crossing of two segments belonging to the same signal.
The four binary pairs are enough. Every fine vertex consequently
has at most four possible incident residue tuples, for fixed
switch choices. At a trivalent network vertex we use its listed
states, not all bit combinations. The other fine edges carry zero.

### 3.4. Returning to the original charge and clauses

Add a fixed unit flow from the fine origin to the chosen supply
vertex along any grid path inside the origin patch. This depends
on switch choices only. It adds charge 1 at the origin and
subtracts 1 at the supply. Translate the local lists by these
edge offsets modulo three, also where the path overlaps a wire.
This bijective translation does not enlarge any list. All listed
states now satisfy the required fine star equation.

For each fine edge, list its possible ternary values using the
wire bit and offset, a singleton when unused. At each fine
vertex use the list just constructed, a singleton if no signal
there is used. Convert a listed edge value to the three one-hot
bits. Recall that source clauses are the one-hot tests on an
edge and negative clauses forbidding the illegal tuples at a
vertex. For each clause project the appropriate list to its
positions **before signs** and write those words in its raw
cells, repeating the first to fill four slots. Every cell
satisfies its clause. Declare the site active if the projected
list is nonconstant.

To assign an active address on $x$, evaluate the appropriate
local state or edge bit and choose a slot carrying its projection.
Use an arbitrary default, such as slot zero, on invalid local
inputs. For a wire joining patches one may use the tail's rule
for its value throughout. On locally legal inputs the rules
agree. Each choice uses boundedly many coarse bits, even at a
crossing. At every inactive site **all** choices give the same
word. Hence only consistency violations can remain after honest
gate evaluation. They vanish whenever the coarse one-hot and
star clauses for the bounded number of involved patches hold,
since the fine edge value agrees at both ends. This verifies
properties 1 and 2. In particular no condition is imposed on
the arbitrary inactive addresses by the proof of local legality.

The probability of activity is at most $2/p$ by the two possible
through signals, or $1/p$ at a network vertex. The offset alone
cannot make a site active. A union bound gives property 3 for
sets of at most $\Delta+1$ sites. The dependence assertion
holds because patch size, generator count, site count per
vertex and path lengths in the layout are bounded independently
of $t$. No signal is propagated through an unbounded sequence
of copy choices. Usage of a connection is decided by its two
endpoints, and the offset uses only the choice at the supply.
This finishes the substitution.

## 4. Isolating address sites for products of local functions

The factors in (1) can overlap. We give the replacement for
the independent-cell selection in
[Note 30, Section 3](30-unlimited-switches.md#3-separating-a-dictionary-of-products).
It is important that only $d_j(X)$ can read the switches via $X$.
The address factors are fixed **before** drawing the switches.

Consider a dictionary of at most $2^{\epsilon n_0}$ terms
$T=d(X)\prod_Q f_Q(A_Q)$, including 1. Drop identically zero
factors by discarding their terms. Absorb constants and combine
repeated factors on a clique. Replace each zero entry of each
address factor by 1, obtaining a nowhere-zero address function
$T^*$ by multiplying these modified factors, *omitting* $d$.
Let $Z(T)$ be the union of cliques whose original factor has
a zero. Call two terms far if $T^*/U^*$ depends essentially
on at least $h$ address sites. Here $h=\lfloor\delta n_0\rfloor$
for a sufficiently small fixed $\delta>0$. Essential dependence
means that changing that word alone can change the function.
For a site $i$ the ratio between any two settings of its word
depends only on its closed neighborhood $N[i]$ in $G$.

Draw the switches. Independently mark sites with fair bits
and sample one uniform two-bit word per site. Leave $i$ free if
all of $N[i]$ are inactive, $i$ is marked and all its neighbors
are unmarked. Fix every other inactive site to its sample.
Call the free words $z$. They form an independent set with no
active neighbors. Thus a surviving term has the form

$$
 T_j(x,z)=a_j(x)\prod_{i\ {\rm free}}v_{ji}(z_i).
$$

All free factors here are nonzero vectors. Drop terms vanishing
identically. The choices can be made so that simultaneously

1. every surviving term has $|Z(T)|<h/4$,
2. every surviving far pair has projectively different free
   factors at at least $\beta n_0$ positions for a fixed $\beta>0$.

**Proof.** Each bad clique in a term has probability bounded
below by a positive constant of being entirely inactive,
unmarked, and fixed to an input giving zero. Indeed its size
is at most $\Delta+1$ and property 3 applies. This kills the term.
If the union of bad cliques has size at least $h/4$, there
are $\Omega(h)$ such cliques. From these events one can
greedily extract $\Omega(h)$ independent ones. Each event
examines a bounded number of independent underlying choices
and each choice is used by only boundedly many events since
a vertex lies in at most $2^\Delta$ cliques. Survival has
probability $\exp(-\Omega(n_0))$.

For a far pair with both bad sets small, take the at least $h/2$
essential sites outside both sets. For each such site choose
neighbor values witnessing a change in the ratio there.
With probability bounded below all of $N[i]$ are inactive,
$i$ is marked, and all its neighbors are unmarked and fixed
to just those values. At $i$ no incident factor of either term
had a zero. The two free factors are therefore projectively
different if both terms survive. Once more a linear number
of these events use disjoint underlying choices. A lower-tail
bound for independent indicators gives at least $\beta n_0$
successes except with probability $\exp(-\Omega(n_0))$.
For example apply Markov's inequality to $2^{-Y}$ for the
success count $Y$ and take $\beta$ small. The union bound over
terms and pairs works for sufficiently small $\epsilon$.

Define $U_j(x)$ by multiplying the modified address factors of
$T_j$ that meet **no free site**, after substitution.
These functions are units. For a pair $j,c$ that is not far,

$$
 \deg(U_j/U_c)\le d_0 h,\qquad
 \deg(a_j/U_c)\le 2d_0 h. \tag{3}
$$

Indeed set all free words to constants in the original ratio
of units. The removed factors become scalars, since no free
site has an active neighbor. At most $h$ essential words
can contribute, each reading at most $d_0$ coarse bits.
Restoring the zero entries for $a_j$ only introduces functions
on $Z(T_j)$, plus the fixed data scalar. Take $d_0\ge1$
and choose $\delta$ so that $10d_0h\le D$.

## 5. From isolation to a lower bound with arbitrary sharing

We detail the use of earlier lemmas to specify which parameters
have to survive the change of dictionary.

### 5.1. Test spaces

Let $W_s$ be the span of the surviving terms with polynomial
coefficients of degree at most $s$ in $x,z$. Apply product
linear functionals $\phi$ on the free-word factors, leaving
functions of $x$. A hit on $j$ at site $i$ means the local
functional annihilates $v_{ji}$. Require a robust test to hit
at least one member of each far pair in at least $r_0$ distinct
positions. A center has at most $L$ hits. Take
$r_0=\lfloor\beta n_0/128\rfloor$ and $L=\lfloor r_0/64\rfloor$,
decreasing $\beta$ if necessary so that $L\le d_0 h$.

The restoration proof in
[Note 30, Lemma 2](30-unlimited-switches.md#4-restoring-product-tests)
uses only linear separation of far pairs on free sites and a
small dictionary. In its notation one can replace its $m$ by
$8\beta n_0$ up to rounding. More explicitly, on any released
positions with at least $\beta n_0/4$ differences per far pair,
the robust tests span there. Contract a nonzero tensor one
position at a time by a uniform functional conditioned on a
nonzero remainder. At every difference the hit probability is
at least $3/16$ by the two independent linear constraints
in that lemma. The lower tail and a union bound give spanning
by duality. After modifying at most $L$ positions of a test
with center $c$, retain each unmodified position independently
with probability $1/2$. Every term far from $c$ has at least
$r_0-2L$ eligible old hits. With positive probability each
retains more than $L$, and all far pairs have at least
$\beta n_0/4$ differences released. Expand on the released
positions by spanning. Every resulting center is not far from
$c$. Again choose $\epsilon$ sufficiently small for these
bounds.

Impose the linear tests on $P\in W_L$

$$
 \phi(P)/U_c\in C_D
 \quad\text{for all robust }\phi\text{ and their centers }c. \tag{4}
$$

The proof of [Note 30, Lemma 3](30-unlimited-switches.md#5-an-invariant-for-arbitrarily-many-switches)
now applies with (3). Only centers contribute, since a
degree-$L$ coefficient can affect at most $L$ free positions,
and two centers are not far. Multiplication by a polynomial
of degree $b$ preserves the tests from $W_s$ when $s+b\le L$.
Indeed each multiplier monomial changes at most $b$ local
functionals. Restore as above, converting the new denominator
$U_j$ to the old one via $U_j/U_c$. The degree sum is at most
$2d_0h+L+d_0h+b\le D$. In particular $T_j Q$ passes for
$\deg Q\le L$ when $Q(x,z_0)\in C_D$ at every Boolean $z_0$.
This last assertion follows directly by contracting the free
factors, then using $a_j/U_c$ if $j$ contributes.

Conversely a polynomial of degree at most $L$ with some
specialization outside $C_D$ fails (4). Robust tests span, and
any nonzero contraction of that polynomial has at most $L$
hits on the constant dictionary term, which can serve as center.

### 5.2. The dictionary and multiplication steps

Suppose $SB<2^{\epsilon' n_0}$ with $\epsilon'$ small. Write
$b_Z$ for the bounded Boolean factor of a symbol and $v_Z$
for the table part, using 1 for the missing part. Choose
decompositions (1) of all $V_M$ and $v_Z$ before drawing
switches. Use all summands as dictionary terms and include 1.
For each occurring pair $M,MZ$, include each summand of $V_M$
times every prefix of each summand of $v_Z$, ordered data
first and then clique factors. Each prefix product is still
of the form used in Section 4. There are $O(n)$ cliques,
at most $S^2$ pairs and at most $B^2$ products per pair before
prefixes. Decreasing $\epsilon'$ fits the dictionary budget.
Now make the common substitution.

Use the Boolean approximation step of
[Note 30, Section 6](30-unlimited-switches.md#6-adding-all-bounded-degree-boolean-names)
on the remaining $x,z$, only for $b_Z$. Its input degree bound $d\ge1$
is constant, since each address word now uses at most
$\max(2,d_0)$ bits and $X$ is fixed. For clarity write
$Q\equiv0$ when all $Q(x,z_0)$ belong to $C_D$. Use the
binary degree-$D$ space specified by this condition, extended
to $K$. It excludes 1 and is closed under multiplication
within the degree budget. There are $\Theta(n_0)$ bits, with
constants allowed to depend on $L_0$. With
$k=\lfloor L/8\rfloor$, $\ell=\lfloor L/(8d)\rfloor$ and
$a=d\ell$, the conditions for
[Pang, Theorem 4.3, v2](https://arxiv.org/pdf/2610.00837v2#page=8)
are as in Note 30. In particular $k+2a+2d\le D$,
$k+a+d+(\Delta+1)\max(2,d_0)\le L$ and the binomial-sum ratio there is
bounded below by a positive constant since $k$ is linear in
the bit count and $d$ fixed. Use sufficiently small $\epsilon'$.

This gives $F\not\equiv0$ of degree at most $k$ and degree
at most $a$ approximants $P_M$ to the Boolean products, exact
on bounded-length lists, $P_1=1$, and

$$
 F(P_{MZ}-b_ZP_M)\equiv0
$$

for every occurring pair by the telescoping comparison of
Note 30. Map $M$ linearly to $FP_M V_M$. Initial identities
map to zero exactly. A lifted violation maps to $F$ times
a bounded-degree function specializing into $C_D$ as in
Section 2 and passes by the criterion after (4).

The discrepancy at multiplication by $Z$ is exactly
$V_{MZ} F(P_{MZ}-b_ZP_M)$, which passes by expansion and the
same criterion. For the actual multiplication first multiply
the previous image by $b_Z$, then by each summand of $v_Z$
separately. The data factor is scalar. Each clique multiplier
has degree at most $(\Delta+1)\max(2,d_0)$, a constant.
After every prefix the product belongs again to $W_{k+a+d}$
by construction, so (4) persists throughout for sufficiently
large $n$. Add the results. This is the prefix argument of
[Note 31, Lemma 2](31-joint-tables.md#3-restoring-tests-for-tables-of-unbounded-degree)
with clique factors. Formal multiplication is injective on
monomials, hence all pairs needed above occur. Linear
combinations preserve (4), but the last line maps to $F$ and
fails. This contradiction proves (2) since $n=L_0^2 n_0$.

## 6. Consequences and boundaries

**The cost of allowing joint inputs.** Choose one occurrence for
each needed indicator bit $x$ of the source. For each of its four
cells write $l$ for the address indicator and $u$ for the raw
bit. In addition to single-bit shifts allow a table
$\omega+(l\oplus u)$, reading just this site and this raw bit.
Equivalently use the two original bits and the defining
polynomial $\omega+l+u$. In measuring site support use honest
address flags. Put $p(b)=\omega^2(\omega+b)=\omega^b$ on bits.
By [Note 30, equation (5)](30-unlimited-switches.md#7-a-hard-source-and-the-two-bit-upper-bound),

$$
 p(l\oplus u)\,p(l)^2p(u)^2=\omega^{lu}.
$$

Multiplying over the four cells recovers the phase of the
selected bit on valid address rows. The phase is a unit even
off those rows. Form the edge units for residue indicators
1 and 2, using the square of the second phase. The bounded
local proofs of vertex products and edge cubes in Note 30
apply unchanged since there are constantly many cells, bounded
degree and bounded occurrence chains. Multiply vertex products
and telescope the cubes. Thus $O(n)$ added joint shifts suffice
for polynomial size. By (2) any polynomial-size proof using
these shifts needs $\Omega(n)$ distinct sites together in a
single monomial.

The trade-off of [Note 31, Theorem 1](31-joint-tables.md#1-results)
also holds on the four-cell lifts with the alternative basic
permissions of Theorem 1 here, including the bounded-degree
condition on the address graph. For $0\le k\le n$ additional
acyclic variables defined by arbitrary written polynomials,
with no free identities on those variables, optimal log size
is $\Theta(\log n+n/(k+1))$ in that note's size convention.
Indeed its reverse elimination on independent basic symbols
makes a proof on the basic symbols of size at most
$(S\cdot S^{2k})^{O(1)}$. Apply Theorem 1 to this proof.
The matching construction in Note 31 uses original bits alone
in the written definitions and works for four cells.

**Choosing a proof after the data are revealed.** There is a
distributional consequence that distinguishes a single
specialization from a common proof. Fix $G$ and the degree and
length bounds. Choose a list of products of clique functions of
addresses. Then draw $X$ by Section 3 and pin it with unit clauses.
After the draw allow *any* refutation with the following requirements.

* Each table multiplier and the table part of every proof
  monomial, evaluated at this $X$ and on honest gates, lies
  in the $K$-linear span of the list. Coefficients need not be
  fixed in advance.
* Boolean factors need only have bounded address degree at
  this $X$. Initial identities of bounded monomial length
  may be valid just on the pinned cube. Proofs may use
  different symbols, identities and lines for different draws.

There exists $c>0$ such that if the list length and monomial
count are both at most $2^{cn}$, the probability of admitting
any such proof is at most $2^{-cn}$. Indeed take every pair
of list entries and include products of the first with all
prefixes of the second, as well as the entries and 1. This
fixed dictionary suffices for all multiplication steps. The
only random failure probability needed is the exponentially
small one in Section 4, including its extra marks and samples.
Whenever isolation succeeds, Section 5 excludes every such
proof at this draw. The Boolean approximation can be chosen
after the proof, and the pin axioms map to zero. A draw admitting
a proof must fail isolation for every choice of marks and
samples. Decreasing $c$ absorbs the constants, since $L_0$ is
fixed independently of the list.

In contrast, *every single* pinned array admits a polynomial
proof with a polynomial list chosen afterwards, even with no
edges in $G$. On one site the phase of a selected bit is now
a table of that address alone, computed with the pinned raw
word entries as constants. Supply these bounded tables with
their ordinary definitions and apply the same vertex and edge
derivation as above with the pin equations. All products used
are products of one-site functions. Thus even a catalogue of
prearranged polynomial lists from which to choose one after
the draw needs exponentially many lists to cover a constant
probability by polynomial-size proofs, by the union bound. There are at most $2^{O(n)}$
raw arrays, so this order of catalogue size suffices. The
count is of lists specifying the available product spans,
not of individual gate truth tables.

**Physical transfer.** Compile as in
[Note 31, Section 7](31-joint-tables.md#7-transfer-to-planar-weights)
with the stated representatives. Use the same permissions on
the representatives and allow bounded-degree Boolean definitions
in all physical bits. The forward projection makes every physical
bit a bounded table of lifted bits. After fixing $X$ these bits
have bounded degree in the addresses, and each physical violation
vanishes whenever its bounded list of supporting lifted clauses
holds. Thus it specializes into $C_D$ by the assignment-indicator
argument.
The same proof gives the lower bound in $n$, hence at least
$2^{\Omega(\sqrt N)}$ for $N$ columns under Theorem 1's
permissions. For the upper bounds first recover the lifted
clauses on their representatives. As in Note 31, this does
not give free shifts on arbitrary physical auxiliary bits.

**Interpretation.** With two cells, written Boolean computation
on the data alone gives polynomial proofs by Note 32. With
four, even allowing semantic data tables and all the local
address phases of Theorem 1 still costs exponential size.
In particular a uniform analogue of the reconstruction lemma
of Note 32 with polynomial-size derivations of the source
clauses on data-only bits would contradict the bound, since one
could append its Boolean mod-three proof on those bits.
On these unsatisfiable sources the implication of semantic
existence alone would be vacuous. The obstruction is to
deriving the reconstruction in the stated rules.

The constants in the lower bound are small. The patches are
large even for small degree bounds. We assert an asymptotic
result for powers of two, without any practical hardness
estimate at the sizes used for verification. A remaining
question is whether the separation persists with arbitrary
global tables of the addresses as well, still keeping the
two sides separate. The bounded-degree hypothesis on $G$
is used in the isolation step.

## 7. Reproduction and limits

Run from the root with Python 3.10+ and the standard library,
with assertions enabled.

```sh
python3 -B research/parity/four_rows.py
python3 -B research/parity/patch_routes.py
python3 -B research/parity/isolated_checks.py
python3 -B research/parity/probe_checks.py
```

[Flow checks](parity/four_rows.py) generate the selector paths
and binary trees of Section 3.1. Masks on all legal input rows
check the joint tuple count and charge of every trivalent
vertex, and both output digit wires per incidence. Reorienting
a coarse edge just exchanges its two signed digit names. There
are 6,534 legal rows in total for degrees 4 through 8 and
charges 0 and 1, including auxiliary cases absent from the
specific graphs. The script checks 12 switched networks at
degree four. At a crossing it checks all offsets on four
edges and all illegal star tuples, finding 3,402 cases needing
four different projected words.

[Layout checks](parity/patch_routes.py) test 149,248 seam and
shear connections by direct arithmetic on fine tori. For three
entire local networks, including all unused paths, they check
interval disjointness on every row and column, the incidences at
every terminal, turn and network vertex, and count the remaining
interior crossings by a sweep. The sides in this test are chosen
for each sample separately.

| Degree | Charge | Copies | Patch side | Tracks | Crossings |
|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 4 | 65,536 | 9,864 | 1,722,478 |
| 4 | 0 | 8 | 131,072 | 30,880 | 4,694,928 |
| 6 | 0 | 4 | 524,288 | 100,896 | 170,147,216 |

[Isolation checks](parity/isolated_checks.py) evaluate 120 pairs
of overlapping products on every assignment of four sites
on a path. They check support of the repaired ratios, local
detection of projective differences on 2,000 surviving slices,
and 1,920 factorizations with two free sites. They also check
2,304 marking and activity configurations of a small correlated
example, rank examples and all 64 single-position phase identities.
[The earlier probe tests](parity/probe_checks.py) exercise the
restoration argument reused from Note 30.

The tests cover pieces of the construction. They do not generate
a whole fine proof instance at the constants of the theorem,
certify a planar proof trace or prove an exponential bound by
enumeration. The asymptotic claims rest on Sections 2–5.
