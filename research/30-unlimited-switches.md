# Single-bit shifts with unlimited switches

Note 30. Base [9db25267910d1301fa61d6ac4f127bafa4ef1212](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/9db25267910d1301fa61d6ac4f127bafa4ef1212).
[Finite checks](parity/probe_checks.py) and [proof checks](parity/probe_proofs.py).

## 1. The separation

Over $K=\mathbb F_4=\mathbb F_2[\omega]/(\omega^2+\omega+1)$,
[Note 28](28-affine-phases.md) made short proofs by naming $x+\omega$
for individual bits. [Note 29](29-proof-alternation.md) bounded the
size of proofs with a limited number of switches between address
and data multipliers. Its pyramids have short proofs with enough
switches.

Here we change the source of the contradiction and use just **two
cells per address bit**. The following bounds permit unrestricted
proof DAGs, with no switch, degree or depth limit on their derived
lines.

**Theorem 1.** There is an infinite family of width-at-most-three
CNFs with $\Theta(n)$ variables plus clauses and the following
properties for explicit polynomial calculus with resolution (PCR)
over $K$.

* Even with shifts $x+\omega$ on **every original bit** and names
  for **all Boolean-valued polynomials of any fixed degree** in the
  original bits, a refutation needs $\exp(\Omega(n))$ distinct
  formal monomials. The two kinds of names may occur together
  in arbitrary products. The lower bound even allows arbitrary
  $K$-valued tables within each individual data cell and arbitrary
  $K$-valued functions of all the address bits together.
* Allowing shifts of selected two-bit XORs, one address bit and
  one data bit, in addition to the single-bit shifts gives
  polynomial-size proofs on the very same instances. No global
  Boolean names are needed.

The bound is tight in the exponential scale by branching on all
original bits. The two-bit shifts are affine polynomials over $K$.
Their definitions can be written $Z-\omega-x-y=0$. Naming the
Boolean XOR alone is already covered by the lower bound.

There is also a separation on the planar weights, with a different
specification of which bits may be shifted. In [Section 8](#8-the-physical-encoding)
shifts on representatives of all the CNF bits still leave an
exponential lower bound in the square root of the column count.
Shifts on certain additional physical bits suffice for short proofs.
Thus a claim extending the direct lower bound to shifts of **all**
physical bits on this compilation would be false.

**Cost and rules.** A line is an explicit ordinary polynomial,
asserted to be zero. Use original Boolean and formal complement
axioms, monomials forbidding false rows, linear combinations and
multiplication by one formal variable. End with 1. Count the union
of the monomials across the proof after collecting like terms.
No free rewriting of products is needed or assumed. Definitions are
parallel and have fixed meanings even when their equations are not
used. Shifts in the lower bound take original bits as arguments.
For a Boolean name of degree at most $r$ use its defining polynomial
of syntactic degree at most $r$ over $K$, Boolean-valued on the
full cube. Formal complements have degree one. Allow Boolean and
complement axioms for Boolean names and $Z^4-Z=0$ for field names.
The extra tables in the first bullet can use their full multilinear
definitions. Section 6 specifies a more general identity convention.

**Method.** A single matrix rank on an expanded certificate need
not survive sharing. Instead we test each proof line by a family of
linear functionals on the unused cells. Each test sees a cluster of
products that agree up to scalars on almost all selected cells.
After dividing by a common nonzero function, the remaining degree
is small. The crucial point is that we can **restore the test family
after each multiplication**, with the same parameters. Section 5
gives a version for tensor rank of actual proof lines that does not
use polynomial approximation. Section 6 adds global Boolean names
and handles the formal monomial count.

## 2. A two-cell lift

Let $\Phi$ be a CNF with $\Theta(n)$ bits and $O(n)$ clauses of
width at most a fixed $w\ge 1$. Each clause is nonempty with
distinct underlying variables. Omit unused bits. Order the
occurrences of each variable in a chain. Use one address bit $a_C$
per clause $C$. Its two data cells each contain independent raw
bits for the positions in $C$. A raw bit represents the underlying
variable before applying the literal sign.

1. Compute the clause value inside each cell by binary ORs on
   signed raw bits. Require the selected output to be true by
   an implication from $[a_C=i]$ for cell $i\in\{0,1\}$. For a
   unit clause use its signed bit directly.
2. For consecutive occurrences of the same variable in clauses
   $C,D$, and each $i,j$, form the address flag
   $g=[a_C=i]\land[a_D=j]$. Require equality of their raw bits
   $u,v$ in those cells under $g$. Use the two clauses
   $(\neg g,\neg u,v)$ and $(\neg g,\neg v,u)$, in this order
   of literals.

Use the three usual clauses for each gate equivalence. The result
$\Psi$ has width at most three and size $\Theta(n)$. An assignment
to the selected occurrences gives a solution of $\Phi$ exactly
when the selected clauses and chain equalities hold. Conversely
a solution extends with arbitrary addresses and arbitrary unselected
raw bits by filling the gates.

**Evaluation.** Before choosing addresses, evaluate the gate bits
honestly on the address vector $A$ and all independent raw cells
$X=(X_c)_c$. Each cell has at most $w$ raw bits. Address flags use
only $A$. For given addresses replace every selected position
by the corresponding common bit $x_j$ of $\Phi$. Keep the other
cells independent for now. All gates and consistency checks hold
everywhere. Every violation of a selected-output implication is
just the corresponding original violation. These statements also
hold when $\Phi$ is unsatisfiable, as pointwise statements about
individual checks.

**Degree hypothesis.** Use the space $C_D$ of consequences of the
Boolean axioms and falsifying products of $\Phi$ in ordinary PC
over $\mathbb F_2$ in degree at most $D$, writing negative literals
as $1-x$. Assume $D=\Theta(n)$ and $1\notin C_D$. Decrease $D$
if necessary so it is at most the number of bits. Use the same
notation over $K$ for its scalar extension. The constant stays
outside by taking the two binary coordinates. Multiplying an
element by a polynomial stays in the space if the sum of their
degrees is at most $D$, by deriving all products term by term.
We always use multilinear representatives of Boolean-cube
functions. Multilinearization uses only Boolean equations within
the indicated degree. No unrestricted quotient-ring rule is used.

Section 7 supplies $\Phi$ and the short proofs. Until then only
the degree hypothesis is required.

## 3. Separating a dictionary of products

Consider a list of at most $\exp(\epsilon n)$ terms, each of the
form

$$
 c(A)\prod_e f_e(X_e), \tag{1}
$$

with arbitrary $K$-valued functions. Here and below $e$ in a
product of this type indexes individual cells. Include the
constant term 1. Discard terms with any identically zero
factor. Two nonzero local tables agree *projectively*
if one is a nonzero scalar times the other.

Use the integer parameters

$$
 m=\lfloor D/(100w)\rfloor,\quad
 r_0=\lfloor m/1024\rfloor,\quad
 L=\lfloor r_0/64\rfloor.
$$

All are linear in $n$. We work for sufficiently large $n$ and
choose $\epsilon>0$ small enough in each use of the list.

**Selecting cells.** Choose addresses independently and uniformly.
Independently per clause leave its unselected cell free with
probability $1/2$, otherwise fix it at a uniform raw input. Write
$z$ for all bits of the free cells. Discard terms killed by the
fixing or by their address coefficient. There is a choice such
that

* every surviving term has fewer than $m$ local factors with a
  zero somewhere in their table, counting selected cells in
  particular,
* every pair that differs projectively on at least $m$ selected
  cells differs on at least $m/8$ free cells.

Indeed a term with at least $m$ such factors has one in each of at
least $m/2$ distinct clauses. In each, a designated one kills it
independently with probability at least $2^{-w}/4$. For a pair
differing on at least $m$ selected cells there must have been at
least $m$ distinct clauses with some difference before selection.
In any $m$ such clauses chosen **before** selection the chance
of exposing a difference in the free cell is at least $1/4$
independently. The lower tail below $m/8$ is exponentially small
in $m$. A union bound over terms and pairs suffices. We call
pairs with at least $m$ selected differences **far**, using the
original local tables before identifying selected occurrences.

After substitution write a surviving term, absorbing scalars, as

$$
 T_j(x,z)=a_j(x)\prod_{e\ {\rm free}}v_{je}(z_e).
$$

All $v_{je}$ are nonzero vectors in their cell's space of functions.
For each index $j$ define $U_j(x)$ by multiplying its selected
factors with every zero entry replaced by 1. Ignore the scalar.
These are nowhere zero. Two elementary bounds will be used.

* If $j,c$ are not far, $a_j/U_c$ has degree at most $2wm$.
  Outside the differing cells and the cells with zeros of the
  center $c$, the local ratios are constant.
* For the same pair $U_j/U_c$ has degree at most $3wm$, by
  excluding the zero-containing cells of both terms.

Identifying repeated variables can only reduce the support bounds.
All degrees here are multilinear degrees. The inverses are taken
pointwise.

## 4. Restoring product tests

A test $\phi=\bigotimes_e\phi_e$ is a product of linear functionals
on the free-cell function spaces over $K$. Its action on a function
of $x,z$ leaves a function of $x$. A **hit** on term $j$ at $e$
means $\phi_e(v_{je})=0$. Write $h_\phi(j)$ for the number of hits.
A test is **robust** if every far pair has at least $r_0$ positions
hitting at least one of the two terms. Count a position once.
Call $c$ a center for this test if $h_\phi(c)\le L$. All centers
of one robust test are mutually not far, since $2L<r_0$.

**Lemma 2 (restoration).**

1. Robust tests span the whole dual of the free-cell function space.
2. Fix a robust $\phi$ with a center $c$. Replace its local
   functionals arbitrarily on at most $L$ cells. The resulting
   product test is a linear combination of robust tests $\psi$
   for which every center of $\psi$ is not far from $c$.

**Proof.** First consider a set of positions on which we need to
supply new functionals. Suppose each far pair has at least $m/32$
projectively differing vectors there. On just these positions we
can span the full dual using tests that supply all $r_0$ required
hits there.

To prove spanning, take any nonzero tensor on these positions,
possibly entangled. Process them in a fixed order. At each position
choose a uniform linear functional conditioned on leaving the
partially contracted tensor nonzero. This is possible. The bad
functionals form the annihilator of a nonzero subspace of the
current factor, obtained by contracting the other factors in all
ways. Fix a nonzero vector $s$ in this subspace. Given two
projectively distinct nonzero vectors $v,v'$ at this position,
at least one, say $v$, is independent of $s$. For an unconditioned
uniform functional $\ell$,

$$
 \Pr[\ell(v)=0,\ \ell(s)\ne0]=3/16 .
$$

This event preserves a nonzero tensor. Conditioning therefore
leaves probability at least $3/16$ of hitting the pair, whatever
the previous choices. For each pair the lower tail is bounded by
that of $\lfloor m/32\rfloor$ independent Bernoulli trials of
success probability $3/16$ (couple each conditional trial by a
fresh uniform random number). The probability of fewer than
$r_0$ hits is $\exp(-\Omega(m))$. The union bound still works
for small $\epsilon$. Some such test detects the tensor. This
proves spanning by duality and proves part 1 by using all positions.

For part 2 exclude the at most $L$ modified positions from a
random retained set. Keep each other position independently with
probability $1/2$. For every term far from $c$, the old test hit it
at least $r_0-L$ times. At least $r_0-2L$ of those positions are
eligible for retention. With positive probability, simultaneously,

* each such term still has more than $L$ hits on retained positions,
* every far pair has at least $m/32$ differing vectors on released
  positions, including the modified positions among the released.

Indeed the first count has mean at least $(r_0-2L)/2$,
and the second count dominates a binomial with
at least $m/8$ trials and probability $1/2$. Use the same exponential
tails and union bound. All lower-tail estimates used here also
follow by applying Markov's inequality to $2^{-X}$ for the indicated
success count $X$.

Keep the old functionals on the retained positions. On the released
ones expand the requested tensor of functionals using the spanning
statement just proved. Each resulting test is robust by the released
positions alone. The retained hits exclude all centers far from
$c$. This proves part 2. Empty products and empty sets of far pairs
give the same conclusions directly.

## 5. An invariant for arbitrarily many switches

For $s\le L$ let $W_s$ consist of sums of $T_j$ times polynomials
in $x,z$ of degree at most $s$. These are spaces of functions, with
no preferred representation. On $W_L$ impose the linear tests

$$
 \frac{\phi(P)}{U_c}\in C_D
 \qquad\text{for every robust }\phi\text{ and every center }c
 \text{ of }\phi. \tag{2}
$$

The tested polynomial always has degree at most $2wm+L$. Indeed a
coefficient monomial of degree at most $L$ can affect at most $L$
free positions. A term with more hits contributes zero, and each
remaining term is itself a center. Apply the first ratio bound in
Section 3. This also shows that $\phi(P)=0$ if there is no center.

**Lemma 3.** Suppose $P\in W_s$ passes (2) and $H$ has degree
$d$ in $x,z$, where $s+d\le L$. Then $HP$ passes (2).

Expand $H$ into monomials. Each such multiplication pulls an
$x$-monomial outside the test and changes at most $d$ local
functionals by precomposing with multiplication on their cells.
Apply Lemma 2, part 2, to the modified test for a fixed old center
$c$. For each resulting $\psi$ with some center $j$, the required
contribution before the outside monomial is

$$
 \frac{\psi(P)}{U_c}=\frac{U_j}{U_c}\cdot\frac{\psi(P)}{U_j}.
$$

The rightmost factor belongs to $C_D$ by the hypothesis. The
ratio has degree at most $3wm$. The entire comparison fits since
$2wm+L+3wm+d\le D$. Tests without centers contribute zero.
This proves the lemma, including closure under arbitrary
cancellations. The old center does not have to remain a center
of the new test.

We will also use a zero criterion. If $Q$ has degree at most $L$
and $Q(x,z_0)\in C_D$ for every fixed Boolean $z_0$, then
$T_j Q$ passes (2). For $h_\phi(j)>L$ it contributes zero. Otherwise
contracting the free factors times $Q$ produces a linear combination
of the polynomials $Q(x,z_0)$, of degree at most $L$. Multiply by
$a_j/U_c$ within the degree bound.

**Theorem 4 (line version).** Evaluate proof lines before choosing
addresses as in Section 2. Start with the lifted violations and any
identities evaluating to zero, take linear combinations and multiply
by arbitrary functions whose degree in the raw cells for **each
fixed address vector** is bounded by a constant $d$. End with the
constant 1. In any common dictionary (1) spanning these line
functions over $K$, the number of entries is $\exp(\Omega(n))$.
In particular the sum of their tensor ranks, with all addresses
grouped as one factor and one factor per raw cell, is that large.

Otherwise use Sections 3 and 4 for this dictionary, adding 1.
After substitution each line belongs to $W_0$. Initial lines pass
(2) by the zero criterion with the constant term, since a remaining
violation is an original axiom. Multiplication preserves (2) by
Lemma 3. The next line is again in $W_0$ by its own representation,
regardless of the number of previous multiplications. Finally,
some robust test detects the constant free tensor by Lemma 2.
The constant term is then a center with $U_c=1$. The last line
fails (2).

For products of single-cell tables and address functions this
already bounds the number of distinct monomials, including with
all single-bit shifts. It also permits different decompositions
of every line and arbitrary pointwise rewriting that preserves
the line function. The following extension deals with a sum of
products in which even one monomial may have very high tensor
rank because of its Boolean factors.

## 6. Adding all bounded-degree Boolean names

Use formal PCR as in Section 1. For each variable $Z$, including
formal complements, write its evaluated function before address
selection as

$$
 Z=b_Z v_Z.
$$

Here $b_Z$ is Boolean and $v_Z$ is $K$-valued, possibly with zeros.
For each fixed address vector both must have degree at most a fixed
$d\ge1$ in the raw cells. Use one fixed choice per variable. Set
$V_M=\prod_{Z\in M}v_Z$ with multiplicities. Denote the number
of distinct monomials by $S$ and the tensor rank of $V_M$ in (1)
by $R_M$. For each $M$ use any decomposition of this rank, chosen
before the restriction. Identities added as axioms must be true
on the full cube under the declared definitions and have bounded
monomial length after collection. There is no bound on their
number of terms. An arbitrary address function can alternatively
be defined by its full table with long address products, as
specified below.

**Theorem 5 (monomial version).** For fixed degree and axiom length
bounds,

$$
 S+\sum_M R_M\ \ge\ \exp(\Omega(n)). \tag{3}
$$

For the lower bound of Theorem 1 put the Boolean names and original
literals entirely into $b_Z$, with $v_Z=1$. Put the shifts, address
functions and individual data-cell tables into $v_Z$, with $b_Z=1$.
After honest evaluation each original bit reads at most $w$ raw
bits for fixed addresses. Thus we can take $d\ge rw$ for the
degree-$r$ names with $r\ge1$, and every $R_M\le1$. For long
address-only definitions put **all** address literals entirely
into $v_Z$ instead. Those products then need no Boolean approximation.
More generally, the length condition may count just the number
of factors with $b_Z$ not identically 1 per axiom monomial, provided
the total evaluated degree of each axiom monomial for fixed
addresses stays bounded. These conventions also cover the
complement equations.

**Proof.** Suppose the left side of (3) is below $\exp(\epsilon n)$.
Use all the decomposition terms together, adding the constant, in
Sections 3 and 4. In what follows the same symbols denote the
functions after making the common substitution. Degree bounds on
the factors persist.

On the combined Boolean variables $x,z$, of total number $v=\Theta(n)$,
use the binary space

$$
 \widetilde C_D=\{P:\deg P\le D,\ P(x,z_0)\in C_D
              \text{ for every Boolean }z_0\}.
$$

For the use of PC here take ordinary polynomials before
multilinearization. The space is itself a degree-$D$ consequence
space by taking all its members as axioms. Indeed it contains
the Boolean equations, is linear, and is closed under variable
multiplication within degree $D$ by specialization. It excludes
1. This is only an auxiliary space. The defining system need not
be listed efficiently. Write $\equiv$ for equality modulo this
space and extend scalars to $K$ when needed.

Use [Pang, Theorem 4.3, version 2](https://arxiv.org/pdf/2610.00837v2#page=8)
in characteristic two, as in
[Note 28, Section 2](28-affine-phases.md#2-a-product-comparison-using-a-common-multiplier).
For clarity, the inputs are the $S$ lists of failure polynomials
$g_Z=1-b_Z$ in each monomial. Boolean-valued functions have binary
multilinear representatives. Take

$$
 k=\lfloor L/8\rfloor,\quad \ell=\lfloor L/(8d)\rfloor,\quad
 a=\ell d,\quad
 \eta=\frac{\sum_{i\le k-d}\binom vi}{2\sum_{i\le k}\binom vi}.
$$

Here $k\ge d$, $k+d+a\le D$, and $\eta$ is bounded below by
a positive constant for large $n$. Indeed the ratio of successive
partial sums backwards at $j$ is at least $j/(v+1)$. Decrease
$\epsilon$ to get $S(1-\eta)^\ell<1$. The theorem gives one
binary $F\not\equiv0$ of degree at most $k$ and products

$$
 P_M=\prod_{i=1}^{\ell}(1-q_{Mi}),\qquad
 q_{Mi}\in\operatorname{span}_{\mathbb F_2}\{g_Z:Z\in M\},
 \qquad F P_M g_Z\equiv0\quad(Z\in M).
$$

For lists with at most $\ell$ nontrivial entries use the exact
product of the $b_Z$ instead, padding by ones. It satisfies the
same conditions by Boolean reduction. In particular $P_1=1$.
For any occurring pair $M,MZ$ we have

$$
 F P_{MZ}\equiv F P_M b_Z. \tag{4}
$$

Indeed $1-P_M$ is a sum of the old failures times polynomials
of degree at most $a-d$, by telescoping. Thus $F P_{MZ}$ agrees
with $F P_{MZ}P_M b_Z$. In the other direction telescope
$1-P_{MZ}$ against $F P_M b_Z$, using the old error equations and
$b_Z(1-b_Z)=0$ on the cube. All products fit in $k+2a+2d\le D$.

Assign each formal monomial the function

$$
 B_M=F P_M V_M\in W_{k+a}
$$

and extend linearly to lines. Every initial line passes (2).
For its monomials the short-list choice is exact. The assigned
function is $F$ times the true evaluation of that line, either
zero or an original violation times $F$. Apply the zero criterion.
For long address-only definitions the evaluated identity is
also exact because those literals use no failure factors.

For multiplication by $Z$, the discrepancy for each pair is

$$
 B_{MZ}-(b_Z v_Z) B_M
     = V_M \cdot v_Z F(P_{MZ}-b_ZP_M).
$$

The second factor on the right has degree at most $k+a+2d\le L$
and specializes into $C_D$ by (4). Expand **only** $V_M$ in its
dictionary. The zero criterion proves that the discrepancy passes
(2), even though $V_M$ itself can have very large degree. The
ordinary product of the assigned previous line by $b_Zv_Z$
passes by Lemma 3 since $k+a+2d\le L$. Formal multiplication by
a single variable is injective on monomials, so all pairs needed
in this argument occur. By linearity the new line passes (2) and
is again in $W_{k+a}$.

Finally the assigned last line is $F$. If every robust contraction
of $F$ belonged to $C_D$, spanning would put every specialization
in $C_D$, contrary to the choice of $F$. Choose a robust test
witnessing this failure. Its hit count on the constant term is
at most $k$, since otherwise it annihilates every monomial of $F$.
So the constant is an eligible center. This contradicts (2) and
proves (3).

## 7. A hard source and the two-bit upper bound

**Source.** Use a connected loopless bounded-degree expander on
$n$ vertices with edge expansion at least one, allowing parallel
edges. Such graphs exist for all large $n$ by the permutation
argument in [Note 24, Section 2](24-local-proof-size.md#2-legal-projections-of-an-inconsistent-system).
Orient the edges, let $B$ be incidence positive at tails, and
give vertices charges $q$ of total one in $\mathbb F_3$. Use three
Boolean indicators $x_{e,j}$ for each edge residue. Require exactly
one by the usual positive clause and three pairwise bans. For each
vertex exclude every tuple on the incident edges with signed sum
different from its charge by a clause on the corresponding negative
indicators. This is the bounded-width source $\Phi$ *before* any
splitting. All occurrences are bounded in number, each indicator
occurs at least twice and every clause has distinct underlying
variables. Its lift $\Psi$ has width three. Inconsistency follows
by summing the incidence rows.

Here is the degree argument from
[Note 28, Section 3](28-affine-phases.md#3-the-bottom-equations)
specialized to these axioms. Put $D=\lfloor n/16\rfloor$. On
one-hot inputs expand a degree-$D$ polynomial in the characters
$\chi_l(y)=\omega^{l\cdot y}$ of the edge residues $y$. Only labels
of support at most $D$ occur. Identify two such labels when
$l-l'=B^\top u$ with $u$ supported on fewer than half the vertices,
giving the first vector the phase $\omega^{u\cdot q}$ relative to
the second. The potential is unique by connectivity. Its support
has size at most $2D$ by expansion, since the boundary of its
support lies in the support of the difference. Two potentials
compose consistently since $4D<n/2$. This gives one nonzero basis
vector per class, with the indicated relative phases.

Boolean and one-hot axioms vanish already on evaluation. In a
forbidden star indicator $Q$, let $b$ be the row label of its
vertex $v$ and $t\ne q_v$ the forbidden sum. As functions,
$\chi_b Q=\omega^t Q$. On the other hand shifting its Fourier
labels by $b$ multiplies the image by $\omega^{q_v}$, since
all labels stay on that bounded star. Thus $Q$ maps to zero.
Multiplying a zero image by an edge indicator preserves zero
within degree $D$. Expand the indicator in single-edge characters
and shift every label together, preserving the witnessing potentials
and phases. Linear combinations preserve zero, and 1 has nonzero
image. This proves the hypothesis of Section 2.

**Recovering a phase.** For a bit $u$ with a shift name write
$p(u)=\omega^2 Z_u=\omega^u$ on bits. For an address literal $l$
and a raw bit $u$ the product

$$
 p(l\oplus u)\,p(l)^2 p(u)^2=\omega^{lu} \tag{5}
$$

holds because $-2=1$ modulo three. If $l$ is complemented, use
$p(1-x)=\omega p(x)^2$, also for the XOR. Thus the new shifts
need only take two **positive** input bits. For each indicator
$x$ choose one occurrence. Multiply (5) for its two cells with
$l=[a_C=i]$ and $u$ the corresponding raw bit. Write $P_x$ for the
whole product including its scalar. Its value is $\omega$ to the
power of the selected bit. In fact for address $a$ and raw bits
$u_0,u_1$ we may use the shorter product
$$
 P_x=p(a\oplus u_0)^2p(u_0)^2p(a\oplus u_1)p(u_1)^2 .
$$
The two constant powers of $\omega$ cancel and $p(a)^6=1$ on bits. Choose
this product from the start. There is no Boolean lookup name.

For an edge put $A_e=P_{x_{e,1}}P_{x_{e,2}}^2$. At each vertex
derive

$$
 H_v-\omega^{q_v}=0,\qquad
 H_v=\prod_{e\ {\rm out\ of}\ v} A_e
      \prod_{e\ {\rm into}\ v} A_e^2.
$$

Only boundedly many clauses and occurrence chains are needed per
vertex. Include the one-hot tests and all incident star tests for
that vertex, and the chains connecting their bits to the chosen
occurrences. They imply the equation by direct evaluation.
Bounded implications have bounded-size PCR proofs. Replace the
shift names by their definitions using monomial multiples of the
definition equations. On the bounded cube write the resulting
polynomial as a sum of assignment indicators times its values,
modulo Boolean and complement equations. Each nonzero summand
violates an included clause. This also proves $A_e^3=1$ without
using any clauses since the factors are units on the whole cube.

Multiply the running prefix equation by the next $H_v$ one factor
at a time and add a scalar multiple of the new vertex equation.
The last product contains $A_e^3$ for every edge. Telescope these
out by the cube identities, giving $1-\omega=0$. Scale to 1.
This takes $O(n^2)$ elementary steps with boundedly many terms
per line, as in [Note 28, Section 6](28-affine-phases.md#recording-the-ternary-values).
There are no restrictions on alternations in either direction of
the theorem.

**How many mixed shifts are necessary?** In addition to Theorem 1's
lower-bound names allow the shifts of (5). For a proof monomial
count distinct data cells touched by its mixed shifts and take the
maximum $b$ over monomials. Then

$$
 \log S + b = \Omega(n).
$$

Indeed condition on the raw inputs of those cells in the product
$V_M$. Expand by their point indicators, leaving a function of
the addresses and the remaining pure factors. This gives
$R_M\le 2^{wb}$, so (3) applies. More generally any proof of
subexponential size in the model of Theorem 5 needs a monomial
with exponential tensor rank in its unmasked product $V_M$.
The number of switches alone makes no appearance in this conclusion.

## 8. The physical encoding

Compile $\Psi$ by [Note 13](13-guarded-parity.md#transfer-to-all-promises-at-once)
with the stated literal order on the two consistency clauses.
The $N=O(n^2)$ columns retain the single selector cycle, strict
distinct two-bit weights, alternating target, planar bipartite
subcubic union and matching overlap. Use the local selector and
carry tables or the guarded tables encoded by false rows.

**Corollary 6.** Choose one original physical representative per
CNF input bit (including gate bits). Shifts on those representatives
and all Boolean-valued definitions of fixed degree in the physical
bits still require $\exp(\Omega(n))$, hence
$\exp(\Omega(\sqrt N))$, distinct monomials. On the same compilation,
adding single-bit shifts on representatives of certain first-true
selectors gives polynomial-size proofs. The choice of representatives
is part of the construction.

For the lower bound evaluate the physical bits from the raw cells
and addresses using the forward assignment of
[Note 29, Section 6](29-proof-alternation.md#6-planar-weights-and-mixed-multipliers).
Copy signals from the original endpoints, fill each bounded device
on its ports, and specify fixed fallbacks such as zeros for undefined
interiors. Each physical bit sees only boundedly many CNF bits.
Each physical test follows on this assignment from a bounded
list of CNF clauses. The construction uses direct transmitted values
throughout long chains. The representatives at even variable
columns are nonshared selector labels, up to fixed complements.
They carry their CNF values even away from a satisfying assignment.

For fixed addresses all physical bits have bounded degree in the
raw cells. After Section 3's substitution, a physical violation at
fixed $z$ belongs to $C_D$. Indeed it depends on boundedly many
$x$ bits, and can be nonzero only if one of a bounded list of
original $\Phi$ violations holds. Include the bits of those violations
and expand by assignment indicators, each nonzero summand a multiple
of some original violation. This argument also covers guarded
equations interpreted on bits. It is the only change needed in
the initial-line check of Theorem 5. Take physical bits and global
Boolean names entirely into $b_Z$, and the allowed representative
shifts into $v_Z$. The latter are pure address or single-cell
functions, so $R_M\le1$.

For the upper bound recover the positive triples and their input
literals inside PCR by the reverse derivation in
[Note 29, Section 6](29-proof-alternation.md#6-planar-weights-and-mixed-multipliers).
Retain the representatives for the first-true selectors as well,
using one occurrence copy of each such positive variable.
The same equality derivation works for all its copies. The bounded
gadget for the ordered clause $(\neg g,\neg u,v)$ gives

$$
 s_{ij}=g(1-u)
$$

for its second first-true selector, **on rows satisfying the gadget**.
Here $u$ is the raw bit of the occurrence in cell $i$, and $j$
indexes a cell of its neighbor. Use the reversed clause for the
other endpoint, relabeling indices as needed. For each chosen
occurrence take an adjacent link, available since there are at
least two occurrences. Exactly one of the four address flags is
true. Hence $\sum_{i,j}s_{ij}=1-X$ on these rows, with $X$ the
selected value of the occurrence. Consequently

$$
 P_x=\omega\prod_{i,j} p(s_{ij})^2
$$

represents $\omega^X$. A fixed complement on a representative
again uses $p(1-u)=\omega p(u)^2$. Substitute these products in
Section 7. Each vertex identity uses boundedly many recovered
clauses and selector relations, and the cube identities for the
products remain unconditional. This proves the corollary without
needing shifts of XORs in the physical system.

In fact if a monomial uses shifts on $b$ additional physical bits,
the same rank argument gives $R_M\le 2^{O(b)}$. Each extra
physical bit reads only constantly many raw cells besides
addresses. Hence even with shifts on **all** physical bits, a
short proof must use $\Omega(n)$ distinct additional shifted
bits together in some monomial. The polynomial upper bound shows
why this last assertion cannot be replaced by an unconditional
exponential size bound there.

## 9. Reproduction and limits

From the repository root, use Python 3.10+ without optimization.
The three new scripts need only the standard library and the existing
[Note 28 proof generator](parity/phase_pcr.py).

```sh
python3 -B research/parity/probe_checks.py
D=$(mktemp -d)
python3 -B research/parity/probe_proofs.py --export "$D/certs"
python3 -B research/parity/probe_proofs.py --verify "$D"/certs/*.json
python3 -B research/parity/probe_verify.py "$D"/certs/*.json
```

**Testing the repair step.** [The tensor checks](parity/probe_checks.py)
include a small example with eight free cells, local dimension two,
and three products, each repeating one of $(1,1),(1,\omega),(1,\omega^2)$
on all cells. Declare all pairs far. Use $L=1$ and compare two
hit thresholds. These are small experimental parameters, separate
from the asymptotic constants of Section 3.

| Hit threshold | Robust projective tests | Full span dimension | Changes tested | Changes losing robustness | Outside the required span |
|---|---:|---:|---:|---:|---:|
| 4 | 31,710 | 256 | 240 | 114 | 0 |
| 3 | 133,854 | 256 | 1,620 | 444 | 240 |

Here a change specifies a robust test with a center, one designated
site and a replacement functional up to nonzero scaling, including
the original choice. The zero functional gives zero automatically.
The counts of changes identify permutations of the other seven
sites. For each old center the permitted new tests span dimension
238 in both rows. The script starts from one representative per
permutation orbit and closes the span by adjacent transpositions
of independent generators. The second row demonstrates that full
spanning alone does not give the compatible expansion in Lemma 2.

The script also checks conditional hits, small restriction counts,
and ranks of products of addressed phases. Pinning cell zero to 0
at each of $k$ distinct addresses and leaving cell one free gives
the $k$-fold tensor power of the matrix with rows $(1,1)$ and
$(1,\omega)$, of rank $2^k$. This illustrates why computing
phases after selection can be expensive in representation (1).
The check of Section 8 enumerates all private bits in the first-true
gadget, all 64 consistency inputs and 1,024 signed readings of
the selectors on the 32 admitted inputs.

**Explicit upper-bound certificates.** [The second script](parity/probe_proofs.py)
builds $\Psi$ for small incidence graphs, including a parallel-edge
example. It uses Note 28's schedule with its ternary branch active.
Its bit variables are replaced by the appropriate signed lookups
and its shifts by scalar multiples of the products from Section 7.
To justify each substituted premise, the generator emits multiples
of the actual lifted axioms, including the gate clauses, shift
definitions, Boolean and complement equations. It chains the
conditional equalities along occurrences. Subsequent substitution
steps distribute multiplication over the written polynomial.

The JSON stores the vertex count, oriented edges and a sequence of
blocks. Each block sums terms given by an earlier line number, a
nonzero coefficient and a list of formal multipliers. Signed IDs
distinguish bits and formal complements. The coefficient codes
$1,2,3$ represent $1,\omega,1+\omega$. The reader reconstructs
the starting axioms and checks the final constant in the formal
ring, retaining every power. It shares the instance builder but
uses neither the proof schedule nor the substitution logic.

[The independent reader](parity/probe_verify.py) imports no project
code. It reconstructs the clauses by offsets, encodes formal
monomials by products of distinct primes assigned to the variables
(with multiplicity for repeated factors), and multiplies nonzero
coefficients by adding exponents modulo three. It checks the
conclusion and rejects an extra multiplication by the first
formal bit at the end.

| Vertices | Lifted clauses | Original lifted bits | Shift names | Blocks | Single-variable multiplications |
|---|---:|---:|---:|---:|---:|
| 2 | 246 | 84 | 8 | 499 | 72,968 |
| 3 | 1,338 | 438 | 24 | 3,642 | 379,476 |
| 4 | 4,030 | 1,288 | 40 | 13,242 | 1,198,053 |

The generator also rejects altered conclusions and checks four
explicit satisfying assignments per graph when the last unit charge
is removed. These examples test the construction and proof rules.
They do not measure asymptotic lower bounds. For the physical
gadgets we reran [pc_local.py](parity/pc_local.py) and
[integration.py](parity/integration.py) (NetworkX needed for the
latter). The physical argument uses composition of the local tables.
We did not generate a full physical PCR trace for a lifted graph.

**Scope.** Theorem 1 removes the switch restriction for the stated
system. It allows arbitrary tables on the entire address side and
within each data cell, together with all fixed-degree Boolean
definitions. The model in Note 29 also allowed an arbitrary function
of **all data cells jointly**. Such a function can have high degree
and high tensor rank. We have no size lower bound here with that
permission. There is also no lower bound for unrestricted decision
algorithms. The result isolates a proof-system limitation and
leaves P versus NP open.
