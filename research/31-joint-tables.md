# Joint data tables and the number of extension variables

Note 31. Base [1842d0fff16312f77668ff869a878b699b7ed317](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/1842d0fff16312f77668ff869a878b699b7ed317).
[Finite checks](parity/joint_checks.py) and [bundle proofs](parity/bundle_proofs.py).

## 1. Results

[Note 30](30-unlimited-switches.md) allows arbitrary functions of
one data cell at a time and of all the addresses together. A single
function of many cells can have exponential tensor rank. We give
an extension to functions of **joint observations across the entire
instance**, and determine a sharp cost of introducing extra variables
whose definitions can mix the inputs without that restriction.

The coefficient field is $K=\mathbb F_4$ with
$\omega^2+\omega+1=0$. All logarithms in this note are base two.
We use explicit polynomial calculus with resolution (PCR), with
unlimited switching, arbitrary sharing and no degree bound on the
derived lines. The formulas have width at most three and $\Theta(n)$
variables plus clauses. Sections 2 and 5 specify one family, fixed
before the proof, the available observations or the budget are chosen.

**Theorem 1.** At each source clause an address selects one of $R$
data cells. Take any fixed $R=2^\ell\ge 2$. Place a comparison graph
on these $R$ cells separately for each clause. On its edges expose
the coordinatewise differences of the two raw words modulo three.
Let $c$ count clauses whose comparison graph is connected.

* With the basic permissions below, if $c=o(n)$, every refutation
  has exponential size. This includes arbitrary field-valued
  functions of **all comparisons and all addresses jointly**.
  In particular one may expose all comparisons except those
  between two groups in every bank.
* With connected comparison graphs in every bank there are
  polynomial-size proofs, using only bounded-size tables besides
  single-bit shifts.
* Permit in addition $k$ new field variables defined in acyclic
  order by **arbitrary explicit polynomials**. For $c=o(n)$ and
  $0\le k\le n$, the minimum size $S$ satisfies

$$
 \log S=\Theta\left(\log n+\frac{n}{k+1}\right). \tag{1}
$$

The constants are uniform in $k$. The upper bound works even
with no comparisons, with parallel definitions on original bits
alone. Thus $\Theta(n/\log n)$ extra variables are necessary and
sufficient in order of magnitude for polynomial size. The same
bounds hold if one charges only definitions with at least two
terms, or measures the maximum number of these reached from
**one monomial** by following definitions recursively.

For $R=2$ and no comparisons this gives the definition budget
directly on the two-cell construction of Note 30 with the explicit
graphs below. For larger $R$ the observations can involve every
raw data bit. For example, take two cliques of size $R/2$ per bank.
For each raw word position, within-group differences determine
every bit in a nonconstant group, since a nonzero signed difference
of two bits identifies both. The lower bound still applies. It
uses assignments where all the exposed differences vanish.

**Scope.** We also obtain a necessary tensor-rank condition for
global tables of unrestricted degree, including arbitrary functions
of all the raw data without any observation restriction. That
condition alone gives no size bound for completely unrestricted
data tables. The parameter in (1) counts variables with written
definitions. A single oracle for an arbitrary mixed function with
no definition cost is a different permission. The results are about
refutations in the specified systems, with no conclusion about
unrestricted decision time or P versus NP.

## 2. Formula, observations and proof rules

Use a source $\Phi$ as in
[Note 30, Section 2](30-unlimited-switches.md#2-a-two-cell-lift).
It has $\Theta(n)$ bits and $O(n)$ nonempty clauses of width
at most a fixed $w$, each on distinct variables. Its Boolean
polynomial calculus degree over $\mathbb F_2$ is $\Omega(n)$.
Use a degree budget $D=\Theta(n)$ below refutation degree.
The source in Section 5 has bounded occurrences as well.

At each clause $C$ use $\ell$ address bits. Compute the $R$
address indicators by binary ANDs of the corresponding literals,
using a literal directly when $\ell=1$. Give each cell one raw
bit per position of $C$, before the sign. Compute the signed OR
within each cell and require that the selected output is true.
For every consecutive pair in the chain of occurrences of one
variable and every pair of cell indices, compute the AND of the
two address indicators and require the indicated bits equal under
that flag. Use the usual three clauses per binary gate and the
two conditional equality clauses. All gate outputs are original
bits of this width-three formula. This changes the size by a
constant factor for fixed $R$. Satisfiability is preserved by
reading the selected bits and, conversely, copying a solution.

Write $X_{C,i}$ for the raw word of cell $i$. For each comparison
edge $ij$ in bank $C$ expose $X_{C,j}-X_{C,i}$ over $\mathbb F_3$.
Orient comparison edges arbitrarily. The observations are inputs
to table functions, with no additional constraints on the formula.
All tables are functions on independent original bits. The use of
$\mathbb F_3$ here only specifies their arguments.

**Basic permissions.** Start with Boolean and formal complement
axioms on the original bits and the falsifying monomials of the
clauses. Also allow the following basic names with fixed meanings.

1. Boolean-valued polynomials over $K$ of any fixed degree bound
   $r$ in original bits and their complements.
2. Arbitrary $K$-valued tables on the bits of a single cell, including
   its OR gates, and shifts $x+\omega$ on any original bit.
3. Arbitrary $K$-valued tables on the addresses, their gates and
   the complete list of exposed comparisons.

Allow any additional initial identity on these basic symbols
valid on the full original cube with names evaluated as declared,
with at most a fixed number of factors per monomial. This bound
can be any sufficiently large constant depending on $r,w,R$.
It includes the ordinary definitions of the bounded-input tables.
There is no bound on the number of terms in an identity. Give
Boolean symbols the Boolean and complement equations and every
symbol its fourth-power equation. Treat a formal complement as
a separate Boolean symbol with its declared meaning. The initial
identity permission cannot use proof lines as premises. The
large tables need not be explicitly expanded, and finding their
valid identities is free. The lower bound thus applies to smaller
choices of basic axioms as well.

**Extra definitions.** In topological order adjoin field variables

$$
 Y_i-H_i=0,\qquad Y_i^4-Y_i=0, \tag{2}
$$

where $H_i$ is any written polynomial over the basic symbols and
earlier $Y$'s. These variables are field-valued. No other identities
involving them are free. In particular a Boolean function can be
written as an extra polynomial without granting any new semantic
inference rule. Section 4 describes an optional Boolean convention.

Take linear combinations and multiply by individual variables
in the ordinary polynomial ring. Derive 1. For definiteness let
$S$ be $n$ plus the number of used symbols plus the number of
distinct formal monomials after collection, including all referenced
declarations (2), recursively, and the used initial equations.
The additive $n$ sets the baseline in (1). We do not count
description lengths of the basic oracles. The upper bounds are
also valid for the total written length, including variable indices,
since those proofs only use short tables. Unused extra definitions
can be discarded.

## 3. Restoring tests for tables of unbounded degree

We record the extension of Note 30 needed here. First reduce to two
virtual cells per bank. For each disconnected comparison graph,
partition its components into two nonempty groups. For each connected
one take any nontrivial bipartition. Copy one independent virtual
word to every cell of a group. Choose one representative index
in each group. A virtual address bit chooses the representative
of its group. Compute all gates honestly. This is a restriction
by substitution, used only in the proof of the bound.

Every remaining violation is an ordinary selected-clause or
consistency violation, or zero. After identifying the selected
positions with their source bits as in Note 30, the only possible
nonzero violations are the falsifying products of $\Phi$.
Unselected words are still independent from bank to bank.
Inside disconnected banks all exposed differences are zero.

For a function on the virtual variables let $\rho$ denote its tensor
rank over $K$ with **all virtual addresses in one factor** and
one factor per virtual word. Each summand thus has the form

$$
 a(A)\prod_e f_e(X_e).
$$

For the next lemma, one may replace the basic table permissions by
arbitrary field-valued functions of the original bits. Separate
the symbols into Boolean factors of bounded raw degree for every
fixed virtual address (including the original bits), and table
factors of unrestricted degree. A Boolean name of type 1 has raw
degree at most $rw$ for fixed addresses. For each formal monomial
$M$ let $V_M$ be the product of its table factors, with repetitions,
evaluated on the virtual variables **before** choosing the virtual
addresses. Use 1 for an empty product.

**Lemma 2.** For a proof without extra definitions let $P$ denote
its size in the convention of Section 2, and put

$$
 B=\max\big(\{1\}\cup\{\rho(V_M): M\text{ occurs}\}
              \cup\{\rho(T): T\text{ a used table symbol}\}\big).
$$

Then $\log P+\log B=\Omega(n)$. In particular the assertion
allows arbitrary separate address and data functions with no
degree limit. A short proof in that model has to use high tensor
rank in a table or a product, even with unlimited switches.

**Proof.** Here are the details of the change to
[Note 30, Sections 3–6](30-unlimited-switches.md#3-separating-a-dictionary-of-products).
Assume $PB<2^{\epsilon n}$ for a sufficiently small constant.
Choose decompositions of all the displayed products and tables.
For a multiplication by a formal variable $Z$, let $b_Z$ be its
Boolean factor and $v_Z$ its table factor, setting the unused one
to 1. For each occurring pair $M,MZ$, for every summand of $V_M$
and every summand of $v_Z$, include in the common dictionary
the first summand multiplied by **each prefix of the second**.
Order its factors as the address function followed by the virtual
cells in a fixed order. A product of two terms is still one term
because functions on the same cell can be multiplied locally.
Include the original decompositions and the constant. At most
$O(nP^2 B^2)$ terms are needed. Indeed a pair of monomials determines
the multiplying variable. This count is independent of the number
of lines or paths.

Apply Note 30's cell selection and restoration lemma to this
dictionary. The hypotheses are unchanged since the words have
bounded width and there are two virtual cells per clause.
For precision, use its notation $x$ for source bits and $z$ for
free unselected bits after the restriction. Write $C_D$ for
the degree-$D$ consequence space of $\Phi$ extended to $K$.
For the restricted dictionary terms $T_j$, let $W_s$ be their
span with polynomial coefficients of degree at most $s$ in $x,z$.
We use these consequences from Note 30 with $L=\Theta(n)$.

* There is a linear test condition on $W_L$. It is preserved by
  multiplication of $W_s$ elements by degree-$d$ functions when
  $s+d\le L$ (Lemma 3 there).
* $T_j Q$ passes if $\deg Q\le L$ and $Q(x,z_0)\in C_D$ for every
  fixed Boolean $z_0$ (the zero criterion).
* A polynomial $F$ of degree at most $L$ with some specialization
  outside $C_D$ fails the tests, since the robust tests span and
  the constant term can serve as center whenever its contraction
  of $F$ is nonzero.

Use [Note 30, Section 6](30-unlimited-switches.md#6-adding-all-bounded-degree-boolean-names)
with the fixed degree bound $d$ on the $b_Z$ alone. The common
multiplier theorem of [Pang, Theorem 4.3, v2](https://arxiv.org/pdf/2610.00837v2#page=8)
is applied only to these Boolean factors. In particular it needs
no degree control of the $v_Z$ here. For clarity, use the lists
of $1-b_Z$ per monomial, the auxiliary degree space specified by
specialization into $C_D$, $k_0=\lfloor L/8\rfloor$ and
$t=\lfloor L/(8d)\rfloor$. With $a=td$ the needed inequalities
$k_0+2a+2d\le D$ and $k_0+a+d+w\le L$ hold for large $n$.
The number of auxiliary bits is $\Theta(n)$, so the partial
binomial-sum ratio in Note 30 is bounded below for fixed $d$.
Decreasing $\epsilon$ therefore suffices for the union bound.

We obtain a common $F$ of degree at most $k_0$ failing the tests
and polynomials $P_M$ of degree at most $a$, exact on bounded-length
lists, with $P_1=1$. For each pair,

$$
 Q=F(P_{MZ}-b_ZP_M)
$$

specializes into $C_D$ at every $z_0$, by equation (4) there.
Map $M$ linearly to $F P_M V_M$. Initial lines pass by exactness,
since their images are zero or $F$ times an original violation.
No bound on the degree of individual summands of a vanishing
identity is needed. Their images lie in $W_{k_0+a}$.

For the multiplication step the discrepancy on $M,MZ$ is exactly
$V_{MZ} Q$. Expand $V_{MZ}$ and apply the zero criterion. To handle
the actual multiplication of the previous image, first multiply
by $b_Z$. Then multiply by each summand of $v_Z$ separately,
one cell factor at a time, and add. The address factor is now
a scalar. After **each** prefix the product belongs again to
$W_{k_0+a+d}$ by the dictionary construction, even if the full
multiplier had degree linear in $n$. Each next factor has degree
at most $w$, so the invariant persists. Formal multiplication is
injective on monomials, hence all pairs needed above occur.
Linearity handles all cancellations. The last line maps to $F$,
a contradiction.

**Application to observations.** A product of type 3 tables after
the substitution depends only on the virtual addresses and on the
two virtual words in each of the $c$ connected banks. Expand on
the point indicators of those at most $2wc$ bits. All remaining
table factors, including shifts, are single-cell or address
functions and can be absorbed into the terms. Thus $B\le 2^{2wc}$
even for arbitrarily many tables in one product. We have proved

$$
 \log P+c=\Omega(n). \tag{3}
$$

The same argument permits additional joint observations whenever
the copy substitution makes them constant off those exceptional
banks, or makes them depend only on the addresses there.

## 4. Paying once for a shared definition

Let $s_i$ be the number of terms in $H_i$ after collection.
For a formal monomial $M$, let $I(M)$ contain each extra variable
in $M$ and recursively every extra variable in the right hand
sides of those definitions. Count each index only once, regardless
of multiplicities or how many paths reach it. Define

$$
 \lambda=\max_M \sum_{i\in I(M)}\log\max(1,s_i),
 \qquad
 b=\max_M|\{i\in I(M):s_i\ge2\}|.
$$

Use the monomials of the proof and the referenced declarations.
In particular the single variable $Y_i$ occurs in (2).
Neither the number of paths nor the number of gate applications
inside an expanded formula appears in this definition.

**Theorem 3.** In the model of Section 2,

$$
 \log S+\lambda+c=\Omega(n),\qquad (b+1)\log S+c=\Omega(n). \tag{4}
$$

The second estimate follows from the first since $s_i\le S$.
With a constant bound on $s_i$, a short proof for $c=o(n)$ needs
$\Omega(n)$ nontrivial definitions in the dependency set of one
monomial. Even with unbounded $s_i$ it needs $\Omega(n)$ binary
additions there if each written sum of $s_i$ terms is implemented
separately by $s_i-1$ additions for $s_i\ge1$.

**Proof.** Work temporarily with functions on independent basic
symbols, with each Boolean symbol ranging over $\{0,1\}$ and
each other symbol over $K$. In particular two formal complements
are independent in this temporary space. We impose no semantics of
basic names in this calculation. Reduce powers using $x^2=x$ for
Boolean symbols and $u^4=u$ for field symbols. The reduced polynomial
of a function is unique, by interpolation one variable at a time
on its own domain. This is a calculation of images for a simulation.
We will implement all needed reductions in ordinary PCR.

For the image $E(M)$, start by reducing the powers in $M$.
Eliminate the extra variables in reverse topological order, reducing
the remaining powers after every step. The result is the unique
reduced polynomial on the basic domains obtained by evaluating
the definitions. When eliminating $Y_i$ its exponent in a term
is at most three. The written $H_i$ has at most $s_i$ terms,
and its square has at most $s_i$ terms by Frobenius. Its cube
has at most $s_i^2$ terms by multiplying the two. The zero
polynomial causes no increase. All uses of $Y_i$ have now been
handled, since no later substitution can reintroduce it.
It follows that

$$
 |\operatorname{supp} E(M)|
 \le\prod_{i\in I(M)}\max(1,s_i)^2\le 2^{2\lambda}=:W. \tag{5}
$$

This is why a repeated subcomputation need only be counted once.
The expansion need not be an efficient algorithm for computing
the optimal proof. Extend $E$ by linearity.

Here are details that turn the calculation into a syntactic
refutation on basic symbols.

* Basic initial equations of bounded monomial length can be reduced
  using their Boolean and fourth-power equations. Equation (2)
  maps to zero identically by interpolation, even on independent
  basic symbols. A zero line is obtainable by cancellation.
* Linear combinations commute with $E$. For multiplication of a
  previous line $P$ by a variable $Z$, first derive the ordinary
  product $E(P)E(Z)$ by multiplying by the individual factors of
  each monomial of $E(Z)$ and taking the linear combination.
  The support size of $E(P)$ is at most $SW$, and $E(Z)$ has at
  most $W$ terms by (5) or is a single basic variable. Each
  multiplier word has length at most $3S$.
* Reduce this ordinary product to $E(PZ)$. For each of its at most
  $SW^2$ monomials the old term minus the reduced term is a sum
  of at most $6S$ monomial multiples of the power equations.
  Indeed remove one excess Boolean power or three excess field
  powers per step. Each multiple uses a word of length at most
  $6S$. Subtract these corrections in PCR. The result is the
  desired image by uniqueness of the reduced representative.

The number of original lines could exceed the cost in Section 2.
There is no need to charge the same simulation repeatedly.
All line images use a common set of at most $SW$ monomials.
An ordinary product step uses prefixes from at most $S$ possible
multipliers, each with at most $W$ words of length at most $3S$.
All the input monomials for the power corrections come from
multiplying the common set by one of these words. Fix one reduction
order per monomial. Each correction then uses polynomially many
new monomials in $S$. The same bound holds for reducing the
bounded-length basic axioms. Thus the union of formal monomials
in this basic proof, including intermediate steps, has size at
most $(SW)^{O(1)}$. This argument does not count the degree of an
original monomial as a separate cost. Only reduced images and their
products are written in the simulation. The last line is 1.

Apply (3) to this proof to obtain (4).

**Optional Boolean convention.** One can declare an extra output
Boolean, allow its Boolean equation and reduce its powers as such
if $H_i$ is Boolean on the independent product of the declared
domains of its arguments. The proof above still works. A separate
complement output, if wanted, is charged as another definition
$1-Y_i$. Granting uncharged complements to all one-term gates
would change the parameter. No independence condition on basic
definitions is needed, since we keep the basic axioms themselves
in the simulation.

## 5. One family at every scale

We need an expander whose vertices can be grouped into $p^2$
equal classes, with boundedly many neighboring classes **at every
scale**. Use $h\ge 1$, $m=2^h$, $n=m^2$ and vertices $(x,y)$ modulo $m$.
Add one directed edge per vertex for each of the maps

$$
 (x+1,y),\quad (x,y+1),\quad (x+3y,y),\quad (x,y+3x).
$$

Delete loops and retain parallel edges. The degree counting both
ends is at most eight. This is a translation and shear graph of
the type studied by [Lee, *On expanders from the action of*
$GL(2,\mathbb Z)$](https://arxiv.org/abs/1301.6296), with
$S$ the upper triangular shear of coefficient three. We include
a direct expansion proof for these conventions.

**Expansion.** The translations ensure connectivity. If the
undirected edge expansion had no uniform positive lower bound,
there would be sets of size at most $n/2$ with boundary divided
by size tending to zero. Subtract the mean from their indicators
and normalize in Euclidean norm. The resulting vectors $f$ have
mean zero and change by $o(1)$ in norm under each map and its
inverse. Indeed before normalization the squared change under
one permutation is at most the boundary, whereas the squared
centered norm is at least half the size.

Use the unitary complex Fourier transform on the finite torus
and put mass $|\hat f(a,b)|^2$ on each frequency. The origin has
zero mass. Translation by one in the first coordinate acts by a
unit phase with distance from 1 bounded below when the centered
representative of $a$ has absolute value at least $m/16$.
Similarly for $b$. Hence the box $|a|,|b|<m/16$ has mass
$1-o(1)$. Frequencies are permuted by the transpose shears and
their inverses. The mass of any set changes by $o(1)$ under
these permutations by Cauchy–Schwarz applied to the difference
of the squared moduli.

In the box excluding the origin split into $H$ with
$|a|\ge |b|$ and $V$ with $|a|<|b|$. The two images
$(a,b\pm3a)$ of $H$ are disjoint, since the sign of the second
coordinate relative to the first distinguishes them. Both have
second coordinate strictly larger in magnitude. The two images
$(a\pm3b,b)$ of $V$ are likewise disjoint with first coordinate
larger. There is no wraparound in these images. All four sets are
therefore disjoint and their total mass is
$2(\mu(H)+\mu(V))+o(1)=2-o(1)$, impossible for a probability
measure. This proves a uniform expansion constant $\gamma>0$.
This Fourier calculation is separate from the proof field.

**Source degree.** Use the one-hot edge indicators and star
constraints over residues modulo three from
[Note 30, Section 7](30-unlimited-switches.md#7-a-hard-source-and-the-two-bit-upper-bound),
with charge 1 at the origin and 0 elsewhere. A star constraint
forbids each tuple of residues with signed sum different from
its charge, with positive signs at tails. Exactly one indicator
per edge must be true. The number of clauses per vertex is
bounded by a constant and all occurrences are bounded. The source
is inconsistent by summing the rows.

For clarity the character proof there works with
$D=\lfloor\min(1,\gamma)n/16\rfloor$. Expand on one-hot inputs
in characters $\omega^{l\cdot y}$ of the edge residues.
Labels supported on at most $D$ edges are identified up to the
charge phase when their difference is a gradient of a potential
supported on fewer than half the vertices. That potential is
unique by connectivity and has support at most $2D/\gamma$ by
expansion. Two such witnesses compose since $4D/\gamma<n/2$.
A forbidden star indicator is an eigenfunction of multiplication
by its row character with eigenvalue the forbidden phase. In
the identified image the same multiplication gives the required
phase, so its image is zero. Boolean and one-hot axioms already
vanish. Multiplication by an indicator within the degree bound
shifts labels by the same single-edge characters and preserves
the identifications with phases. The constant has nonzero image.
Thus there is no degree-$D$ refutation, as required for Section 3.

**Quotients.** For every power of two $p$ dividing $m$, reduce
both coordinates modulo $p$. Each class has $n/p^2$ vertices.
All four permutations commute with reduction, including inverses.
For a fixed generator and a class, the edges leaving that class
all have heads in one class, allowing for deleted loops. If the
classes differ, no loop was deleted and the edges form a matching
between them. Keep this directed bundle separate even if other
generators have the same endpoints in the quotient. Ignore internal
edges for the list of bundles. There are at most $4p^2$ bundles
and at most eight incident to each class. This property controls
the number of definitions as well as their written lengths.

## 6. Matching proofs

**Local calculation.** We will use the following elementary PCR
construction on $t$ bits, with a bounded number of extra output
variables locally defined by written sums of $2^{O(t)}$ monomials
of length $O(t)$. The outputs in this use have parallel definitions.
A bounded-degree relation on these outputs that follows on the
satisfying rows of the local clauses has a derivation of written
length $2^{O(t)}$ for $O(t)$ local clauses. Replace outputs one
at a time using multiples of their definitions. The bounded number
of replacements and factors keeps the expansion within the bound.
Use the complement and Boolean equations to multilinearize.
The resulting polynomial equals the sum of its values times
the corresponding complete Boolean assignment indicators, by
multilinear interpolation. Every nonzero summand violates a local
clause. Its assignment indicator follows by multiplying the
falsifying product by missing literals. Expanding signed literals
and implementing all the reductions by monomial multiples costs
$2^{O(t)}$, even with a polynomial overhead in $t$. Indices for
the whole instance can cost an additional $O(\log n)$ bits each.

**Localizing a selected value.** For each source indicator $x$
choose a fixed occurrence and let $X_x$ be its selected bit,
represented by the sum of the $R$ products of an address indicator
and the corresponding raw bit. Use the actual products of address
literals for the indicators. This expression is Boolean on the
entire cube. It equals the selected value at every other occurrence
of $x$ on the chain constraints. All relevant chains have bounded
length. Put

$$
 p_x=1+(\omega-1)X_x,\qquad
 A_e=p_{x_{e,1}}p_{x_{e,2}}^2 .
$$

On the entire cube $p_x=\omega^{X_x}$, so $A_e^3=1$.
On a legal one-hot row $A_e=\omega^{y_e}$ for residue $y_e$.

**One variable per directed bundle.** Choose the largest power of
two $p\le m$ with $4p^2\le k$, or take $p=1$ when $k<4$.
When $p=1$ there are no crossing bundles. Always
$p^2\ge(k+1)/16$ for $0\le k\le n$. For each crossing bundle $B$
introduce one variable with the definition

$$
 Y_B=\prod_{e\in B} A_e. \tag{6}
$$

Write the fully distributed polynomial in original bits and
literals, with no names for $A_e$, $p_x$ or $X_x$. It has
$2^{O(t)}$ terms of length $O(t)$ where $t=n/p^2$. The total
number of new variables is at most $k$.

For each quotient class $U$ derive, with $q(U)$ its charge sum,

$$
 \prod_{B\ {\rm out\ of}\ U}Y_B
 \prod_{B\ {\rm into}\ U}Y_B^2
       -\omega^{q(U)}=0. \tag{7}
$$

Indeed include the lifted tests for all stars of $U$, all incident
edge one-hot tests and the chains connecting these occurrences to
the chosen ones. These use $O(t)$ bits and clauses. On every
satisfying row multiply the corresponding vertex identities.
Internal edge contributions cancel, leaving precisely (7).
At most eight definitions occur here with output exponents at
most two. The local calculation therefore applies, also when the
local system itself has no satisfying rows. Likewise derive
$Y_B^3-1=0$ locally from each definition alone and the bit
axioms. This step uses the unconditional unit property.

Combine (7) in any order. If $P-a$ has been derived and the
next line is $Q-b$, derive $(P-a)Q+a(Q-b)=PQ-ab$ by individual
multiplications and linear combination. The product at the end
contains exactly one cube per bundle, and the charge factor is
$\omega$. Remove each cube by multiples of its equation to get
$1-\omega$, then scale to 1. This last phase takes polynomial
written length in $n$. The entire cost is
$\operatorname{poly}(n)2^{O(n/(k+1))}$. Together with (4)
and $S\ge n$ this proves (1), including the budget on the number
of nontrivial definitions reached from a single monomial.

The same crossing-graph calculation also explains why using
arbitrary macro variables for large edge sets would be misleading.
Equation (6) pays for writing their functions. If the functions
could be supplied for free, that part of the estimate would
disappear.

**When comparisons connect a bank.** For each chosen indicator
occurrence in a connected bank take cell zero as reference.
The observations determine the difference $d$ between its
selected raw bit and its reference raw bit modulo three. Sum
oriented differences on any fixed paths from the reference and
select the path by the address. A type 3 table can supply
$\omega^d$ on this bounded set of arguments. Multiplying it by
$\omega^2(u_0+\omega)$, using the single-bit shift on the
reference bit $u_0$, gives a scalar times a monomial of value
$\omega^{X_x}$. Its defining table has bounded arity in the
original bits and is valid on the whole cube.

Use these monomials for $p_x$. The local calculation gives the
individual vertex identities and the edge cube identities with
constant cost per vertex or edge. Combine them just as in (7).
One connected occurrence per needed indicator suffices here.
In particular, connecting every bank suffices with no extra
variables. In a system starting with two connected components in
every bank, adding one comparison per bank suffices, and by (3)
any polynomial-size basic proof requires $\Omega(n)$ additional
comparisons. The proof does not give a classification by the
number of connected banks alone for every intermediate pattern.

## 7. Transfer to planar weights

Use [Note 13](13-guarded-parity.md#transfer-to-all-promises-at-once)
on the lifted formula, with the layout and representatives of
[Note 29, Section 6](29-proof-alternation.md#6-planar-weights-and-mixed-multipliers).
This gives $\Omega(n)\le N\le O(n^2)$ columns, one selector cycle
of distinct two-bit weights strictly below the alternating target,
planar bipartite subcubic union and matching overlap. Use either
the selector and carry tables or the guarded tables on bits.

Use the same basic permissions on the **representatives** of the
lifted bits, with signs accounted for, and allow all Boolean-valued
definitions of fixed degree in arbitrary physical bits. The extra
definitions (2) may read any of the physical bits. Then (1) and
(4) hold with the same $n$, hence in particular

$$
 (b+1)\log S+c=\Omega(\sqrt N).
$$

For the lower bound follow
[Note 30, Section 8](30-unlimited-switches.md#8-the-physical-encoding).
In the forward assignment every physical bit is a bounded table
of lifted bits. Each physical test follows from a bounded list
of lifted clauses on this assignment. The signed representatives
carry the lifted bits even off satisfying inputs. These facts are
unaffected by the number of cells in a bank since they concern
the compiler of a width-three CNF. After the copy restriction
the raw degree of each physical bit for fixed addresses is
bounded. At every specialization of the free bits, expand a
physical violation on the bounded union of its support and the
supporting source clauses. Each nonzero assignment indicator
is a multiple of an original violation. Hence it is in $C_D$
and the initial-line argument of Lemma 2 applies. The reduction
of extra definitions in Section 4 is independent of the layout.

For the upper bounds first recover the lifted clauses on the
representatives in polynomial size by the reverse derivation
of Note 29. Use Section 6 on these literals. There is no need
to expand the physical layout inside each quotient class.

This model charges a shift on any other physical bit as an extra
definition. Such a shift has only two terms. In particular with
$c=o(n)$ and only these additional shifts, a polynomial-size proof
needs $\Omega(n)$ of them together in a monomial by (4).
The distinction matters because physical auxiliary bits can
already combine addresses and data, as Note 30 demonstrates.

## 8. Reproduction and limits

From the repository root with Python 3.10+ and the standard library,
using a fresh directory for the traces, run

```sh
python3 -B research/parity/joint_checks.py
dest=$(mktemp -d)
python3 -B research/parity/bundle_proofs.py --export "$dest"
python3 -B research/parity/bundle_proofs.py --verify "$dest"/*.json
python3 -B research/parity/bundle_verify.py "$dest/path0.json"
```

[Joint checks](parity/joint_checks.py) enumerates all simple comparison
graphs with each present edge oriented one way, on two and four
cells. On four cells it finds 624 connected and 105 disconnected
cases. It tests recovery along paths and the copy restriction.
It also exhibits the need to specify **when** rank is measured.
With two disjoint comparisons per bank on single-bit coordinates
take $\omega^{\sum_C d_{01,C}d_{23,C}}$ for the joint table.
Before copying, setting cells zero and two to 0 leaves the matrix
$(\omega^{u\cdot v})_{u,v\in\{0,1\}^j}$ on $j$ banks. It is
the tensor power of an invertible two-by-two matrix. The script
checks ranks through 256. After copying on components the table
is 1.

The same script compares reverse elimination with direct evaluation
on 10,240 inputs across 160 small circuits, including shared gates,
large exponents and zero polynomials. It replays power corrections
for multiplication. In (5) the square on the term count is sharp
for a single gate. Write $Y=\sum_{j=1}^s u_j$ with independent
field inputs. Then $Y^3=\sum_{i,j}u_i u_j^2$ has $s^2$ distinct
reduced monomials. The check covers $2\le s\le16$ and a shared
three-term gate reused through four product gates.

[Bundle proofs](parity/bundle_proofs.py) checks all scales for
$m=2,4,8,16,32,64$ (27 quotients and 5,466 budgets), including
matching sizes and class sums for planted flows. Exhaustive cuts
give minimum edge expansion 3 and 2 for $m=2,4$ respectively.
There are two levels of exported proof.

* At $m=16$ the five quotient traces start **from** the class
  and cube equations. Their reader constructs these equations
  directly from the quotient coordinates. The largest trace
  uses 1,248 blocks and 1,477,578 individual multiplications.
* The complete small trace uses a path on four vertices with
  arcs $0\to2$, $1\to3$, $0\to1$ and charge 1 at vertex 3.
  This tests an internal edge and a bundle of two edges between
  classes $\{0,1\}$ and $\{2,3\}$. It starts from the actual
  two-cell lift (376 bits and 1,138 clauses), bit axioms and one
  definition with 256 terms on its right. It reuses the clause
  derivations of [Note 30](parity/probe_proofs.py) and combines
  them by interpolation on one-hot tuples. The reader constructs
  the definition directly from the raw bits. There are no shift
  axioms in this trace. The proof uses 1,024 blocks and 1,127,330
  individual multiplications.

A block sums scalar multiples of earlier lines multiplied by
explicit words. Replay works in the formal ring without implicit
power reductions and requires the last line to be 1. Generation
also checks rejection of scaled conclusions and of the same proofs
on zero-charge controls. The latter have the zero flow as a solution.

A [standalone path checker](parity/bundle_verify.py) imports no
generator code. It reconstructs the clauses, uses polynomial
arithmetic modulo $t^2+t+1$ and encodes exponents as integer digits
with a radix larger than a formal degree bound (36 here). It finds
$Y+1$, $Y^2+\omega$ and $Y^3+1$ individually before the final 1.
Changing the constant coefficient of the definition or switching
to zero charge defeats the same transcript.

The path is a small test of the derivation, outside the expander
family. No full lifted torus or physical refutation is generated.
These checks do not prove the asymptotic bounds.

**Open boundary.** A table of all raw data alone can still have
large rank after the copy restriction. The prefix argument does
not settle whether arbitrary such data functions, combined with
separate address functions and the bounded-degree Boolean names,
give polynomial proofs. A lower bound there would have to cope
with high rank at essentially no cost.
