# Reconstructing addresses from the data alone

Note 32. Base [e345aa71f3b76889f00cbbaa5820bfb692f0df5b](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/e345aa71f3b76889f00cbbaa5820bfb692f0df5b).
[Checks](parity/data_checks.py), [proof generator](parity/data_proofs.py)
and [standalone reader](parity/data_verify.py).

## 1. The two-cell question

Can arbitrary functions of the raw data, kept separate from functions
of the addresses, give short proofs in the setting of
[Note 31](31-joint-tables.md)? **Yes for two cells.** In fact we can
use only Boolean gates on the data, with their ordinary definitions.
The gates never see the addresses. They reconstruct an address
vector that need not equal the original. The proof transfers the
existence of the original choice to the correctness of the
reconstructed one.

Use the width-three lift of [Note 30, Section 2](30-unlimited-switches.md#2-a-two-cell-lift)
with two cells per clause, applied to the explicit mod-three sources
of [Note 31, Section 5](31-joint-tables.md#5-one-family-at-every-scale).
Write $n$ for the number of source vertices. The number of input
bits plus clauses is $\Theta(n)$. We use ordinary explicit polynomial
calculus with resolution (PCR), multiplying by one formal variable
at a time, taking linear combinations and ending with 1. There
is no implicit reduction of powers. We distinguish two ways of
allowing functions.

**Theorem 1 (written gates).** Over every field these lifted formulas
have bounded-degree PCR refutations with $O(n^3)$ gates, lines and
total monomial occurrences. Every new variable is Boolean with a
bounded-fan-in, bounded-size definition using raw data bits and
earlier such gates only. No semantic identities are required.
Over $\mathbb F_4$, without those gates, even all the basic names
of Note 31 with no comparisons still require $2^{\Omega(n)}$
distinct monomials. Moreover, any polynomial-size proof using the
additional bounded-size written gates needs $\Omega(n)$ of them by
[Note 31, Theorem 3](31-joint-tables.md#4-paying-once-for-a-shared-definition).
We do not match that gate count in the written model.

**Theorem 2 (global tables).** Over $K=\mathbb F_4$ take the basic
permissions of Note 31 with no comparisons. Adjoin $k$ new Boolean
tables, each on *all* raw data, and allow true initial identities
affine in the $k$ outputs, of bounded total monomial length.
Boolean axioms for the outputs are also allowed. Then

$$
 \log_2 S+k=\Omega(n).
$$

Here $S$ counts $n$, used symbols and distinct monomials in the
proof as in Note 31. The bound holds even if the new tables read
the addresses and all other original bits too. With $O(n)$ tables
of the data alone there are proofs with $S=O(n)$, using identities
that have only polynomially many terms. Thus the threshold for
polynomial size in this model is $\Theta(n)$. Also **any** choice
of dual certificates in Section 4 must have an individual output
of exponential tensor rank over $K$.

Section 5 proves the lower bound. Section 6 shows why the degree
in the table outputs matters. For identities involving products of
at most $b$ outputs per term, with boundedly many output monomials
per identity, the sharp threshold with *mixed* tables is
$\Theta(n^{1/b})$ for each fixed $b\ge1$. We give a weaker
lower bound without the sparsity assumption. The mixed construction
there does not settle the data-only threshold for $b>1$.

These statements are about proof complexity. Checking a free
semantic identity can itself require proving unsatisfiability.
Theorem 1 avoids this issue. None of the bounds separates P from NP.

## 2. A reconstruction lemma for arbitrary sources

Let a source CNF have $m$ nonempty clauses of width at most a
fixed $w$, using distinct variables within a clause. Omit unused
variables. Index the clauses by $1,\ldots,m$. In bank $i$ there
is one address bit $a_i$. Cell $t$ has one raw bit per literal
position, before taking its sign. The lift computes both signed
ORs, requires the selected one true, and links consecutive
occurrences of a variable by conditional equality for each of
the four pairs of addresses. Use the specified gate clauses
of Note 30. Denote the entire raw array by $X$. Set $a_0=0$.

For fixed $X$ these constraints on $a$ are just a signed graph.
To see this, for an occurrence with raw pair $u,v$ the selected
value is

$$
 u+(u+v)a_i\quad\text{over }\mathbb F_2.
$$

It is a constant, an address or its negation. An invalid cell $t$
forces $a_i=1-t$. Equality of two selected occurrences gives one
equation with at most two address bits. Use vertex 0 for a missing
endpoint. In particular a false constant equation is a loop
of offset 1 at 0. Write an active edge $(i,j,r)$ for the requirement
$a_i\oplus a_j=r$, $r\in\{0,1\}$. This use of XOR is a Boolean
description independent of the PCR field.

**Local derivations.** For any fixed number of Boolean variables,
a bounded-degree polynomial consequence valid on all satisfying
assignments of bounded-size polynomial premises has a constant-size,
bounded-degree PCR derivation. Eliminate complements and reduce
powers by monomial multiples of the axioms. Expand in complete
Boolean assignment indicators. For an assignment with nonzero
target value, multiply a premise nonzero there by its indicator
and divide by its value there, reducing powers again. This derives
that indicator. The bound depends on the fixed local parameters,
including the degrees. The same argument applies when variables
are gates viewed as bits with their immediate defining equations.
We use this fact only on bounded sets, always with the needed
premises already available.

Introduce activation bits for each possible outcome of each local
test by gates on the raw bits. For example, determine the offset
and the surviving endpoints of an equality by the four raw bits.
Merge parallel activations of the same type by binary ORs.
The preceding local argument derives

$$
 E_{ij}^r=1\ \Longrightarrow\ a_i\oplus a_j=r. \tag{1}
$$

Throughout, such an implication denotes its forbidden Boolean
rows, or equivalently the polynomial of its violation. For OR
merges propagate (1) at each binary gate. Use 0 for an absent
activation and identify reverse edges. A loop with offset 1 is
proved inactive by (1).

**Elimination.** Keep vertex 0. Remove $k=m,m-1,\ldots,1$.
Save the current incident edges for reconstruction. Before
removing $k$, for each $i,j<k$ including $i=j$ and each $r,s$
insert

$$
 E_{ik}^r\land E_{jk}^s
 \quad\text{into the OR for } E_{ij}^{r\oplus s}. \tag{2}
$$

Preserve the old activations among the remaining vertices.
Each inserted guard implies the new relation by the two old
instances of (1). The old address $a_k$ is used in this derivation,
never in the new gate definitions. This proves (1) at every stage.
At the end the contradiction loop at 0 is inactive.

**Reconstruction.** Put $b_0=0$. Insert $k=1,\ldots,m$ in this
order, maintaining (1) with $b$ instead of $a$ on the corresponding
remaining graph. Each saved active edge to $i<k$ requests
$b_i\oplus r$. Any two active requests agree, by (2) and the
already proved relation on $i,j$. This includes two requests to
the same vertex with opposite offsets.

Start at 0 and scan the requests, replacing the current value by
the requested bit when the guard is active. The last value is
$b_k$. After each update derive that every active request already
processed is met. For an old request this is a bounded implication
from its previous conclusion, pairwise agreement with the new
request and the update gate. For the new one use the update
alone. Inactive self-loops and offset-zero self-loops need no
update. The old edges among lower vertices are covered since
their activations imply the merged ones. The total cost of
(2) and all the scans with their proofs is $O(m^3)$, counting
$O(k^2)$ bounded steps at each $k$.

For each source variable choose one occurrence and compute
its selected raw bit using the new $b$, by a Boolean gate.
All occurrences agree along their chains. For each bank the new
choice satisfies its signed clause by the invalid-cell guards.
Derive these facts locally, propagate equality down each chain,
and replace at most $w$ occurrences per clause. This yields
every source clause on the chosen bits. All added gates are
functions of $X$ alone, including on inputs with no consistent
address vector.

**Reconstruction lemma.** With the stated cost and bounded degree,
the lift derives a copy of the source on new data-only bits.
Consequently any subsequent PCR refutation of that source using
written Boolean gates can be appended, replacing source bits
by the chosen bits. Formal complements can be defined explicitly.
No assumption of unsatisfiability enters the reconstruction.
In particular for every satisfiable source the construction
succeeds on any raw array admitting an address assignment.

## 3. Finishing with Boolean gates over any field

For completeness the mod-three sources needed in Theorem 1
have bounded-degree polynomial proofs with Boolean gates over
every field. Each edge has three one-hot bits for its residue.
The source clauses enforce one-hot and forbid each tuple at a
vertex whose outgoing minus incoming sum violates the vertex
charge. Degrees of vertices and occurrence counts are bounded.
The total charge is one modulo three.

List the signed edge occurrences by vertex. Maintain a one-hot
triple for the running sum modulo three by fixed Boolean gates,
starting at zero. Each update and its one-hot property have
bounded proofs, since the incoming state is one-hot and the
edge bits are one-hot. For each vertex, the bounded set of
updates and its star clauses gives the change by its charge.
Starting from zero derive final residue one.

Reorder the same list by adjacent swaps to put the two occurrences
of each edge together. At each swap create just the new intermediate
state after the first of the two items. Keep the old state after
both. Its transition from the new intermediate state with the
second item follows locally by commutativity of addition modulo
three and the old two transitions. Keep that derived transition
as a premise for later swaps. Thus $O(n^2)$ bounded steps suffice,
even when some of the literals coincide. In the paired order
every pair contributes zero. The same final state has residue
zero, yielding 1 by the local argument. These gates use only
reconstructed source bits. This proves Theorem 1.

Only the truth table of the three-state update uses addition
modulo three. Its Boolean definition and all its local verifications
work also in characteristic three. Bounded-fan-in gates can be
split into binary AND, OR and NOT gates with bounded overhead.
If the basic permissions of Note 31 are extended to arbitrary
data tables and bounded-length identities, possibly nonlinear in
the table outputs, the gates can also be named as parallel tables
with their immediate gate equations used as such identities.
In the written version they are ordinary acyclic extensions.
Count a separate complement when used, at constant overhead per
gate as in Note 31, Section 4.

## 4. A linear number of global Boolean outputs

We now work over $K=\mathbb F_4$. For each of the $O(m)$ original
local checks write the single affine binary equation on the
addresses from Section 2. Keep the coefficients as bounded
Boolean functions of the raw bits. An implication forbidding
choice $t$ has violation equal to its invalidity bit times
$[a_i=t]$. For equality take the XOR of the two lookup expressions.
Collect the equations as

$$
 B(X)a+c(X)=0. \tag{3}
$$

Each row has at most two address columns. It follows locally from
the lift by the same bounded derivation as (1). For every fixed
raw array, (3) is consistent over the binary field exactly when
some address choice extends to a satisfying assignment with those
raw bits. All original gates can be filled honestly. In particular,
if the source is unsatisfiable, (3) is inconsistent for every $X$.

Choose one binary vector $u(X)$ per array with

$$
 u(X)^\top B(X)=0,\qquad u(X)^\top c(X)=1. \tag{4}
$$

Such a vector exists by linear separation of $c$ from the column
space. Gaussian elimination with a fixed pivot order computes
one in polynomial time. Introduce one Boolean table per entry
of $u$. Equations (4) are true initial identities on the entire
original cube. Their monomials have bounded length and are linear
in the new tables. Multiply each row of (3) by its table, add,
then cancel the address terms using the column equations of
(4) multiplied by their respective addresses. The last equation
of (4) gives 1. This uses $O(m)$ distinct monomials including
the intermediate sums. The identities of (4) depend on global
inconsistency. Their permission is essential to this particular
short argument. Sections 2–3 give a separate syntactic proof
with more gates.

**Rank of a selector.** View a function of $X$ as a tensor with
one factor per individual raw cell, before fixing any data.
For any choice satisfying (4) on the Note 31 sources, some
$u_i$ has rank $2^{\Omega(n)}$ over $K$. Indeed apply
[Note 31, Lemma 2](31-joint-tables.md#3-restoring-tests-for-tables-of-unbounded-degree)
to this very proof, with the original bits in the bounded Boolean
part. Take the identity two-cell restriction. No product requires
more than one table factor. The proof uses no Boolean equations
for $u_i$ and its size is linear. Therefore the maximum rank in
that lemma is already attained by a single table, up to the
constant 1. This concerns tensor rank with individual factors,
without asserting high rank across any particular bipartition.

## 5. Fixing arbitrary table values in a proof

Here are the exact conventions for the lower bound. Keep the
original and basic names in [Note 31, Section 2](31-joint-tables.md#2-formula-observations-and-proof-rules)
for two cells with **no comparisons**, and no written extra
definitions in this model. Add $k$ Boolean symbols $Y$ with
arbitrary meanings on the original cube. Allow their Boolean,
complement and fourth-power equations. For the other additional
initial identities use bounded total monomial length after
collection and require validity everywhere on the original cube
with names evaluated. In testing the dependence of these
identities on $Y$, substitute $1-Y_i$ for a formal complement and
reduce each Boolean power. In Theorem 2 the resulting polynomials
must be affine in $Y$. Products and derived lines are unrestricted.
All length and basic degree bounds are fixed independently of $n$.

The point is to choose a single constant setting of $Y$ without
paying for the ranks of the functions they originally represented.

### 5.1. The input from the two-cell lower bound

We give details of which parts are used so that the order of
choices is explicit. Assume $S<2^{\epsilon n}$ for a sufficiently
small fixed $\epsilon>0$. Apply
[Note 30, Sections 3–6](30-unlimited-switches.md#3-separating-a-dictionary-of-products)
to the **basic factors only**, ignoring all $Y$ factors and
their complements. In its notation form one dictionary term
$V_M$ per proof monomial, the product of the single-cell tables,
shifts and address tables, and include 1. Evaluate the original
gate bits honestly. The remaining factors other than $Y$ are
Boolean of bounded degree for each fixed address vector.
All table factors used here have bounded degree for fixed
addresses too, though their products need not. The usual
dictionary has at most $S+1$ entries. Deleting factors in this
bookkeeping does not delete the original formal monomial labels.

Choose the addresses and fix some unselected cells as in that
note. Identify selected positions with their common source bits
$x$ and leave free cells $z$. Use its degree-$D$ binary consequence
space $C_D$ extended to $K$ and write $H\equiv0$ if
$H(x,z_0)\in C_D$ at every Boolean setting $z_0$. All uses are
within degree $D$. This relation is linear and allows multiplication
by polynomials while the degree sum stays within $D$. We use
multilinear representatives. A zero function reduces to zero
by Boolean reduction. The source degree argument and parameters
are those of Note 31, Section 5.

Use the same common multiplier step as
[Note 30, Theorem 5](30-unlimited-switches.md#6-adding-all-bounded-degree-boolean-names),
based on [Pang, Theorem 4.3, v2](https://arxiv.org/pdf/2610.00837v2#page=8).
The lists of failures are those of the remaining basic Boolean
factors. Write $b_Z,v_Z$ for the Boolean and table parts of one
basic symbol and take both to be 1 for a $Y$ literal. With
$L=\Theta(n)$ the test parameter of Note 30, the construction
gives

* $F\not\equiv0$, $\deg F\le L/8$,
* polynomials $P_M$ of degree at most $L/8$ for the Boolean
  products, exact on all bounded-length initial monomials, with
  $P_1=1$,
* $F(P_{MZ}-b_Z P_M)\equiv0$ for every occurring multiplication
  pair.

Indeed the lists have size at most $S$ in number, the single
factor degree bound $d$ is constant, and one takes
$\lfloor L/8\rfloor$ and $\lfloor L/(8d)\rfloor$ as the multiplier
degree and number of approximating factors. The binomial-sum
ratio there stays bounded below and its degree comparisons have
the same slack. For a $Y$ literal the error comparison just
uses the unchanged list. No assertion about its original degree
is required.

**Fixing criterion.** Suppose a constant binary vector $y$ and a
polynomial $G$ of degree at most $L/4$ satisfy

$$
 FG\not\equiv0,\qquad FG\,E(y)\equiv0 \tag{5}
$$

for every additional identity $E$ after the above restriction,
with basic symbols evaluated. Each $E(y)$ has bounded degree
in $x,z$ since its monomials have bounded length. Then the
refutation is impossible.

In fact let $c_M$ be the value of the $Y$ literals in $M$ at $y$.
Map each monomial to $c_M FG P_M V_M$ and extend linearly.
The images lie in $W_{L/2}$ of Note 30. Initial identities
pass its tests by (5) with the constant dictionary term.
Boolean and complement equations for the new symbols vanish.
Source violations pass by the same zero criterion, since they
are zero or original violations times $FG$. For multiplication
by $Z$, actual multiplication of the previous image by the
evaluated basic factor or the chosen scalar preserves the tests
by Lemma 3 there. For each pair the discrepancy is

$$
 c_{MZ} V_{MZ} G F(P_{MZ}-b_ZP_M).
$$

The coefficient of the dictionary term has degree at most
$L/2+d$ and specializes into $C_D$, so it also passes. All these
steps fit within $L$ for large $n$. Every needed pair occurs by
injectivity of formal multiplication. The last image is $FG$,
which fails the tests by robust spanning with constant center,
as in Note 30. This proves the criterion.

### 5.2. The affine case

Split the coefficients of the restricted identities in the
binary basis of $K$. We have a system

$$
 A(x,z)Y=t(x,z)
$$

over $\mathbb F_2$ with all entries of degree at most a fixed
$e\ge1$. It is consistent at **each** cube point, by the original
meanings of the tables. We use only this semantic fact. The two
binary coordinates are taken before multiplying by $F$.

Choose a square minor $\Delta$ of $A$ of largest order $r$
such that $F\Delta\not\equiv0$, allowing the empty determinant 1.
For the following argument suppose $k$ is at most a sufficiently
small constant times $n$, say $6e(k+1)\le L/4$. Let $I,J$ be the
selected rows and columns. For $r$ binary values $y_J$ set the
other outputs to 0 and form the indicator

$$
 H_y=\prod_{i\in I}\big(1+t_i+\textstyle\sum_{j\in J} A_{ij}y_j\big).
$$

On points with $\Delta=1$ precisely one such $y$ works on $I$.
Thus $\sum_y\Delta H_y=\Delta$ on the cube. Some choice has
$F\Delta H_y\not\equiv0$. Put $G=\Delta H_y$, of degree at most
$2er$.

For any other row $l$ let $\Gamma$ be the bordered determinant
on rows $I,l$ and columns $J,t$. We need $F\Gamma\equiv0$.
Pointwise consistency alone would express $t$ in terms of
columns of $A$ with potentially high-degree coefficients.
Here is the bounded-degree argument.

Abbreviate the bordered matrix by $M$. For each **constant**
binary row vector $\lambda$ of length $r+1$, let $D_\lambda$
indicate $\lambda M=(0,\ldots,0,1)$, a product of $r+1$ equality
tests of degree at most $e$ each. Wherever $\Gamma=1$ there is
exactly one such vector. Put $U=F\Gamma D_\lambda$. Write $v_j$
for column $j$ of $A$ restricted to these rows. On the support
of $U$, Cramer's rule gives

$$
 \lambda v_j=\det[\,v_J\mid v_j\,].
$$

For $j\in J$ this is zero. For every other $j$ the determinant
is a larger minor of $A$, hence $U(\lambda v_j)\equiv0$
by maximality and bounded multiplication. Yet on this support
at least one $\lambda v_j$ must be 1, since $\lambda$ takes
value 1 on $t$ and the system has a solution at each point.
Thus $U\prod_{j=1}^k(1+\lambda v_j)=0$ on the cube. Telescoping
the product gives $U\equiv0$. The degree cost beyond $F$ is
at most $3e(r+1)+ek$, including the larger minor. Summing over
$\lambda$ proves $F\Gamma\equiv0$.

Add the fixed combination of the columns $J$ with coefficients
$y_J$ to the last column of $M$. Wherever $H_y=1$ the first
$r$ entries in that column are now zero. Hence

$$
 FG(t_l+A_l y)=F H_y\Gamma\equiv0.
$$

The selected rows already vanish after multiplication by $G$.
This proves (5), including $r=0$ and $r=k$. All the degree costs
fit by the assumed bound. It follows that $\log_2 S+k=\Omega(n)$,
proving Theorem 2. The argument does not charge the size of the
truth tables and does not require the coefficient polynomials
to have few terms.

## 6. Higher products of table outputs

Keep the bounded initial length, allowing nonlinear identities.
Write each binary coordinate of an identity as a sum of squarefree
monomials in $Y$ with coefficients in the other symbols, after
eliminating complements of $Y$. Let $M$ count distinct output
monomials including 1 across these identities, and $u$ bound
the number per identity (take at least 1). Let $b\ge1$ bound
their degree in $Y$. Do not count the automatic Boolean,
complement and fourth-power equations of $Y$.
Then

$$
 \log_2 S+Mu=\Omega(n),\qquad M\le\sum_{j=0}^b\binom{k}{j}. \tag{6}
$$

To see this, start with $G=1$ in Section 5.1 and with all binary
vectors $y$ as candidates. If some candidate passes (5) for every
identity, stop. Otherwise take a candidate and a failed binary
row $E$, so $FG E(y)\not\equiv0$. Partition by the values of the
at most $u$ binary coefficients of this row on $x,z$. At least
one part has $E(y)=1$ and $FG$ times its indicator inequivalent
to zero, by summation. Multiply $G$ by that indicator and
require the row with those constant coefficients to vanish on
all remaining candidates.

The candidates remain nonempty. The current $FG$ is not the
zero function, and at any point in its support the actual
table outputs meet all imposed rows. The new coefficient vector
is linearly independent of the previous ones because the
removed candidate annihilated all previous rows. There are at
most $M$ such steps. Each costs degree at most $eu$ with $e$
as in Section 5.2. If $eMu\le L/4$, the fixing criterion applies.
This proves (6). In particular even with dense identities
polynomial size requires $k=\Omega(n^{1/(2b)})$ for fixed $b$.
For affine identities the bordered-minor argument is stronger.

**Sharpness for sparse mixed identities.** If $u$ is bounded,
the lower bound for polynomial size is $\Omega(n^{1/b})$.
Here is a matching construction allowing outputs on the entire
original cube. List the $q=O(n)$ input clauses of the unsatisfiable
lift, let $d=\lceil q^{1/b}\rceil$, and index them by distinct
tuples in $[d]^b$. On each original assignment choose the first
violated clause. Use $bd$ Boolean tables $Y_{ij}$ indicating
the $j$th choice in coordinate $i$ of its tuple. Another $O(bd)$
tables give prefix sums in each coordinate, which are bits because
the rows are one-hot. Their three-term identities and endpoints
give $\sum_j Y_{ij}=1$ with boundedly many output monomials per
initial identity.

For a tuple $t$ put $P_t=\prod_{i=1}^b Y_{i,t_i}$. Add the true
identity $P_t(1-V_t)=0$ where $V_t$ is its input clause violation,
or 0 for an unused tuple. These identities use at most $b$ outputs
per monomial and total monomial length at most $b+3$. From the
input violations derive $P_t=0$ for every tuple. Multiplying
the row-sum equations out by ordinary monomial multiples gives
$\sum_t P_t=1$ at polynomial cost for fixed $b$. This is a
contradiction. The choice of a violated clause uses both sides.
The construction illustrates the strength of the free identity
rule. It gives no corresponding upper bound for data-only tables.

**Field-valued outputs.** The affine lower bound and both threshold
orders extend to arbitrary $K$-valued tables. In the argument
for (5) parameterize each field output by two binary coordinates
$y_0+\omega y_1$. This only changes the choice of constants and
the system used to find them. Every assigned field constant
satisfies its fourth-power equation. Affine rows remain affine,
and an identity of output degree at most $b$ still has degree
at most $b$ in those coordinates, with at most $2^b$ terms per
original output monomial before collection. Count powers with
multiplicity in this degree for field symbols. The two upper
bounds already use binary-valued functions, and neither needs
Boolean axioms for their outputs.

## 7. Scope of the separation

* At two cells, the address equations (3) are affine for every
  raw array. The repeated graph operations in Section 2 provide
  a way of implementing the reconstruction inside PCR. The
  high-rank tables required by Note 31 can therefore arise from
  ordinary gates on one side alone.
* At four cells, arbitrary lookups on two address bits already
  include AND. Even the allowed address set of a single bank
  can have size three, for example when just the last cell is
  invalid. Such a set is not an affine subspace or a projection
  of an affine solution set. This rules out the exact affine
  reconstruction of Section 2 on arbitrary such banks. It leaves
  the proof size with general data tables open there.
* For the planar compilation with the representatives of
  [Note 31, Section 7](31-joint-tables.md#7-transfer-to-planar-weights),
  the polynomial constructions transfer by first deriving the
  lifted clauses on the representatives. Every new gate or table
  reads only the indicated representatives, with signs corrected.
  For the lower bounds use the same basic physical permissions
  with no comparisons. Under the forward assignment every
  physical bit has bounded raw degree at fixed addresses and the
  original physical violations pass the initial tests as in
  that section. The restricted coefficient bound $e$ stays
  constant, and pointwise consistency holds by evaluating the
  tables on that full physical assignment. Thus the same lower
  bounds hold in $n$, hence in particular with $\Omega(\sqrt N)$
  on the right for $N$ columns. This uses a designated projection
  and makes no claim of recovering it from the weights.

## 8. Reproduction and limits

From the repository root with Python 3.10+ and the standard library,
using assertions, run

```sh
python3 -B research/parity/data_checks.py
dest=$(mktemp -d)
python3 -B research/parity/data_proofs.py "$dest"
python3 -B research/parity/data_verify.py "$dest"/data*.json
```

[Finite checks](parity/data_checks.py) compares independent evaluation
of the clause and link violations with their reconstruction from the
zero and unit address vectors. It checks every raw array and address
choice for five tiny sources (69,908 arrays in total). For each array
it checks either a solution or a binary certificate (4). It also
runs the actual gate decoder on 256 planted zero-charge arrays of
the two small graphs below. All the resulting assignments satisfy
the lifted clauses, including the 230 cases where the decoder
changes the address vector.

The same script checks the bordered determinant, the dual-vector
partition on the invertible border, the telescoping identity and
the fixed-solution indicator step. It enumerates the 29,368
consistent local systems of $r+1$ rows on $k$ columns for
$0\le r\le k\le3$, taking the first $r$ columns as $J$ by symmetry.
Of these, 767 have invertible border. It checks the signed state
updates on 108 adjacent-swap inputs. Finite tests of these identities
do not establish the asymptotic degree estimates.

[The generator](parity/data_proofs.py) uses the two-cell clauses of
Note 30, discarding its extra names. It writes truth-table gate
definitions and resolution steps with explicit weakening. Every
gate has at most four input bits. The reader
[data_verify.py](parity/data_verify.py) imports no project code.
It reconstructs the clauses, forbids address and original auxiliary
inputs to the added gates, checks all source clauses on reconstructed
bits at a marked step before any empty clause and replays the
refutation. Gates are specified by their full bit tables on their
immediate inputs. The forbidden rows of a gate are also bounded
local consequences of its polynomial definition and bit axioms.

Each resolution step has a direct PCR check over the integers.
For the target falsifying monomial $T$, multiply each parent by
the missing factors to obtain $Tx$ and $T\bar x$, then subtract
$T(x+\bar x-1)$. The reader checks this identity with distinct
formal literals and no implicit power reductions. Weakening
multiplies by the new factors. This proves validity over every
field. The maximum degree in the replay from gate rows is nine.

| Directed edges | Lift clauses | Gates | Resolutions | Weakenings | Total rows |
|---|---:|---:|---:|---:|---:|
| $0\to1$ | 246 | 281 | 4,924 | 132 | 7,411 |
| $0\to2,\ 1\to2$ | 692 | 1,888 | 27,367 | 352 | 39,024 |

The charge is one at the last vertex and zero elsewhere.
The reader rejects changing to zero charge, inserting an address
as a gate input, or damaging a resolution pivot. These small
proofs finish by exhaustive resolution on at most six reconstructed
bits. They test the entire reconstruction but do not implement
the asymptotic reordering proof of Section 3 on the expander
family. No full planar proof trace was generated.
