# Unlimited Boolean outputs and the tree-depth of their identities

Note 36. Base [6166c022b885e57cfd65f9e78250d3a214b4f346](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/6166c022b885e57cfd65f9e78250d3a214b4f346).
[Selector checks](parity/selector_checks.py) and
[identity and chain checks](parity/identity_checks.py).

## 1. Count interactions in the identities

[Note 35](35-address-messages.md) bounds proofs that have access
to a short message from the addresses. We now allow **any number
of arbitrary Boolean outputs, even on the data and addresses
together**. The whole input may be recoverable from them. The
restriction concerns which outputs occur together in the initial
equations of the proof.

**Theorem 1.** On the four-cell lifts of [Note 33](33-four-cells.md)
with the basic permissions below, add any number of arbitrary
Boolean outputs. Form a graph on these outputs by joining two
if a used initial identity contains both, possibly in different
monomials. For any fixed bound on the tree-depth of this graph,
every explicit PCR refutation over $\mathbb F_4$ needs
$2^{\Omega(n)}$ distinct monomials. There is **no** interaction
restriction on derived lines, including a single product
containing arbitrarily many outputs.

Allowing a path instead of bounded tree-depth admits linear-size
refutations under the same semantic identity rule. Even with
written definitions alone there are polynomial-size proofs with
constant pathwidth and bounded degree of the interaction graph.
These upper bounds use mixed inputs.

**Family and rules.** Here $n$ counts vertices in the one-hot
mod-three source on the translation and shear graph of
[Note 31, Section 5](31-joint-tables.md#5-one-family-at-every-scale)
and is the square of a power of two. Use its width-three lift
with four cells per source clause, of size $\Theta(n)$. Write
$X$ for all raw data and $A$ for all two-bit addresses. A
selected word has to satisfy its clause and repeated selected
occurrences must agree. Measure all functions after filling
the original gates honestly.

Use ordinary formal polynomial calculus with resolution (PCR)
over $K=\mathbb F_4$, multiplication by one variable, linear
combinations and conclusion 1. Count the union of formal
monomials after collection, including used axioms, as $S$.
Allow arbitrary sharing and degree. Include input violations,
Boolean and formal complement equations for Boolean symbols,
fourth-power equations, and arbitrary true initial identities
of bounded monomial length with no bound on the number of terms.
Each name has a fixed meaning on the full original cube. True
identities must hold on that cube when names are evaluated.

Keep the following basic permissions simultaneously.

* Original bits and their complements, and any Boolean names
  of bounded address degree for fixed $X$, with no degree
  bound in the data.
* Arbitrary field tables on all the data alone and arbitrary
  field tables on cliques of one graph of bounded degree on
  address sites. This includes original single-bit shifts by
  adding the bounded-degree occurrence links as in Note 33.

Only the **extra** outputs are vertices of the interaction
graph. Identify a complementary name with its output. Each
identity makes its whole output scope a clique. Basic names
stay at their given evaluations. The distinction between
basic and extra names is fixed in advance.

Tree-depth is the minimum height of a rooted forest on the
vertices such that the endpoints of every edge are comparable
by ancestry. Count height in vertices, with the empty forest
of height zero. A star has height at most two regardless of
the number of leaves. A bound on the height concerns neither
proof depth nor a circuit computing the truth tables.

**Method.** At fixed data the used identities form a system
solvable at every address. We choose new Boolean answers of
bounded polynomial degree satisfying all of them at once.
They need not reconstruct the declared answers. The main
step separates two disjoint unions of supports of low-degree
polynomials by another polynomial of bounded degree, regardless
of the number of polynomials. This allows reconstruction after
elimination in a forest with unbounded branching.

The argument also gives a quantitative result for growing
height, field outputs and the products in which they occur.
The unrestricted case of arbitrary separate global tables
on the two sides remains open.

## 2. A polynomial separator under a promise

In this section all polynomials are binary functions on a
Boolean cube with multilinear degree. We count the zero
function as degree zero. A promise $H$ is a binary polynomial
and applies where $H=1$.

**Lemma 2.** Let $\mathcal U,\mathcal V$ be finite lists of
polynomials of degrees at most $a,b$ respectively. Suppose
$Huv=0$ on the cube for every $u\in\mathcal U,v\in\mathcal V$.
There exists a polynomial $Q$ supported on $H=1$ such that
on the promise

* $Q=1$ wherever some $u$ is nonzero,
* $Q=0$ wherever some $v$ is nonzero.

If $\deg H\le s$, one can take

$$
 \deg Q\le 2^b(s+a)-a . \tag{1}
$$

The bound depends on neither list length nor input dimension.

**Proof.** If all $Hu$ vanish take zero. Otherwise fix $u$
with $R=Hu\ne0$. For $b=0$ every $v$ is then identically
zero and we can take $H$. For $b>0$ let $J$ be the variables
of a maximum-degree monomial of $R$. For translations $t$
supported in $J$,

$$
 \sum_{t\subseteq J} R(x+t)=1 .
$$

Indeed every monomial missing a coordinate of $J$ cancels,
and the only one containing all of $J$ is the chosen one.
This includes the constant case. Put

$$
 H_t(x)=H(x)R(x+t),\qquad v_t(x)=v(x)+v(x+t).
$$

The promises $H_t$ sum to $H$ and have degree at most $2s+a$.
Whenever $H_t=1$, the translated point lies in the original
promise with $u=1$. Thus every $v(x+t)=0$ and $v_t(x)=v(x)$.
Translation cancels the top degree of $v$, so $\deg v_t\le b-1$.
Apply induction to $H_t$, the **unchanged** first list and
the list of differences $v_t$. Sum the resulting separators
over $t$. Outside $H$ this is zero. On the first forced region
its value is $\sum_t H_t=1$, and on the second it is zero.
Overlaps of the promises cause no problem in characteristic two.
The degree bound is $2^{b-1}(2s+2a)-a$, proving (1).

For example let $x_1,\ldots,x_m$ be arbitrary bits and consider
all the equations $x_i(1-y)=0$. Taking $y=1$ works, whereas
setting $y$ to the indicator that at least one equation forces
it to 1 could cost degree $m$. The freedom to choose the value
on the unforced region is essential.

## 3. Simultaneous choices by elimination

Consider a finite system on input bits $x$ and unknown bits
$y$. A constraint on a scope of unknowns gives, for each
assignment of that scope, a list of binary polynomials in $x$
which must all vanish. Their degrees are at most $e\ge1$.
Join unknowns in a common scope. Assume that **for every $x$**
there is a simultaneous solution. The number of constraints
and the number of bits are unrestricted.

**Theorem 3.** For a forest of height $h$ witnessing tree-depth,
there are simultaneous polynomial choices $y_i(x)$ satisfying
the system on the full cube with degrees at most

$$
 B=E 2^E,\qquad E=e(2^h-1). \tag{2}
$$

**Elimination.** Assign each nonempty scope to its deepest
vertex. This is possible since every clique lies on one chain.
For a vertex $v$ and a fixed assignment of its strict ancestors,
compute two lists $L_0,L_1$. For value $c$ of $v$ use the
constraints placed at $v$ at these values and append the lists
already returned by its children with $v=c$. Return to the
parent the list

$$
 \{fg:f\in L_0,\ g\in L_1\}.
$$

Indeed a value is impossible precisely when some member of
its list is 1. Both values are impossible precisely when
one of the returned products is 1. This includes empty lists.
Subtrees of different children have no joint constraint once
the ancestors are fixed. The same applies to roots. Constraints
without unknowns already vanish by total solvability.

At depth $i$ starting from 1, each list **before** making
the pair products has degree at most $d_i=e\,2^{h-i}$. At a
leaf this uses the original bound. Every elimination doubles
the bound at most once regardless of how many children meet.

**Reconstruction.** For each assignment to the strict ancestors
of $v$, maintain a polynomial indicator $H$ for where those
values were chosen. On this promise the subtree is feasible.
At roots use $H=1$. Hence $Hfg=0$ for every $f\in L_0$ and
$g\in L_1$. Apply Lemma 2 in this order. The separator $Q$
chooses 1 if value 0 fails, and 0 if value 1 fails. Either
choice is legal when both are possible.

Use $Q$ and $H+Q$ as the indicators of the two extensions by
1 and 0. They are disjoint and sum to $H$, including outside
the promise. Each child is feasible under the corresponding
choice by elimination. The value of $y_v$ is the sum of the
$Q$ over the disjoint ancestor assignments. At each step the
maximum indicator degree obeys

$$
 s_0=0,\qquad s_i\le 2^{d_i}(s_{i-1}+d_i).
$$

Since $\sum_i d_i=E$, expansion gives $s_i\le E2^E$.
This proves the assertion. It bounds degree only. Listing
all the polynomials or the eliminated constraints can be
expensive.

**Some height dependence is necessary.** On $m$ input bits
use the forced chain $y_1=x_1$, $y_i=x_i y_{i-1}$ for
$i>1$. After fixing unknown values the tests have degree
one. The unique last output has degree $m$. At $m=2^h-1$
the path fits a height-$h$ forest by recursive bisection,
so a uniform bound cannot be subexponential in $h$. This
does not show that the double exponential in (2) is needed.

## 4. Two ways to measure arbitrary field outputs

In addition to the extra Boolean outputs allow arbitrary extra
$K$-valued outputs. Both kinds may read all inputs together.
We give two choices for the unknowns in Theorem 3. Use a single
choice throughout a proof. In both, fix $X$, leave $A$ as the
input bits and keep basic symbols at their honest evaluations.
Take all used initial identities, reserving input clause
violations for the refutation. Only the product version below
also records multiplication steps.
A field unknown is two bits in the basis $1,\omega$ with
$\omega^2+\omega+1=0$. Read every field equation in these two
binary coordinates. Use one bit for a Boolean output, replacing
its complement by one minus the bit.

* **Individual outputs.** Introduce unknowns for the extra
  Boolean and field outputs. Keep the initial identities on
  these unknowns. Put $t$ equal to the maximum number of
  distinct extra field outputs in any one formal monomial
  in the proof. Extra Boolean outputs do not count.
* **Products.** Keep the extra Boolean unknowns. For each
  distinct nonempty formal product $H$ of extra field factors
  occurring as the entire field part of some monomial, use
  a two-bit unknown $T_H$. Include also the singleton for
  every used extra field symbol. Set $T_{\varnothing}=1$.
  In each initial identity replace that part of each monomial
  by its corresponding value $T_H$. For every actual
  multiplication by an extra field symbol $Y$ on a nonzero
  line, include for each incoming monomial with field part $H$
  the equation
  $T_{HY}=T_H T_Y$.
  Here the field part includes **only extra** field factors,
  with multiplicities. Use $t=1$ in this version. We need
  no other product equations.

Both systems are solvable for every $A$, using the actual
values and products. They may also have other solutions.
In each equation take its scope of unknown bits, joining all
pairs in that scope. One can simply use syntactic scopes,
or remove inessential bits from an equation at fixed $X$.
Every test at fixed unknown values has degree at most a
constant $e$ in $A$, independent of the number of terms.
This follows from bounded initial monomial length and the
bounded address degree of each basic symbol. The new product
equations use no addresses. All constraints thus have the
form of Section 3.

Let $h$ bound the tree-depth of these bit graphs for every
fixed $X$. The forest may depend on $X$. A height bound on
the syntactic graph on output symbols also suffices after
replacing each two-bit symbol by a chain of length two, at
most doubling the height. In the product version this syntactic
graph includes the $T_H$ vertices and scopes of the added
multiplication equations. With only Boolean outputs the first
choice uses exactly the graph of Theorem 1 or a subgraph.

**Theorem 4.** Write $B$ as in (2). There are constants
$c,C>0$ depending only on the basic degree bounds, graph
degree and initial length bound such that for all large $n$
at least one of the following holds:

$$
 (1+t)(1+B)\ge c n
 \qquad\text{or}\qquad
 \log_2 S\ge c n\,2^{-C(1+B)} . \tag{3}
$$

For fixed height the individual version gives
$\log_2 S+t=\Omega(n)$. The product version gives
$\log_2 S=\Omega(n)$ with no bound on the number of field
factors in a monomial. In this second version the additional
equations can increase the height. In either version, for
fixed $0<\epsilon<1$ and

$$
 h\le(1-\epsilon)\log_2\log_2\log_2 n ,
$$

we have $1+B=(\log n)^{o(1)}$. If $t\le n^{1-\epsilon}$
then $\log_2 S\ge n^{1-o(1)}$. In particular the individual
version with Boolean outputs proves Theorem 1.

### 4.1. Low-degree values for the field factors

Apply Theorem 3 separately for each $X$. The resulting
functions of $X,A$ can be used without having to compute
them. The chosen values satisfy all the equations on all
honest inputs. In particular every extra Boolean output
is now Boolean of address degree at most $B$. For each
formal monomial $M$ write $R_M$ for the chosen value of its
extra field part. In the first version form the product
and in the second use the single corresponding value.
The empty part always gives 1. Then

$$
 \deg_A R_M\le 3t B,\qquad
 R_{MY}=R_M r_Y \tag{4}
$$

for every actual multiplication pair, with $r_Y$ equal to the
chosen value of a singleton extra field symbol or 1 for any
other symbol. Degrees are for each fixed $X$. In the first
version each positive exponent can be reduced to at most
three since $y^4=y$ on $K$, including at zero. In the second
version the multiplication equations give precisely the
needed equalities. There is no assumption of a homomorphism
on other products.

### 4.2. Applying the four-cell tests

Here are the details of the size and degree losses. Write
$V_M$ for the product of **basic** field factors only, and
$b_Y$ for the Boolean value of a Boolean symbol, basic or
extra, using 1 for other symbols. Suppose both alternatives
in (3) fail, with $c$ small and $C$ large.

Use the restriction and linear tests of
[Note 33, Sections 2–5](33-four-cells.md#2-strategy-and-the-required-substitution).
The dictionary consists of 1 and the $V_M$, in total at most
$S+1$ products on the same bounded-degree graph. This fits
the exponential budget there. Recall the following properties
on the remaining $v=\Theta(n)$ Boolean bits $x,z$.

* The restriction fixes $X$. Each address reads at most a
  fixed number of remaining bits. There is a binary degree-$D$
  consequence space $C_D$ on the coarse bits $x$, extended
  to $K$ when needed, with $D=\Theta(n)$ and $1\notin C_D$.
  Write $Q\equiv0$ if $\deg Q\le D$ and each $Q(x,z_0)$
  belongs to $C_D$. This specializes multiplication within
  degree. All input violations after honest evaluation have
  bounded degree and satisfy this condition.
* For $L=\Theta(n)$ sufficiently small, let $W_s$ be the
  span of dictionary terms with coefficients of degree
  at most $s$ in $x,z$. There is a linear test on $W_L$.
  If $P\in W_s$ passes then $JP$ passes whenever
  $s+\deg J\le L$. For $\deg Q\le L$ and $Q\equiv0$, every
  $V_M Q$ passes. For $\deg Q\le L$ and $Q\not\equiv0$,
  $Q$ itself fails. These are precisely the conclusions of
  [Note 33, Section 5.1](33-four-cells.md#51-test-spaces).

Take an integer $d=C_0(1+B)$ for a sufficiently large fixed
integer $C_0$. After substitution, all $b_Y$, basic individual
field multipliers and all $r_Y$ have degree at most $d$.
Each $R_M$ has degree at most $3td$. Thus by our assumption
we can take $(1+3t)d$ less than any required small constant
times $L$.

Use [Pang, Theorem 4.3, v2](https://arxiv.org/pdf/2610.00837v2#page=8)
on the binary degree-$D$ space specified by $\equiv0$.
As in [Note 30, Section 6](30-unlimited-switches.md#6-adding-all-bounded-degree-boolean-names),
one may use all members as axioms, with ordinary polynomials
before Boolean reduction. The space contains the Boolean
equations and is closed under the required operations. Take

$$
 k=\lfloor L/8\rfloor,\quad
 \ell=\lfloor L/(8d)\rfloor,\quad a=d\ell,\quad
 \lambda=\frac{\sum_{i=0}^{k-d}\binom vi}
                   {2\sum_{i=0}^{k}\binom vi}.
$$

We have $d\le k/2$, $k\le v$, $k+2a+2d\le D$, and
$k+a+3td+d\le L$. By decreasing $c$ we also have $\ell$
at least the initial length bound. The binomial ratio is
at least $\tfrac12((k-d+1)/(v+1))^d\ge 2^{-O(d)}$.
Consequently $\ell\lambda\ge n\,2^{-O(d)}$ and
$S(1-\lambda)^\ell<1$ by the assumed failure of (3).

Apply the theorem to the $S$ lists of Boolean failures
$1-b_Y$ in the monomials, inserting a zero for an empty list.
It gives $F\not\equiv0$ of
degree at most $k$ and products $P_M$ of $\ell$ factors
$1-q$, with $q$ a binary linear combination from the list,
such that $FP_M(1-b_Y)\equiv0$ for every entry. Use exact
Boolean products on lists of length at most $\ell$, padding
with ones. For each actual pair,

$$
 F(P_{MY}-b_Y P_M)\equiv0 . \tag{5}
$$

Indeed $FP_{MY}\equiv FP_{MY}b_Y$ by the new error equation.
Telescope $1-P_M$ against $FP_{MY}b_Y$ and $1-P_{MY}$
against $FP_M b_Y$, comparing both with $FP_{MY}P_M b_Y$.
Use the old errors and $b_Y(1-b_Y)=0$ on the cube, within
degree $k+2a+2d$.

Map each formal $M$ linearly to

$$
 F P_M R_M V_M\in W_{k+a+3td}.
$$

All used initial identities map to zero exactly by the
choice system and short lists. Input violations map to $F$
times their honest evaluations and pass. Linear combinations
preserve passing. At multiplication by $Y$ first multiply the
old image by its chosen factor, namely $b_Y$, $r_Y$ or the
basic field multiplier, according to the type of $Y$. This
preserves the test within $L$. By (4) the discrepancy for
each monomial is

$$
 V_{MY}\big[R_{MY}F(P_{MY}-b_Y P_M)\big].
$$

The bracket is of degree at most $L$ and specializes into
$C_D$ by (5) and the multiplication budget. Thus the
discrepancy passes. All required pairs really occur because
formal multiplication by a variable is injective on monomials.
The conclusion maps to $F$ and fails the test, a contradiction.

## 5. Boundaries on the same formulas

### 5.1. A path and a star of equations

List the $m=\Theta(n)$ original CNF violations $V_i$ as products
of at most three literals on the full original cube, including
the gate clauses. Introduce extra Boolean symbols with declared
values $y_i=\prod_{j\le i}(1-V_j)$ and use the initial identities

$$
 y_0=1,\qquad y_i=y_{i-1}(1-V_i),\qquad y_m=0 .
$$

Take $y_0$ as a constant. The last identity is true because
the formula is unsatisfiable. From each $V_i=0$ multiply by
$y_{i-1}$ and derive $y_i=y_{i-1}$. These give a linear-size
refutation on a path of extra outputs. This example spends
semantic power on the last identity. It makes no claim that
checking that identity is easy.

Even observing only co-occurrences **inside monomials** would
miss an obstruction. Let $z_i$ indicate the first violation.
Use $\sum_i z_i=1$ and $z_i(1-V_i)=0$. These true identities
give a linear-size proof and no two extra outputs occur in
a common initial monomial. The incidence graph between the
outputs and identities is a star with private leaves, of
tree-depth at most three, whereas the output graph used here
contains a clique on all $m$ outputs.

### 5.2. Bounded pathwidth using written gates only

There is a second upper bound avoiding semantic end conditions.
Use bounded-fan-in Boolean gates with their defining equations.
The elementary local inference used below is that any Boolean
consequence on a bounded number of bits has a bounded-size
PCR derivation from the local premises when their degrees
are bounded. Expand in assignment indicators. Each nonzero
indicator term violating the conclusion is a scalar times
a multiple of some violated premise, modulo Boolean and
complement equations. The reductions use bounded degree.
This argument also works for a bounded set of gate definitions.

For each source indicator bit choose one occurrence and form
a **basic** named bit for its selected value by the four-cell
multiplexer. Its address degree at fixed data is bounded.
Use bounded local definitions on the input bits. From the
lifted clauses derive the original source clauses on the
chosen bits. Indeed the four flags select exactly one slot,
each selected cell satisfies its signed clause, and the flags
link consecutive occurrences. Each occurrence chain and each
source clause has bounded length. Thus these are bounded
local inferences, including the clauses for one-hot edge
indicators and for legal stars.

Now list the two signed incidences of each edge in vertex
order. We give a version of the swap proof of
[Note 32, Section 3](32-data-only.md#3-finishing-with-boolean-gates-over-any-field)
that keeps the initial graph narrow. Make a separate running
sum modulo three for this list and for **each** list after
one more adjacent swap on the way to grouping the edges into
oppositely signed pairs. There are $O(n^2)$ lists of length
$O(n)$. Never share an extra state gate between lists.
They share only basic inputs.

Use a one-hot triple for each state starting at residue zero.
At a step with sign $s$ and edge bits $b_0,b_1,b_2$,
compute the new coordinate $j$ as the Boolean OR over
$i=0,1,2$ of the AND of $b_i$ with old coordinate $j-si$
(indices modulo three). Use private binary gates. The definitions
are total even off the legal rows. On one-hot inputs derive
one-hot preservation and the transition by local inference.

For the vertex order, each vertex block changes the sum by
its charge by the source clauses. This yields final residue
one. Compare the two computations for each successive pair
of lists. Derive equal states along the identical prefix, then
equal states after the swapped pair by the two transitions
in each computation and commutativity modulo three. Continue
through the identical suffix. Finally derive residue zero for
the paired order since each pair cancels. The final-state
equalities give a contradiction. All steps are bounded local
inferences or linear combinations, giving $O(n^3)$ gates and
total monomial occurrences.

For each list use a path of bags with the incoming and outgoing
state bits and all private gates of one step per bag. Concatenate
the paths for the different lists. Bag sizes are bounded and
each extra output occurs in at most two consecutive bags.
Every initial gate identity is contained in one bag as far
as extra outputs are concerned. Equalities across lists are
**derived**. This gives constant pathwidth and bounded maximum
degree. Recursively removing the middle bag of each list also
gives tree-depth $O(\log n)$. The use of fresh copies is why
the swaps do not create a large graph of initial identities.

### 5.3. Changing the alphabet

The field term $t$ in the individual version of Theorem 4
cannot simply be removed. The mixed shifts of
[Note 35, Section 6](35-address-messages.md#6-sharpness-and-the-remaining-separation-problem)
use just one extra field name per defining equation. With
only their definitions and individual fourth-power equations,
the graph on extra symbols is edgeless. Each shift reads one
address flag and one raw bit jointly. The phase calculation
there gives a polynomial proof using $O(n)$ such symbols.
Thus at bounded height, polynomial size requires and admits
order $n$ distinct extra field symbols together in a single
monomial in this mixed model. The product version must charge
a growing height for these short proofs.

### 5.4. Unpredictable declared values with simple alternatives

Here is a test of the distinction between declared outputs
and choices validating the identities. It applies to the
prediction condition in [Note 35, Section 6](35-address-messages.md#6-sharpness-and-the-remaining-separation-problem).

On $v=\Theta(n)$ address bits, for each integer $d\ge1$ take
$\lfloor v/(2^d(d+2))\rfloor$ private blocks of $d+2$ bits.
This fits by summing $2^{-d}$. On block $i$ of level $d$
write the bits as $u_i,s_i,t_{i1},\dots,t_{id}$. Declare the
pure address output and use the identity

$$
 Y_i=u_i+s_i\prod_{j=1}^d t_{ij},
 \qquad (1+s_i)(Y_i+u_i)=0 .
$$

Only the equation on the right is an initial identity, besides
the ordinary Boolean and complement equations. The left specifies
the truth table. All these identities admit $Y_i=u_i$ instead.
The output graph is edgeless. Yet the joint output is uniform
on linearly many bits, by the private $u_i$.

Moreover, for every fixed degree bound $d$ and **every** fixed
family of binary predictors of degree at most $d$ on all the
address bits, with probability $1-2^{-\Omega_d(n)}$ the
declared outputs differ from the predictions in $\Omega_d(n)$
positions. To see this, keep only the $m=\Theta_d(n)$ blocks
of level $d$. For any fixed binary error pattern, its equations
have distinct top monomials $s_i\prod_j t_{ij}$ on disjoint
supports, with all other terms of degree at most $d$. On their
common solution set every monomial divisible by one of these
top monomials can be expressed in smaller degrees by substitution.
The remaining monomials span all functions there, since all
monomials span on the Boolean cube. Their number is
$2^v(1-2^{-d-1})^m$. This bounds the number of solutions.
Summing the probability bound over at most
$\sum_{j\le \delta m}\binom mj$ error vectors for sufficiently
small fixed $\delta>0$ proves the assertion. This example
addresses predictability of the declared vector only. It
does not claim to evade the general test with proposed
evaluations in Note 35.

**Scope.** The lower bound also holds when every extra Boolean
answer reads only addresses, even if their joint image is
exponentially large. The proof may replace those answers
differently for each $X$ because only the evaluations of used
identities enter the linear tests. The mixed upper bounds
do not resolve the unrestricted separate-table question of
Note 35. For mixed Boolean outputs there is still a gap between
the growing-height lower bound of Section 4 and logarithmic
height in the upper constructions. These results concern
refutations in the specified system and do not decide P versus NP.

## 6. Reproduction

Run from the root with Python 3.10 or later and assertions
enabled. Both scripts use only the standard library.

```sh
python3 -B research/parity/selector_checks.py
python3 -B research/parity/identity_checks.py
```

[Selector checks](parity/selector_checks.py) implement (1)
using translations and subset inversion. On three input bits
they take one list for every obtainable union of supports.
For degree at most one they check all promises avoiding
conflict, giving 87,681 cases. For degree at most two they
use the largest conflict-free promise for each pair, giving
61,504 cases. The forest test uses every one of the 120
parent arrays on five outputs with parents preceding children,
with 12 seeded systems each. Brute force over all inputs and
outputs checks the rejected sets and the reconstructed answers.
There are 381 total systems and 1,059 which fail on some input.

[Identity checks](parity/identity_checks.py) solve the forced
chains at heights 1 through 3, replay the formal prefix proof
for the eight clauses banning all rows on three bits, and
enumerate 1,024 field assignments for two product orders.
A 32-step circuit has 483 extra bits with bags of size 18
and maximum graph degree five. Its first two updates with
variable incoming state give 108 signed swap tests. For
Section 5.4 the script compares 41 predictor families at
each of three degrees with the bound on each error class.
The default predictors attain the bound in these cases.

The finite checks exercise individual arguments. The
asymptotic lower bound relies on the proof and the imported
results above. The running-sum test does not generate an
entire PCR refutation of a lifted expander.
