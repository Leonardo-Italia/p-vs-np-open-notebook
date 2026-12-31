# Singly exponential degree for simultaneous Boolean choices

Note 37. Base [4b5d67dce96401b3e0ff49225313624814bd48b6](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/4b5d67dce96401b3e0ff49225313624814bd48b6).
[Polynomial checks](parity/factored_checks.py) and
[affine and lower-bound checks](parity/affine_choice_checks.py).

## 1. The height dependence

Consider a finite constraint system with input bits $x$ and
unknown bits $y$. Each constraint names a scope of unknowns.
For each assignment to that scope it lists binary polynomials
in $x$ of multilinear degree at most $e\ge1$. Every listed
test must vanish. Join two unknowns in a graph if they occur
in the same scope. Let a rooted forest of height $h$ on the
unknowns make the ends of every edge comparable by ancestry.
Height counts vertices. The minimum possible height is the
tree-depth of the graph.

**Theorem 1.** Suppose every input has at least one solution.
There are simultaneous choices $y_v(x)$ solving the system
everywhere with degree over $\mathbb F_2$ at most

$$
 B=hM\sum_{j=0}^{e-1}(e-j)\binom Ej,\qquad
 E=e(2^h-1),\qquad M=e(4^h-1)/3 . \tag{1}
$$

For fixed $e$ this is $O_e(h\,2^{(e+1)h})$, down from
$E2^E$ in [Note 36, Theorem 3](36-output-identities.md#3-simultaneous-choices-by-elimination).
There is no bound on the number of inputs, unknowns, tests
or terms of a test. Even a single test may be a quadratic
of arbitrarily high rank. This is a degree bound. Computing
the choices efficiently is a separate question.

For affine tests the worst necessary degree is
$\Theta(4^h)$. In fact, a system of linear size in the
number of input bits, with a path for each of several
private groups of unknowns attached to one root, forces
degree $4^{h-1}$ at that root. This lower bound applies
also when $e>1$. Thus for every fixed $e$ the dependence
is singly exponential in $h$, with the optimal base here
determined only for $e=1$.

On the four-cell lifts with unlimited mixed Boolean outputs
of [Note 36](36-output-identities.md), (1) gives a lower
bound $\log_2 S\ge n^{1-o(1)}$ on explicit PCR size up to
height $(1/(e+1)-\epsilon)\log_2\log_2 n$ for every fixed
$0<\epsilon<1/(e+1)$. The previous guarantee reached a
multiple of $\log_2\log_2\log_2 n$. Section 5 gives the
parameters including the field-output versions.

Two facts make the improvement possible. Elimination
multiplies many **small-degree factors**. When a translation
copies a previous condition, each copied factor can lose one
degree. The resulting pieces can overlap. We retain both
branches as parity sums of feasible pieces and postpone the
decision of which branch is actually followed until the end.

## 2. Splitting a factored promise

Work with functions on a Boolean cube over $\mathbb F_2$.
Products are conjunctions and sums are parities. Call a
product of polynomials of degree at most $e$ a piece. Keep
the factor list, discard factors equal to 1, and drop zero
pieces. Count the empty product as 1.

**Lemma 2.** Let $H$ be one piece. Let $U$ be a list of
products of at most $k$ polynomials of degree at most $e$
and $V$ a list of arbitrary polynomials of degree at most
$b$. Suppose $Huv=0$ for all $u\in U,v\in V$. We can
split $H$ as a sum of pieces with labels 0 and 1 such that
each piece is supported inside $H$ and

* on every piece labelled 0, all of $U$ vanish,
* on every piece labelled 1, all of $V$ vanish.

Each output piece results from its own sequence of at most
$b$ rounds. In one round we keep the old factors, add at
most one factor of degree at most $r-1$ per old factor
of degree $r$, and introduce at most $k$ fresh factors of
degree at most $e$.

**Proof.** If every $Hu$ vanishes, return $H$ labelled 0.
Otherwise choose $u$ with $R=Hu\ne0$. For $b=0$ all of
$V$ must vanish identically, so return $H$ labelled 1.

For $b>0$, take the variables $J$ of a highest-degree
monomial in the multilinear form of $R$. As in
[Note 36, Lemma 2](36-output-identities.md#2-a-polynomial-separator-under-a-promise),
summing $R(x+t)$ over all binary shifts supported in $J$
gives 1. Monomials missing a variable of $J$ cancel in
pairs, and the chosen monomial contributes 1. This also
works for $J$ empty. Thus

$$
 H=\sum_{t:\,\mathrm{supp}(t)\subseteq J} H_t,\qquad
 H_t(x)=H(x)R(x+t).
$$

Write $\Delta_t p(x)=p(x)+p(x+t)$. If $H=\prod_i p_i$,
then on the whole cube we have

$$
 H_t(x)=H(x)\,u(x+t)\prod_i(1+\Delta_t p_i(x)). \tag{2}
$$

Indeed $p_i(x)=1$ on $H$, and both sides vanish off $H$.
Each difference loses at least one degree for nonconstant
$p_i$, by cancellation of the top terms. The factors of
$u(x+t)$ account for the fresh factors. This proves the
round bound even if the expanded $H$ has very high degree.

On $H_t$, every $v(x+t)$ vanishes by the hypothesis at
the translated point. Thus $\Delta_t v$ agrees with $v$
there. Recurse on $H_t$, the unchanged $U$ and the list
of differences of $V$, of degree at most $b-1$. The
hypothesis holds again. Each returned piece is supported
where its label is legal for the original lists. Concatenating
the lists for all shifts gives the required parity sum.
This proves the lemma.

**Counting the factors.** Mark each fresh factor at birth.
Whenever a derivative factor is added, give it the mark of
its parent. In $q$ subsequent rounds at most $\binom qj$
factors of a mark can have passed through exactly $j$
derivatives. The strictly increasing list of rounds in which
the derivatives were taken determines the descendant on
this one sequence of pieces. Such a factor has degree at
most $e-j$. Only $j<e$ matters, since constants can be
removed. The count is per piece, irrespective of how many
shifts were used in parallel.

For instance, starting at $H=1$, the parity of the pieces
labelled 1 separates the supports of $U$ from those of
$V$ with degree at most
$k\sum_{j=0}^{e-1}(e-j)\binom b{j+1}$, by summing the
birth rounds. This is polynomial in $b$ for fixed $e$
even when the degree of a product in $U$ grows with $b$.

## 3. Reconstruction without a new high-degree condition

**Eliminate.** Place each constraint of nonempty scope at
its deepest vertex. The scope lies on a chain. Empty scopes
are satisfied everywhere by totality. For a vertex $v$ and
an assignment $\alpha$ to all its strict ancestors, form
lists $L_0,L_1$ as in Note 36. For $c\in\{0,1\}$, take
the tests placed at $v$ at $\alpha c$ and append all lists
returned by children at this prefix. Return the list of
products $fg$ for $f\in L_0$, $g\in L_1$.

At input $x$ a value $c$ permits the whole subtree exactly
when every member of $L_c$ vanishes. Once the ancestors and
$v$ are fixed, constraints in different child subtrees
have no remaining unknown in common. Thus the returned list
detects precisely the impossibility of both values, including
the case of an empty list. At depth $i$ starting at 1, each
member of $L_c$ before pairing is a product of at most
$k_i=2^{h-i}$ initial tests. Each pairing doubles the bound
at most once.

**Propagate pieces.** Begin at each root with the one piece
1 for the empty prefix. More generally, at vertex $v$ take
a list of pieces for each ancestor prefix $\alpha$. Maintain
the invariant that **on each piece separately** the subtree
of $v$ is feasible with $\alpha$. Denote the parity of that
list by $H_\alpha$, with the path understood. The invariant
holds at the roots by totality.

Apply Lemma 2 separately to each piece with $U=L_0$,
$V=L_1$, $k=k_i$ and $b=b_i=e k_i$. The hypothesis follows
from the invariant. For each $c$, collect all pieces labelled
$c$ for $\alpha c$, and write their parity as $H_{\alpha c}$.
On each such piece all tests placed at $v$ hold and every
child subtree is feasible at the new prefix. Pass the same
two lists to every child, so the invariant holds. We have

$$
 H_{\alpha0}+H_{\alpha1}=H_\alpha. \tag{3}
$$

There is no assertion that the two summands have disjoint
supports. In particular both can be 1 where $H_\alpha=0$.
Replacing the new list by its expanded parity as a single
factor would forfeit the degree estimate of Lemma 2.

**Choose.** At each input start with the empty prefix at
each root, whose parity is 1. Whenever the current prefix
has parity 1, exactly one extension has parity 1 by (3).
Choose that extension and use it at all children. An odd
list has at least one active piece. Hence the chosen value
satisfies the constraints at the current vertex. All choices
are made consistently down the forest.

Explicitly, on a root-to-$v$ path of length $i$ the
polynomial for $y_v$ is

$$
 y_v(x)=
 \sum_{\beta\in\{0,1\}^i:\,\beta_i=1}
       \prod_{j=1}^i H_{\beta_1\cdots\beta_j}(x). \tag{4}
$$

Only the chosen path of bits has every factor 1. Any
different path has a zero at its first divergence, regardless
of cancellations further down. This is where the parities
are converted to actual indicators, just once per output.

**Degree.** Trace any one piece back to the root. The total
number of rounds is at most $\sum_i b_i=E$, with at most
$\sum_i k_i b_i=M$ fresh factors. Each mark therefore
contributes at most $\sum_{j=0}^{e-1}(e-j)\binom Ej$ to
the degree of this piece. The same bound times $M$ holds
for each parity. Equation (4) costs a factor of at most
$h$, proving (1). For $h=0$ there is nothing to choose.

## 4. Sharp order for affine tests

**Proposition 3.** If the set of inputs failing each test
at fixed unknown values is a union of affine subspaces
of codimension at most $w\ge1$, simultaneous choices exist
with degree at most $w^2(4^h-1)/3$. This applies with
$w=1$ to affine tests. For every $h\ge1$ a total system
with affine tests forces degree $4^{h-1}$ in one output.

**Upper bound.** Intersecting two affine subspaces adds
at most their codimensions if the intersection is nonempty.
Elimination therefore gives for each value at depth $i$ a
union of flats of codimension at most $d_i=w2^{h-i}$
on which this value fails. Reconstruct in a decision tree
asking affine questions. Each branch has a current affine
domain $D$ given by all answers so far. Restrict both
failure unions to $D$, discarding empty intersections.
Relative codimensions cannot increase. The two unions are
disjoint there by feasibility.

If either union is empty, choose that value. Otherwise
pick a flat $P$ of the first union and query independent
equations defining it inside $D$. This costs at most $d_i$.
On $P$ take value 1. In every other answer branch each
surviving flat $Q$ of the second union loses at least
one relative codimension. Indeed the equations of $P$
and $Q$ on $D$ are separately consistent but jointly
inconsistent. In coordinates on $D$, elimination gives
a nonzero linear form in both row spans assigned opposite
values. Every branch fixes this form. A surviving $Q$
then needs at least one fewer independent equation.
Repeat on the smaller domains. After at most $d_i$
rounds the second union is empty or contains the entire
current domain, so a decision costs at most $d_i^2$.

Use each leaf domain for every child with the chosen
prefix. For any one output, compose only the trees on
its ancestor path, including the vertex itself. The total
depth is at most $\sum_i d_i^2$. Each leaf indicator is
a product of affine answers, giving the degree bound.

**Lower bound.** Set $d=2^{h-1}$ and take $d^2$ inputs
$x_{ij}$. Force one unknown $y$ to be

$$
 f(x)=\bigwedge_{i=1}^d\bigvee_{j=1}^d x_{ij}.
$$

For each row use a private path with endpoints
$p_{i0}=y$, $p_{id}=0$. Also use a private path with
endpoints $q_0=1-y$, $q_d=0$. Only the internal path
bits and $y$ are unknowns. Impose, for all $1\le i,j\le d$,

$$
 p_{i,j-1}(1-p_{ij})(1-x_{ij})=0,\qquad
 q_{i-1}(1-q_i)x_{ij}=0. \tag{5}
$$

With $y=1$ each row path must drop from 1 to 0 at some
column containing a 1. With $y=0$ the other path must
drop at some entirely zero row. Conversely use a single
drop at a witness on each required path and zeros on
inactive paths. Thus the system is total and forces
$y=f$. No monotonicity premise is needed.

After fixing unknowns every test is affine. There are
$2d^2$ equations of monomial length at most three. Removing
$y$ leaves paths of $d-1$ internal vertices, each fitting
height $\log_2 d$ by choosing the middle recursively.
This includes $d=1$ with no internal vertices. The
multilinear polynomial
$\prod_i(1+\prod_j(1+x_{ij}))$ contains the monomial on
all $d^2$ inputs once. Its degree gives the claimed lower
bound.

**Limit of the affine argument.** A quadratic
$\sum_{i=1}^m x_i z_i$ cannot be constant on an affine
flat of codimension less than $m$. Its polar form is
nondegenerate and vanishes on pairs of directions of any
such constant flat, by taking second differences. The
direction space lies in its orthogonal complement, so
has dimension at most $m$. Thus bounded-degree tests in
Theorem 1 need not admit the bounded-codimension covers
used in this proposition.

## 5. Consequence for explicit PCR

Use the same inputs, rules and size measure as
[Note 36, Sections 1 and 4](36-output-identities.md#1-count-interactions-in-the-identities).
Here $n$ counts vertices of the mod-three source of
[Note 33](33-four-cells.md), with four cells per source
clause. Count distinct formal monomials $S$ in polynomial
calculus with resolution over $\mathbb F_4$. The basic
symbols include arbitrary tables on raw data $X$, field
tables on cliques of one bounded-degree graph of address
sites and Boolean names of bounded address degree for fixed
$X$. True initial identities have bounded monomial length.
Extra Boolean outputs may read all data and addresses
together. The interaction graph uses the entire scope of
each used identity, with no restriction on co-occurrence
in derived lines.

**Corollary 4.** Use either system of
[Note 36, Section 4](36-output-identities.md#4-two-ways-to-measure-arbitrary-field-outputs).
For individual outputs $t$ bounds the number of distinct
extra field outputs in one monomial, so $t=0$ suffices for
Boolean additions alone. For products use $t=1$ and include
the prescribed multiplication equations on field products.
Measure height $h$ on the resulting unknown **bits**, two
per field value, uniformly for each fixed $X$. Let $e\ge1$
bound the binary test degrees in the addresses at fixed
$X$ and fixed unknown bits. For $B$ as in (1), there are
constants $c,C>0$ for the fixed basic bounds such that
for all large $n$,

$$
 (1+t)(1+B)\ge cn
 \quad\text{or}\quad
 \log_2 S\ge cn\,2^{-C(1+B)} . \tag{6}
$$

When the affine covers of Proposition 3 hold uniformly,
one may instead use its degree bound.

**Proof.** The unknowns are the extra Boolean values and
the specified field coordinates. Keep the true identities
and, in the product version, the multiplication equations.
The input violations are reserved for the proof. The
declared evaluations solve the system for every address
at fixed $X$. The basic degree and length bounds give
constant $e$, even for identities with many terms.

Apply Theorem 1 for each fixed $X$. It supplies Boolean
answers of address degree at most $B$ satisfying every
equation. This is the entire selection hypothesis in
[Note 36, Sections 4.1–4.2](36-output-identities.md#41-low-degree-values-for-the-field-factors).
In particular, the chosen extra field part of each
monomial has degree at most $3tB$ by fourth-power reduction
or the single product value, and it respects every actual
multiplication pair. The Boolean answers may enter long
products. The common multiplier argument there, using
[Pang, Theorem 4.3, v2](https://arxiv.org/pdf/2610.00837v2#page=8)
and the linear tests of Note 33, uses degree parameter
$O(1+B)$ for individual Boolean answers. It gives (6)
with no dependence on the representation of the answers.

For fixed $0<\epsilon<1/(e+1)$, if

$$
 h\le\left(\frac1{e+1}-\epsilon\right)\log_2\log_2 n,
 \qquad t\le n^{1-\epsilon},
$$

then $B=O_e((1+\log\log n)(\log n)^{1-(e+1)\epsilon})
=o(\log n)$. The first alternative fails and
$\log_2 S\ge n^{1-o(1)}$. In particular polynomial-size
proofs with Boolean additions alone require height at
least $(1/(e+1)-o(1))\log_2\log_2 n$.

**Scope.** The mixed Boolean constructions of
[Note 36, Section 5](36-output-identities.md#5-boundaries-on-the-same-formulas)
give polynomial proofs at height $O(\log n)$. This leaves
a gap. The forced root in (5) limits uniform degree bounds
for simultaneous choices. It supplies neither a short
PCR proof nor a lower bound against other approaches.
The optimal degree for general quadratic tests and the
height needed for polynomial-size proofs remain open.
This result does not resolve P versus NP.

## 6. Reproduction

Run at the repository root with Python 3.10 or later,
standard library only and assertions enabled.

```sh
python3 -B research/parity/factored_checks.py
python3 -B research/parity/affine_choice_checks.py
```

[Polynomial checks](parity/factored_checks.py) reuse truth
table primitives from Note 36. They test Lemma 2 on three
bits for every nonzero affine promise and pair of single
tests of degree at most two satisfying the hypothesis
(74,217 cases). For each $e=1,2,3$ the script tries eight
seeded systems on each of the 120 parent arrays on five
unknowns with parents preceding children. Enumeration of
all output assignments gives an independent feasibility
oracle on five input bits. There are respectively 215,
221 and 258 total systems among the 960 for each degree.
The script checks the computed answers on all inputs in
every total case.

**Negative control.** Take four input bits with truth tables
encoded as integers, bit $i$ giving the value at input $i$.
Use a root $y$ and children $a,b$. The only tests are

| Fixed values | Test that must vanish |
|---|---|
| $y=0$ | 0xb1d7 |
| $(y,a)=(1,0)$ | 0xd288 |
| $(y,a)=(1,1)$ | 0x271b |
| $(y,b)=(0,0)$ | 0x12e2 |
| $(y,b)=(1,1)$ | 0xffff |

With the script's tie breaking, (4) gives
$(y,a,b)=$ (0xfdf7, 0xd0a0, 0x0200).
Keeping only the last factor of each product in (4)
gives 0x4600 for $b$ and violates the last test at
inputs 10 and 14. This illustrates the risk of ignoring
earlier choices for this splitting procedure.

[Affine checks](parity/affine_choice_checks.py) use point
sets on three bits, with one cover per union. They check
117 disjoint ordered pairs at codimension bound one and
4,569 at bound two. Separately they enumerate all binary
matrices for $d=1,2,4$, computing reachable path states
directly from (5). The forced root has odd weight in
each case, confirming full degree on up to 16 inputs.

The finite checks exercise selection and the lower-bound
examples. They do not establish the asymptotic statements
or independently reprove the PCR transfer.
