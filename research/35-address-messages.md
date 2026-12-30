# How much global address information must reach the data?

Note 35. Base [5d9b2d78c66a39788438f8a6436812b498eab456](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/5d9b2d78c66a39788438f8a6436812b498eab456).
[Polynomial checks](parity/carrier_checks.py) and
[message examples](parity/message_checks.py).

## 1. An arbitrary one-way message

On the four-cell lifts of [Note 33](33-four-cells.md), let one
encoder read **all** the address bits $A$ and send a common
message $m(A)$. Supply as many names as desired for arbitrary
field-valued functions of **all** the raw data $X$ and this
message together. The encoder and the decoders are free truth
tables. How long a message makes polynomial-size proofs possible?

**Theorem 1.** In the model below the threshold is $\Theta(n)$
bits. In fact if $S$ counts distinct formal monomials and
$\alpha=\max_y\Pr_A[m(A)=y]$ for uniform addresses, then

$$
 \log_2 S+\log_2(1/\alpha)=\Omega(n). \tag{1}
$$

Thus every message class of a polynomial-size proof has
exponentially small density. A $k$-bit message has
$\alpha\ge 2^{-k}$ even when the encoder is very unbalanced.
The bound also applies to an arbitrary number of pure address
tables by taking their **joint** output as the message. In
particular, adding $o(n)$ global field-valued address tables
still requires exponential size, with **no** restriction on
their degree, their decompositions or their products. The
upper bound in the threshold uses a decoder with both inputs.

**Model.** Use the width-three formulas and explicit polynomial
calculus with resolution (PCR) of [Note 34, Section 1](34-changing-graphs.md#1-no-common-graph-is-needed).
There are $\Theta(n)$ bits plus clauses, where $n$ counts
vertices of the original mod-three graph and is the square of a
power of two. Each site has a two-bit address and four raw cells.
Work over $K=\mathbb F_4$. Multiply by one formal variable at a
time, take linear combinations, derive 1. Count the union of
monomials after collection, including used axioms, with unlimited
sharing and degree. Include input violations, Boolean and
complement equations for Boolean symbols, fourth-power equations,
and arbitrary additional identities of bounded monomial length
true on the full original cube with names evaluated. The number
of terms per identity is unrestricted. In particular identities
can be nonlinear in the new outputs.

Evaluate the original gate bits honestly when measuring the
following permissions, which apply simultaneously.

* Allow all the message decoders just described, including raw
  data functions and the message bits themselves.
* Allow Boolean names of bounded address degree for fixed $X$ and
  fixed message. Precisely, for each message value they admit
  Boolean extensions of this degree to the whole address cube,
  with the data still arbitrary. Include original bits and
  complements among the Boolean factors.
* Allow field tables on the cliques of one graph of bounded
  maximum degree on the sites. The graph and tables may be
  selected by the message. This covers all original single-bit
  shifts $Y+\omega$ with $\omega^2+\omega+1=0$ by adding the
  bounded-degree occurrence links, as in Note 33. At a fixed
  message these clique tables use only their specified addresses.

The communication cost here describes the **common input of
the decoders**. The proof may also multiply symbols from both
sides, and the bounded-degree Boolean names are still available.
There is no bound on formula size for evaluating an oracle.

**Why the old estimate can be silent.** A single Boolean address
table can already require more than $2^N$ summands in the measure
$R_b$ of Note 34 for $N$ sites and $b=o(N)$. Fix the data.
There are at most $2^{N^2}4^{1+N2^b4^{b+1}}$ terms, by counting
graphs and tables on all cliques. Even raising this to $2^N$
gives less than the number $2^{4^N}$ of Boolean functions for
large $N$. Pad with zeros. Such a table can consume the whole
lower bound of Note 34, but its output uses just one bit in
(1). The argument below bypasses its decomposition entirely.

**Idea.** Freeze a message to one frequent value. The resulting
identities may fail outside that class. We find a low-degree
polynomial that kills all the failures without having to represent
the class indicator. A translation of the address slots makes
this polynomial survive the hard projection. The common multiplier
for the Boolean proof factors must then be chosen relative to
the surviving polynomial. Choosing two nonzero multipliers
independently would allow their product to vanish.

## 2. A low-degree polynomial for a dense set

Use multilinear Boolean polynomials throughout, with degree
measured after reduction. For $E\subseteq\{0,1\}^v$, write
$H_E(r)$ for the dimension over $\mathbb F_2$ of the restrictions
to $E$ of polynomials of degree at most $r$. Put
$N_v(r)=\sum_{j=0}^r\binom vj$. The following argument specializes
the rank method of [Pang, Section 4, v2](https://arxiv.org/pdf/2610.00837v2#page=6)
to ordinary point evaluations and adds a requirement on where
the multiplier survives. We give the proof.

**Lemma 2.** Let $U$ have density $\alpha>0$ in this cube.
Fix integers $1\le e\le r\le v$ and $t\ge1$. Suppose

$$
 \alpha>(1-\lambda)^t,\qquad
 \lambda=\frac{N_v(r-e)}{2N_v(r)}.
$$

There is a binary polynomial $G$ of degree at most $r+et$,
nonzero somewhere on $U$, such that

$$
 Gg=0\quad\text{on the cube for every polynomial }g
 \text{ of degree at most }e\text{ vanishing on }U. \tag{2}
$$

The result also holds for $K$-valued $g$ by taking its two
binary coordinates. The support of $G$ need only be contained
in the common zero set of these polynomials, which can be
strictly larger than $U$.

**Proof.** The ratio $H_E(j)/N_v(j)$ is nonincreasing for
$0\le j\le v$. Indeed scan squarefree monomials in graded
lexicographic order and retain independent restrictions. They
form a down-set. A discarded monomial remains dependent on
earlier monomials after multiplying by any new variable,
since repeated variables reduce degree and disjoint
multiplication preserves the order. If $a_j$ are the retained
counts in degree $j$, double counting inclusions gives
$(j+1)a_{j+1}\le(v-j)a_j$. Thus $a_j/\binom vj$ and its
binomially weighted prefix averages are nonincreasing.
In particular $H_U(r)\ge\alpha N_v(r)$ since $H_U(v)=|U|$.

Start with $P=1$. Let $E$ consist of the points where $P=1$
and at least one of the binary $g$ in (2) is nonzero.
Choose a uniform $q$ from their linear space. On each point of
$E$ the value of $q$ is a fair bit. Select $H_E(r-e)$ points
giving independent evaluations in degree $r-e$. Some choice
of $q$ takes value 1 on at least half of these points.
The space of $q$ times polynomials of degree at most $r-e$
then has restriction rank at least $H_E(r-e)/2$ on $E$.
It is zero on $E'=E\cap\{q=0\}$. Consequently

$$
 H_{E'}(r)\le H_E(r)-H_E(r-e)/2\le(1-\lambda)H_E(r).
$$

Replace $P$ by $P(1-q)$. The new error set is $E'$ and $P$
remains 1 on $U$. After $t$ steps $H_E(r)<H_U(r)$, so there
exists a polynomial $f$ of degree at most $r$ vanishing on $E$
but not on all of $U$. Take $G=fP$.

**Quantitative form.** For $4e\le w\le v$, choose
$r=\lfloor w/2\rfloor$ and $t=\lfloor w/(2e)\rfloor$.
The ratio of consecutive binomial partial sums backwards at
$j$ is at least $j/(v+1)$, by comparing the coefficients
at $j-1,j$. Hence degree at most $w$ suffices whenever

$$
 \log_2(1/\alpha)< c_e\, w (w/v)^e \tag{3}
$$

for a sufficiently small $c_e>0$ depending only on $e$.
In particular even an arbitrarily small fixed linear degree
budget admits sets of exponentially small density.

## 3. A bound on a single set of addresses

Here is a version allowing the changing and growing graphs of
[Note 34](34-changing-graphs.md). Fix any nonempty set $U$ of
addresses of density $\alpha$. Give every symbol one proposed
evaluation on **all** $X,A$, as follows.

1. Keep all original bits and their complements honest. Each
   other symbol is classified as a Boolean factor of bounded
   degree in $A$ for each fixed $X$, or a field table.
2. Every used initial identity, apart from the input violations,
   evaluates to zero on **all** $X$ and $A\in U$. Its evaluation
   on the full address cube at each fixed $X$ has degree at most
   a constant $e\ge1$. This last condition is automatic if each
   symbol has bounded address degree after this choice and
   initial monomial lengths are bounded. Retain the length
   bound throughout.
3. For each monomial $M$, let $V_M$ be its product of field
   table factors with multiplicities. Use $B$ for the maximum
   of 1, all $R_b(V_M)$ and all $R_b$ of individual table
   multipliers used on nonzero lines, on the **proposed**
   evaluations. Recall that $R_b(V)$ is the least number of
   terms in a sum for $V$ of the form

$$
 d(X)\prod_Q f_Q(A_Q)
$$

Here the graph joining pairs in the same scope $Q$ has
maximum degree at most $b$ separately for each summand.

The proposed evaluations need not agree with the declared
ones outside $U$. In fact we only use the conditions above,
so even agreement on $U$ can be replaced by validity of the
listed identities there.

**Theorem 3.** For constants $c,C,\eta>0$, all sufficiently
large $n$ and $0\le b\le n^\eta$,

$$
 \log_2 S+\log_2 B+\log_2(1/\alpha)
 \ \ge\ c n/(b+1)^C. \tag{4}
$$

The constants are uniform for the fixed degree and length
bounds. As in Note 34 one can decrease $\eta$ so the right
side is at least $c\sqrt n$ in this range.

Theorem 1 follows for the lower bound. Take $U$ to be a
largest message class and substitute its message everywhere.
Use each decoder at this message as a data-only function,
and extend the Boolean and clique names by the specified
rules. All initial identities hold on $U$ for every $X$.
Every remaining symbol has bounded address degree, and $B=1$
at constant $b$ since all clique factors now use one graph.
No information about how the decoder behaves on other messages
enters the bound.

## 4. Translating the slots in the projection

We recall precisely what is used from
[Note 34, Sections 2–5](34-changing-graphs.md#2-a-projection-with-polynomially-many-local-changes).
Let $N=\Theta(n)$ be the number of sites, $v=2N$ the number
of address bits. Set $p=\lceil p_*(b+1)^2\rceil$ with $p_*$
sufficiently large. Let $n_0=\Theta(n/p^4)$ be the coarse
vertex count there. The parameter $p$ may grow up to a
sufficiently small power of $n$.

* The switches select active sites, assign addresses $a_i(x)$
  at these sites, and fill the raw data. Each $a_i$ reads at
  most $d_0$ bits of the coarse input $x$ for a fixed $d_0\ge1$.
  Any inactive words are allowed. The binary coarse consequence
  space $C_D$, extended to $K$ when needed, excludes 1 at
  $D=\Theta(n_0)$ and is closed under multiplication within
  degree. Every honest input violation has bounded degree after
  substitution and specializes into $C_D$ for each fixed choice
  of inactive words.
* Independently sample a background $Z$ in independent patches
  as in Note 34 and draw marks. Keep the marked
  inactive words $z$ free. Other inactive
  sites use $Z_i$.
* For a fixed dictionary containing 1 of at most
  $\exp(n_0/p^{C_1})$ terms of graph degree at most $2b$,
  the conclusions of Lemma 4 of Note 34 hold except with
  probability at most $\exp(-n_0/p^{C_1})$ for a sufficiently
  large constant $C_1$. This quantitative failure bound follows
  from its deviation estimate by increasing $C_1$ to absorb the
  prefactors and the union over terms and pairs. We call such
  a successful restriction good. There are $\Theta(n_0)$ bits
  in $x,z$ together on a good restriction.
* More explicitly, on a good restriction let $W_s$ be the
  span of dictionary terms times degree-at-most-$s$ polynomials
  in $x,z$. There is $L=\Theta(n_0/p^{u+12})$, $u$ constant,
  and a linear test on $W_L$ as in
  [Note 34, Section 5.1](34-changing-graphs.md#51-tests-with-different-sets-of-clean-positions).
  A passing element of $W_s$ stays passing when multiplied
  by any polynomial of degree at most $L-s$. Write $Q\equiv0$
  if $Q$ has degree at most $D$ and $Q(x,z_0)\in C_D$ for
  every fixed Boolean $z_0$. For $\deg Q\le L$, every dictionary
  term times $Q$ passes if $Q\equiv0$, and $Q$ itself fails
  if $Q\not\equiv0$.

**Modification.** Independently draw a uniform two-bit offset
$r_i$ at every site. Apply the projection of Note 34 and then
translate the whole address array by $T_r(A)=A\oplus r$. At
every site put the raw cell formerly at $j$ in slot $j\oplus r_i$.
Write $T'_r$ for this permutation of the raw data and make
both changes before evaluating the gates. The free variables
$z$ are coordinates **before** the translation.

The selected words are unchanged. The lists of legal words
and all dependencies needed for local consistency in
[Note 33, Section 3.4](33-four-cells.md#34-returning-to-the-original-charge-and-clauses)
are preserved. In particular every input violation still has
the stated specialization property. Data are fixed independently
of $x,z$ once the random choices have been made.

For **each fixed vector of offsets** apply the estimates of
Note 34 to the dictionary with every term replaced by

$$
 d(T'_r X)\prod_Q f_Q((T_r A)_Q).
$$

The graph, number of terms and prefix structure are unchanged.
The new dictionary is fixed before sampling the switches, marks
and background. The original, untranslated restriction of this
dictionary gives exactly the translated evaluation of the old
one. Use the test for the new dictionary. This proves the
same conditional failure bound for every $r$ without changing
the background law. In particular, we do not require one test
to work for all translations simultaneously.

**Lemma 4.** For any nonzero binary multilinear $G$ on the
addresses of degree at most $w$ with $d_0 w\le D$, write
$\widehat G$ for its value after the modified substitution.
Then

$$
 \Pr[\widehat G\not\equiv0]\ge 2^{-w}. \tag{5}
$$

No independence of $\widehat G$ from the good-restriction
event is claimed.

**Proof.** Specialize even the free words to their backgrounds.
Fix switches, marks and $Z$. The entire resulting address
array has the form $h(x)\oplus r$ with $h$ independent of
$r$. Each active word of $h$ is the original $a_i(x)$, and
each inactive word is $Z_i$. Choose a monomial of $G$ of
maximum degree and let $J$ be its bit positions. Fix $r$
outside $J$ arbitrarily.

As a polynomial in the remaining bits of $r$, the resulting
function of $x$ has coefficient **1** on $\prod_{j\in J}r_j$.
Only the chosen monomial can contain every position of $J$.
Summing the functions of $x$ over all $2^{|J|}$ choices of
those bits in characteristic two therefore gives 1.
Each function has degree at most $d_0 w$. Some choice lies
outside $C_D$ by linearity since $1\notin C_D$. That particular
specialization suffices to show $\widehat G\not\equiv0$.
This proves (5), also for $G=1$.

## 5. Proof of Theorem 3

All choices of exponents below are constants. Assume

$$
 \log_2 S+\log_2 B+\log_2(1/\alpha)<n_0/p^{C_2} \tag{6}
$$

for sufficiently large $C_2$. Build the dictionary of
[Note 34, Section 5.2](34-changing-graphs.md#52-one-dictionary-for-the-whole-proof)
for the proposed evaluations, **before** drawing any offsets
or switches. Write a symbol as $b_Y v_Y$, the Boolean and
table parts with 1 for the missing part. Take decompositions
of every $V_M$ and used $v_Y$. Include 1 and all summands.
For every occurring multiplication pair $M,MY$ include each
summand of $V_M$ times each prefix of each summand of $v_Y$,
data scalar first. Degree of the union graph in such a product
is at most $2b$. At most $N2^b$ nonempty cliques are needed
per original summand by grouping by least site. There are at
most $S^2$ pairs by formal multiplication on nonzero lines.
Hence the dictionary has size $O(N2^b S^2B^2)$, within the
budget of Section 4 if $C_2$ is large and $p$ grows slowly
enough.

**Carrying the identities.** Take $w=\lfloor n_0/p^{C_3}\rfloor$
with $C_3$ sufficiently large compared with $C_1$ and $u$.
We may ensure

$$
 \max(2,d_0)w\le L/8,\qquad
 w\ln 2<n_0/(2p^{C_1}).
$$

Choose $C_2$ sufficiently large **after** $C_3$.
Since $v=\Theta(n_0p^4)$, the right side of (3) is at least
$n_0/p^{O(1)}$, with the power now fixed. Thus (6) gives
Lemma 2 with this $w$ on the address cube. Every proposed
identity evaluation at each fixed $X$ vanishes on $U$ and
has degree at most $e$. The **same** $G$ kills all of them
on the entire cube. This holds even for the data array that
will depend on the offsets.

By (5) the survival probability exceeds the failure probability
of a good restriction. Choose a restriction with both properties.
We now have $\widehat G\not\equiv0$ of degree at most $L/8$,
and all proposed initial identities multiplied by $\widehat G$
vanish exactly. For input violations we still use the coarse
specialization property.

**Choosing the second multiplier.** On the remaining $\Theta(n_0)$
bits $x,z$ take the binary space

$$
 \mathcal I=\{P:\deg P\le D',\quad
                      \widehat G P\equiv0\},
 \qquad D'=D-\deg\widehat G .
$$

Here use ordinary polynomials for the input degree and evaluate
products on the cube, taking the binary version of $C_D$.
This is itself a degree-$D'$ polynomial-calculus consequence
space by taking all its members as axioms. Indeed it contains
the Boolean equations, is linear and closed under each allowed
multiplication within degree by the budget for $\widehat G P$.
It excludes 1. Its presentation need not be efficient.

Use [Pang, Theorem 4.3, v2](https://arxiv.org/pdf/2610.00837v2#page=8)
on this space in characteristic two. Let $d\ge1$ bound the
degree of the substituted Boolean factors $b_Y$, a constant
since $X$ is fixed. With $v'$ remaining bits use

$$
 k=\lfloor L/8\rfloor,\quad \ell=\lfloor L/(8d)\rfloor,\quad
 A_0=d\ell,\quad
 \lambda'=\frac{N_{v'}(k-d)}{2N_{v'}(k)} .
$$

As in Note 34, $d\le k\le v'$, $k+2A_0+2d\le D'$,
$\lambda'\ge p^{-O(1)}$ and $S(1-\lambda')^\ell<1$
for sufficiently large $C_2$. The extra degree $\deg\widehat G$
fits because $L\ll D$. Apply the theorem to the $S$ lists of
$1-b_Y$ in the monomials. Obtain a binary $F\notin\mathcal I$
of degree at most $k$ and products $P_M$ of $\ell$ factors
$1-q$ with $q$ a binary linear combination from the list,
such that $FP_M(1-b_Y)\in\mathcal I$ for every list entry.
For lists of length at most $\ell$ use the exact Boolean
product, padding with ones, so $P_1=1$.

For each pair $M,MY$, modulo $\mathcal I$, first insert $b_Y$
into $FP_{MY}$ using its error equation. Telescope $1-P_M$
against $FP_{MY}b_Y$ and $1-P_{MY}$ against $FP_M b_Y$.
Old failures vanish by the error equations and the extra
one in the second comparison by $b_Y(1-b_Y)=0$. Both fit
in degree $k+2A_0+2d$. With $J=\widehat G F$ this gives

$$
 J\not\equiv0,\qquad J(P_{MY}-b_YP_M)\equiv0 . \tag{7}
$$

**PCR steps.** Assign $J P_M V_M$ to monomial $M$ and extend
linearly. Every used initial identity maps to zero by the
short-list choice and (2). Every input violation maps to
$J$ times a bounded-degree function specializing into $C_D$,
so passes the test with dictionary term 1. Additions preserve
the test. For a multiplication by $Y$ first multiply the old
image by $b_Y$, then by each summand of $v_Y$ separately,
one clique factor at a time after the data scalar. Each
prefix product is back in $W_{\deg J+A_0+d}$ by construction.
Each next factor has degree at most $(b+1)\max(2,d_0)$.
The test is preserved throughout since

$$
 \deg J+A_0+d+(b+1)\max(2,d_0)\le L .
$$

Sum over the summands. For each monomial the discrepancy from
the assigned image is $V_{MY}J(P_{MY}-b_Y P_M)$, which passes
by (7) and the specialization criterion on the summands of
$V_{MY}$. Formal multiplication by a variable is injective
on monomials, so all these pairs occur. The conclusion maps to
$J$, which fails the test by (7).

This contradicts (6). In choosing the constants, first take
the exponents for Note 34, then $C_3$, then $C_2$, finally
the permitted power of $n$ bounding $p$ small enough that
$n_0/p^{C_2}$ dominates $\log n+b$ and all the displayed
degree budgets hold. This is possible since all losses are
fixed powers of $p$. As $n_0=\Theta(n/p^4)$ and
$p=\Theta((b+1)^2)$, (4) follows with $C=2(C_2+4)$,
decreasing $\eta$ as necessary.

## 6. Sharpness and the remaining separation problem

For the upper bound send the full $2N=\Theta(n)$ address bits.
It suffices to add, for each cell of a chosen occurrence of
each source indicator, the decoder $\omega+l+u$, where $l$ is
the address flag for that cell and $u$ the corresponding raw bit.
For a slot $\tau$ use $(1+a_1+\tau_1)(1+a_2+\tau_2)$
in place of $l$ in the decoder definition on the original
cube, where $a_1,a_2$ are the site address bits. Thus the
decoder uses only the data and the message even on dishonest
gates. Derive the equation with the actual flag $l$ from its
gate clauses on the bounded local truth table. These give
the extra joint shifts in
[Note 33, Section 6](33-four-cells.md#6-consequences-and-boundaries).

For clarity, $p_0(b)=\omega^2(\omega+b)=\omega^b$ for a bit.
The identity

$$
 p_0(l\oplus u)\,p_0(l)^2 p_0(u)^2=\omega^{lu}
$$

holds on all four rows. Taking the product over the cells gives
the phase of the selected bit. Use the phases for residue
indicators 1 and 2, squaring the second, to obtain an edge
unit. On each legal star the product with the incidence signs
equals the prescribed charge phase, taking squares for negative
signs. Each edge unit cubes to 1. These bounded local identities
have bounded PCR derivations by Boolean assignment expansion
using the gate equations and occurrence chains of bounded length.
Multiply the vertex identities successively by the preceding
products and add to telescope. Their edge factors cancel in
cubes while the charge product is $\omega$. All products of
phases here are single monomials times constants in the supplied
names, giving polynomial size as detailed in Note 33. This
finishes Theorem 1.

This example also rules out replacing the common message length
by the maximum sent to **one** decoder. Each extra decoder needs
just the single flag bit, yet the joint vector recovers addresses
at linearly many distinct sites. In the other direction, for a
collection of arbitrary pure address symbols with joint image
of size $t$, and even arbitrary data decoders of that joint
output, (1) gives $\log_2 S+\log_2 t=\Omega(n)$. More generally
one may subtract any fixed low-degree Boolean predictions from
Boolean names before encoding their joint residuals, since
restoring the predictions uses the allowed bounded degree
after fixing the message. Here the joint residual must be a
function of $A$ alone, for example when both the symbols and
their predictors read only addresses.

**A necessary condition on separated proofs.** Suppose the
extra global names are pure address tables $Y_1,\dots,Y_m$,
alongside data-only tables and the basic Boolean and clique
permissions independent of the global outputs. Let $P_i$
predict $Y_i$ using an arbitrary function on a clique of a
common bounded-degree graph on addresses. For Boolean $Y_i$
one may instead use any Boolean predictor of bounded address
degree. All predictors are chosen in advance and use only $A$. Then for any
$0\le h\le m$,

$$
 \Pr_A[d_{\rm Ham}(Y(A),P(A))\le h]
 \ \le\ S\,2^{-c n}\sum_{j=0}^h\binom mj 3^j . \tag{8}
$$

Indeed fix the entire error vector $Y-P$. Restore the names
as the predictors plus those constants, with complements
restored consistently. On a nonempty class a Boolean-valued
name predicted by a Boolean function has a binary error.
All proposed symbols have bounded degree and the table
products use one bounded-degree graph, taking the union
with the basic graph. Apply (4) with $B=1$ to the class,
then count error vectors. There are no extra decoders of
the joint output in this assertion.

Thus if $S$ is polynomial and $m=O(n)$, every such fixed
prediction misses $\Omega(n)$ entries except on a set of
exponentially small density. If $m$ is polynomial the same
holds with $\Omega(n/\log n)$ misses. Use
$\sum_{j\le h}\binom mj3^j\le(3\mathrm e m/h)^h$
for $1\le h\le m$ and a sufficiently small constant in each
choice of $h$. The zero-radius bound or (1) already forces
$m=\Omega(n)$ in this setting. This is a necessary condition
only.

**Covers.** Suppose a collection
of proposed evaluations, each with $B\le B_0$ and the same
bounds, validates all used initial identities on respective
address sets for every $X$. If the sets cover a fraction
$\beta>0$ of addresses, their number is at least

$$
 \frac{\beta}{S B_0}\,2^{c n/(b+1)^C}.
$$

This follows by summing (4) in its density form. No common
partition or agreement among the proposed evaluations is needed.

**Open case.** Pure global address symbols alone may have an
injective joint output, even without helping the proof. Sending
all the addresses to a data decoder permits an actual mixed
operation. The upper bound does not give a short proof with
only separate unrestricted address and data tables. For a
polynomial-size proof with those permissions, Note 34 forces
a product or multiplier of exponential $R_b$ at fixed $b$,
and (4) now rules out even a single sufficiently dense address
set on which all identities can be validated for all data by
cheap proposed evaluations of the stated kind. Whether such
proofs exist remains open. These are bounds on a specific
proof system and give no separation of P and NP.

## 7. Reproduction

Run from the root using Python 3.10 or later with assertions
enabled. Both scripts use only the standard library.

```sh
python3 -B research/parity/carrier_checks.py
python3 -B research/parity/message_checks.py
```

[Polynomial checks](parity/carrier_checks.py) compute restriction
ranks by rows and vanishing bases by columns for all 65,535
nonempty subsets of the four-bit cube. With degree pairs
$(e,r)=(1,2),(2,3)$ they construct 131,070 polynomials as
in (2), checking each successive rank gain, the degree budget
and the entire vanishing basis. In 87,572 cases the common
zero set strictly contains the original set. The small runs
use the actual ranks to decide when to stop. A separate exact
calculation checks the sufficient numerical hypothesis of
Lemma 2 at ten bits.

[Message checks](parity/message_checks.py) use all 65,535
nonzero binary functions on four bits and four active masks
for two sites. They check the top-coefficient identity for
every outside offset and test survival against a linear
functional preserving 1, for 262,140 cases. A separate
three-bit experiment checks 58,975 spaces of possible second
multipliers for point-set constraints. It finds 150,038
choices of sample and two individually surviving factors whose
product fails to survive. On the inconsistent system
$ab=0, ac=bc=1$ it also checks degree-two consequences with
one extra free bit and 30 nonconstant affine first multipliers.
Of the products with affine second multipliers, 60 vanish
identically and 12 more lie in the consequence space after
both specializations. Finally it checks 256 slot permutations
and phase reads and the joint range of eight flags on two sites.

These finite checks concern ingredients of the proof.
They do not estimate the asymptotic constants or constitute
a formal verification. The underlying projection and test
checks are listed in [Note 34](34-changing-graphs.md#7-reproduction).
