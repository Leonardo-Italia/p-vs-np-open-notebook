# Changing address graphs and growing neighborhoods

Note 34. Base [b66ac700e46bbdd76a0961a608abe48422be6739](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/b66ac700e46bbdd76a0961a608abe48422be6739).
[Restriction checks](parity/overwrite_checks.py) and
[matching examples](parity/matching_lists.py).

## 1. No common graph is needed

Keep the four-cell formulas of [Note 33](33-four-cells.md).
They have $\Theta(n)$ bits plus clauses, where $n=m^2$ and $m$
is a power of two. There is one two-bit address per site.
Write $X$ for all raw data and $A$ for all address words.
The field is $K=\mathbb F_4$. We remove the requirement of one
fixed graph of interactions on the addresses. We also let the
neighborhood size grow as a power of $n$.

For a function $V$ of the two arrays, let $R_b(V)$ be the minimum
number of terms in a sum over $K$ with each term of the form

$$
 d(X)\prod_Q f_Q(A_Q). \tag{1}
$$

Within a term, join two sites if some $Q$ uses both. The resulting
simple graph must have maximum degree at most $b$. There is
**no restriction on the union of graphs of different terms**,
even in the same sum. In particular a term can use an arbitrary
partition into blocks of at most $b+1$ sites with arbitrary
functions on the blocks. Overlaps are allowed under the degree
condition. Every entry of every table can be chosen freely on
its indicated inputs. Repeated factors on a scope can be combined.

Use explicit polynomial calculus with resolution (PCR), ordinary
formal polynomials, multiplication by one variable, linear
combinations and conclusion 1. Include the input violations,
Boolean and formal complement equations only for Boolean
symbols ($\bar Y=1-Y$ under evaluation), and fourth-power equations
$Y^4=Y$. Also allow arbitrary initial identities of bounded
monomial length true on the full original cube with names
evaluated. The number of terms in a true identity is unrestricted.
A name has fixed meaning on the original bits. Fill the original
gate bits honestly to measure the following functions on $X,A$.

* Count original bits and their complements as Boolean factors.
  Also allow any Boolean name of bounded degree in the address
  bits for each fixed $X$, with no degree bound in the data.
* Classify the other names as tables. Write $V_M$ for the
  product of the table factors of a formal monomial $M$,
  with multiplicities. Use 1 for the empty product.
  All classifications are fixed for the proof.

Let $S$ count distinct formal monomials after collection,
including used axioms, and $B$ be the maximum of 1, all
$R_b(V_M)$ and all $R_b(V)$ for individual table multipliers
on nonzero lines. Here $\omega^2+\omega+1=0$ in $K$. The shifts
$Y+\omega$ of individual original bits are tables. Each is a
data-only function or depends on a bounded number of address
sites after honest evaluation, as in Note 33.

**Theorem 1.** There are constants $c,\eta,C>0$, independent
of $n,b$ and the proof, such that for all large $n$ and
integers $0\le b\le n^\eta$,

$$
 \log_2 S+\log_2 B\ \ge\ c\, n/(b+1)^C . \tag{2}
$$

The constants can depend on the fixed Boolean degree and initial
length bounds. One can choose $\eta$ so the right side is at
least $c\sqrt n$ throughout. No effort is made to optimize the
exponents. In particular for every $0<\epsilon<1$ there is a
$\delta>0$ for which $b=\lfloor n^\delta\rfloor$ still gives
$\Omega(n^{1-\epsilon})$ on the right.

This allows arbitrary tables on **all the data** simultaneously
with the changing address graphs. Even with completely arbitrary
tables on the addresses separately, a polynomial-size proof
would have to use a product or multiplier with exponentially
large $R_b$ for fixed $b$, and stretched exponentially large
$R_b$ for the growing choices above. A fully unrestricted
address function can have that complexity. The theorem leaves
open the existence of short proofs with both sides unrestricted.

In [Section 6](#6-a-strict-separation-of-the-two-measures) a
single address function has a linear-size sum in (1) with
$b=1$ but exponential cost for **every** fixed bounded-degree
common graph in Note 33. All powers of this function can be
used at once, even with other fixed local phases. Thus (2)
can give a proof lower bound where the earlier rank estimate
on the displayed functions loses its force.

**Method.** A marked position may be isolated for one term
and entangled with active variables for another. We count hits
only on the positions isolated for the particular term. To
control everything else we leave a small total number of words
free. The more difficult issue for growing neighborhoods is
the probability of seeing a local difference. A specified input
on $b$ neighbors can cost $4^{-b}$ by uniform sampling.
Instead we construct a background distribution that can absorb
the changes made by the projection at polynomial cost. We
measure differences on this distribution, using partial
overwrites to control changes of several coordinates at once.

## 2. A projection with polynomially many local changes

We record quantitative features of the actual construction in
[Note 33, Sections 2–3](33-four-cells.md#2-strategy-and-the-required-substitution).
We use its switching parameter $p$ with
$p=\lceil p_* (b+1)^2\rceil$ for a sufficiently large absolute
constant $p_*$. Thus $p$ is large even if $b=0$. All constants
in this section are independent of $p$. Take the patch side
$L_0$ to be a power of two of order $p^2$. The coarse graph
has $n_0=n/L_0^2=\Theta(n/p^4)$ vertices and the number $N$
of fine address sites is $\Theta(n_0p^4)$. As in Note 33 we
take $m\ge2L_0$, so $L_0$ divides $m$. We work throughout with
sufficiently large $n$ and $p$ at most a sufficiently small
power of $n$.

For clarity, the coarse graph is the four-generator translation
and shear graph of
[Note 31, Section 5](31-joint-tables.md#5-one-family-at-every-scale)
on the torus of side $m/L_0$. Write $x$ for its one-hot edge
indicators. Its binary degree-$D$ polynomial-calculus consequence
space, extended to $K$, is denoted by $C_D$, with
$D=\Theta(n_0)$ and $1\notin C_D$. As there, use multilinear
representatives and multiplication within the degree budget.
The projection randomly fixes the entire array $X$. It sets
an active subset of the address words to functions of $x$,
each using at most $d_0$ coarse bits for a fixed constant
$d_0\ge1$. Inactive words remain arbitrary. With honest gate
evaluation, every fine violation is of bounded degree and
belongs to $C_D$ for each fixed setting of the inactive words.

**Lemma 2.** Partition the sites into $n_0$ patches according
to the fine vertex of a star clause or the tail of the fine
edge of a one-hot clause. We have the following bounds.

1. Each site is active with probability at most $2/p$.
2. Each patch has $O(p^4)$ sites. The pattern of active sites
   and their prescribed values throughout a patch depend on
   only a constant number of independent $p$-way switches and
   a constant number of coarse bits. Each switch is consulted
   by at most a constant number of patches.
3. For any one fixed order of the sites, each patch admits only
   $p^{O(1)}$ different operations of the following kind.
   Overwrite its active positions up to a specified position
   in that order with their prescribed values and leave the
   others unchanged. Here both the switches and the coarse
   bits can vary, and the full overwrite is included.

**Verification.** Before copying, the trivalent selector network
in a coarse patch has constant size, since a coarse star has at
most eight incident edges. Each vertex of this *original*
network receives one switch choosing one of $p$ copies. Its
port trees route to chosen copies at the opposite ends, with
no further independent choices. Each original wire introduces
$O(p^2)$ vertices and tracks, including all unused connections.
The layout bound of Note 33 therefore allows $L_0=\Theta(p^2)$.
A fine vertex belongs to at most two through paths or one
network node. Activity requires use of one such signal. Each
requires a specific switch value at one endpoint. The additive
charge displacement in the origin patch alone cannot cause
activity. This gives part 1.

The only patches consulted are within a fixed graph radius.
Indeed the layout uses the two ends of an original wire to
decide its through path, with routing internal to a patch
except for an inter-patch step. Each value uses only the local
coarse stars at those ends. This also covers edge clauses at
a seam and the choice of a default slot on illegal inputs.
Even for a fine edge not used as a connection, the rule for
its offset is confined to the origin patch. The coarse degree
bound gives part 2. The bounded supports for the local
implications into $C_D$ in Note 33 are likewise uniform in
$p$. Finally multiply the number of local switch settings by
the number of local Boolean assignments and by at most one
plus the patch size for the possible prefixes. This proves
part 3.

### A background distribution

Fix a total order of the sites. For each patch take the
operations of part 3, together with the operations overwriting
any single site by any of its four values. Denote the resulting
nonempty set of maps on patch assignments by $\mathcal R$.
Take an integer $a\ge1$ independent of $p$ so that
$2|\mathcal R|\le p^a$ in every patch.

Independently for each patch, start with any fixed assignment,
draw a nonnegative integer $k$ with probability $2^{-k-1}$
and apply $k$ independent uniform maps from $\mathcal R$.
Write $\mu_P$ for this distribution in patch $P$ and $\mu$
for their product. Use $Z$ for a sample independent of the
actual switches. For any event $E$ and any $R\in\mathcal R$,

$$
 \Pr[R(Z_P)\in E]\le 2|\mathcal R|\mu_P(E)\le p^a\mu_P(E). \tag{3}
$$

Indeed condition the generation on at least one operation
and on $R$ being last. The earlier operations have the
original law. This argument works with singular maps, without
an inverse or a uniformity assumption on the words. It is
only an existence argument for the lower bound.

## 3. Comparing active changes with background events

Write $Z^{(j)}(x)$ for $Z$ after overwriting the active sites
among the first $j$ positions. Thus $Z^{(0)}=Z$ and
$Z^{(N)}(x)$ uses the actual projection, with inactive sites
still at their background values.

**Lemma 3.** For any event $E$ depending on at most
$6\sqrt p$ sites and any fixed $j$, including $N$,

$$
 \Pr[\exists x:\ Z^{(j)}(x)\in E]
 \ \le\ p^u\mu(E)+p^{-12} \tag{4}
$$

for a constant integer $u\ge1$. The quantifier runs over
all coarse assignments, without satisfying any clauses.

**Proof.** Call a patch touched if it contains an active site
of the event. The probability of any given patch being touched
is at most $12/\sqrt p$ by part 1 of Lemma 2. Join patches
sharing a switch. This graph has constant maximum degree $J$
by part 2. If more than $r=40(J+1)$ patches are touched, there
are 40 independent touched patches. A sharper estimate than
counting possible patch subsets by their number is useful here.
If $s_P$ is the number of sites of the event in patch $P$,
then the union bound over independent 40-sets costs at most

$$
 \left(\sum_P 2s_P/p\right)^{40}
 \le (12/\sqrt p)^{40}\le p^{-12}
$$

for large $p$. For the other outcomes fix the actual switches.
Only $r$ patches can affect the event by overwriting. Take
a union over at most $p^{ar}$ choices of their maps and apply
(3) in each of the at most $r$ patches. This bounds the
conditional probability by $p^{2ar}\mu(E)$, including the
choice of $x$. Take $u=2ar$.

This estimate will also be used for an event that changing one
word *can* change a ratio. Partial overwrites matter. Even if
a ratio has identical values at a word and all its immediate
neighbors at a particular input, it may differ after several
coordinates change together.

## 4. Simultaneous restriction without a common graph

Consider a fixed dictionary containing 1 and at most
$\exp(n_0/p^{C_1})$ terms (1) with graph degree at most **$2b$**.
Here and below $C_1$ can be taken sufficiently large, independently
of $p$. We need the doubled degree to handle multiplication.
The factors are chosen before the switches are drawn.
Absorb empty scopes into the data scalar. Replace each zero
entry in each address factor by 1. Denote the product of these
repaired factors, omitting the data scalar, by $T^*$. It is a unit.

For each term $T$, group the **original** factors by least
site in their scope. There are at most $N$ groups. Each group
has scope contained in the closed neighborhood of its least
site and each site belongs to at most $2b+1$ group scopes.
For each group $q$ let $B_q$ be the event that at least one
of its factors vanishes, and put $m(T)=\sum_q\mu(B_q)$. Thus

$$
 T=d(X)T^*\prod_q(1-{\bf1}_{B_q}).
$$

We repair before grouping. In particular the ratio between two
values of $T^*$ obtained by changing one word uses only the
original neighborhood, even if a group's scope is not a clique.

For a pair $T,U$ put $g=T^*/U^*$. Let $E_i$ be the event that
as a function of word $i$ alone, holding the others fixed,
$g$ is nonconstant. This event only examines the neighbors of
$i$ in the union of **these two** graphs. Set $e_i=\mu(E_i)$.
Use the real thresholds

$$
 h=n_0/p^2,\quad \theta=p^{-8},\quad
 \tau=h/p^{u+2},\quad \sigma=\tau/p^{a+3},\quad
 R=\theta\tau/8 .
$$

Call a pair far if $\sum_i e_i\ge\tau$. Along with the switches
and background draw independent marks of probability $\theta$
at all sites. The free set $I$ consists of **all** marked
inactive sites. Fix the other inactive sites to $Z$.
Write $z$ for the free words. A site in $I$ is clean for $T$
if none of its neighbors in the graph of $T$ are active or free.
At every such site $i$ let $v_{Ti}$ be the vector of the four
values of the product of the original factors containing $i$,
using the fixed neighbors. Empty products give the constant
vector. After restriction,

$$
 T(x,z)=a_T(x,z_{I\setminus I_T})\prod_{i\in I_T}v_{Ti}(z_i),
 \qquad I_T=\{i\in I:\ i\text{ is clean for }T\}.
$$

The residual function is allowed to be arbitrary here. Drop
terms that vanish identically, so all displayed vectors in
surviving terms are nonzero.

**Lemma 4.** There is one restriction such that $|I|\le h$
and, simultaneously for the survivors,

* every far pair has at least $R$ sites clean for both with
  projectively different vectors,
* writing $U_T(x)=T^*(Z^{(N)}(x))$, every pair $T,C$ that
  is not far satisfies, for every constant setting $z_0$,

$$
 \deg(U_T/U_C)\le H,\qquad
 \deg\big(T(x,z_0)/U_C\big)\le H,\qquad
 H=C_0 d_0 p h,\qquad 10H\le D . \tag{5}
$$

Here $C_0$ is an absolute constant, and $p_*$ can be increased
to ensure the last inequality. Degrees are on the coarse cube.

**Proof.** First consider the following counts, before dropping
terms. The expectation of $|I|$ is at most
$N\theta=O(n_0/p^4)\le h/4$.

* For $m(T)\ge\sigma$, count groups with $B_q$ true at $Z$
  and all their sites unmarked and inactive. Each success kills
  $T$. The expected count is at least $m(T)/2$, by independence
  of $Z$ and the union bound $(2b+1)(2/p+\theta)\le1/2$.
* For $m(T)<\sigma$, count groups for which $B_q$ can hold at
  $Z^{(N)}(x)$ for some $x$. By (4) the expected count is at
  most $p^u\sigma+Np^{-12}\le h/4$.
* For each pair that is not far, count sites $i$ for which
  $E_i$ can hold at $Z^{(i-1)}(x)$ for some $x$, numbering
  sites in the chosen order. The expected count is at most
  $p^u\tau+Np^{-12}\le h/4$, again by (4).

For a far pair with both masses below $\sigma$, start at each
$i$ with $E_i$ at $Z$. Exclude backgrounds where some factor
of either term containing $i$ could vanish for at least one
of the four possible settings of $i$. Summed over $i$, the
lost probability is at most

$$
 4p^a(2b+1)(m(T)+m(U))\le 8p^a(2b+1)\sigma\le\tau/2 .
$$

Indeed for a group containing $i$ and a specified reset value,
apply (3) to its zero event, then sum over the sites of the
group. Count the remaining successes for which $i$ is marked,
its neighbors in the two graphs are unmarked and the whole
closed neighborhood is inactive. These extra conditions are
independent of $Z$ and have probability at least $\theta/2$
by the union bound on at most $4b+1$ sites. The expected count
is at least $\theta\tau/4=2R$. Each success gives a common
clean position where all incident vectors agree with their
repaired versions. The ratio is nonconstant there, as required.

**Simultaneity.** Each count just used has at most $N$
indicators. Within a count, each indicator reads the switches,
marks and background patch samples for a scope of at most
$6\sqrt p$ sites, including the switches needed to decide
their values. Quantifying over $x$ uses no further randomness.
Each site belongs to $O(\sqrt p)$ scopes in that count, each
patch contains $O(p^4)$ sites and a switch is consulted by
only constantly many patches. Thus the graph joining indicators
that share a random input has maximum degree $p^{O(1)}$.
Color greedily with $q\le p^{O(1)}$ colors. Within each color
the indicators are independent. The independent random input
for a background patch is its entire assignment.

Take $\rho=\min(R,\sigma/4,h/4)$. A deviation of at least
$\rho$ requires a deviation of at least $\rho/q$ in some color.
For centered indicators $Y$ the bound
$\mathbb E e^{tY}\le e^{2t^2}$ for $|t|\le1$ follows by
Taylor expansion. Taking $|t|=\rho/(4qN)$ and both signs
bounds the failure probability for a count by

$$
 2q\exp(-\rho^2/(8q^2 N))
 \le p^{O(1)}\exp(-n_0/p^{O(1)}).
$$

The powers are absolute since $R=n_0/(8p^{u+12})$ and
$\sigma=n_0/p^{u+a+7}$. Choose $C_1$ large, then the
permitted power of $n$ bounding $p$ small enough that
$n_0/p^{C_1}$ dominates $\log n$. The union bound over the
dictionary and its pairs now works. Thus all heavy terms die,
both upper counts and $|I|$ are at most $h$, and all the
required far pairs have at least $R$ common witnesses.

**Degrees.** For a pair that is not far telescope
$g(Z^{(N)}(x))/g(Z)$ along the successive overwrites.
Only the at most $h$ counted sites can give a nonidentity
factor. Each ratio reads at most $(4b+1)d_0$ coarse bits,
by cancellation of all nonincident factors. This proves the
first bound up to the stated constant. Checking only at the
initial or final assignment would not justify the telescope.

To change $U_T$ into $T(x,z_0)$, first reset the words of
$I$ to $z_0$ in the repaired product. The ratio uses only
the union of their closed neighborhoods, at most
$(2b+1)|I|$ sites. Then multiply by the fixed data scalar
and the original group masks. Only the at most $h$ counted
groups and at most $(2b+1)|I|$ groups meeting $I$ can have
nontrivial masks. Each reads at most $(2b+1)d_0$ bits after
specialization. Adding these bounds gives (5) since
$(2b+1)^2=O(p)$. This use of the small total free set covers
even sites that are clean for neither term.

## 5. Proof of Theorem 1

### 5.1. Tests with different sets of clean positions

Write $W_s$ for the span of surviving terms times polynomials of
degree at most $s$ in $x,z$. Apply product linear functionals
$\phi=\bigotimes_{i\in I}\phi_i$ to the free-word function
spaces over $K$, leaving a function of $x$. Count a hit on $T$
at $i$ **only** if $i\in I_T$ and $\phi_i(v_{Ti})=0$. Take

$$
 r_0=\lfloor R/128\rfloor,\qquad L=\lfloor r_0/64\rfloor .
$$

Require a robust test to hit at least one member of each far
pair at $r_0$ or more of their common clean positions with
projectively different vectors, counting each position once.
A center is a term with at most $L$ hits. Two centers of a
robust test cannot be far.

Here are the details that allow the restoration argument of
[Note 30, Lemma 2](30-unlimited-switches.md#4-restoring-product-tests)
to work with the different sets $I_T$.

1. On any set of positions containing at least $R/4$ witnesses
   per far pair, tests supplying the required hits there span
   its full dual. Indeed contract any nonzero tensor on that
   set, one position at a time with uniform functionals
   conditioned on leaving a nonzero tensor. At a witness for
   a given pair, take a nonzero vector obtained from the current
   tensor by contracting all other positions suitably. At least
   one of the two witness vectors is independent of it. Killing
   that witness vector while keeping the chosen vector nonzero
   has unconditioned probability $3/16$, and preserves a nonzero
   tensor. Thus the conditional probability of hitting the
   pair is at least $3/16$. The probability of fewer than
   $r_0$ hits is $\exp(-\Omega(R))$, for example by taking
   the expectation of $2^{-\#\text{hits}}$ successively.
   A union bound gives a test detecting the tensor, proving
   the span claim by duality. In particular robust tests span
   on all free positions.
2. Modify arbitrary functionals at at most $L$ positions of
   a robust test with center $C$. Retain each unchanged position
   independently with probability $1/2$, releasing all others.
   Every term far from $C$ has at least $r_0-2L$ eligible old
   hits. With positive probability all these terms keep more
   than $L$ hits and at least $R/4$ witnesses are released per
   far pair. Indeed each tail costs $\exp(-\Omega(R))$ and
   $C_1$ can be increased to absorb the dictionary and its
   pairs. Expand on the released positions by part 1. This
   expresses the modified test as a linear combination of robust
   tests whose centers are all not far from $C$.

Impose on $P\in W_L$ the linear conditions

$$
 \phi(P)/U_C\in C_D\qquad
 \text{for all robust tests and all their centers }C. \tag{6}
$$

A term with more than $L$ hits contributes zero, even times a
degree-$L$ coefficient. Each monomial affects at most $L$ free
positions and the clean factors separate from the entire
residual function. For a contributing term $T$ times a
coefficient $Q$, write its contraction divided by $U_C$ as
a linear combination over point evaluations $z_0$ of

$$
 \big(T(x,z_0)/U_C(x)\big) Q(x,z_0).
$$

By (5) the degree is at most $H+L$. In particular $TQ$
passes whenever $\deg Q\le L$ and every $Q(x,z_0)\in C_D$.
This argument needs no tensor factorization on nonclean sites.

If $P\in W_s$ passes and $\deg J=j$ with $s+j\le L$, then
$JP$ passes. For each monomial of $J$, pull out its coarse
part and precompose at most $j$ local functionals with
multiplication on the corresponding free words. Restore by
part 2 above. A resulting test $\psi$ with no center contributes
zero. For any center $T$ of $\psi$, the comparison

$$
 \psi(P)/U_C=(U_T/U_C)\big(\psi(P)/U_T\big)
$$

fits in degree $H+(H+L)+j\le D$ including the coarse part.
Use (5), (6) and closure of $C_D$ within the budget.
Conversely a degree-$L$ or lower polynomial having some
specialization outside $C_D$ fails (6). Point evaluation
is in the span of robust tests, and every nonzero contraction
of this polynomial has the constant term as a center, with
denominator 1.

### 5.2. One dictionary for the whole proof

Suppose $\log(SB)<n_0/p^{C_2}$ with $C_2$ sufficiently large.
For a symbol $Y$ write its evaluation as $b_Y v_Y$, the Boolean
and table factors respectively, using 1 for the missing part.
Choose decompositions of all $V_M$ and of the $v_Y$ used as
multipliers on nonzero lines. Include their summands and 1.
For each occurring pair $M,MY$ also include the product of
each summand of $V_M$ with every prefix of each summand of
$v_Y$, data factor first, then address factors. Each such
product has graph degree at most $2b$. Each individual summand
before taking products needs at most $N2^b$ nonempty scopes,
by their least sites. There are at most $S^2$ pairs, including
a witness pair for each nonvacuous multiplier. Thus
$O(N2^b S^2B^2)$ terms suffice. This fits Lemma 4 by increasing
$C_2$ above $C_1$ and choosing the permitted power of $n$
small enough that $n_0/p^{C_2}$ dominates $\log n+b$.
Make its single restriction.

For a polynomial of degree at most $D$ write $P\equiv0$ if
$P(x,z_0)\in C_D$ at every Boolean setting $z_0$. As in
[Note 30, Theorem 5](30-unlimited-switches.md#6-adding-all-bounded-degree-boolean-names),
the binary version is a degree-$D$ consequence space. Take
all its members as axioms, including Boolean equations, using
ordinary polynomials before multilinearization. It is closed
under the allowed operations within degree and excludes 1.
Extend to $K$ when needed.

All $b_Y$ now have constant degree at most $d\ge1$, since $X$
is fixed and each address reads at most $\max(2,d_0)$ bits.
Let $v=\Theta(n_0)$ count coarse and free bits, using $|I|\le h$.
Take $k=\lfloor L/8\rfloor$, $\ell=\lfloor L/(8d)\rfloor$,
$A_0=d\ell$. For sufficiently large $n$,

$$
 d\le k\le v,\qquad k+2A_0+2d\le D,\qquad
 k+A_0+d+(b+1)\max(2,d_0)\le L .
$$

Indeed $L=\Theta(n_0/p^{u+12})$ and we may decrease the
allowed power of $n$ again. For the common multiplier theorem
of [Pang, Theorem 4.3, v2](https://arxiv.org/pdf/2610.00837v2#page=8)
in characteristic two, the parameter satisfies

$$
 \lambda=\frac{\sum_{i=0}^{k-d}\binom vi}
                   {2\sum_{i=0}^{k}\binom vi}
 \ \ge\ \frac12\left(\frac{k-d+1}{v+1}\right)^d
 \ \ge\ p^{-O(1)}.
$$

The first inequality follows by bounding successive ratios of
binomial partial sums. Thus $S(1-\lambda)^\ell<1$ by taking
$C_2$ large enough and the allowed power small enough. Apply
the theorem to the lists of $1-b_Y$ in the monomials. It gives
one binary $F\not\equiv0$ of degree at most $k$ and products
$P_M$ of $\ell$ factors $1-q$, where $q$ is a binary linear
combination of failures from the list, with
$FP_M(1-b_Y)\equiv0$ for all entries. Use exact products for
lists of length at most $\ell$, padding with ones, so $P_1=1$.

For every occurring pair we obtain
$F(P_{MY}-b_YP_M)\equiv0$. First $FP_{MY}\equiv FP_{MY}b_Y$
by its error equation for $Y$. Telescope $1-P_M$ against
$FP_{MY}b_Y$ and $1-P_{MY}$ against $FP_M b_Y$, comparing
both with $FP_{MY}P_M b_Y$. Old failures vanish by the error
equations and the extra one in the second telescope by
$b_Y(1-b_Y)=0$ on the cube. Both comparisons fit in
$k+2A_0+2d\le D$.

Map each $M$ linearly to $FP_M V_M$. Initial identities map
to zero exactly by the short-list choice. Initial violations
map to $F$ times bounded-degree functions specializing into
$C_D$, hence pass (6). Linear combinations preserve (6).
At a multiplication by $Y$, first multiply the previous image
by $b_Y$, then separately by each summand of $v_Y$ one factor
at a time. The data factor is scalar. Each address factor has
degree at most $(b+1)\max(2,d_0)$. After **every prefix** the
result belongs again to $W_{k+A_0+d}$ by the dictionary choice,
so Section 5.1 applies repeatedly. Sum the results. The
discrepancy per monomial from the assigned image is

$$
 V_{MY} F(P_{MY}-b_Y P_M),
$$

which passes by expanding $V_{MY}$ and using the specialization
criterion. All pairs needed occur since formal multiplication by
one variable is injective on monomials. The conclusion maps to
$F$, which fails (6). This contradiction proves the bound
$n_0/p^{C_2}$ on $\log(SB)$.

Finally $p=\Theta((b+1)^2)$ and $n_0=\Theta(n/p^4)$.
All powers chosen above are fixed before restricting $b$ to
$b\le n^\eta$. Take $C=2(C_2+4)$ and decrease $\eta$ as
needed, in particular below $1/(2C)$. This proves (2)
asymptotically. The assertion for $\epsilon$ follows by
taking $\delta<\min(\eta,\epsilon/C)$.

## 6. A strict separation of the two measures

Reserve two lists of $l$ sites and $\log_2 l$ separate selector
sites, where $l=\Theta(N)$ is a power of two. Take one bit
$u_i,v_i$ from each list site and one bit per selector site
forming $s\in\{0,\ldots,l-1\}$. Define, with indices modulo $l$,

$$
 T(A)=\omega^{\sum_{i=0}^{l-1}u_i v_{i+s}},
 \qquad \omega^2+\omega+1=0 .
$$

For every nonnegative power $j$, $R_1(T^j)\le l$. Sum over
the value of $s$, using unary selector indicators and one
matching of two-site factors in each summand.

In contrast, let $G$ be **any** common graph of maximum degree
$\Delta$ and use the measure $R_G$ of Note 33. At least one
shift has at most $\Delta$ edges of its matching in $G$,
by averaging over the shifts. Keep the matching edges absent
from $G$. Choose one, delete it and every remaining pair with
an endpoint adjacent in $G$ to a chosen endpoint, and repeat.
Each step deletes at most $2\Delta+1$ pairs. This gives
$r\ge(l-\Delta)/(2\Delta+1)$ pairs whose $2r$ endpoints
form an independent set in $G$.

Fix that shift, all data and all other bits, using zeros for
unselected list bits. Flatten on the remaining left versus
right bits, ordering the latter by their matched partners.
Every summand on $G$ is now a product of unaries times a
scalar and has matrix rank at most one. For $T$ the matrix is

$$
 \begin{pmatrix}1&1\\1&\omega\end{pmatrix}^{\otimes r}.
$$

It has rank $2^r$ over $K$. Thus $R_G(T)\ge 2^r$, exponential
for every fixed degree bound, even with the graph chosen
after seeing $T$. This comparison concerns the measures on
evaluated functions. It makes no claim that a short proof
must use this particular name.

**A proof model covered by the new bound.** Allow any number
of table names with a common decision tree querying address
bits. At each leaf permit for each name any product of clique
functions on that leaf's graph of degree at most $b$, times
any data function. Different leaves can have unrelated graphs.
The tree can also query data bits, since their path conditions
are absorbed into the data scalar. With $t$ leaves, expand on
the actual path. Every product of names, of any length, has
$R_b\le t$ since the path is common, all address path conditions
are unary and only one leaf applies. One may superimpose a fixed
graph of bounded degree for the original single-bit shifts by
increasing $b$ by a constant. For fixed degree and $\log t=o(n)$
this gives an exponential lower bound on $S$. The shift example
uses only $l$ leaves. The theorem itself does not require the
tree. In general its hypothesis on complexity is measured on
products, and bounding individual names alone need not control
the products.

**Boundary.** The proof loses its force for unrestricted
$R_b$. For example, fix $X$. There are at most
$2^{N^2}4^{1+N2^b4^{b+1}}$ terms as functions of $A$,
by counting graphs, the data scalar and tables on all cliques
(put 1 on unused scopes). For $b=o(N)$ even the number of
sums padded to $2^N$ terms is strictly below $4^{4^N}$ for
large $N$. Thus some pure address functions have $R_b>2^N$.
The theorem leaves open the model with arbitrary pure data
and arbitrary pure address tables together. It does not bound
general algorithms for the underlying decision problem and
does not separate P and NP.

## 7. Reproduction

Run from the root with Python 3.10 or later, standard library
only and assertions enabled.

```sh
python3 -B research/parity/overwrite_checks.py
python3 -B research/parity/matching_lists.py
```

[Restriction checks](parity/overwrite_checks.py) solve the
background law exactly over the rationals for a two-word
patch. They check 208 pointwise bounds for 13 operations
and 256 two-patch bounds allowing a choice after viewing
the background. A three-word example with a simultaneous
change passes through a sensitive position in all six orders,
even though checking sensitivity just at both endpoints
would miss the change.

The same script uses 120 seeded pairs of products on seven
sites with overlapping factors. It evaluates all four-bit
coarse inputs and all free settings for 1,200 specialized
quotients, recovering polynomial supports by subset inversion.
It checks local vectors, including cases with unequal clean
sets and with zeros. Finally it enumerates all 256 functionals
for 7,140 ordered pairs of projective directions against one
fixed nonzero vector in Section 5.1. At least 48 functionals
per pair hit the pair and preserve that vector's visibility.

[Matching checks](parity/matching_lists.py) compare 6,360
evaluations of the decomposition with direct phase computation.
They test the greedy step on all 32,834 graphs on two, four
or six labeled endpoints and 402 additional graphs on eight
or sixteen endpoints. The six-endpoint check tests the
combinatorial step for three cyclic shifts. The address
selector examples use powers of two. Direct elimination
over the field checks the distinct resulting restrictions,
up to matrices of size 256 by 256.

For the underlying projection and restoration see also the
[checks of Note 33](33-four-cells.md#7-reproduction-and-limits).
The finite exercises test individual steps. The asymptotic
bounds here depend on the proof, with no numerical estimate
of the threshold for large enough instances.
