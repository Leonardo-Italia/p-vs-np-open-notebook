# Switching products of local functions on a sparse contradiction

Note 26. Base [8b699291714e2a7f6ac41e7b1bd6b0298ee027da](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/8b699291714e2a7f6ac41e7b1bd6b0298ee027da).
[Finite checks](parity/clone_checks.py) are described in Section 9.

## 1. Result

[Note 25](25-addressed-proofs.md) allows a proof to name any Boolean
function on up to $s$ original bits. Even all identities valid on
one such group of bits may be used as initial equations. With an
unrestricted number of groups the size lower bound there was
$\exp(\Omega((\log M)^{3/2}))$. It was stronger for polynomially many
groups. We obtain a **stretched exponential bound with unrestricted
groups** on new families. The proof uses a second graph between the
address construction and the inconsistent equations. It has a random
projection which simplifies entire products.

[Section 8](#8-extension-to-boolean-gates-with-unbounded-fan-in)
then iterates the construction. With a fixed number of extra layers
of AND and OR gates, even a gate reading **all** original bits is
allowed. A stretched exponential lower bound survives in this
explicit gate model as well. Corollary 4 permits a growing number
of levels while retaining a superpolynomial size bound.

Write $B$ for the scale in this table.

| Encoding | Scale $B$ |
|---|---|
| Width-at-most-three CNF, forbidden tuples | number of variables plus clauses |
| Alternating weights, either local encoding of Note 24 | $\sqrt{N}$ for $N$ columns |
| Mixed planar leaf windows, with or without private pivots | $\sqrt{f}$ for minimum field-face cover $f$ |

**Theorem 1.** Fix $0\le\alpha<1$. In each row there is an infinite
family of impossible instances such that, over **every field**, with
$s=\lfloor B^\alpha\rfloor$ the number $S$ of distinct formal
monomials in any refutation satisfies

$$
\log S=\begin{cases}
\Omega_\alpha(B^{1-2\alpha}) & 0\le\alpha\le 1/3,\\
\Omega_\alpha(B^{(1-\alpha)/2}/\sqrt{\log B}) & 1/3<\alpha<1.
\end{cases}
$$

The same estimates hold for the logarithm of the number of lines
of $\mathrm{Res}(s)$ on the corresponding forbidden-tuple CNFs with
the four syntactic rules in [Note 25, Section 7](25-addressed-proofs.md#7-counting-lines-for-a-particular-resolution-system).

For instance, on the physical row we get $\log S=\Omega(N^{1/6})$
even with $s=\lfloor N^{1/6}\rfloor$. For fixed
$0<\epsilon<1/3$ and $s=\lfloor N^{1/2-\epsilon}\rfloor$ we obtain

$$
S\ge \exp\big(\Omega_\epsilon(N^{\epsilon/2}/\sqrt{\log N})\big).
$$

The instances are fixed before the field and the proof are chosen.
The physical row retains the single cycle of distinct strict two-bit
weights, alternating target, planar bipartite subcubic union and
matching of common edges of [Note 13](13-guarded-parity.md). The
window row concerns local tests on the recovered variables, with
$f$ minimized over embeddings. It uses a different compilation.

**Rules.** Use exactly [Note 25, Section 2](25-addressed-proofs.md#2-the-proof-system-and-the-support-that-matters).
In polynomial calculus with resolution (PCR), each line asserts
$P=0$. Work in the ordinary polynomial ring with Boolean variables
and formal complements, Boolean equations, $x+\bar x-1=0$ and
monomials forbidding false table rows. Inferences are linear
combination and multiplication by one formal variable. End at $1=0$.
Each additional name denotes a fixed Boolean function with a declared
set of at most $s$ original target bits. An added initial equation on
a group of at most $s$ bits may use them and any names supported
there. It must hold on every assignment to that group satisfying
all original tables contained in it, with names evaluated as declared.
This rule applies only to initial equations. Charge distinct monomials
across the whole proof after collecting coefficients. There is no
bound on the number of factors in a monomial or the number of terms
in an initial equation.

## 2. Two graphs and one random substitution

Let $G$ be a connected oriented loopless multigraph with $n$ vertices,
maximum degree $\Delta=O(1)$ and edge expansion at least one, counting
multiplicity. Such graphs exist for every large $n$ by the permutation
argument of [Note 25, Section 4](25-addressed-proofs.md#an-inconsistent-source-shared-by-all-fields).
Fix $p=2$ or $3$. Use incidence with positive sign at the tail and
negative at the head. All flows and charges are in $\mathbb F_p$.
The coefficient field of the proof will have characteristic different
from $p$.

**Fine graph $F$.** Make $L\ge2$ copies called centers of each
vertex of $G$. For each edge $e=uv$ and each pair of labels $i,j$
connect $(u,i)$ to $(v,j)$. To keep degree bounded, use at $(u,i)$
a separate full binary tree for direction $e$ with $L$ leaves indexed
by $j$, reached by one edge from the center. Use the corresponding
tree at $(v,j)$ indexed by $i$. Join the two matching leaves by a
separate edge for this pair. Orient the entire route from tail to
head. No tree is shared by two base edges. The graph is connected,
has maximum degree at most $\max(\Delta,3)$ and size $\Theta(nL^2)$.
A fine edge has a fixed **owner**, its tree's center or, for a joining
edge, the tail center. Each edge belongs to one base direction.

Initially charge one fixed fine center with 1 and all other vertices
with 0. The substitution works unchanged for any prescribed fine
charges summing to 1, as used in Section 8.
Write $b$ for these charges and $D$ for fine incidence. Then $Dx=b$
is impossible. Choose a label $a_v$ independently and uniformly at
each $v$. Call $(v,a_v)$ selected. Uniformly choose a baseline $x$
satisfying $Dx=b$ at every vertex **except** the selected centers,
with no conditions there. For each label vector there are exactly
$p^{m_F-v_F+n}$ such baselines, where $m_F,v_F$ count fine edges and
vertices. Indeed deleting at least one incidence row leaves independent
rows by connectivity.

Write $P_a y$ for routing the coarse value $y_e$ along the path for
$(a_u,a_v)$ in direction $e$, zero elsewhere. The paths are edge
disjoint. Substitute

$$
x^*=x+P_a y,\qquad q_v=b_{(v,a_v)}-(Dx)_{(v,a_v)} .
$$

The only fine equations left are the coarse incidence equations
$D_Gy=q$. Their total charge is 1, for every baseline. **Allowing
these charges to vary is important.** A change at one selected
center can leave an arbitrary imbalance at an unprocessed neighbor.
Also, a fine coordinate can vary only if its owner is selected,
and it then reads at most its single direction.

**Local meaning.** Put $H=\lfloor n/16\rfloor$. On every set of
at most $H$ coarse edges use the legal assignments of
[Note 24, Section 2](24-local-proof-size.md#2-legal-projections-of-an-inconsistent-system):
correct the total charge in the unique giant after deletion, solve,
and project. The giant has more than half the vertices by expansion.
Every fully read star satisfies its own uncorrected row. Nested
sets project onto one another by using the same correction vertex.
These facts apply to all $q$ above. We never draw a global solution
of the inconsistent system.

## 3. A switching lemma with a movable residual charge

Take any finite product of Boolean tests, each on at most $t$ fixed fine
coordinates. The tests may be arbitrary and the list arbitrarily
long, but fixed before $(a,x)$ is drawn. A test's coarse scope
after the draw consists of the directions of its fine inputs on
selected paths. Unused directions may be omitted only if the
corresponding inputs are fixed. A tree is adequate if on every
legal coarse path it has these properties.

* At zero, a whole false test has its coarse scope read.
* At one, each test is true on every legal extension of the path
  to that test's scope, considered separately.

The perspective of encoding a long branch by erasing centers is
inspired by [Håstad and Risse, Sections 5–6](https://arxiv.org/pdf/2209.05839#page=19).
Their switching lemma concerns a grid with a different restriction.
We give the full counting and recovery argument here for both primes.

**Lemma 2.** Constants $\eta,\gamma,c>0$ and $A$ depending only on
the degree bound can be fixed such that for large $n$, $1\le t\le\eta n$ and
$L\ge At$, except with probability at most $\exp(-cn)$, the product
has an adequate tree of depth at most $d$ with $2d+2t\le H$.
The bound is uniform in the number of tests.

### The tree

List, in a fixed order, all the false patterns of all tests.
A pattern prescribes values on the entire input set of one test.
Order the coordinates within each pattern in advance.
Use $\partial W$ below for **all** edges with at least one endpoint
in $W$, including edges internal to $W$. Write $N[W]$ for $W$ and
its neighbors in the coarse graph. At a stage the tree has already
queried exactly $\partial E$ for a set $E$ of exposed vertices.
Write $\tau$ for the answers. Initially $E$ is empty.

For a pattern $\psi$ let $U$ consist of the coarse vertices outside
$E$ whose **selected** center owns at least one coordinate of $\psi$.
Include even owners of edges off the chosen path. Call the pattern
eligible if there are values $z$ on $\partial U$ agreeing with
$\tau$ on the intersection and satisfying

1. the rows $D_G z=q$ at $U$, and
2. the pattern under $x+P_a(\tau\cup z)$.

The second check is defined because every varying coordinate of
the pattern has an owner in $E\cup U$. The rows at other vertices
are deliberately ignored. In particular eligibility may be more
permissive than legal extendibility.

If no pattern is eligible return one. Otherwise take the first
eligible pattern and a fixed choice of its witness $z$. If $U$ is
empty return zero. Otherwise query every still unread edge of
$\partial N[U]$, in a fixed order, and enlarge $E$ by $N[U]$.
Return zero if the chosen pattern now holds, and continue otherwise.
Even stages with no new edge queries expose their vertices. The
nonempty sets $U_i$ at successive stages are disjoint and no two
from different stages are adjacent.

Stop for analysis as soon as the sum $h=\sum_i |U_i|$ reaches
$h_0=\lceil\gamma n\rceil$, including a stage that would finish at
zero. Call any such prefix bad. Then $h_0\le h<h_0+t$.
Each added vertex costs at most $C=\Delta(\Delta+1)$ queries
including its neighborhood. Take for example
$\gamma=\eta=1/(1000(C+1))$ and $d=C(h_0+t)$.
For large $n$ both $2d+2t\le H$ and $d+\Delta t+t\le H$ hold.

In the absence of a bad prefix, zero leaves have a fully read
false test. At a one leaf, a legal extension making a test false
would extend further to $\partial U$ for its false pattern by the
size inequalities and surjectivity of projections. It would satisfy
the rows at $U$ and certify eligibility. This proves adequacy.
We count even bad prefixes that could never be traversed legally.

### Encoding a bad prefix

Choose one bad prefix deterministically whenever it exists. Denote
the chosen patterns by $\psi_i$, their forcing values by $z_i$,
and the actual answers through stage $i$ by $\tau_i$, with
$\tau_0$ empty. Write $E_i$ for the exposed set after stage $i$.
The $z_i$ have disjoint domains, although $z_i$ and $\tau_i$ may
disagree. Each $z_i$ agrees with $\tau_{i-1}$ on their common domain.

Erase the selected labels of $W=\bigcup U_i$ and retain the other
$n-h$ labels. Store the new baseline

$$
w_1=x+P_a\Big(\bigcup_i z_i\Big),
$$

extending partial edge vectors by zero outside their domains.
This baseline satisfies the fine equations everywhere except
possibly at the $n-h$ retained centers. Indeed all stars of erased
centers have been forced to balance. The paths change no other
rows except at their endpoints. Here and below a retained or erased
center means a formerly selected one.

Add only the following information.

* The composition of $h$ into stage sizes $|U_i|$.
* For every $v\in U_i$, one position among the at most $t$ coordinates
  of $\psi_i$ whose owner is $(v,a_v)$. Use increasing order of $v$.
* The values $z_i$ and the new answers of the branch at stage $i$,
  in the induced edge orders. Pad these to $\Delta |U_i|$ and
  $C|U_i|$ field elements respectively if fixed lengths are desired.

No pattern indices are stored. No answers on other paths are stored.
The erased vertex set is paid for separately by a binomial factor.

### Decoding without knowing the future labels

Before recovering stage $i$ the decoder has restored the earlier labels,
knows $E_{i-1},\tau_{i-1}$, and holds

$$
w_i=x+P_a\left(\tau_{i-1}\cup\bigcup_{j\ge i} z_j\right).
$$

This is a compatible union, since later witnesses agree with earlier
answers. The initial data have exactly this form. All selected labels
in $E_{i-1}$ are known since future erased vertices lie outside it.

Scan the same list. Take the first pattern which agrees with $w_i$
and has **no coordinate owned by a currently known selected center
outside $E_{i-1}$**. The rule only uses available data. We claim it
finds precisely $\psi_i$.

* The chosen pattern passes. Each selected owner in the pattern
  belongs to $E_{i-1}$ or $U_i$. On those stars the displayed union
  supplies exactly the previous answers or the forcing values.
* Every passing pattern was eligible in the original stage. Its
  selected owners outside $E_{i-1}$ must belong to $\bigcup_{j\ge i}U_j$.
  The displayed union supplies balanced stars at all these vertices,
  agrees with the previous answers and realizes the pattern. Restrict
  it to the required stars. This is a witness for eligibility, even
  if the combined values have no legal extension elsewhere.

This recovers the first eligible pattern. Read the stored positions to recover
$U_i$ **and the missing labels there**. Now $z_i$, the new queries
and the actual answers can be read. To update the baseline, consider
only the newly queried edges. If both endpoint labels are now known,
add along their known path the actual answer minus the value of
$z_i$ there (zero if outside its domain). There is no future forcing
on such an edge. If an endpoint label is still missing, **do
nothing**. Such an edge belongs to a future forcing star, whose
value already equals the new answer. It cannot be incident to $U_i$
because the stage sets are nonadjacent. Previously queried edges
need no adjustment, and every edge of $\partial U_i$ has now been
queried. This proves the invariant for the next stage.

At the end all labels are known and the baseline is $x+P_a\tau_{\rm last}$.
Subtract the recorded path changes to recover $x$. This gives an
injection. Querying the neighbors, even when the current test does
not need their answers, is what lets us update a path with both
labels available or leave it untouched.

### Count

For fixed $h$ the number of compressed label and baseline pairs is
at most

$$
\binom nh L^{n-h}p^{m_F-v_F+n-h}.
$$

Here $h<n$, so at least one row remains unconstrained. Side information
has at most $2^h t^h p^{(\Delta+C)h}$ possibilities by the stage
bounds. Divide by $L^np^{m_F-v_F+n}$. With a constant $K$ common to
the two primes the failure probability is at most

$$
\sum_{h=h_0}^{h_0+t-1}\binom nh(Kt/L)^h
 \le \sum_{h\ge h_0}(eKt/(\gamma L))^h .
$$

Choose $A$ so that the base is at most $1/4$. This proves Lemma 2.
In particular the bound did not depend on the length of the list.

## 4. A common linear map for all proof lines

Suppose there are fewer than $\exp(cn/2)$ proof monomials. Each
formal variable has been given a Boolean table on at most $t$ fine
edges **before the draw**. Suppose also that each initial equation
to be checked has joint fine support at most $t$, and after every
draw is valid on the legal projection of its coarse support.
It suffices to check a spanning subset of the initial equations.
Choose one draw successful for all monomials by Lemma 2 and a union
bound. Use the empty true tree for 1.

Here are details of the linear argument from
[Note 25, Section 3](25-addressed-proofs.md#why-this-suffices-for-arbitrary-axiom-arity)
with no separate restriction indicator. Extend the coefficient
field by a primitive $p$-th root $\zeta$. Use one vector per class
of characters $\chi_l(y)=\zeta^{l\cdot y}$ of edge support at most
$H$, with phases

$$
[\chi_l]=\zeta^{u\cdot q}[\chi_k]
\quad\text{when}\quad l-k=D_G^\top u,\quad |\mathrm{supp}(u)|<n/2.
$$

Such a small potential is unique. Two candidates vanish at a common
vertex and their difference is constant by connectivity. The support
of a small potential has boundary at most $2H$ and thus size at
most $2H$ by expansion. Hence two such witnesses add to another of size less than $n/2$. This gives
consistent classes and phases. Expand functions on small scopes by
Fourier inversion, valid because the characteristic differs from $p$.

On any common edge set of size at most $H$, zero image is equivalent
to vanishing on its legal projection. Indeed the annihilator of the
projected incidence kernel consists exactly of gradients supported
there. Normalize their potentials to zero on the giant. The witnesses
are small and their phases use the original charge $q$. Distinct
remaining characters on the projected linear space are independent.
For a sum on different scopes, multiplying by a character preserves
a zero image whenever all translated labels fit, since relations
and phases are preserved.

Map each formal monomial to the image of its tree function, the
sum of the indicators of its one paths. Extend linearly. On every
path of an axiom monomial compare its leaf value with the product
on the entire joint axiom scope. The difference times the path
indicator vanishes on legal assignments by adequacy, using at most
$d+t$ edges. Summing proves that every checked axiom maps to zero.

For multiplication by $X$, overlay paths of the trees for $P$ and
$PX$ and include the coarse scope of the table $X^*$. On every
legal joint assignment, a one for $PX$ forces $X^*=1$ and excludes
a fully exposed false factor of $P$. Conversely a one for $P$
and $X^*=1$ excludes a zero for $PX$ by projecting to the first
path and the single alleged false factor. Consequently

$$
[T_{PX}]=[T_P X^*],
$$

using at most $2d+t$ edges per comparison. Formal multiplication
by one variable is injective on monomials. Thus all required pairs
occur in the proof. Expand $X^*$ in characters and apply the shift
property. Multiplication and linear combination both preserve zero
image. But 1 maps to a nonzero vector, a contradiction.

## 5. Realizing the hypotheses

**Fine CNF.** Use two disjoint indicator systems for the same fine
graph, one modulo 2 and one modulo 3. Require a unique residue per
edge and exclude each forbidden incident tuple at each vertex.
Add a common switch literal to all clauses of one system and its
negation to all clauses of the other, including uniqueness clauses.
Split to width at most three with indicators for all-false prefixes
as in [Note 24, Section 6](24-local-proof-size.md#6-a-uniform-hard-family-and-the-physical-instance).
Call the formula $\Psi$. Both alternatives are impossible. The
bounded degree gives $O(nL^2)$ variables and clauses.

Choose a prime different from the proof characteristic and activate
that system. Set the unused indicator bits to constants. Evaluate
the links by their prefixes, including inactive ones. Every variable
of $\Psi$ is a table on at most $J$ fine edges for an absolute $J$.
After the draw in Section 2 all clauses hold locally. At a selected
center extend to the whole coarse star to check its row and project
back. At every other vertex the fine equation holds identically.

**Optional outer addresses.** Let $R=1$ mean no further operation.
For a power of two $R>1$ apply
[Note 25, Section 4](25-addressed-proofs.md#routing-the-data) to
$\Psi$ with $R$ lanes. Each variable and clause has its own address.
The active lane of an occurrence takes its bits successively from
the clause address in place of variable address bits. No lookup
output bit is introduced. Set inactive input cells to zero. For
fixed addresses every wire then reads at most two original $\Psi$
variables. All clauses hold locally by the gate identities or the
original clause on the active lane. This operation preserves
unsatisfiability, and costs $O(nL^2 R(1+\log R))$ in CNF size.

**Target encodings.** Use the identity, the direct physical compiler
or the window construction as in
[Note 25, Section 5](25-addressed-proofs.md#5-what-can-one-group-see)
and [Appendix A](25-addressed-proofs.md#appendix-a-the-window-transfer-and-the-size-of-its-face-parameter).
Thus

$$
B\le C_0 nL^2R(1+\log R).
$$

All scales tend to infinity. The CNF grows, the physical compiler
retains separate clause gadgets, and the strip construction has
$f$ quadratic in its clause count. Every target bit has a fixed
list of at most $D$ addressed CNF inputs independent of all draws.
In the physical case, first-true selectors and slacks read one
clause. Copies, swaps and crossings transmit the original signals.
Tiles use four old ports and fixed flips, and guard discrepancies
are Boolean XORs. In the window case the junctions copy their
signals, the swap reads two signals, and disks and private pivots
use bounded tables of their ports. All tables are completed
arbitrarily outside valid rows. These transfers carry validity on
legal projections by adding the bounded number of supports needed
for each local check and projecting back. Direct wire assignments
avoid growth with routing length. All such individual checks have
bounded scope, independently of $L,R$. For $R=1$ each target bit
therefore reads at most $DJ$ fine edges. With addresses the bound
is $2DJ$.

## 6. Groups and parameters

Fix $t$ between a sufficiently large absolute constant $t_0$ and
$\eta n$, and take $L=\lceil At\rceil$. Use either

1. $R=1$ with any such $t$, or
2. $R>1$ a power of two and $t=\lfloor\eta n\rfloor$.

There are constants $\kappa,c'>0$ independent of these parameters
such that for $s\le\kappa tR$ we have $\log S\ge c'n$.
Take $t_0$ large enough to cover every original local axiom.

In fact assume $S<\exp(c'n)$. The used added axioms span a space
of dimension at most $S$ in the monomial coordinates of the entire
proof. Choose a basis **from** these axioms. Keep their groups,
at most $S$ of them. For $R=1$ each group uses at most $DJs\le t$
fine edges for small enough $\kappa$.

For $R>1$ choose the outer addresses independently and uniformly
before drawing any centers. For a fixed group at most $2Ds$ tests
can detect a $\Psi$ variable. A test asks whether the variable's
lane or its intermediate lane in a particular clause equals a
specified index. It succeeds with probability $1/R$. A binary OR
can contribute two tests. If $Z$ distinct $\Psi$ variables are
detected, choose one successful test per detected variable. At most
three chosen tests use the same clause address, so $Z\ge3r$ gives
$r$ tests using disjoint address inputs. This includes occurrences
with repeated literals. As in Note 25,

$$
\Pr[Z\ge3r]\le \binom{2Ds}{r}R^{-r}
             \le (2eDs/(rR))^r .
$$

Take $r=\lfloor t/(3J)\rfloor\ge t/(6J)$. Choose $\kappa$ so small
that the base is at most $1/4$. Here $r=\Omega(n)$, so for small
enough $c'$ we can fix addresses with $Z<3r$ for every retained
group. The entire group then reads at most $t$ fine edges.

Assign each name used in the basis its declared function of the
target bits, with a consistent complement. Assign constants to all
other added names, respecting complements. This is a fixed list
of tables on the fine graph **independent of the upcoming draw**.
Even if the proof contains arbitrarily many names in one product,
its factors now obey the hypothesis of Lemma 2. On the joint coarse
scope of any retained group, all contained original tables hold
simultaneously by projection. Therefore each selected identity
holds there. If its own scope is smaller, extend to the group first.
The same reasoning applies to individual original axioms. Section 4
with $c'<c/2$ gives the contradiction. The other added axioms map
to zero by linearity, with no validity demand on the arbitrary
constants outside the basis.

### Expressing the answer in the final scale

For $0\le\alpha<1/3$ take $R=1$ and
$t=\lceil D_1 n^{\alpha/(1-2\alpha)}\rceil$. With $D_1$ a sufficiently
large constant, $B^\alpha\le\kappa t$ since $B\le O(nt^2)$, and
$t\le\eta n$ eventually. Thus $n=\Omega_\alpha(B^{1-2\alpha})$.

For $\alpha=1/3$ use $t=\lfloor\eta n\rfloor$ and a sufficiently
large **constant** power of two $R$. Indeed
$B^{1/3}/(tR)=O(((1+\log R)/R^2)^{1/3})$.
This gives $n=\Omega(B^{1/3})$.

For $1/3<\alpha<1$ take $t=\lfloor\eta n\rfloor$ and round

$$
D_2 n^{(3\alpha-1)/(1-\alpha)}(\log n)^{\alpha/(1-\alpha)}
$$

up to a power of two $R$. The ratio
$B^\alpha/(tR)$ is at most
$O_\alpha(n^{3\alpha-1}(1+\log R)^\alpha/R^{1-\alpha})$,
which is at most $\kappa$ for large fixed $D_2$ and then large $n$.
This yields $B^{1-\alpha}\le O_\alpha(n^2\log n)$, hence
$n=\Omega_\alpha(B^{(1-\alpha)/2}/\sqrt{\log B})$
(trivial if $n>B$). This completes the monomial estimates.

For the line corollary use the simulation in Note 25, Section 7.
In $Q$ lines only conjunction introduction can create a nonsingleton
term, one per use. Give each such term its conjunction name with
the local defining clauses. All are allowed here. The four rules
simulate by resolution and then by PCR with
$(B+Q)^{O(1)}$ monomials, since the original variable count is
polynomial in $B$ on these families. Each displayed logarithmic
lower bound dominates $\log B$, so it also holds up to constants
for $\log Q$. This says nothing similar about the line count of PCR.

## 7. Why the old obstruction survives

In [Note 25, Proposition 4](25-addressed-proofs.md#8-where-simultaneous-support-reduction-runs-out),
the conjunction selecting the actual addressed cells on many
untouched parallel pairs needs a large single table. Our proof
does not try to give every name a table on $O(\sqrt{\log n})$
edges. It permits linear fine support and separately simplifies
products using random centers. No result here strengthens the bound
on the **unchanged** addressed graphs of Note 25. The fine graph
costs a factor $\Theta(L^2)$ before the outer address routing.
This is the principal loss in the displayed exponents.

There is a concrete obstruction to making this stage linear in
$L$ by simply sharing more paths. Suppose every label pair has a
nonempty path between its two centers for a single base direction.
Suppose each edge has a fixed owner among those centers, and every
path using the edge has its owner as an endpoint. Assume maximum
degree $d_0$. Prepend and append virtual stubs owned by the two
endpoints. Every path has a vertex at which consecutive edges
change owner. The two owners identify the pair. At any vertex
there are at most $(d_0+1)^2$ possible ordered incidences, including
a private stub if it is itself a center. Thus at least
$L^2/(d_0+1)^2$ vertices are needed even for this one direction.
Choosing a matching of $\Omega(n)$ directions in a bounded-degree
base graph gives $\Omega(nL^2)$ vertices overall under the same
fixed ownership assumption. Indeed an ordered incidence still
identifies at most one pair across the matching. This is a limit
of that architecture only. A route with no such owner on some
segments would need a different way to recover labels in Section 3.

These bounds concern explicit proofs with the stated rules. They
are unconditional and do not give a lower bound for arbitrary
decision algorithms or settle P versus NP. No priority claim or
formal verification is intended.

## 8. Extension to Boolean gates with unbounded fan-in

The preceding construction can be iterated. The point of this
extension is that a **single new name can depend on all original
bits**. A depth bound controls the new gate definitions. The proof
itself may have arbitrary depth.

**Rules for this section.** Keep all original bits, local names and
initial equations of Section 1. Call these bits and names level zero.
Here $b$ denotes a level count, independent of the charge vector
in Section 2. Allow $b\ge1$ levels of Boolean AND and OR gates on arbitrary
finite lists of lower-level literals, with negation by complements.
Use the same explicit PCR rules, also for the new gates. For an AND
gate $g$ with inputs $\ell_i$ allow the initial equations

$$
g-\prod_i\ell_i=0,\qquad
g\bar\ell_i=0,\qquad \bar g\prod_i\ell_i=0 .
$$

For OR use the dual with complemented output and complemented inputs.
Boolean and complement axioms are allowed at every level. The local
group rule of Section 1 uses only level zero. Empty lists use the
empty product. Each gate has a single declared definition.

**Theorem 3.** For each fixed $b\ge1$ and $0\le\alpha<1$ there are
new families in all three rows of Theorem 1 with
$s=\lfloor B^\alpha\rfloor$ at level zero. Put $k=3^{b+1}$. Every refutation
with these extra rules, over every field, satisfies

$$
\log S=\begin{cases}
\Omega_{\alpha,b}(B^{1/k}) & 0\le\alpha\le 1/k,\\
\Omega_{\alpha,b}((B^{1-\alpha}/\log B)^{1/(k-1)})
 & 1/k<\alpha<1.
\end{cases}
$$

There is no separate restriction on the number of gates, their
sharing or the length of the input lists.

The Boolean gate rule is essential here. For comparison,
[Gali, Definitions 11–12](https://escholarship.org/content/qt04x5z68t/qt04x5z68t.pdf)
allows algebraic definitions, including arbitrary affine forms.
Our theorem does not cover such definitions with unbounded support,
global modular gates, or unrestricted extension.

### The graphs and the order of choices

Start with $G_0=G$ on $n$ vertices and form $G_1,\ldots,G_{b+1}$.
With $n_i=|V(G_i)|$, use $\lceil A' n_i\rceil$ labels to expand
$G_i$ into $G_{i+1}$ by Section 2. Use a sufficiently large
constant $A'$. All degrees are bounded by the same $\Delta\ge3$.
Thus $n_{b+1}=O_b(n^k)$. Put the unit charge on the last graph and
build the two-prime CNF there, with optional outer addresses and
the same final compilations. They give

$$
B\le O_b(n^k R(1+\log R)).
$$

The intermediate graphs need only be connected and of bounded
degree. Only $G_0$ needs edge expansion.

Suppose $S<\exp(c'n)$ for a sufficiently small constant $c'$.
From the used additional initial equations, including the gate
axioms, select a basis of their span as in Section 6. This gives
at most $S$ equations. Distinguish two kinds of definitions.

* Apply the address argument of Section 6 only to the groups of
  selected **level-zero local identities**. Keep the declared
  meaning of a local name if it or its complement occurs in one
  of these identities. Give every other local name a constant
  Boolean value, even if it is an input to a selected gate
  definition. Always use complementary values for opposite literals.
  Original target bits retain their transfer tables.
* Mark a gate if it is the output of a selected defining equation
  or defining clause. This marks at most $S$ gates. Build each
  marked gate from its entire declared input list, using the
  assigned values or trees of those inputs. Give all unmarked
  gates constant Boolean values, with matching complements. This
  also handles gates used only through Boolean and complement axioms.

With $t=\lfloor\eta n\rfloor$ and $s\le\kappa tR$, each level-zero
variable and the joint scope of each selected local identity read
at most $t$ edges of $G_{b+1}$. These tables are fixed before the
graph draws. There is no joint scope bound for a gate definition.
In particular one selected gate may mention far more than $S$
local names. Only the selected equations must be checked directly.
Linearity of the final common map will handle all omitted equations,
including omitted definitions of names assigned constants.

Now move down one graph at a time. At each step the current charge
is already known. Draw labels and a baseline exactly as in Section 2,
and pass its residual charge to the next graph. The total stays 1.
For the first $b$ steps build trees successively for the marked
gates of levels $1,\ldots,b$. Use the last step for all proof
monomials. Lower-level trees survive to later steps by substituting
a constant or a translated single edge at every query. Prune
branches incompatible with constants or with earlier answers to
the same edge. Retain all other queries, even if the
subtree has become constant, so each surviving path specifies its
earlier trace. This never increases depth.

### Switching without intermediate expansion

An input to an AND is now represented by a decision tree of depth at most
$t$. Complementing a tree flips its leaves. Use as the list of
false patterns **all zero paths of all inputs**, each a prescription
on at most $t$ fine edges. For an OR switch the AND of negated
inputs and complement the result. Original tables at level zero
can be read by trees querying their entire scope. At the final
step use the same construction for products in the proof.

Use the tree algorithm of Section 3 on the current two graphs,
but with the threshold $h_0=\lceil\gamma' n\rceil$ measured in
the **bottom** size $n$, at every step. Choose
$\gamma'=\eta/(4C)$ with $C$ from Section 3. The bound for a bad
prefix before substituting the number of vertices is

$$
\sum_{h=h_0}^{h_0+t-1}\binom{n_i}{h}
       (Kt/\lceil A'n_i\rceil)^h
 \le \sum_{h\ge h_0}(eKt/(A'h_0))^h.
$$

This is $\exp(-\Omega(n))$ for large $A'$. The encoding and decoder
used only the local eligibility check, connectivity and the degree
bound. They counted all branches. No legal projection was needed for
that count. With no bad prefix the resulting depth is at most
$Ch_0\le t$ for large $n$, since the last overshooting stage is
absent. At each step a union bound over at most $S$ trees gives
a successful choice conditional on any fixed sequence of earlier
successful draws. Deeper trees need only be fixed before their
own step. This is the reason for using the same depth budget
throughout.

### Verifying all gates on the final graph

Here is the consistency argument needed to justify iteration. For
each AND tree and each monomial tree, after **all** substitutions,

* a zero path fixes a whole zero path of one input tree,
* a one path has no jointly legal continuation to a zero path of
  any one input tree.

In the second condition the union of the two path prescriptions
is required to be legal on the bottom graph. These conditions apply
also to the complemented presentation of an OR. For the first
condition, the original zero verdict read every varying coordinate
of a particular false path. Further substitutions preserve these
fixed values on every surviving branch.

For the second, suppose two conflicting verdicts were compatible
on a legal union of bottom paths. Return to the stage that built
the parent. Its original one path ended with no eligible false
pattern. Take the original input zero path giving the conflict.
Both paths lift back with the assigned values under the subsequent
substitutions. In the coarse graph of that stage, the input
pattern's unexposed selected owners form a set $U$ of size at most
$t$. To check eligibility we need its incident edges and the rows
at $U$. Each such edge at this stage is now constant or a translate
of one bottom edge. Each such row is now an identity or exactly
one bottom row, by the incidence identity in Section 2 applied
successively. Extend the legal bottom assignment by the varying
coordinates of these stars and the full bottom stars of any
surviving rows. This costs at most $2t+2\Delta t\le H$ including
the two paths. Projection gives an extension. Evaluating back on
$\partial U$ witnesses eligibility, a contradiction. This argument
does not extend the whole monomial, nor require any giant on an
intermediate graph.

Use the common map of Section 4 on the bottom graph. For a single
literal take its own final tree, and for 1 the constant one tree.
A singleton has the two displayed properties for itself. For all
other monomials use the final product trees. The selected original
and local equations vanish as before by adjoining their joint
bottom support, of size at most $t$. Fine vertex equations are
identities or surviving bottom rows, so local correctness also
composes.

Two trees with the displayed properties for the **same** input
list agree on every legal overlay of their paths. A zero supplies
a false input path that the other tree's one forbids. This handles
the AND defining product equation and, by duality, the OR equation.
For $g\bar\ell_i$ a one verdict would preclude both $g=0$ and
$\ell_i=1$. Extend its path to a path of $g$ and of $\ell_i$ to
contradict the gate property. For $\bar g\prod_i\ell_i$ a one
verdict excludes $g=1$. Extend to a path of $g$, whose zero then
supplies a forbidden false input. Extending to one or two trees
is legitimate by successive projection onto one more edge at
each query, with at most $3t$ edges in total. For Booleanity compare
the tree for $g^2$ with the literal tree of $g$ viewed as a product
of two identical factors. The two complement trees sum to 1. In
these comparisons multiply each difference by the joint path
indicator and sum as in Section 4. Every legal comparison therefore
gives equality of images even when the functions differ on the
full cube.

For multiplication by $X$, overlay the trees of $P,PX,X$. A one
for $PX$ forces ones for both other trees on every legal overlay.
Conversely a false factor path fixed by a zero of $PX$ contradicts
ones for $P$ and $X$. This uses at most $3t$ edges. Thus
$[T_{PX}]=[T_P T_X]$. Expand $T_X$ path by path into characters
of supports at most $t$ and use the shift argument of Section 4.
The resulting contradiction proves $\log S=\Omega(n)$.

For $\alpha<1/k$ take $R=1$, and at equality take a large constant
power of two. For $\alpha>1/k$ take the next power of two above
a large constant times
$n^{(k\alpha-1)/(1-\alpha)}(\log n)^{\alpha/(1-\alpha)}$.
As in Section 6 these choices ensure $B^\alpha\le\kappa tR$
eventually, and give the claimed estimates.

### Allowing the number of levels to grow

**Corollary 4.** Fix $0\le\alpha<1$ and any $a>1$. On suitable
families in all three rows, with $s=\lfloor B^\alpha\rfloor$,
one may allow

$$
\left\lfloor \log_3\left(\frac{\log B}{\log\log B}\right)
                 -C_{\alpha,a}\right\rfloor
$$

levels of unbounded fan-in Boolean definitions as above and still
require

$$
\log S=\Omega_{\alpha,a}
   \left(\left(\frac{\log B}{\log\log B}\right)^a\right).
$$

In particular $S$ exceeds every fixed polynomial in $B$ for large
enough instances.

We must check uniformity because the constants in the statement
of Theorem 3 can depend on $b$. Take
$b=\lfloor\log_3(n^{1/a})\rfloor$, so $k=3^{b+1}=\Theta(n^{1/a})$.
The degree bound is unchanged. The depth budget, the constant in
the exponential failure estimate and the group bound
$s\le\kappa tR$ are independent of $b$. At each step we can choose
a draw conditional on all prior successes. The local row transfer
is exact and checks only final projected stars. Thus we still
obtain $\log S\ge c'n$ with the same $c'$.

A fixed constant $D_0$ bounds $n_{i+1}/n_i^3$ from above, so
$n_{b+1}\le (D_3 n)^k$ for a fixed $D_3$ by the geometric sum in
the exponent. The last CNF and final compilation have constants
depending only on the fixed degree and fixed compilers. Take $R$
to be $n^{D_4 k}$ rounded up to a power of two, where
$D_4>\alpha/(1-\alpha)$. Then

$$
B\le O((D_3 n)^k R(1+\log R)),\qquad B^\alpha\le\kappa tR
$$

for large $n$. Indeed the exponent of $n$ in $B^\alpha/R$ is at
most $(\alpha-D_4(1-\alpha)+o(1))k$. Therefore
$\log B=O_{\alpha,a}(n^{1/a}\log n)$. By monotonicity of
$z/\log z$ for $z>e$,
$\log B/\log\log B=O_{\alpha,a}(n^{1/a})$.
This gives both the stated depth and the size bound. The additive
constant in the depth can depend on $a$. The families can change
with both parameters.

## 9. Reproduction

Run from the repository root with this note and its companion script
in place. The checks used Python 3.12.14 with assertions enabled and
only the standard library.

~~~sh
python3 research/parity/clone_checks.py
~~~

**Decoding.** The checker builds the trees and joining edges
explicitly with two labels. On the directed three-vertex path it
enumerates every choice of labels and admissible baseline, generating
the baselines by a rooted forest and checking them independently
by enumerating joining-edge matrices. Three fixed lists exercise
off-path coordinates and simultaneous owners. On the four-vertex
path it adds 192 reproducibly sampled draws per prime. At each
nonempty stage on every branch it encodes the prefix, checks the
remaining row equations and asks a separate decoder for the original
labels, baseline and complete sequence of pattern indices. It also
checks verdicts by direct arithmetic on all coarse vectors, including
ones that violate rows.

| Prime | Exhaustive draws | Coarse checks including samples | Encoded prefixes | Multiple stages | Multiple owners in last stage |
|---|---:|---:|---:|---:|---:|
| 2 | 256 | 7,680 | 4,672 | 172 | 392 |
| 3 | 1,944 | 68,040 | 43,122 | 1,290 | 1,890 |

These are small controls of the injection. The finite checker decodes
even prefixes below the asymptotic threshold. The two paths are
too small to test the expansion margins in the proof. A separate
seeded test uses three labels, asymmetric binary trees and a
six-cycle with one parallel edge. It decodes another 800 and 15,390
prefixes, respectively, including 640 and 14,580 with multiple
stages. Its lists deliberately use selected paths.

**A failed shortcut.** Take two arcs $0\to1$, one $1\to2$ and a
directed five-cycle on $2,\ldots,6$. Select label zero everywhere,
use zero baseline and put unit charge at the selected center of 3.
Use two successive patterns requiring zero on the outgoing trunk
of the first arc and on the outgoing trunk at vertex 1, respectively.
If only the star of 0 is queried, the first forcing can be $(0,0)$
and the actual answers $(1,-1)$. The second forcing can then be
$(1,-1,0)$ on the first three arcs. These answers extend legally
by correcting at 3 in the giant, yet the two forcing assignments
clash. Including vertex 1 in the first exposure avoids the conflict.
This refutes that shortcut for this encoding, without excluding
other ways of recording adjacent stars.

**Two successive substitutions.** On this seven-vertex graph the
two expansions have 110 and 1,756 vertices. Four seeded draws per
prime exercise two gates followed by six products, including short
and long defining clauses. Tests here are deliberately chosen after
the draws to exercise live paths. For each correction on the five-cycle
the checker enumerates all corrected coarse solutions and evaluates
the fine inputs and the switched trees independently. It obtains
80 checks for $p=2$ and 180 for $p=3$, with respectively 40 and
120 true outputs of the first gate. The projected three-edge sets
agree for every choice of correction vertex. In each draw a point
violating the first row makes an input predicate disagree with its
constant tree. This illustrates why the proof uses legal overlays.

The tests do not generate final weights of these new asymptotic
families or exhaust all proofs. The physical and window transfers
use the earlier mathematical compiler arguments. No conclusion
about arbitrary algebraic extension gates, unrestricted proof
systems, or P versus NP follows from these estimates.
