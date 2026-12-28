# How many Boolean gate levels make the refutations short?

Note 27. Base [0b444ec37d5c132da99c17062f684cab3acbd3b3](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/0b444ec37d5c132da99c17062f684cab3acbd3b3).
[Decoder and circuit checks](parity/depth_checks.py) and
[exportable clause proofs](parity/prefix_rup.py) accompany the arguments.

## 1. A depth interval on the same instances

[Note 26](26-switching-local-proofs.md) left a large gap. Its
iteration gave superpolynomial size at about $\log_3\log B$ levels
of Boolean definitions. Computing a sum modulo a small prime by
grouping logarithmically many inputs at a time suggests trying
$\log B/\log\log B$ levels. We get both a lower and an upper
bound at this second scale. The two depth budgets differ by a
factor tending to two.

For context, [Håstad and Risse](https://arxiv.org/abs/2209.05839v3)
prove size and line lower bounds for bounded-depth Frege on grid
Tseitin formulas using switching. Note 26 draws on their approach
to encoding restrictions. The comparison here is within the
notebook's PCR model with local names and Boolean definitions,
on new families. We make no comparison of optimal bounds across
proof systems.

Use the three rows and size scales of Note 26.

| Local encoding | $B$ |
|---|---|
| Width-at-most-three CNF, forbidden tuples | variables plus clauses |
| Alternating weights, either selector and carry tables or guarded tables | $\sqrt N$ for $N$ columns |
| Mixed planar leaf windows, with or without private pivots | $\sqrt f$ for the minimum number of faces covering marked leaves over all embeddings |

The physical row retains the single selector cycle of distinct
strict two-bit weights, alternating target, planar bipartite
subcubic union and matching of common edges of [Note 13](13-guarded-parity.md).
The last row concerns the recovered local tests.

**Theorem 1.** Fix $0\le\alpha<1$. Put $s=\lfloor B^\alpha\rfloor$
and $\Lambda=\log B/\log\log B$. In each row there is an infinite
family of impossible instances with a specified integer $b$ tending
to infinity. For every coefficient field the following hold on
the **same family**.

1. With at most $b$ gate levels, every refutation needs
   $S\ge B^{\Omega_\alpha(\log\log B)}$ distinct formal monomials.
2. With at most $(2+o(1))b$ levels there are refutations of
   polynomial size, even counting all monomial occurrences.
   These use no extra local names.

In the CNF and window rows $b=((1-\alpha)/2+o(1))\Lambda$.
In the physical row

$$
((1-\alpha)/2-o(1))\Lambda\le b\le(1-\alpha+o(1))\Lambda.
$$

This interval allows for variation in the number of crossings in
the physical layout. Both bounds on proof size use the actual $b$,
specified by the construction. In particular every fixed depth
coefficient below $(1-\alpha)/2$ on the $\Lambda$ scale gives the
superpolynomial lower bound in all three rows. We do not locate
an exact critical coefficient.

**Rules.** Use the system of [Note 26, Section 1](26-switching-local-proofs.md#1-result)
and [Section 8](26-switching-local-proofs.md#8-extension-to-boolean-gates-with-unbounded-fan-in).
In polynomial calculus with resolution (PCR), each line is an
explicit polynomial equated to zero. Use ordinary formal variables
and complements, Boolean and complement equations and monomials
forbidding invalid tuples. Infer linear combinations and products
of lines by single formal variables. Derive $1=0$. Count distinct
formal monomials across the proof after collecting coefficients.

Level zero consists of original bits and arbitrary Boolean names,
each with a fixed function on at most $s$ original bits. As extra
initial equations allow all identities on a group of at most $s$
original bits and any number of names supported there, valid
whenever the original tables contained in that group hold and
names have their declared values. Subsequent levels allow AND and
OR gates on arbitrary finite lists of lower-level literals with Boolean and complement
equations. For AND of $\ell_i$ with output $g$ allow

$$
g-\prod_i\ell_i=0,\qquad g\bar\ell_i=0,\qquad
\bar g\prod_i\ell_i=0 .
$$

For OR use the dual with complemented inputs and output. Each gate
has one definition. The group rule uses only level zero. There is
no limit on sharing, fan-in, number of definitions or proof depth.
The depth parameter counts **levels of definitions**.

## 2. A switching bound independent of the ambient graph size

Here is the change to Note 26. On a coarse graph of $M$ vertices
its counting argument paid $\binom Mh$ to locate $h$ erased labels.
At the first of many switches $M$ can be much larger than the
desired tree depth. We will store a full vector of labels in which
the erased entries have been replaced. The decoder learns which
entries to ignore as it goes.

We recall the draw and tree so the change can be checked directly.
Let $G$ be a connected oriented loopless multigraph on $M\ge2$
vertices of maximum degree at most a fixed $\Delta\ge3$.
Take $p=2$ or $3$. Incidence
uses a positive sign at the tail. Make $L$ centers per vertex.
For each base edge $uv$ give every pair of labels $i,j$ a directed
path from $(u,i)$ to $(v,j)$. Use the bounded-degree construction
of [Note 26, Section 2](26-switching-local-proofs.md#2-two-graphs-and-one-random-substitution).
Each center has a separate full binary tree of $L$ leaves for
each incident direction, attached by a single edge. Join the
appropriate pair of leaves for each $i,j$. Each tree edge including
the attachment is owned by its center, each joining edge by the
tail center. The fine graph $F$ has $\Theta_\Delta(ML^2)$ vertices
for $M\ge2$ and degree at most $\Delta$.

Fix fine charges $b_F$ summing to one in $\mathbb F_p$. Choose
one uniform label $a_v$ independently at every vertex, then a
uniform fine flow $x$ satisfying the charge rows except at the
selected centers $(v,a_v)$, where there are no conditions. There
are $p^{|E(F)|-|V(F)|+M}$ such baselines per label vector by
independence of the remaining incidence rows. Write $P_a y$ for
routing $y_e$ along the selected path of each edge $e$. Under
$x+P_a y$ every fine coordinate is fixed or a translate of one
coarse coordinate. Variation requires its owner to be selected.
The remaining equations are precisely the coarse rows with charges
$q_v$ equal to the deficits at selected centers. They still sum to
one.

Write $I(U)$ for all edges incident to a set $U$, including
internal edges. Take a fixed ordered list of patterns, each
prescribing values on at most $t\ge1$ distinct fine coordinates
in a specified order. They are the ways a product can be false.
For input decision trees use all paths to zero of the input
trees. The empty list is allowed.

**Tree.** Initially the exposed set $E$ and answers $\tau$ on
$I(E)$ are empty. For a pattern, let $U$ be all vertices outside
$E$ whose selected centers own a coordinate in it. Include owners
even for coordinates off the active paths. A pattern is eligible
if some $z$ on $I(U)$ agrees with $\tau$ on common edges, balances
the rows at $U$ with charges $q$, and realizes the pattern under
$x+P_a(\tau\cup z)$. Missing entries are zero. No other rows
are tested. Take the first eligible pattern with a deterministic
witness, returning one if none exists. With $U$ empty return zero.
Otherwise expose the closed neighborhood $N[U]$ in addition to
$E$, query all newly incident edges in fixed order, and return
zero if the actual answers realize the pattern. Continue otherwise.

Stop for analysis at the first prefix with $h=\sum_i |U_i|\ge h_0$
for an integer $h_0\ge1$, even if the last stage would return zero.
Then $h<h_0+t$. We count prefixes on all branches without feasibility
pruning. The nonempty $U_i$ are disjoint and nonadjacent across
stages. Each stage adds at most $C|U_i|$ queries where
$C=\Delta(\Delta+1)$.

**Lemma 2.** For $L\ge 4t$ and a constant $K$ depending only on
$\Delta$, the probability of at least one such prefix is at most

$$
\sum_{h=h_0}^{h_0+t-1} (Kt/L)^h .
$$

In particular $L\ge A t$ for a sufficiently large constant
depending only on the degree bound gives failure $\exp(-\Omega(h_0))$,
uniformly in $M$, the charges and the length of the list.
Without failure the tree has depth at most $Ch_0$.

### A label that can be ignored later

Choose one stopped prefix deterministically for each bad draw.
Write $\psi_i,z_i$ for its patterns and witnesses, $\tau_i,E_i$
for the cumulative answers and exposure, and $W=\bigcup_i U_i$.
The $I(U_i)$ are disjoint. As in Note 26, store the baseline

$$
w_1=x+P_a\left(\bigcup_i z_i\right).
$$

All formerly selected centers over $W$ now balance. Any new label
at a vertex of $W$ therefore gives a valid exception there, since
**every** center over it balances.

After each stage, tally, separately at each vertex $v$, all
coordinate occurrences in the chosen patterns so far owned by
any $(v,j)$. Count multiplicities across stages. Announce $v$ once,
immediately **after** the first stage at which its tally reaches
$L/4$. Break ties by vertex order. There are at most
$4ht/L\le h$ announcements, since there are at most $h$ stages.

For each $v\in W$ choose a replacement label avoiding every owner
label seen there through the announcing stage **inclusive**, or
through the end if never announced. This excludes at most
$L/4+t\le L/2$ labels. There are at least $(L/2)^h$ replacement
vectors for this one prefix. Store the resulting full vector
$\tilde a$, leaving all other labels unchanged. A replacement
may coincide with the old label if the vertex was announced
before its recovery stage.

Keep the following tape.

* The composition of $h$ into stage sizes and one position in
  $\psi_i$ per vertex in $U_i$ giving its selected owner, in
  increasing vertex order.
* The values of $z_i$ and the new answers in their edge orders.
* For each announcement, one bit saying whether the vertex is
  in $W$. For each newly queried edge, one bit saying whether
  an endpoint belongs to a **later** $U_j$.

The decoder infers the announcement order from recovered patterns.
In particular the tape contains no vertex indices or pattern indices.
One can pad each bit stream to its maximum length for fixed $h$.

### Reading the tape

Start with $\tilde a,w_1$. Restore labels in place. Before stage
$i$ mask exactly the announced members of $W$ that have not yet
been restored. The baseline invariant is

$$
w_i=x+P_a\left(\tau_{i-1}\cup\bigcup_{j\ge i} z_j\right).
$$

The union agrees on overlaps since later witnesses respect the
earlier answers. Previously exposed vertices have their true labels.

Scan from the beginning for the first pattern agreeing with $w_i$
and having no coordinate owned by a currently displayed, unmasked
label outside $E_{i-1}$.

* The intended $\psi_i$ passes. All its actual selected owners
  are exposed or in $U_i$, so the invariant gives its values.
  Every still unrecovered replacement is either masked or avoids
  the pattern, including when its announcement is due just after
  this scan.
* Any passing pattern was eligible. Every actual selected owner
  outside $E_{i-1}$ in it must be in $\bigcup_{j\ge i}U_j$, because
  every other outside label is real and unmasked. The invariant
  supplies complete balanced stars for those owners, compatible
  with the earlier answers. Their restriction together with those
  answers realizes the pattern.

Thus this is precisely the originally selected pattern. The
positions reveal $U_i$ and its true labels. Restore them, tally
the pattern, process announcements and read the witnesses and new
answers. For a new edge flagged as touching a later $U_j$, leave
the baseline alone. Its later witness already supplies the new
answer and it cannot touch $U_i$. On every other new edge both
endpoint labels are now real. Add the new answer minus the value
of $z_i$ there (zero outside its domain) along their path. No
future witness uses that edge. Previously queried edges need no
change. This proves the invariant for the next stage, including
when a stage has no new queries.

Finally subtract $P_a\tau_{\rm last}$ to recover $x$. We recover
the draw and the replacement choices, as the original stored
vector and the recovered set $W$ give those choices.

### Counting

For fixed $h$ there are at most as many pairs $(\tilde a,w_1)$
as original draws, since $w_1$ is a valid baseline for $\tilde a$.
The tape has at most

$$
2^h t^h p^{(\Delta+C)h}2^{(1+C)h}
$$

possibilities. The injection counts each bad draw with at least
$(L/2)^h$ choices. Divide by the common number of draws and by
this multiplicity, then sum over $h$. This proves Lemma 2.
In particular no assumption about the ratio $M/h_0$ was used.

## 3. Iteration and the lower bound

Let $G_0$ have $n$ vertices, constant maximum degree and edge
expansion at least one, as in [Note 25, Section 4](25-addressed-proofs.md#an-inconsistent-source-shared-by-all-fields).
Fix small constants $\eta,\gamma>0$ with $C\gamma<\eta/2$
and $(3+2\Delta)\eta<1/32$. Set

$$
t=\lfloor\eta n\rfloor,\quad h_0=\lceil\gamma n\rceil,\quad
L=\lceil A t\rceil .
$$

For any integer $b\ge0$, build $G_1,\ldots,G_{b+1}$ by expanding
each preceding graph as in Section 2 with **the same** $L$.
Only the bottom graph $G_0$ needs expansion. For
$m=|V(G_{b+1})|$ we have, uniformly in $b$,

$$
\log m=(2b+3)\log n+O(b+1).
\tag{1}
$$

Indeed every step multiplies the size by a factor between two
fixed positive constants times $n^2$. The new $L$ depends on
the bottom size, where Note 26 used the current graph size.

On the top graph put a unit charge at one vertex and zero elsewhere.
Use [Note 26, Section 5](26-switching-local-proofs.md#5-realizing-the-hypotheses).
Encode two systems of edge indicators and forbidden vertex tuples
for moduli 2 and 3. A switch guards all clauses, including uniqueness,
activating one impossible system for either value. Split to width
three with prefix bits. Use either no additional routing ($R=1$)
or the power-of-two address banks of [Note 25](25-addressed-proofs.md#routing-the-data)
with $R$ lanes. Call the resulting CNF size $P$. The constant
degree, edge banks and routing give

$$
\Omega(mR)\le P\le O(mR(1+\log R)).
\tag{2}
$$

The lower bound counts at least the data cells for the edge
indicators. Use the identity, Note 13 physical compilation or
Note 25 Appendix A window compilation. Thus $B=P$ in the first
row and $B=\Theta(P)$ in the last, since the clause count is
comparable to $P$ (bounded width and all variables used), and the
minimum face count is quadratic in the clause count. In the middle
row $\Omega(\sqrt P)\le B\le O(P)$ by the separate matched pairs
for the cubic core and at most quadratic column overhead.

**Uniform claim.** There are constants $\kappa,c>0$ independent
of $n,b,R$ such that, for large $n$ and $s\le\kappa tR$, every
refutation with at most $b$ levels satisfies $\log S\ge cn$.

Here are the details of how we use Note 26. Assume the contrary.
From the used extra initial equations choose a basis of their span
from among them. This selects at most $S$ equations by the monomial
measure. For a selected level-zero group identity keep the entire
group and interpret its names as declared. Give all local names
not required in these identities Boolean constants, respecting
complements. Mark only gates with selected defining equations or
clauses, at most $S$ gates. Treat all unmarked gates as constants
with complementary values. Boolean and complement equations by
themselves need no marking. Use the complete input list of each
marked gate with these conventions, even for one selected short
clause. The same conventions apply throughout the proof.

Activate a prime $p$ different from the characteristic. By
[Note 26, Sections 5–6](26-switching-local-proofs.md#6-groups-and-parameters)
the target variables have bounded fine support at fixed addresses,
and addresses can be fixed so every retained group sees at most
$t$ top edges. Indeed a group of $s$ bits makes at most $2Ds$
lane tests for a fixed compiler constant $D$. Detecting $3r$
distinct pre-routing variables supplies $r$ tests with disjoint
address inputs, since a clause has at most three variables.
The probability is at most $(2eDs/(rR))^r$. Take
$r=\lfloor t/(3J)\rfloor$ with $J$ bounding the edge support of
one pre-routing variable. A small $\kappa$ makes this exponentially
small in $n$ and a small $c$ permits the union bound. For $R=1$
use the deterministic bound $DJs\le t$. Compiler constants are
independent of the graph sizes and number of expansion steps.
Original table checks use bounded extra support.

Switch down one graph at a time using its current charges, first
the marked gates at successive levels and finally the proof
monomials. Each AND or product uses zero paths of its inputs.
For OR take the AND of complements and flip the result. Earlier
trees survive further substitutions by constants or translates
of single edges, keeping the query traces. At any step the at
most $S$ lists are fixed before its draw, with pattern lengths
at most $t$. Lemma 2 gives a successful choice by a union bound
for small enough $c$, since $h_0=\Omega(n)$ and $Ch_0\le t$.
Proceed conditionally after each success. There is no joint union
bound over $b$ and no requirement of expansion at intermediate
steps.

For clarity, the conclusion uses precisely the correctness argument
of [Note 26, Section 8](26-switching-local-proofs.md#verifying-all-gates-on-the-final-graph).
The underlying tree and eligibility test have not changed. On
at most $H=\lfloor n/16\rfloor$ bottom edges, legal assignments
are projections of flows correcting the unit imbalance in the
giant left by deleting those edges. Such projections extend to
larger scopes up to $H$. A zero of a product fixes a whole false
input path. A one is incompatible with a legally overlaid false
input path, since lifting the two paths and the required stars
would certify eligibility. This uses at most $2t+2\Delta t\le H$
edges. Every intermediate row has become an identity or one
bottom row. Comparing two product trees and a literal uses at
most $3t$ edges. Thus all the same comparisons of gate equations,
group identities and multiplication steps apply.

In particular the common linear map of [Note 26, Section 4](26-switching-local-proofs.md#4-a-common-linear-map-for-all-proof-lines)
sends each monomial to the character image of its tree on $G_0$.
Small gradients are identified with their phases, so vanishing on
each legal overlay suffices. Multiplication by a literal uses the
same translations of characters on every term. The assumptions
are the expanding bottom graph, a characteristic different from
$p$, and the scope inequalities above. All checked axioms map to
zero, hence so do the omitted ones by linearity and all inferred
lines by the comparisons. The constant one has nonzero image.
This proves the uniform claim.

**Fixed depths as a consequence.** For fixed $b\ge1$ one may
replace $k=3^{b+1}$ in Theorem 3 of Note 26 by $k=2b+3$ on these
new families. In detail, for $s=\lfloor B^\alpha\rfloor$,

$$
\log S\ge
\begin{cases}
\Omega_{\alpha,b}(B^{1/k}) & \alpha\le 1/k,\\
\Omega_{\alpha,b}((B^{1-\alpha}/\log B)^{1/(k-1)}) & \alpha>1/k .
\end{cases}
$$

For $\alpha<1/k$ use $R=1$, and at equality take a sufficiently
large constant power of two. Otherwise round a large constant
times $n^{(k\alpha-1)/(1-\alpha)}(\log n)^{\alpha/(1-\alpha)}$
up to a power of two. Equations (1)–(2) give $B^\alpha\le\kappa tR$
and in the last case $B^{1-\alpha}=O_{\alpha,b}(n^{k-1}\log n)$.
Then use $\log S\ge cn$. This improvement concerns $b\ge1$.
For local names alone Note 26 already optimizes a separate small
support regime.

## 4. Choosing a growing depth

Use natural logarithms. For Theorem 1 take

$$
b=\left\lfloor n/(\log n)^2\right\rfloor .
$$

Use $R=1$ for $\alpha=0$. Otherwise round
$m^{\alpha/(1-\alpha)}(\log m)^{1/(1-\alpha)}$ up to a power of
two. Then $B^\alpha/R=O_\alpha(1)$ by (2), so the uniform claim
applies. Moreover

$$
\log P=(1/(1-\alpha)+o(1))\log m,\qquad
\log m=(2+o(1))b\log n .
$$

In all rows $\log B=\Theta_\alpha(n/\log n)$ and
$\log\log B=(1+o(1))\log n$. Consequently
$n=\Theta_\alpha(\log B\log\log B)$. In the CNF and window
rows $\log B=\log P+O(1)$,
and in the physical row it is between $\tfrac12\log P-O(1)$ and
$\log P+O(1)$. These prove all the lower estimates and depth
comparisons of Theorem 1. In particular $m,R,P$ are polynomial
in $B$. The upper bound below needs only these size facts and
the indicated form of the source.

## 5. Recovering the source clauses inside a proof

We construct a polynomial-size resolution derivation with weakening
and the available gate clauses. Every step converts to PCR over
any field with polynomial overhead as in [Note 24, Section 6](24-local-proof-size.md#6-a-uniform-hard-family-and-the-physical-instance).
Represent a clause by its falsifying product. Multiply the two
parent products by missing factors to give a common context with
opposite pivot factors, then use the complement equation. Repeated
literals in gate lists can be avoided. Tautologies follow from
Boolean and complement equations. The short and long gate clauses
are exactly among the permitted axioms. Proofs below may reuse
lines.

We will use two elementary devices. A consequence on $r$ bits
from clauses on those bits can be obtained by branching on all
unset bits after falsifying the consequence, weakening a violated
clause at each leaf and resolving back. This costs $2^{O(r)}$
for $r\ge1$. Also any argument under fixed literals can carry
their negations as context throughout, by weakening and resolution.
Branching on $O(\log B)$ bits is therefore affordable. A long
wire is handled by chaining binary equality clauses, never by
branching on all its bits.

### Undoing the last compilation

For CNF no work is needed. In the two other rows use the known
layout of the constructed instance. We need existence of a short
proof. We need no algorithm for recognizing unknown layouts.

* **Physical.** For the guarded encoding first restore the selector
  and carry bits by constant-size Boolean formulas of at most two
  gate levels. In the [notation of Note 13](13-guarded-parity.md#start-from-the-guarded-equations)
  take $d_i=s_i\oplus h_i$, $d_0=s_0$, the shared selector $x=d_i$
  and the within-pair carry $e=a_i d_{i-1}$, writing the latter
  directly as a function of its original bits. Both bottom selectors
  are $s_0$. The pair rows and the endpoint rules imply the
  restored column equations by bounded truth tables. For the
  carry encoding start directly there.

  Collapse each 16- or 22-column block by bounded consequences.
  Its port flips are literal signs and agree along a wire.
  This gives the old column tables, including the retained end
  columns. Collapse the 18-column disks and the terminal pin
  to equalities on transmitted bits and the pin's zero carry.
  Chain the equalities along each old wire. In the resulting
  bipartite layout the gap pins and cycle swaps likewise give
  zero carries at their ends and equality for the original
  transmitted signals, even where the selector paths reconnect
  differently. These are precisely the port tables in
  [Note 13, transfer](13-guarded-parity.md#transfer-to-all-promises-at-once).
  Undo insertions in reverse order. If a later cut subdivided
  an internal edge of an earlier gadget, first derive the
  equality restoring that edge for the earlier projection.
  Propagating these relations to the matched pairs gives copies
  at every variable and exact one at every clause. This uses
  only constant-size consequences and chains of equalities.

  The two triples sharing $a_p,b_p$ imply equality of successive
  copies except at the special end of the singleton $T$ cycle.
  That name already has a single retained occurrence. Hence all
  retained triples can use one representative per name. The
  triple $E(F,F,T)$ forces $F=0$, so companions are complements.
  Project each constant-size selector and slack gadget to its
  signed clause. We have derived the routed CNF on representative
  literals.
* **Windows.** Use [Note 25, Appendix A](25-addressed-proofs.md#appendix-a-the-window-transfer-and-the-size-of-its-face-parameter).
  Project each constant-size disk to its signed exact-one relation
  and each wire to equality. If private pivots are present, include
  them in the constant-size projection. The three XOR triangles
  and junctions in a swap imply the two transmitted equalities.
  Chain along spokes and rings, keeping one representative per
  name. A single copy of each selector constraint suffices to
  derive the original clause from the four exact-one constraints.
  Discard any added tautologies.

Every individual projection here follows from the indicated
bounded gadget tables. Using a derived equality to replace a
literal in a clause is a resolution step. Consequently the
number of lines and their lengths are polynomial in $B$.

### Undoing the outer addresses

If $R>1$ introduce, for each pre-routing bit $i$, the lookup gate

$$
X_i=\bigvee_{\ell=0}^{R-1} \left([A_i=\ell]\land Y_{i,\ell}\right)
$$

using a single AND of signed address bits and the data bit per
term, then an OR. These two levels are in the proof. For a routed
clause $j$, branch on $B_j$ and the at most three addresses $A_i$
of its variables, at most $4\log_2 R$ bits. In each branch the
gate clauses imply $X_i=Y_{i,A_i}$ by killing the other terms
and reducing the selected one. At each occurrence its XOR controls
are fixed. The conditional-copy clauses equate the active data
cell successively with the lane obtained by replacing low bits
of $A_i$ by those of $B_j$. At the final lane $B_j$ the flag
is true, giving the desired clause after eliminating any local
binary OR and using these equalities. Resolve back on address
bits. There are at most $R^4$ branches per clause. For $R=1$
use the representatives directly.

Eliminate the constant-length splitting chains by bounded
consequences. We now have the guarded indicator clauses for the
two primes. From here on carry the guard literal as context in
each of two derivations, one per active prime. Resolve the two
guard literals at the end. Gate definitions throughout are
unconditional. Only $O(1)$ levels have been used so far.

## 6. A short proof by prefix sums on edges

Fix an active prime $p$. We use only Boolean definitions and the
guarded clauses. Even if the coefficient field has characteristic
$p$, all statements about residues below are Boolean tables.

Order the top graph edges. For each prefix form, at every vertex,
the sum modulo $p$ of the signed incident values included so far.
Use one-hot outputs, meaning one indicator for each possible
residue, exactly one true. At a vertex this needs just a bounded
table on incident edge indicators. Choose arbitrary output residues
on malformed inputs. Implement these tables by two levels of AND
then OR, with the same top type for all outputs. Constants are
allowed by empty lists. Their correct conditional tables and
one-hot clauses follow by bounded consequences.

For each prefix separately, sum the $m$ vertex residues on the
same balanced tree of branching at most $r=\lfloor\log B\rfloor$,
with at most $\lceil\log_r m\rceil$ rounds, grouping consecutive
blocks of at most $r$ nodes each round. There are only polynomially
many prefixes and nodes. All corresponding nodes have the same
vertex sets across prefixes.

### One more gate level per round

A naive implementation pays two levels per round. To pay one,
alternate the top gate type. Treat each output residue separately.

* If the children have AND outputs, use a disjunction over
  accepting tuples of the conjunction of the chosen child
  indicators. Flatten each conjunction into one AND of the lists
  defining those indicators.
* If the children have OR outputs, use a conjunction over
  rejecting tuples. For each such tuple require the disjunction
  of all indicators for **other** residues at each position,
  pooled across positions. Flatten each disjunction into one OR
  of those indicators' defining lists.

Thus the flattened inner gates sit at the **same level** as
the child outputs and the new top gate sits one level higher.
In particular the second construction uses positive child
indicators by the one-hot condition. Flattening a negated child
in the wrong polarity need not work. Each flattened gate reads
the *inputs* of previous top gates, flattening just one boundary.
Each top list has at most $p^r$ terms, up to a
constant for leaf tables. A flattened list uses at most $pr$
such lists. All lengths and gate counts are polynomial in $B$.

Here is why the proof also fits. For each flattened AND $w$,
derive its equivalence to the conjunction of the child indicators
it replaces. For each child, $w$ implies every input by short
clauses, hence the child by its long clause. Conversely all these
children together imply each input of $w$, hence $w$ by its long
clause. These are linear chains of resolutions in the list
lengths, with duplicates removed. Use the dual argument for OR.
Now condition on one input tuple and the child one-hot clauses.
Each inner gate is fixed by the derived equivalences. The output
is fixed by the long and short top clauses. Derive these
conditional output clauses for all $p^r$ or fewer tuples. One-hot
and all required local consequences follow on the $O(pr)$
interface bits by the branching argument of Section 5. No step
branches on the whole collection of inner gates.

### Why consecutive roots agree

The empty prefix has root zero by local propagation. Consider
adding one edge $e=uv$, and condition on its value $a$ in the
active system. For every node with vertex set $D$ derive that
the new output equals the previous output plus

$$
a\left(\mathbf 1_{u\in D}-\mathbf 1_{v\in D}\right)\pmod p .
$$

Use clauses forbidding the incorrect old and new pairs under
the condition. At a leaf this follows from the incident tables
and the active uniqueness clauses. At an internal node the
child shifts add to the claimed shift. Use just the two local
transition tables, one-hot clauses and the child pair relations,
on $O(pr)$ bits. The same branching argument is polynomial. At
the root the shift is zero for every $a$. Discharge the condition
by the active edge clauses. This proves equality of consecutive
roots including for parallel edges.

Propagate zero to the last root. But at the last prefix each
vertex table is forced to its specified charge by the active
vertex clauses. Propagating these values gives root one. This
derives the guard literal, as required. All resolution proofs
have polynomial total symbol count. Translating as in Section 5
gives polynomial total monomial occurrences in PCR.

The number of definition levels is at most

$$
O(1)+\lceil\log_r m\rceil
=(2+o(1))b
$$

by (1) and Section 4. In particular there is no chain of gate
definitions from prefix to prefix. Only proof inferences have
that dependency. This completes Theorem 1.

## 7. Reproduction and limits

Run from the repository root with assertions enabled. Both scripts
use the Python standard library. The first imports the bundle graph
and elementary flow helpers from Note 26 in the same directory.
The runs below used Python 3.12.14.

~~~sh
python3 -B research/parity/depth_checks.py
python3 -B research/parity/prefix_rup.py
~~~

**Packets.** The first script finds the first eligible pattern
by exhaustive star search along specified branches. It runs a
separate decoder given the graph, prime, patterns and packet.
It requires recovery of the original labels, baseline and entire
sequence of selected indices.

* On a four-vertex path, $L=4,t=1$, the first label is fixed to
  zero, the charge is at that center, and the baseline is zero.
  The list tests the outgoing trunks of vertices 0 and 2 at all
  labels for value one. Use answers $(0,1,z)$ for every $z$.
  All $4^3$ remaining label settings and all nine choices of the
  two replacements yield 1,152 distinct packets for $p=2$ and
  1,728 for $p=3$. A separate $L=8,t=2$ test recovers both
  endpoints of one edge at a single stage in all 49 packets
  per prime, including use of a joining coordinate.
* On a path with 20 vertices take $L=8,t=2$ and original label
  seven everywhere. Ten stages recover the even vertices in
  order. The first seven patterns also touch labels zero through
  six at vertex 18, one per stage. The last pattern needs label
  seven there. No replacement at 18 can avoid all ten patterns.
  After two stages vertex 18 is announced. All six available
  replacements there work, including seven. Ignoring the masks
  misses the first eligible pattern at a later stage in all six
  trials per prime.
  Vertex 19 is announced with a negative bit. Nine flagged new
  edges touch future forced stars. These lists are designed to
  exercise the decoder, without sampling a failure probability.

**Sums.** An explicit flattened circuit with binary grouping has
three rounds above buffered inputs on five vertices. It checks
all $2^5$ and $3^5$ leaf tuples and all node shifts in 384 and
4,374 prefix steps respectively, using all flows on six directed
edges including a parallel pair.

**Clause proofs.** The second script is a separate implementation
from the independent review. It builds the guarded indicator
axioms before splitting, the gate clauses and two derivations
of the empty clause, one per example. In each example both
moduli are present. For every inference it verifies that the
cited premises already occur and that unit propagation with the
negated conclusion gives a conflict (reverse unit propagation,
RUP). In particular it checks the clauses justifying flattening
and the transitions between consecutive prefixes.

| Vertices | Edges | Group size | Gate levels | Input clauses including definitions | RUP additions |
|---:|---:|---:|---:|---:|---:|
| 5 | 6 | 2 | 5 | 28,125 | 33,895 |
| 7 | 7 | 3 | 4 | 47,226 | 50,855 |

For a second checker, export to a **new** directory and use
[DRAT-trim at 2e3b2dc](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)
in forward mode with only RUP additions. In the checker source
directory one can build with `gcc -O2 -std=gnu99 drat-trim.c -o drat-trim`.
With the executable on the path, run the following from the
notebook root. Both checks gave `s VERIFIED`.

~~~sh
python3 -B research/parity/prefix_rup.py --export prefix-proofs
for n in 5 7
do
  drat-trim prefix-proofs/prefix$n.cnf prefix-proofs/prefix$n.drat -U -f
done
~~~

These are checks of the gate construction starting at guarded
source clauses. They do not execute the reverse physical or
window compilations, generate the asymptotic instances, check
the PCR translation automatically or certify the lower bound.
The proof of the lower bound uses the earlier compiler and
character arguments. No claim of priority or formal verification
is intended.

**Remaining gap.** The lower construction still spends
$\Theta(t^2)$ vertices per old vertex per switch. The fixed-owner
obstruction of [Note 26, Section 7](26-switching-local-proofs.md#7-why-the-old-obstruction-survives)
applies to this design. Improving the leading factor by cheaper
routing would require a replacement for that ownership condition
or a different analysis. The upper construction uses explicit
Boolean definitions. Neither estimate bounds arbitrary algebraic
extensions, global modular gates or unrestricted decision algorithms.
P versus NP remains open.
