# How often must a short proof switch between addresses and data?

Note 29. Base [509adf7dca4671b806df6c20c3e0d5459c9466b8](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/509adf7dca4671b806df6c20c3e0d5459c9466b8).
[Rank and pebbling checks](parity/turn_checks.py) and
[explicit proofs with replay](parity/turn_proofs.py).

## 1. A size trade-off for proofs with sharing

[Note 28](28-affine-phases.md) gave polynomial-size refutations using
products of shifts $x+\omega$ over $\mathbb F_4$. How much work can go
into the **order** of the multiplications, even when every individual
product commutes? On a new family, polynomial-size refutations require
linearly many switches in the height of a pyramid. We give matching
upper and lower bounds on log size throughout the range. There is also
a version that charges the ranks of the coefficients between successive
lists of intermediate results, regardless of how the proof is written.

Use explicit polynomial calculus with resolution (PCR) over **any
field** $K$. Write each equation as its left hand side with right
hand side zero. Start with Boolean and formal complement equations
and the products of literals forbidding false rows. Take linear
combinations and multiply by individual variables in the ordinary
polynomial ring. Derive 1. Allow sharing. Let $S$ count distinct
formal monomials across all lines after collecting coefficients,
$L$ count lines, and $d$ be the dimension of their linear span.
Thus $d\le\min(S,L)$.

The CNF bits are partitioned into address bits (A) and data bits (B),
including local auxiliary bits on their own sides. Read only the
multiplications on a path from an axiom to the last line. Record A or B
for the variable, with complements on the same side. A **switch** is
a change of letter. Let $a$ be the maximum number of switches on
any such path. Addition and the length of a string of identical
letters are free in this parameter.

For the lower bound even permit names for arbitrary field-valued
functions of *all* the bits on one side at a time. Include any
identities valid on the full cube with the names evaluated, for
example definitions, or Boolean axioms for Boolean-valued names.
Products may mix the two sides. In particular every single-bit shift
from Note 28 is available. The upper bounds need no names.

**Theorem 1.** There are explicit unsatisfiable width-at-most-three
CNFs of size $M=\Theta(h^8)$ for which, for large integer heights $h$,

* no refutation has $a=0$,
* every refutation satisfies $a\log(2d)=\Omega(h\log h)$,
* for each integer $1\le t\le h$ there are refutations with $a\le t$
  and total monomial occurrences and line count at most $h^{O(h/t)}$.

Thus for a budget $1\le t\le h$ the optimal log size is
$\Theta((h/t)\log h)$ for either $S$ or $L$. Polynomial size first
becomes possible at order $h=\Theta(M^{1/8})$ switches. These are
bounds for the **same formulas** at every budget, simultaneously
over all fields. A path with a single multiplication has no switch.

[Section 6](#6-planar-weights-and-mixed-multipliers) gives the
analogue for the planar alternating weights, in both local encodings.
It allows mixed multipliers of bounded matrix rank, charging each as
a separate block. This includes all affine functions of the physical
bits with a rank bound depending on their support, and all shifts of
individual physical bits at constant rank. We specify the projection
for measuring this parameter. [Section 7](#7-what-the-parameter-misses)
explains a limitation of drawing conclusions from large switch counts.

**Scope and prior work.** The ingredients are the reversible pebbling
description of Nullstellensatz degree by
[de Rezende, Meir, Nordström and Robere](https://arxiv.org/abs/2001.02481)
and lifting to algebraic tilings by
[Pitassi and Robere](https://www.cs.toronto.edu/~toni/Papers/pr-stoc18.pdf).
We give the particular dual and rank calculation in full. We use
these static methods to bound the dimension available **between
changes of side in a proof DAG**, then match the bound by ordering
the products inside short pieces of the pyramid. The examples have
easy unrestricted refutations. This does not lower-bound arbitrary
algorithms or resolve P versus NP.

## 2. A rank calculation for a proof DAG

Evaluate every line on a rectangular array of Boolean assignments.
These need not satisfy the axioms. On the array each A variable is
a row function and each B variable a column function. Fix any weight
matrix $W$ over $K$ on the same array. For the matrix of values $P$
of a line write

$$
r(P)=\operatorname{rank}_K(W\circ P)
$$

with entrywise multiplication. A row multiplier acts by left
diagonal multiplication, a column multiplier by right diagonal
multiplication. More generally a multiplier of ordinary matrix
rank at most $u$ increases $r$ by a factor at most $u$, by expanding
it into outer products. Write $T$ for the sum of $r$ over the
distinct starting axioms with nonzero evaluations.

**Lemma 2.** With only A and B multiplications,

$$
\operatorname{rank} W\le 2T(2d)^a .
$$

Indeed, let $V_i$ be the span of evaluations of lines reached by at
most $i$ runs on every incoming path. A run is a nonempty maximal
string of one letter. Prune unused nodes first. Each $V_i$ has
dimension at most $d$. For $i=0$ take the axiom span, including any
linear combinations made without multiplication.

For $i\ge1$ every member of $V_i$ is a sum of row multiples and
column multiples of elements of $V_{i-1}$. To see this, pass through
additions backwards. At a last A multiplication keep tracing through
A multiplications and additions, stopping at axioms or B
multiplications. At a stopped B **line**, every path ends with B
and acquires another run on the traced suffix. So this entire
line belongs to $V_{i-1}$. Products and sums of the suffix row
functions are row functions. The B case is symmetric. This argument
does not require synchronizing paths at addition nodes.

At $i=1$ collect these coefficients directly on the original axioms.
The rank of any member is at most $2T$. At each subsequent step
collect separately on a basis of $V_{i-1}$. If the maximum rank
there is $r_{i-1}$, the new maximum is at most
$2\dim(V_{i-1})r_{i-1}$. The final line evaluates to the all-ones
matrix. There are at most $a+1$ runs, proving the lemma, also when
there are no multiplications.

**More general cuts.** Suppose lists of evaluated intermediate
results connect the axioms to the all-ones matrix. The initial list
contains each used axiom only once. If it occurs several times,
aggregate its coefficients before measuring the first step.
In step $j$ each output is a sum of entrywise multiples of the
preceding list, one coefficient matrix per input and output, of
ordinary rank at most
$\rho_j\ge1$. Write $w_j$ for the length of intermediate list $j$.
With $b$ steps,

$$
\operatorname{rank}W\le T\prod_{j=1}^b\rho_j
                         \prod_{j=1}^{b-1}w_j. \tag{1}
$$

This follows by the same rank inequality, first summing the actual
axiom ranks. Zero-evaluation axioms can always be dropped. One may
supply any such factorizations, even if they incorporate cancellations
over many paths. In particular a single static identity expressing 1
by axiom multiples needs a coefficient of rank at least
$\operatorname{rank}W/T$ among the nonvanishing axioms. This rank
concerns an **aggregate coefficient**, not the rank of an individual
line in the dynamic proof.

## 3. The lifted pyramid

Take $h\ge2$ and $R=h^2$. The pyramid has $n=(h+1)(h+2)/2$
vertices $(i,j)$, $0\le i\le h$, $0\le j\le h-i$. Row zero
consists of sources. The parents of $(i,j)$ are $(i-1,j)$ and
$(i-1,j+1)$. Write $z$ for the top. On abstract bits $y_v$ forbid
the patterns given by these indicator polynomials

$$
1-y_s\quad(s\text{ a source}),\qquad
y_l y_r(1-y_v)\quad(l,r\text{ parents of }v),\qquad y_z .
$$

Induction forces all bits to 1, contradicting the last requirement.
The $y$'s will **not** be input variables or proof names.

For each vertex introduce A bits $a_{vi}$ selecting exactly one
$i\in[R]$, using A prefix bits with $p_{v0}=0$, $p_{vR}=1$ and
allowed rows $000,011,101$ on $(p_{v,i-1},a_{vi},p_{vi})$.
Introduce independent B bits $b_{vi}$. Logically $y_v$ reads
$b_{vi}$ at the selected $i$.

For each forbidden pattern on $k\le3$ vertices and every tuple of
$k$ indices, forbid the conjunction of all indicated address bits
and the $k$ corresponding data literals expressing that pattern.
To stay at width three compute the two conjunctions separately by
private binary ANDs within each side, then forbid the pair of true
outputs by a binary clause. Use the literal itself for length one.
Encode each local table by the clauses forbidding its false rows,
or use the usual three clauses per AND. The latter is the convention
for the scripts. A bottom or top unit on $y$ thus costs $R$ binary
clauses. The $\Theta(h^2)$ internal tests use $\Theta(R^3)$ gates
and clauses each. This proves the claimed size, counting variables
plus clauses. The incidence graph is connected, since every selected
cell participates and the prefix tests connect each bank.

Here is the rectangular array for Section 2. A row is a vector
$\alpha\in[R]^n$ of addresses. A column is another such vector
$\beta$. Choose all prefix and AND bits honestly and set

$$
a_{vi}=[\alpha_v=i],\qquad b_{vi}=[\beta_v\ne i].
$$

This tests the lookup on a subset of its inputs, giving
$y_v=[\alpha_v\ne\beta_v]$. The only possibly false clauses are
the final bans on pairs. Each violation matrix is a rectangle
contained in the failure of its abstract constraint.

## 4. A weight with an exponential rank gap

For completeness the following dual works over every field.
A reversible move toggles a vertex if all its parents are present.
For a multilinear monomial $y_U$ define $\lambda(y_U)$ to be 1
if $U$ is reachable from the empty configuration with at most $h$
pebbles at every step, and 0 otherwise. Extend by linearity after
Boolean multilinearization. Then $\lambda(1)=1$.

No reachable configuration contains the top. Here is the
blocked-path argument, also given in
[Nordström, Section 4.3](https://people.csail.mit.edu/jakobn/research/PebblingSurveyTMP.pdf#page=17).
At the first moment all source-to-top paths are blocked, a pebble
must be added at a source. An internal placement already has both
parents occupied and cannot close an open path. Take a path open
just before the placement. For each of its $h$ nonsource vertices,
approach that vertex via the other parent, continuing straight
backwards to a source, then follow the original path to the top.
The $h$ off-path portions are disjoint. In coordinates $(j,h-i-j)$
a downward step increases just one coordinate by one. An unused
step followed straight increases the coordinate the path did not
increase, keeping the other coordinate strictly below its value
on all later path vertices and their departing rays. Thus all
$h$ portions already required separate pebbles, leaving no room
for the source.

For a forbidden-pattern indicator $q$ of width $k$ we have

$$
\lambda(q\,y_U)=0\qquad \text{if } |U|\le h-k. \tag{2}
$$

For a source or internal vertex the two terms agree in reachability
by one legal toggle (or are identical). For the top use the preceding
argument. This includes overlaps between $U$ and the pattern.

Let $I$ and $J$ be the identity and all-ones matrices of order $R$.
Apply the dual entrywise to

$$
H(y)=\bigotimes_v(I-y_v J),\qquad W=\lambda(H).
$$

On the tensor power of the zero-sum subspace $W$ acts as the
identity, since only the empty term survives there. Even if the
characteristic divides $R$ this gives
$\operatorname{rank}W\ge(R-1)^n$.

At each entry $(\alpha,\beta)$ the polynomial $H$ is up to sign
the full assignment indicator of the inequality bits. Hence
$\lambda(qH)$ equals $W$ masked by the corresponding forbidden
pattern. By (2) only terms with at least $h-k+1$ factors $J$
can survive. The rank is at most

$$
B_h=\sum_{j\ge h-2}^{n}\binom nj R^{n-j}.
$$

Restricting to any rectangle inside the violation cannot increase
this bound. In particular every nonzero weighted axiom has rank
at most $B_h$, and $T\le M B_h$.

For large $h$, $n/R\le1$ and
$B_h/R^n\le\sum_{j\ge h-2}1/j!\le2/(h-2)!$.
Also $(1-1/R)^n$ is bounded below by a positive constant.
Consequently

$$
\frac{\operatorname{rank} W}{T}\ge h^{\Omega(h)}. \tag{3}
$$

Lemma 2 proves the lower bounds. More generally (1) requires
$\sum_j\log\rho_j+\sum_{j<b}\log w_j=\Omega(h\log h)$.
With polynomially many intermediate entries per list and polynomial
coefficient ranks this needs $\Omega(h)$ steps, even allowing
identities among evaluations on this array alone.

## 5. Proofs with any prescribed switch budget

We keep the formal complement variables in the following argument.
Write

$$
E_v=\sum_i a_{vi}\bar b_{vi},\qquad G_v=1-E_v .
$$

These are explicit polynomials, with no abbreviation in the proof.
A **static expression** for a line is a sum of monomial multiples
of available equations. We allow coefficients in $K$. Expand it
one multiple at a time in PCR, then add. Within each multiple
we can put every A factor first and every B factor last, or the
reverse. The same chosen order is used throughout one stage.

First, the following lines have polynomial-size static expressions
from the original axioms

$$
 E_s,\qquad G_lG_r E_v,\qquad G_z. \tag{4}
$$

Indeed $p_{vi}-p_{v,i-1}-a_{vi}$ follows on three bits, and summing
with the two pins gives $\sum_i a_{vi}-1$. The complement equations
therefore give $G_v-\sum_i a_{vi} b_{vi}$. For each tuple of indices
the product of all selected literals follows from the two small
AND circuits and the final ban. Sum each such family and replace
each positive-data sum by $G$ using the previous identity multiplied
by the other factors. These replacements telescope and involve a
bounded number of factors of length $O(R)$.

For the bounded consequences just used, expand all Boolean
assignments to the bounded set of bits. Each false assignment
indicator is a multiple of a violated clause. Modulo Boolean and
complement equations the desired polynomial is the sum of these
indicators times its values. This is a static calculation since
substituting $1-x$ for a complement and reducing a power each
subtract a multiple of an initial equation. All such local degrees
are bounded. Substituting these constant-size expressions and
distributing products proves (4) in the ordinary ring.

Divide the $h$ steps upwards into $t$ nonempty consecutive slabs of
thickness at most $s=\lceil h/t\rceil$. For each vertex on the top
of a slab derive $E_v$ from the lines at its bottom and (4), using
the polynomial identity

$$
E_v=G_lG_r E_v+E_l E_v+G_l E_r E_v. \tag{5}
$$

Recursively expand only the designated parent errors $E_l,E_r$
down to the bottom. At most $2^{s+1}$ terms result before expanding
the coefficients. Every coefficient has at most $2s$ factors of
length at most $R+1$. Substitute the static expressions (4) wherever
needed, including for the sources in the first slab. Keep the
previous slab outputs as premises. This gives one static expression
per output at cost $h^{O(s)}$, including all intermediate polynomial
lengths, multiplications and additions. At the top add the static
expression for $G_z$ to get 1.

Use A then B in odd slabs, B then A in even slabs. Any path reads
a subsequence of the concatenation of these words with arbitrary
repetitions of each letter, using the last order also for $G_z$.
There are at most $t$ switches. This proves Theorem 1. It also
matches the order in (1) with linearly many stages and polynomial
list lengths and ranks by taking one layer at a time.

## 6. Planar weights and mixed multipliers

Compile the CNFs by [Note 13](13-guarded-parity.md#transfer-to-all-promises-at-once).
Use one selector cycle of distinct two-bit weights strictly below
the alternating target, planar bipartite subcubic union and matching
overlap. The column count $N$ satisfies
$\Omega(h^8)\le N\le O(h^{16})$ by the explicit linear stages and
quadratic crossing bound. Use either local selector and carry tables,
or the guarded tables, interpreted on bits and then encoded by false
rows over $K$.

**Measuring a path.** Fix the lift below from the rectangular array
to the physical bits, whether or not its entries are satisfying.
Label each multiplier A or B if its evaluation depends only on the
row or only on the column respectively. Ignore constants. A mixed
multiplier counts as its own singleton block, separating the runs
on its two sides even when those runs have the same letter. Let $b$
be the maximum number of blocks on a path, counting each pure run
once. Let $u\ge1$ bound the ordinary ranks of the mixed multipliers.
We can again add names with identities true on the full input cube
and measure their evaluations by the same rule.

**Theorem 3.** In both physical encodings,

$$
 b\log((2+u)d)=\Omega(h\log h).
$$

For original bits, complements and arbitrary functions of a bounded
number of bits we may take $u=O(1)$. For names affine over $K$ in the
physical bits, $u=O(N)$ suffices. For $1\le t\le h$ there are ordinary
PCR proofs of size $h^{O(h/t)}$ with $b\le t+O(1)$. In particular polynomial
size costs order $h$ blocks even allowing polynomial ranks. The
parameter uses the constructed layout and a specified assignment
map. No reconstruction algorithm from unknown weights is assumed.

**Forward lift.** Use the local tables of
[Note 24, Section 6](24-local-proof-size.md#6-a-uniform-hard-family-and-the-physical-instance)
on the CNF inputs of Section 3. Here are details relevant to
off-solution values. Pad by repeating literals. Prescribe companions
by complementation, the constant bits by their intended values and
the first-true selector and slacks per clause, choosing a fixed
fallback such as zeros for undefined outputs. Give occurrence copies
the values of their names and use the explicit private pairs of
[Note 13](13-guarded-parity.md#a-parsimonious-cubic-source-with-12c-clauses) on each retained
triple, with the chain pinned as there. Assign the signal from
each variable to its two residual edges and matching carry. Between
matched pairs put zero carry. Pins, swaps and crossing disks transmit
the prescribed original signals at the terminals. Assign interiors
by their tables, completing undefined cases by zeros. Use the fixed
port flips in each last block and complete its interior in the same
way. Designate the outside carries zero. Use these actual prescribed
selectors and the XOR of outgoing carry and selector for guarded
bits. Prescribe the two bottom selectors consistently (the bottom
variable transmits a single bit).

In particular boundary values are assigned **before** filling a
block. A wire retains its original value through any number of
crossings. Thus each physical bit reads only constantly many CNF
bits. Each physical test holds if a bounded list of CNF clauses
holds. Indeed each retained triple needs at most its own clause,
the copy checks and private triples use only a bounded number of
retained triples, and a matched pair needs only its incident
relations. Each successive fixed disk uses just its own ports,
and the guarded checks follow on a bounded number of columns.
These are a constant number of stages with direct wire assignments.
On the array every CNF bit reads constantly many individual one-hot
address or data tests (a prefix is itself one row test). Hence a
physical bit has bounded rank by its bounded truth table. A sum of
$O(N)$ such matrices has rank $O(N)$.

For clarity, the possible failures of a physical test split into
constantly many rectangles. Partition by all A and B bits needed
for the test **and for its bounded list of supporting clauses**.
On each failing part at least one of these clauses fails throughout.
Its failure is inside a forbidden pattern of Section 4. Every weighted
physical axiom therefore has rank $O(B_h)$, and (3) still holds
with $T=O(N B_h)$. This uses the supporting clauses as well as the
small bit supports. Small supports alone would not ensure the
rank bound on the axioms.

**Mixed runs.** Define $V_i$ as in Lemma 2 with blocks in place of
runs. For pure last runs the same argument gives the factor $2d$.
Each line ending with a mixed multiplication comes directly from
$V_{i-1}$, so has rank at most $u r_{i-1}$. A basis chosen from
such outputs has at most $d$ members. Adding the two contributions
gives $r_i\le (2+u)d r_{i-1}$ with $r_0\le T$. This proves the
lower bound. It also works on the direct CNF with mixed names.

**Reverse derivation with a bounded initial cost.** We need the
stronger fact that every original CNF clause on its representatives
has a polynomial-size **static** expression from the physical
axioms with multipliers of bounded degree. We detail this point
because a polynomial-length chain of resolution steps alone would
not give the claimed block bound.

Use the layout of [Note 27, Section 5](27-gate-depth.md#5-recovering-the-source-clauses-inside-a-proof)
with the following choice in the cycle construction. In inserting
gap pins repeatedly subdivide the edge at the same old even vertex.
When joining cycles use the current edge at that vertex and an edge
at an old even vertex of the next cycle, in the orientations of
[Note 10](10-bipartite-alternating.md#eliminate-the-pins-and-join-the-cycles).
Use the old endpoint again for the last pin. These cuts only split
connections between devices or at old endpoints. They never split
an edge internal to a pin or swap.

At each bounded gadget derive its terminal constraints by the static
truth-table calculation in Section 5. Pass equalities as linear
differences of bit values, accounting for signs by $1-x$. A chain
of these differences sums to the endpoint difference **without
multiplication**, even if different geometric paths transport the
signal. In a bounded relation, replacing an endpoint by its equal
costs a bounded-degree multiple of this difference by telescoping.
Concretely, the stages are as follows.

1. For guarded tests express the missing bits by the bounded formulas
   of [Note 28, Section 6](28-affine-phases.md#reaching-the-guarded-clauses),
   including $d_i=s_i\oplus h_i$ and within-pair carry $a_i d_{i-1}$
   in the notation of Note 13. Use their Boolean polynomials locally.
   Collapse the 16- or 22-column blocks to flipped port constraints.
2. Project the transparent crossing disks and last straight pin.
   Sum transmitted differences along every old wire. Restore the
   local tables of the preceding layout by endpoint replacements.
3. Project the pins and swaps just described in parallel. Sum
   differences along each signal, and use zero end carries to
   recover copy and exact-one at the matched pairs. For occurrence
   copies, two triples sharing a private pair imply equality. Sum
   around each intact copy cycle. The special true name needs just
   its sole retained occurrence.
4. Use the retained forced triple, the companions and each bounded
   selector gadget to recover the original clauses. Choose each
   representative at the even variable column for the copy in the
   companion triple, following a residual selector to its final
   boundary with the fixed sign as in
   [Note 13](13-guarded-parity.md#a-source-whose-input-bits-remain-identifiable).
   It is a nonshared selector, also an original guarded label. In
   the forward lift this literal carries its CNF input even on a
   false clause.

At each of constantly many stages substitute earlier expressions
and distribute. Long sums add polynomial cost and no degree.
This proves the stronger fact, including the use of original
complements for opposite signs by the complement axioms. The
representative Boolean axioms are already available or follow
locally. Each path of the initial static derivation therefore uses
$O(1)$ multiplications. Above it run Section 5 on representatives,
all pure by construction. This proves the upper bound.

## 7. What the parameter misses

* **Unfolding is expensive.** Without mixed multipliers every
  tree proof has at least $h^{\Omega(h)}$ axiom leaves even with
  arbitrarily many switches. Indeed each leaf contributes at most
  its weighted rank, by following its unique path. With at most
  $m$ mixed multiplications per path the leaf count times $u^m$
  has the same lower bound. Conversely the one-slab proof, expanded
  as a tree, costs $h^{O(h)}$, also after the initial physical
  expansion. These estimates concern occurrences, not distinct
  monomials in the unfolded tree.
* **A long path alone can be misleading.** Multiplying successively
  by alternating row and column functions gives an aggregate
  coefficient of rank at most one regardless of length. Inequality
  (1) still sees the obstruction after any such reordering. On
  these formulas every polynomial-size proof, when expanded back
  onto the original axioms, has an aggregate coefficient of rank
  $h^{\Omega(h)}$. Short proofs actually build up that rank by
  sharing. A large rank of a coefficient does not imply a long
  dynamic proof.
* **Open direction.** On the direct CNFs the pyramid has a short
  one-layer-at-a-time proof. The argument does not force large
  size if the proof can afford order $h$ alternations. An
  unrestricted size lower bound for a different family allowing
  all single-bit shifts would need an additional obstruction to
  the successive reuse of intermediate results.

## 8. Reproduction

Run from the repository root with Python 3.10+ and assertions
enabled. No external packages are needed for these three scripts.

```sh
python3 -B research/parity/turn_checks.py
python3 -B research/parity/turn_proofs.py
D=$(mktemp -d)
python3 -B research/parity/turn_proofs.py --export 2 4 2 "$D/small.json"
python3 -B research/parity/turn_proofs.py --verify "$D/small.json"
python3 -B research/parity/turn_proofs.py --export 3 9 3 "$D/next.json"
python3 -B research/parity/turn_verify.py "$D/small.json" "$D/next.json"
```

[The finite checks](parity/turn_checks.py) test all 4,096 settings of
the external address and data bits at $h=1,R=2$. With the top ban
removed, 64 have completions. All violate the ban. They also enumerate
reversible moves through $h=6$, check (2), and build small weight
matrices and pattern masks over prime fields, including characteristics
dividing $R$. For example at $h=2,R=3$ over $\mathbb F_2$ the full
rank is 243 and some masked ranks are 324. Masking an entire pattern
can raise rank. The proof uses a separate upper bound for these
masks and only then restricts to rectangles. The small examples do
not exhibit the asymptotic gap. The integer estimates in the script
already certify a ratio of at least $2^{31}$ at $h=24,R=576$ for
the direct CNF without building that matrix.

[The proof generator](parity/turn_proofs.py) checks twelve choices of
height, bank size and budget and rejects a tightened budget and
a deleted summand. Some checks use smaller banks than in the theorem.
A JSON file lists $h,R,t$ and the successive slab outputs. Each
summand records an axiom or earlier output, an ordered multiplier
list and an integer coefficient. Signed IDs refer to distinct
formal variables for a bit and its complement. The replay expands
each product one multiplication at a time, then checks the sum
and tracks the largest switch count by final letter.

[The independent reader](parity/turn_verify.py) imports no generator
code. It reconstructs the clauses by offsets, assigns each formal
variable a different prime to index monomials, and enumerates all
run words on the proof paths. Both readers use integer coefficients
without reducing powers. For $(h,R,t)=(3,9,3)$ they verify 244,812
summands and 1,023,102 single-variable multiplications. The reduced
words are the empty word, A, AB, ABAB, B and BAB. These counts describe
the constructed proofs. They are not measurements of optimal size.

For the previously established physical gadgets we also reran
[pc_local.py](parity/pc_local.py) and
[integration.py](parity/integration.py) (the latter requires NetworkX).
These check local identities and separate small compiled examples.
The exported proofs are for the CNFs. We have not generated a full
physical PCR trace for a lifted pyramid or formalized the argument
in a proof assistant.
