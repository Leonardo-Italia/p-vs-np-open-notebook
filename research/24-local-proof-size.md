# Small local witnesses and large algebraic refutations

Note 24. Based on
[9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb).
[Finite checks](parity/local_size_checks.py) are described in Section 9.

## 1. Scope and results

[Note 16](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/blob/9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb/research/16-polynomial-calculus.md) gives a sharp degree bound over
the binary field. Substituting a bounded table for every variable
controls degree, but expanding just **one** long monomial after
substitution might cost exponentially many terms. Also the physical
planarization can square the number of variables. A size estimate
exponential in squared degree divided by that number would then
give only a constant in the exponent.

**Theorem A.** There is a single infinite family of infeasible instances
of [Note 13](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/blob/9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb/research/13-guarded-parity.md) for which **over every field**
every polynomial calculus with resolution (PCR) refutation of either
local encoding below uses $2^{\Omega(\sqrt N)}$ **distinct monomials**.
There are refutations of total monomial size $2^{O(\sqrt N)}$.
The lower bound holds already for ordinary polynomial calculus (PC)
and implies the corresponding exponential clause lower bound for
resolution on the local forbidden-tuple CNFs.

Here $N$ is the even number of columns. The target is $2(2^N-1)/3$.
The distinct strict two-bit weights form a single selector cycle.
Its simple union with the numerical path is planar, bipartite and
subcubic, and shared edges form a matching. The encodings are the
local selector and carry tables (including the outside pins) and
the local parity and guard tables of Note 13. Over **any** coefficient
field encode a table by forbidding its false Boolean tuples. In
particular, parity is evaluated as a Boolean function before encoding.
Equivalently one can use fixed bounded-degree local equations with
exactly those Boolean zeros. A binary parity equation read verbatim
over another field would usually be wrong.

**Theorem B.** For the mixed leaf construction of
[Note 23](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/blob/9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb/research/23-leaf-fields.md) there are connected planar window instances
with $k$ free bits and minimum field-face cover $f=\Theta(k)$ over all
embeddings, with an explicit optimal unmarked state and an explicit
minimum cover, whose local window PCR refutations need
$2^{\Omega(\sqrt f)}$ distinct monomials over every field.
This order is tight on this family. Separately, under ETH there is
no deterministic $2^{o(\sqrt f)}\operatorname{poly}(\text{input length})$
decision algorithm even with both pieces of advice. The latter bound
also applies to deciding whether some unmarked ground state respects
the leaf requests, and to the corresponding final weights with $f$
measured on the recovered graph.

**Additional result.** Section 8 extends these lower bounds to proofs
with extra names for arbitrary small Boolean functions, even allowing
a slowly growing number of arguments with a weaker exponent.

The proof bounds concern explicit polynomials. A line asserts $P=0$.
Allow Boolean equations, formal complement variables with
$x+\bar x-1=0$, local axioms, linear combinations and multiplication
of a line by one variable, ending with $1=0$. Work in the ordinary
polynomial ring, collecting coefficients, with no free factoring,
extension, rewriting or division rule. A forbidden tuple contributes
the product of the literals indicating that tuple. This is the PCR
convention of [Alekhnovich, Ben-Sasson, Razborov and Wigderson,
Section 4.1](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/ABRA01/ABRA01.pdf#page=17).
We count the union of monomials over the entire proof, ignoring
coefficients. In particular this is a lower bound for total monomial
occurrences. It says nothing comparable about simultaneous space,
line count alone in PCR, or the time of unrestricted algorithms.

## 2. Legal projections of an inconsistent system

Let $G$ be a loopless oriented multigraph on $n\ge 2$ vertices, of maximum
undirected degree at most a fixed $\Delta$, with
$|\partial X|\ge h|X|$ for $0<|X|\le n/2$, for some fixed $0<h\le1$.
Count edges in the cut with multiplicity. Fix a prime $p$. Take the
incidence matrix $B$ over $\mathbb F_p$, with opposite signs at the
ends of each edge, and a charge $b$ with nonzero total. The system

$$
Bx=b
$$

is inconsistent. Put $H=\lfloor hn/16\rfloor$. Deleting a set $S$ of
at most $H$ edges leaves a unique component of more than half the
vertices, called its giant. Otherwise summing the cut bounds gives
$hn\le 2|S|$. All other components together have at most $2|S|/h$
vertices by the same calculation.

Define $A(S)$ by correcting the entire charge imbalance at one
vertex of this giant, solving the corrected system, and projecting
its solutions to $S$. This nonempty affine set consists precisely
of assignments on $S$ satisfying the sum of the **original** rows
of each small component. Indeed after the assigned edges are removed,
the outstanding charge must sum to zero in each component and this
suffices by elimination on a spanning tree. The giant's equation
then follows by total balance. In particular the correcting vertex
is immaterial. A fully exposed vertex satisfies its original equation.

For $S\subseteq U$, $|U|\le H$, the giant for $U$ is contained in the
one for $S$. Use the same correcting vertex. Then $A(U)$ projects
**onto** $A(S)$, and a uniform point projects uniformly by affinity.
A partial assignment is called legal if it lies in the corresponding
$A$. All probabilities here are ordinary real probabilities.

Graphs as above exist for all large $n$. For instance take 20 independent
uniform permutations of the vertices, draw each arc to its image,
and discard loops. The degree is at most 40. If a set of $x\le n/2$
vertices has fewer than $x$ outgoing arcs, at least $19x$ of its
$20x$ images stay inside. For specified images this has probability
at most $(x/n)^{19x}$ by sampling without replacement separately in
each permutation. The union bound for that $x$ is at most
$\binom nx\binom{20x}x(x/n)^{19x}\le [20e^2(x/n)^{18}]^x$.
Summing gives less than one, proving existence with $h=1$.
This existence argument suffices for the proof lower bound.

**Local substitution lemma.** Fix $K,a\ge1$. Suppose every formal
Boolean variable $X$ of a target encoding is represented by a bit
table $X^*$ on at most $K$ edges of $G$, with complementary tables
for complementary variables. Each axiom uses at most $a$ variables
and becomes true on every legal assignment to the union of their
edge scopes. It suffices to check this on a bounded superset of
that union by projection. Then any PCR refutation over any field
of characteristic different from $p$ has at least $\exp(\delta n)$
distinct monomials for some fixed $\delta>0$ and all sufficiently
large $n$. There is **no factor for the number of target variables**
in the exponent. The following three sections prove the lemma.

## 3. Separating small sets of edges

Put $r=\lceil K/h\rceil+1$ and $R=2r+1$. Suppose nonempty edge
blocks $S_i$ of size at most $K$ have pairwise endpoint distances
greater than $R$ in $G$, and their union $S$ has size at most $H$.
Then

$$
A(S)=\prod_i A(S_i).
$$

Indeed if a small component $D$ after deletion has boundary using
$j\ge2$ blocks, select one boundary endpoint in $D$ per such block.
The radius-$r$ balls around them within $D$ are disjoint, and each
has at least $r+1$ vertices by a path to another selected endpoint.
This contradicts $h|D|\le jK$. Hence every small component remains
a component upon deleting just its one boundary block. All its
equations already occur in that block's test. Projection gives the
reverse inclusion.

From $m$ pairwise edge-disjoint blocks one can greedily select at
least $m/C$ separated ones, where for example

$$
C=1+2K\Delta\sum_{j=0}^R\Delta^j.
$$

Charging every removed block to one edge incident to the current
neighborhood proves the bound, using disjointness. The product
property concerns unconditioned legal projections. After specifying
some other edges we will explicitly pay for conditioning.

## 4. One restriction for all monomials

View each monomial as a conjunction of its substituted factors.
We use the small-restriction idea of
[Segerlind, Buss and Impagliazzo](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/resK/index.html).
The argument here is given in full because legal projections need
not be independent even for disjoint variables.

Suppose fewer than $\exp(\delta n)$ monomials occur, including the
constant. We construct a single legal setting $\rho$ of an edge set
$T$ and one decision tree per monomial, querying edge values in
$\mathbb F_p$. Write $t=|T|$ and let $d$ bound tree depth. We will
have $t+2d+(a+2)K\le H$. For **each legal** combined assignment
on $T$ and a path consistent with $\rho$ we require the following.

* At a zero leaf some factor is fully assigned and false.
* At a one leaf each factor is true on all legal extensions to
  the combined scope and that factor's own scope.

The second condition is separate for each factor. It never requires
one legal extension to all the factors of a long monomial. Use a
constant one tree for the empty product. Inconsistent paths may
return anything. All trees are completed to functions on the full
cube including these paths.

Start with $T$ empty. At stage $i=1,\ldots,K$ the unresolved factors
on each open path have at most $K-i+1$ unassigned edges each. Ignore
inconsistent paths. Remove factors forced true in the sense above,
and close a path at zero for any fully assigned false factor. Close
it at one if no factors remain. These decisions persist by projection.
For every remaining factor there is a nonempty unknown part $S$
and a setting on $S$ that makes it false together with the path and
$\rho$, legal on that combined scope. In particular this falsifying
pattern belongs to $A(S)$.

Take a maximal pairwise disjoint collection of these unknown parts
on each open path. Fix small positive constants $\tau_i,b_i$ below.

* If the collection has size less than $\tau_i n$, its union meets
  every remaining part. Query the union on this path, costing at most
  $K\tau_i n$ additional depth. This reduces every remaining unknown
  size by at least one.
* Otherwise, **before** choosing the next restriction, select
  $\lfloor\tau_i n/C\rfloor$ separated parts from the collection,
  and one associated factor and falsifying pattern for each.
  We will hit at least one of these patterns on every such old path
  simultaneously. A hit fixes a false factor together with the
  path, so the path closes at zero or becomes inconsistent.

Here is the simultaneous step. Let $t,d$ refer to the **old** trees
and restriction. Include edges outside $T$ independently in $D$
with probability $\theta_i=b_i/(4\Delta)$. Abort this trial for
$|D|>b_i n$, of probability at most $1/4$ by expectation. For each
other $D$, take uniform values from $A(T\cup D)$ conditioned on
$\rho$. This is possible by projection. For any event the conditioning
increases its probability by a factor at most $p^t$.

For a fixed old large path and fixed non-aborting $D$, before this
conditioning the selected parts fully included in $D$ get independent
uniform legal values by projection and Section 3. Each hits its
prescribed pattern with probability at least $p^{-K}$. If there are
$j$ complete parts, the conditioned miss probability is at most
$p^t(1-p^{-K})^j$. We do **not** condition the draw on the path.
The hit only has to falsify the factor when combined with that path.
Averaging, dropping the non-abort indicator in the upper bound, and
using independence of the *inclusions* of disjoint parts gives

$$
\Pr[\text{no abort and miss on this path}]
\le p^t\big(1-(\theta_i/p)^K\big)^{\lfloor\tau_i n/C\rfloor}.
$$

There are at most $\exp(\delta n)p^d$ old paths. Choose all constants
$\tau_i,b_i$ positive and at most $h/(1000K^2)$, working backwards
from $K$ to 1. Once they are chosen at stage $i$, put
$\lambda_i=\tau_i(\theta_i/p)^K/(2C)$. For each earlier $j$ require

$$
(b_j+K\tau_j)\log p\le\min_{i>j}\lambda_i/(4K),
\qquad 0<\delta<\tfrac14\min_i\lambda_i
$$

with $\delta$ selected last. All required scopes fit for large $n$
since finally $t\le n\sum_i b_i$ and $d\le n\sum_i K\tau_i$.
At stage $i$ the union bound on all misses without abort is at most
$\exp(-\lambda_i n/2)$ for large $n$, using only earlier stages
in $t,d$. Thus a successful choice exists. Enlarge the restriction,
prune fixed queries and ignore any new inconsistent paths. After
stage $K$, inspect fully determined factors once more. This gives
the stated trees and restriction.

## 5. A linear invariant for restricted trees

Extend the coefficient field to contain a primitive $p$-th root
$\zeta$. A refutation over the original field remains one over the
extension. For $y\in\mathbb F_p^{E(G)}$ write
$\chi_y(x)=\zeta^{y\cdot x}$. These characters are a basis on each
edge cube by Fourier inversion, since $p$ is invertible. We use a
small-support version of the monomial relations of
[Buss, Grigoriev, Impagliazzo and Pitassi, Sections 6–7](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/lineargaps/journalfinal.pdf).

On labels of support at most $H$, identify $y$ with $z$ if
$y-z=B^\top u$ for a vertex vector $u$ supported on fewer than
$n/2$ vertices. Such $u$ is unique because the kernel consists of
constants and the union of two such supports misses a vertex.
In fact $|\operatorname{supp}u|\le2H/h$, since every edge leaving
its support belongs to $\operatorname{supp}(y-z)$. Two witnesses
can be added with union size at most $4H/h<n/2$. This proves
transitivity and consistency of phases.

Take one basis vector per class and impose the rule

$$
[\chi_y]=\zeta^{u\cdot b}[\chi_z].
$$

Set the representative's image equal to its basis vector and extend
linearly on the span of small characters. Two facts will be used.

1. For a function $F$ of a common set $S$ of at most $H$ edges,
   $[F]=0$ exactly when $F$ vanishes on $A(S)$. Indeed differences
   of labels supported in $S$ that annihilate the projected
   $\ker B$ are precisely $B^\top u$ supported in $S$, by linear
   algebra. Such $u$ is constant on the components after deleting
   $S$. Subtract its giant value to obtain small support. Conversely
   every small witness here is zero on the giant, so its phase
   uses the uncorrected $b$. The remaining distinct characters on
   the translation space of $A(S)$ are independent by Fourier
   inversion. Translating to the affine set supplies exactly the
   stated phases.
2. If $[F]=0$ then $[F\chi_w]=0$ whenever all shifted labels fit.
   Shifting each label by $w$ preserves each within-class relation
   with the same phase. By linearity this works for multiplication
   by a small table when all corresponding shifts fit. Here $F$
   may be a sum on many different scopes, whose **union** need
   not be small.

For a formal monomial $M$ in the proof let $T_M$ be its tree function,
written as the sum of indicators of its one paths. Let $I_\rho$ be
the indicator of the restriction. Map $M$ to $[I_\rho T_M]$ and
extend linearly on proof polynomials. Each summand uses at most
$t+d$ edges. The constant maps to $[I_\rho]\ne0$ by legality.

An axiom maps to zero. For each of its monomials compare the tree
with the actual product of the tables path by path, multiplying by
$I_\rho$ and the path indicator. On the combined scope of restriction,
path and all axiom tables, the difference vanishes on legal points
by the leaf conditions. Its image is therefore zero by fact 1.
The actual substituted axiom times $I_\rho$ also maps to zero.

For multiplication by a formal variable $X$, whenever both are used,

$$
[I_\rho T_{MX}]=[I_\rho T_M X^*].
$$

Overlay the two trees. On each pair of paths include also $T$ and
the scope of $X^*$, costing at most $t+2d+K$. On legal points there
with $\rho$ and both paths, if $T_{MX}=1$ then $X^*=1$ and
$T_M$ cannot have a fixed false factor. Conversely if $T_M=1$
and $X^*=1$, a zero of $T_{MX}$ would have a fully fixed false
factor, either $X$ or a factor of $M$. The latter contradicts the
one verdict by projecting to the first path, restriction and just
that factor. Thus fact 1 applies to the difference multiplied by
the joint path and restriction indicators. Summing proves the
identity. This step avoids evaluating a long conjunction on one
globally consistent assignment.

In formal multiplication by $X$, distinct monomials remain distinct.
Thus the identity applies term by term. Fact 2 now preserves zero,
since shifts use at most $t+d+K$ edges. Linear combinations preserve
zero by construction. The last line contradicts the nonzero image
of the constant. This proves the local substitution lemma.

## 6. A uniform hard family and the physical instance

Use the same graph for $p=2,3$, taking a unit charge at one vertex
in each system. Make a separate Boolean encoding for each, with
one indicator per edge and per residue. Require exactly one per
edge and exclude every illegal assignment of residues at a vertex
by a clause on its incident indicators. The width is bounded, with
$O(n)$ variables and clauses. Guard **all** clauses of the first
system by adding the literal $s$ and all clauses of the second by
adding $\neg s$, for a new switch $s$. Either value activates an
inconsistent system. Split wide clauses into width-three chains
as in Note 16, making each link the indicator that the preceding
prefix is false. Repeat literals to pad short clauses. Call the
result $\Phi_n$.

For any coefficient field choose a prime among 2 and 3 different
from its characteristic. Fix the switch to activate that system,
set inactive indicator variables to constants, and map each active
indicator to its own edge test. Compute the links as above, including
those for guarded inactive clauses. Every variable has bounded
support and every clause holds on legal projections by Section 2.
In particular, a vertex clause may be checked after adding its
whole star. This proves the required uniformity in the field.
The two primes give two fixed sets of constants and one takes
the smaller lower bound.

**Composition rule.** If the next stage assigns each new bit by a
table of a bounded number of previous bits and each new constraint
follows from a bounded number of previous constraints on those
tables, enlarge the edge scope by all those supports and project.
This verifies the hypothesis of Section 2 at the new stage. A
constant number of such stages is harmless. A long wire or chain
needs direct support control.

Apply [Note 13](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/blob/9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb/research/13-guarded-parity.md) to $\Phi_n$. We use precisely
the wire audit in [Note 16](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/blob/9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb/research/16-polynomial-calculus.md#the-physical-compiler-has-bounded-local-witness-support).
First-true selectors, companions and slacks depend only on their
own clause. Cubic occurrence copies carry the original bit and the
pin chain uses constants. The retained triple's private bits are
tables of that triple. The matched columns pass a single variable bit
inside each pair, with zero carries between pairs. Along a sequence
of swaps or crossings, prescribe each transmitted bit from the
original incidence, so internal bits see only the fixed local ports.
The final shared-matching blocks see four old ports and fixed flips.
All local tables can be completed arbitrarily off their legal rows.
The guarded discrepancy is the Boolean XOR of the physical carry
and outgoing selector, by Note 13. These are functions on bits,
independent of the coefficient field. The composition rule now
applies, including for any added bounded-scope local consequences
justified by boundedly many of these relations.

The lemma gives $\exp(\Omega(n))$ distinct monomials. By Note 13
the number $N$ of columns is $O(n^2)$ and all the promises of
Theorem A hold. Conversely the bag-indicator construction in the
last section of Note 16 uses $N^{O(1)}2^{O(\sqrt N)}$ lines of
$2^{O(\sqrt N)}$ terms each. It uses only bounded local interpolation,
literal multiplication and summation over consistent assignments,
so works in every field and in PC. Formal complement axioms
also let one switch local representations at constant cost.

For resolution, a clause is represented by the product of its
falsifying literals. For parents with opposite pivot literals,
multiply each product by the missing nonpivot factors of the
other parent, obtaining $Mx$ and $M\bar x$ for the union product
$M$ of the remaining literals. Subtract $M(x+\bar x-1)$ from their
sum. Weakening just adds factors. One can discard tautologies using
weakening, or derive their products from Boolean and complement
axioms. This costs polynomially many monomials per clause in the
number of variables. This proves Theorem A.

## 7. A face parameter for the leaf problem

Here the proof lower bound is for the **window tables**, either on
the three free bits with their private pivot projected away, or with
that pivot included. The ETH claim is a separate decision statement.
We give details of the size and embedding so the face parameter is
intrinsic to the pair graph of the recovered tests.

### A cubic plane network

Start with $m\ge1$ clauses of three signed literals on $v$ used
variables. Allow repetitions and assume connected incidence. One
can connect components with at most $v-1$ tautologies
$(x\vee\neg x\vee y)$ first. In the following $m$ includes any
such clauses. Use four exact-one constraints per clause,

$$
 E(u_1,u_2,u_3),\qquad E(u_i,\neg L_i,w_i)\quad(1\le i\le3),
$$

where the $u_i,w_i$ are fresh. This is equivalent under projection
to the clause. Choose the first true literal and $w_i=L_i-u_i$
for a local lift. Make three identical copies of each constraint
using the same names. There are $v+6m$ names, each with at least
three occurrences.

Each edge of our plane network carries one bit. A junction imposes
equality of its three incident bits. An $E$ node tests exactly one
of its three incident literals, allowing signs. Make a ring of
junctions per name, one junction per occurrence with a spoke to its
constraint. Order the rings along the top of a strip, with all
$u_1$ names before all $u_2$ names. Lay out each ring so its inside
is empty. Place the $12m$ constraints along the bottom grouped by
original clause. Sort the $36m$ spokes from top order into bottom
order by adjacent transpositions. The number $X$ of inversions is
$\Theta(m^2)$ for large $m$. In particular $u_2$ in each earlier
clause precedes $u_1$ in every later one at the bottom, reversing
their order at the top.

For each swap with cyclic boundary $a,b,a',b'$ use

$$
t=a\oplus b,\qquad a'=t\oplus b,\qquad b'=a\oplus t.
$$

A gate $z=x\oplus y$ consists of a triangle
$E(x,A,B),E(y,B,C),E(\neg z,C,A)$. The three private edge bits
are uniquely determined on each admitted triple, as follows by
adding the equations and testing the four possible input pairs.
Contracting the three gate triangles to $X_0,X_1,X_2$ in order
gives a hexagon
$X_0,J_b,X_1,J_t,X_2,J_a$ with chord $X_0J_t$. The three $J$
nodes are junctions. The four exterior ports are at
$J_a,J_b,X_1,X_2$ in cyclic order. Expand each triangle with its
ports in the required order. Thus the swap is plane and has
nine exact-one nodes and three junctions. Outputs copy the original
two bits. In particular crossing many other wires never increases
the support needed to assign a transmitted bit.

Write $G_0$ for the resulting graph. Its numbers of exact-one nodes
and junctions are

$$
q=12m+9X,\qquad j=36m+3X.
$$

It is connected, cubic and bridgeless. Before routing, every spoke
has an alternative path via a copy of its constraint and another
incident name, using the rings. Ring edges lie on cycles. Each
internal edge of a swap lies on a cycle by the hexagon and triangle
description. For a routed spoke segment, follow its two remaining
tails and the old alternative path, passing through connected swap
interiors as needed. This is a walk avoiding the segment, even if it
revisits a swap. In particular deleting any one vertex leaves a
connected graph, since otherwise some component has just one
attachment at this cubic vertex.

### Mixed windows with signed ports

Replace every $E$ node by the mixed disk of
[Note 23, Section 3](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/blob/9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb/research/23-leaf-fields.md#3-building-a-quadratic-instance-with-isolated-fields)
at length $L=2$. Keep each junction as one free bit. Each old edge
becomes a single equality wire between the corresponding junctions
or disk terminals $A_i$. This includes direct disk-to-disk edges.
For clarity, the complete instructions follow. Spins are $s_x=(-1)^x$.
Each test is the existence of its own bit $z$ with
$\ell_1+\ell_2+\ell_3+z=h\bmod 3$. Write $N$ for $h=2$ (NAE)
and $R$ for $h=0$ (forbid weight one).

* At port $i$ let $\ell_i$ be its sign function, either identity
  or complementation. Put one central triangle on $\ell_i(F_i)$
  for $i=0,1,2$ and three outer ones on
  $\ell_i(U_i),\ell_{i+1}(W_i),\neg Z_i$ with cyclic indices.
  Each triangle uses two copies of $N$. Per index add equality
  wires $A_iB_i,B_iF_i,A_iU_i,B_{i+1}W_i,t_iZ_i$ and a pin with
  leaves $a_i,b_i$ and root $t_i$.
* A pin uses two copies each of $R(a,b,t),R(a,b,\neg t),N(a,b,t)$.
  It forces $(a,b,t)=(1,1,0)$. A wire $uv$ uses a fresh $w$
  and $N(u,\neg v,w),N(u,\neg v,\neg w)$ and two copies of
  $N(u,v,w)$. It enforces $u=v=1-w$.
* For each triangle side of coupling $J$ (product of its two
  literal signs in spins), and each pin arm of coupling $J=1$,
  add two copies of $N(\ell(u),v,w)$ for fresh $w$ and literal
  with spin $-Js_u$. Every endpoint setting extends. In twice the
  loss this replaces $Js_us_v$ by $1-Js_us_w+s_vs_w$.

A valid disk has a central NAE and forbids any two true input
literals by its outer triangles. The converse follows by copying
the inputs along wires and filling the pins and subdivisions.
All these assignments are bounded local tables. The disk drawing
of Note 23 permits either rotation of its three labels up to cyclic
order. It contracts to a $K_4$ with three rim corners, one socket
on each rim edge and a pendant pin per socket. The center represents
the central triangle, each socket an outer triangle, and the
corners the pairs $A_i,B_i$. In the inverse expansion each corner
splits along consecutive incidences, and the raw triangles for the
subdivisions fit in strips beside their edges. Hence the raw graph
and the pair graph are connected planar graphs.

Before subdivision the skeleton has $V=27q+j$ vertices and
$e=33q+3(q+j)/2$ edges, counting twelve triangle sides, six pin
arms and fifteen internal wires per disk plus the external wires.
After subdivision it has

$$
k=V+e\quad\text{free bits},\qquad 4e-10q\quad\text{windows}.
$$

In $2U$ where $U$ is the number of failed windows, each triangle
before subdivision contributes $1$ plus its three signed pair terms,
each pin $4+s_a+s_b+s_as_t+s_bs_t$, each wire
$2+s_us_w+s_vs_w$. Thus

$$
2U=2e-2q+\sum_{uv}J_{uv}s_us_v+\sum_{a\text{ leaf}}s_a,
\qquad U=D-4q,
$$

where $D$ counts unmet pair and unary preferences. The pair graph
is the bipartite subdivision of the subcubic skeleton with unit
couplings and exactly $6q$ fields, all at leaves. Each of the $4q$
disjoint subdivided triangles forces one unmet pair preference.

**Unmarked optimum.** Drop the unary preferences. Assign the
original variables arbitrarily. Per clause set the selectors to
$(1,0,0)$ and choose each $w_i$ to make $(u_i,\neg L_i,w_i)$
NAE. This works simultaneously on copies. Propagate the spokes
through the swaps exactly. Every $E$ now has at least NAE.
Each disk can set its three unpinned roots separately to make its
outer triangles NAE, and set both leaves opposite their root.
All wires can be satisfied. On each subdivided edge choose an
intermediate spin minimizing its two terms. Each triangle has
exactly one unmet preference, proving the unmarked optimum $4q$.
With the requests restored this optimum is attainable exactly when
the source formula is satisfiable.

### The minimum face count

In the actual pair graph let $f$ be the minimum number of faces
incident to all marked leaves, also minimizing over embeddings.
We claim

$$
f=2+(q+j)/2-(v+6m)=2+18m-v+6X.
$$

First contract in any embedding to the socket construction, keeping
pendants. Suppress the degree-two paths, contract the triangles
and corner pairs, and delete loops produced by contraction.
This can only preserve or merge faces, so a cover induces one of
at most the same size. Delete pendants while recording a requirement
at every socket to use at least one of its two incident faces.

Outside any one disk, the remaining network is connected by the
vertex-deletion property of $G_0$. It must approach all three
corners in the same face of the local subdivided $K_4$, necessarily
the rim face. Each of the other three faces is internal and sees
only its own socket. Collapsing the disks to trivalent vertices
identifies the external faces with the faces of an embedding of
$G_0$. Each sector of a disk on an external face has a socket.
Group the sockets by their external face. Every nonempty group
needs a separate face since the alternative internal faces serve
only that group. Conversely, for a chosen embedding of $G_0$,
expand the disks with each pendant on the external side of its
socket and the third outer terminal facing that side. The external
faces touching an $E$ node suffice in the expanded drawing.

Euler's formula gives $2+(q+j)/2$ faces in $G_0$. A face avoiding
$E$ must use a cycle entirely of junctions, since $G_0$ is
bridgeless and remains connected after vertex deletion. The induced
junction graph has only the $v+6m$ original rings as cycles.
Indeed a swap input junction meets two gate triangles and only
one incoming wire, the middle junction meets only gate triangles,
and every swap output is at an $E$ node. An original ring can
bound at most one face as its vertices have spokes. All these
ring faces occur simultaneously in the strip drawing. This proves
the formula over all embeddings and constructs an optimal cover.

### Consequences

For the proof bound, take $\Phi_n$ of Section 6, connecting it
as necessary. The tautologies are unconditional, the first-true
lift is clause-local and all copied signals are direct tables
of their own bits. Internal crossing bits depend on two such
signals. A disk needs only its incident bits, and a private pivot
is fixed on every legal window. The composition rule of Section 6
therefore gives the lemma's hypotheses at window level. Since
$m=O(n)$ and $k=\Theta(f)=O(n^2)$, the lower bound is
$2^{\Omega(\sqrt f)}$. For the reverse bound use Note 16's separator
bags on the planar raw graph. Each triple is a clique and occurs
in some bag by the subtree intersection property. Attach a child
bag on its three arguments and its private pivot if needed.
There are $O(k)$ tests, giving total size $2^{O(\sqrt k)}$.

For the conditional time bound apply the same network construction
to **arbitrary** sparse 3-CNF, independently of the expander family.
Handle empty formulas or an empty clause directly. Padding and
connecting take linear size. By the
[sparsification lemma of Impagliazzo, Paturi and Zane](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiZane_2001_jcss.pdf),
for each fixed $\epsilon>0$ the instances from $n_0$ input variables
have $m=O_\epsilon(n_0)$ and there are at most $2^{\epsilon n_0}$
of them, with polynomial overhead per instance. Thus
$f=O_\epsilon(n_0^2)$. The optimal cover and unmarked assignment
are produced in polynomial time. A solver with the claimed excluded
time would take $2^{o(n_0)}$ per sparse instance up to polynomial
factors. Choosing $\epsilon$ below the positive ETH exponent gives
the contradiction. This makes no claim of a tight time exponent
for general $f$.

Finally [Note 23, Section 6](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/blob/9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb/research/23-leaf-fields.md#6-transfer-to-the-final-weights)
applies unchanged to these signed rows. In detail the window and
mixer supports still distinguish all free bits. Old junctions have
three distinct incident wires and the wire graph has no isolated
single edge between degree-one junctions. Disk terminals are
distinguished by their triangles, pins and wires, the two leaves
by their respective arm subdivisions. Each subdivision bit has
its own introducing rows, and occurs third if it has just two uses.
No other name is confined to that same set of rows. All free bits
have at least two window occurrences and at least three uses in
the split triples counting the duplicate second row. Per window
with signs $\sigma_i$ and $b'$ negatives use a private full trit
$r$ and binary pivot $z$ with

$$
\sigma_1x+\sigma_2y-r=0,\qquad
r+\sigma_3w+z=h-b'\pmod 3
$$

once and twice respectively. The private pivots have four mixer
incidences versus at least six for every free bit. Full trit
elimination and the greedy basis of Note 21 recover exactly the
tests, up to names, ordering and the bit conventions of Note 23.
The residual field system is consistent since each pivot is
private. Thus the same $f$ applies to the recovered pair graph and
the weight length is polynomial, with $O(k^2)$ columns and the
promises of Theorem A. If advice uses reader indices the reduction
can track its own wire names and orientations through the compiler
and reader, or give the corresponding labeling with the advice.
The advice is not needed for the weights-only lower bound.
This completes Theorem B. The proof bound here concerns local
window axioms. Theorem A uses a different, shorter physical
compilation for its sharp bound in $N$.

## 8. How much local abbreviation survives?

The hard instances can be fixed **before** choosing the abbreviation
budget. Let $M=N$ in Theorem A or $M=f$ in Theorem B. Allow extra
Boolean names for arbitrary functions of at most $s$ original Boolean
variables and include their truth-table definitions. All such names
can be available simultaneously. For each fixed $s$ the lower bound
remains $2^{\Omega(\sqrt M)}$ distinct PCR monomials. Even for

$$
1\le s=o\left(\frac{\log\log M}{\log\log\log M}\right)
$$

the lower bound is $2^{M^{1/2-o(1)}}$. For example one can take
$s=\lfloor\sqrt{\log\log M}\rfloor$ for sufficiently large $M$.
This allows arbitrary choices of the original bits in each group,
with no geometric restriction. It includes fixed bounded fan-in and
bounded depth definitions by flattening their dependencies. It puts
no lower bound on unrestricted extension rules.

**Tracking constants.** The new edge support bound can be taken as
$K=K_0s$ with $K_0$ fixed. The new axiom arity is $a=O(s+1)$ and
the local correctness condition holds identically for definition
axioms. The fixed-$s$ claim follows at once. For growing $s$ use the
same proof with $\tau_i=b_i=\eta_i$ and

$$
\eta_K=\frac{h}{1000K^2},\qquad
\lambda_i=\frac{\eta_i^{K+1}}{2C(4\Delta p)^K},\qquad
\eta_{i-1}=\frac{\lambda_i}{8K(K+1)\log p}\quad(i>1),
\qquad \delta=\lambda_1/8 .
$$

These decrease as we move to earlier stages, meeting Section 4's
inequalities. With $h,\Delta,p$ fixed, $\log C=O(K+\log(K+1))$,
so $\log(1/\eta_{i-1})$ is at most $(K+1)\log(1/\eta_i)$ plus
$O(K+\log(K+1))$. Iterating gives

$$
\log(1/\delta)=O\big((K+1)^K\log(K+2)\big).
$$

Since $M=O(n^2)$, the allowed growth gives $K\log(K+1)=o(\log\log n)$.
Hence $\log(1/\delta)=(\log n)^{o(1)}$ for growing $K$, and
$\delta n=n^{1-o(1)}$. In particular the floors in Section 4
still retain at least half the intended sample size, since
$\tau_i n/C\ge 2\lambda_i n$. Also $(a+2)K=o(n)$, all scopes
fit, and at each stage the failure bound stays below one.
This proves the quantitative claim.

**An implication for proof lines.** The same two estimates hold
for the **number of lines** of $\mathrm{Res}(s)$ on the original
forbidden-tuple CNFs over their own variables, with the rules of
[Segerlind, Buss and Impagliazzo, Definition 2.1](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/resK/resKSIAM.pdf).
Here a line is a disjunction of terms of at most $s$ literals.
Give each such term $T=\bigwedge_i \ell_i$ a name $y_T$, using
the literal itself for singletons. Include the local defining clauses
$\neg y_T\vee\ell_i$ and $y_T\vee\bigvee_i\neg\ell_i$. These
axioms satisfy exactly the same support hypothesis. If a convention
identifies the empty conjunction with true or a contradictory term
with false, use a constant name with the corresponding unit axiom.

After replacing terms by names, subsumption is weakening.
Conjunction introduction resolves $A\vee\ell_i$ for each $i$
against the long defining clause to give $A\vee y_T$.
Elimination uses a short defining clause. For cut, resolve
$B\vee\bigvee_i\neg\ell_i$ with the short clauses to obtain
$B\vee\neg y_T$, then resolve against $A\vee y_T$. Identical
literals can be collected and tautologies handled by the Boolean
axioms. This simulates the lines by resolution and then by PCR
as in Section 6. The number of possible terms, hence the overhead
in monomials per line, is at most $M^{O(s)}$ because both initial
encodings have $O(M)$ bits on these families. Its logarithm is
negligible in both estimates. No analogous line-count conversion
has been assumed for general polynomial lines.

## 9. Reproduction and scope

Run from the root of this revision with assertions enabled.
The checks used Python 3.12.14 and NetworkX 3.7.

~~~sh
python3 research/parity/local_size_checks.py
python3 research/parity/pc_local.py
python3 research/parity/integration.py
~~~

The expected finite checks follow.

* For each of mod 2 and mod 3 the first script enumerates all
  assignments on two triangles joined by a bridge. For 52 scopes
  having a giant it compares the cut tests to the projections
  with every possible defect in that giant. It checks 393 nested
  projections, including uniform fiber counts, and 37 product
  tests per prime. In $\mathbb F_7$ it compares the character
  phases to direct evaluations for 393 and 1,504 labels respectively.
  The examples also exhibit the failure of unqualified independence.
* Take cycle edges $i\to i+1\pmod{13}$, one extra edge $5\to0$
  and unit vertex charges. The product $M$ of all vertex indicators
  is identically zero since $13$ is nonzero modulo both primes, yet
  the constant one tree is locally valid. For the additional factor
  $X=[x_0=0]$ query $x_1$ first. If $x_1=1$, return one since
  every legal extension to edge 0 satisfies row 1. Otherwise query
  $x_0$ too and return zero. Either $X$ or row 1 is then fully
  exposed and false. Thus the tree for $MX$ computes $[x_1=1]$.
  With edge 4 restricted, all scopes used here have a giant.
  Even after deleting edges $0,\ldots,4$ and any one star, at least
  eight vertices on the nine-cycle through the chord remain connected.
  This extra edge matters because deleting $4,10,11$ on the unchorded
  cycle leaves components of sizes 6, 6 and 1. The checker verifies
  the leaf conditions by enumerating every possible defect in the
  giant. The two functions $[x_1=1]$ and $[x_0=0]$ differ on the
  full cube, but their restricted images agree under all 64 and 729 tested
  restriction/shift pairs. A deliberately incorrect query value
  breaks the identity. Both tiny graph tests use particular scopes
  with a giant beyond the conservative asymptotic cutoff. They check
  local identities, **not** a finite instance of the size bound.
* The script builds signed windows directly. It invokes the separate
  table-join checker from Note 23 to try both pivots and eliminate
  hidden bits. All eight signed disks (66 bits, 134 windows each)
  and the entire swap (567 bits, 1,178 windows) give the prescribed
  boundary tables. The swap has four admitted rows. On 32 closed
  $K_4$ tests the edge-bit relations and projected windows agree,
  with 20 SAT and 12 UNSAT. Walsh coefficients, the pair and raw
  graphs, and on closed cases the mixer incidences are checked too.
  For one disk and three junctions the reduced socket graph has
  3,456 rotation systems, two plane, with minimum cover three.
* At the network level the checker constructs the full cubic graphs,
  traces their faces using explicit rotations, checks bridges,
  articulation points and junction cycles, then collapses each
  swap with the previously verified four-port table. It compares
  the resulting projected relation to direct source enumeration.
  A negative integer denotes a negated variable.

| Clauses | Swaps | Cubic vertices | $f$ | Source solutions |
|---|---:|---:|---:|---:|
| $(1,1,1)$ | 234 | 2,856 | 1,423 | 1 |
| $(1,1,1),(-1,-1,-1)$ | 1,008 | 12,192 | 6,085 | 0 |
| $(1,-2,3),(-1,2,2)$ | 1,044 | 12,624 | 6,299 | 5 |

The other scripts are the existing local arithmetic and routing
checks. They replay 132,858 local identities, 38 boundary rows
and 4,092 splitting evaluations, and the five physical controls
with 1, 2, 3, 0 and 1 lifts, up to 1,411,542 columns. The large
strip examples above were checked at network level only. We did
not construct their final weights or a large expander refutation.
The asymptotic results are mathematical arguments, without a Lean
formalization or a claim of priority in the literature.

Section 4 spends a stage for every possible remaining input and
its conditioning bound deteriorates rapidly. [Note 25](25-addressed-proofs.md)
gives an alternative using one restriction. With a further change
to the instances it treats names with polynomially growing support,
at the cost of a weaker size bound. Even an efficient global
summation of the source charges can see an inconsistency that
these local proofs find expensive. Nothing here rules out a
different short proof system or decides P versus NP.
