# Local extensions on polynomially many bits

Note 25. Based on
[9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/9d6e7b81c7b970b779c25b8efdb96aa4e2dfc8cb).
[Finite checks](parity/address_checks.py) accompany the proofs.

## 1. What changes

How much can a refutation gain by naming functions of the input
bits? We let each function read a polynomial number of bits at
arbitrary positions. We also allow every polynomial identity
valid within one permitted group of bits as an initial equation.
The cost of discovering such identities is ignored.

This extends the small-support result in
[Note 24, Section 8](24-local-proof-size.md#8-how-much-local-abbreviation-survives).
Two ideas give a superpolynomial bound in the new model. The first
is to construct all the decision trees for a proposed proof before
sampling a single restriction. The second is to route each source
bit through a bank of lanes. The routing circuit is part of the
fixed instance. The proof of the lower bound chooses addresses
after inspecting a proposed refutation.

**Theorem 1.** Fix $0<\epsilon<1/2$. There are infinite families
of unsatisfiable instances in each row below. Use the indicated size
$M$ and allowed support $s$ (round down). On each family, over
**every** field, the system in Section 2 needs at least

$$
\exp\!\big(\Omega_\epsilon((\log M)^{3/2})\big)
= M^{\Omega_\epsilon(\sqrt{\log M})}
$$

distinct formal monomials in any refutation.

| Instance and encoding | $M$ | $s$ |
|---|---|---|
| Width-at-most-three CNF, forbidden tuples | variables plus clauses | $M^{1-\epsilon}$ |
| Alternating weights, local carry or guarded tables | columns $N$ | $N^{1/2-\epsilon}$ |
| Mixed planar leaf windows (Appendix A), with or without private pivots | minimum field-face cover $f$ | $f^{1/2-\epsilon}$ |

The physical family of [Note 13](13-guarded-parity.md) has even
$N$, target $2(2^N-1)/3$ and one selector cycle of distinct two-bit weights
strictly below the target, a planar bipartite subcubic union with
the numerical path and common edges forming a matching. The window
claim concerns the recovered local tests, with $f$ minimized over
embeddings of the pair graph. The two compilations are separate.
In the physical row use either the selector and carry tables,
including both outside pins, of [Note 16](16-polynomial-calculus.md),
or the [local guarded tables](13-guarded-parity.md#start-from-the-guarded-equations).
Evaluate parity as a Boolean function before encoding a table over
an arbitrary coefficient field.

The instances depend on $\epsilon$, but are fixed before the choice
of field, local functions or proof. For example, on an appropriate
physical family we allow arbitrary functions of $N^{0.49}$ original
bits each. This is an asymptotic example. With the parameters in Section 6
it uses at least $n^{200}$ lanes per variable for an $n$-vertex
source graph. The displayed lower bound is superpolynomial and
weaker than a bound exponential in a positive power of $N$.

**A stronger trade-off.** Write $n$ for the number of vertices of
the source expander used below. Fix any constant $D$. If at most
$M^D$ groups of at most $s$ bits each suffice for the extra axioms
in the proof, the bound improves to $\exp(\Omega_{\epsilon,D}(n))$.
The groups may depend on the proof, overlap and support arbitrarily
many names. Here $n\ge M^{c_\epsilon}$ for some $c_\epsilon>0$
for large instances. In particular this applies to adding any
polynomial-size bank of local gates with just their definitions,
Boolean and complement axioms, and even all the individual groups'
local consequences. With unrestricted choice of groups, the
first bound follows by extracting a linear basis of the used axioms.

Section 8 also gives an obstruction at the same logarithmic scale
to reducing all the relevant variable supports by this particular
address substitution. It is not a matching upper bound on proofs.

**Corollary 2.** On the corresponding forbidden-tuple CNFs the
first bound also holds for the number of lines of $\mathrm{Res}(s)$
with the four rules specified in Section 7. As usual for PCR, our
monomial bound alone gives no such lower bound on PCR line count.

## 2. The proof system and the support that matters

Use explicit polynomial calculus with resolution (PCR), following
[Alekhnovich, Ben-Sasson, Razborov and Wigderson, Section 4.1](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/ABRA01/ABRA01.pdf#page=17).
Each line asserts $P=0$. Use Boolean axioms $x^2-x=0$ and formal
complement variables with $x+\bar x-1=0$. Each forbidden tuple
gives the equation setting its indicator monomial to zero, using
$x$ for a one and $\bar x$ for a zero. The final line is $1=0$.

Allow formal names for arbitrary Boolean functions of at most
$s$ original bits of the target encoding. Fix each name's meaning and declared
set of input bits throughout a proof. A literal and its formal
complement refer to the same set. Names have Boolean values.

In addition to the usual original table axioms, allow the following
**initial equations**. Choose a group $B$ of at most $s$ original
bits. On these bits and names whose declared inputs are contained
in $B$, use any explicit polynomial equation true for every
assignment to $B$ satisfying the original tables contained in $B$,
evaluating each name as declared. This includes definitional
identities, truth-table clauses and Boolean and complement equations.
For a gate defined in terms of other gates, one group must contain
the original inputs used throughout that definition. For example,
binary gates through depth $d$ have such groups of size at most
$2^d$ if inputs have depth zero. For the trade-off, count groups for
the added axioms, including Boolean axioms for added names. Original
Boolean and complement axioms are free of this count.

This is a deliberately generous initial axiom convention. Recognizing
all such axioms need not be efficient. Subsequent inferences are only
linear combinations and multiplication by one formal variable in the
ordinary polynomial ring. In particular the group rule cannot use
previous proof lines as new premises. No semantic simplification of
high-degree products is allowed. The measure is the number of distinct
monomials in the union of the supports of all the explicit lines.
No bound on the number of names in one axiom or its degree is required.

Here is a useful observation about this measure. If a proof has $S$
distinct monomials, the vector space of its lines has dimension at
most $S$. Among the actual added axioms used choose a linear basis
of their span. This needs at most $S$ groups. It suffices to make the
basis axioms map to zero under the **same linear map on the proof's
monomials**. Then every used added axiom maps to zero. A name absent
from those basis axioms can be assigned a constant in the lower-bound
argument, with the opposite value for its complement. This does not
change any selected axiom. We do not infer that the declared functions
of the omitted names were constant. We only need a map annihilating
the selected equations. This is why even a single very long monomial
does not force us to pay for every name written in it.

## 3. One restriction, chosen after the trees

We state explicitly the quantitative improvement used later.

**Lemma 3.** Use the expander and inconsistent prime-modulus incidence
system defined below.
Suppose each formal variable has a bit table on at most $K$ source
edges. In each axiom to be checked, the **union** of table supports
uses at most $K$ edges and the substituted axiom vanishes on legal
assignments there. A spanning set of the axioms suffices. For some
$c>0$ depending only on the fixed expansion, degree and prime,
if $1\le K\le c\sqrt{\log n}$ then at least $\exp(n^{2/3})$
distinct monomials are needed for large $n$, over any field of
characteristic different from the prime. For bounded $K$ the bound
is $\exp(\Omega(n))$.

The proof uses the preselection of branches in
[Segerlind, Buss and Impagliazzo, Theorem 3.3](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/resK/resKSIAM.pdf#page=5).
Here the underlying values lie in legal affine projections and the
trees have to respect that legality. We supply the details.

### Local facts

Let $G$ be a connected loopless multigraph on $n\ge2$ vertices
with an orientation. Edge expansion at least $h$ means that at least
$h|X|$ edges leave each vertex set $X$ of size at most $n/2$,
ignoring directions and counting multiplicities.
Let $B_0$ be its oriented incidence matrix,
$\Delta$ a degree bound, $0<h\le1$ its edge expansion lower bound,
$p$ the prime, and $b$ a charge vector of nonzero total modulo $p$.
Here $h,\Delta,p$ are fixed. The system $B_0x=b$ over $\mathbb F_p$
is inconsistent by summing its rows. Write $H=\lfloor hn/16\rfloor$.
For a set $U$ of at most $H$ edges,
deletion leaves a unique component on more than half the vertices.
Otherwise summing all component cut bounds would give $hn\le2|U|$.
Correct the imbalance at any vertex of this giant, solve the
corrected incidence equations, and project to $U$, obtaining $A(U)$.
These are exactly the assignments satisfying the cut sums of the
other components, by elimination on a spanning tree per component.
Specifically, each residual component has a solution if its
remaining charges sum to zero. The corrected total supplies the
giant's equation, independently of the correcting vertex. Call
an assignment on $U$ legal if it lies in $A(U)$.
A fully exposed vertex satisfies its original equation. Nested legal
sets project onto one another with uniform fibers by choosing the
same correcting vertex and using affinity.

Among $m$ disjoint nonempty edge blocks of size at most $K$, greedily
select at least $m/C$ blocks at pairwise endpoint distance greater
than $2r+1$, where

$$
r=\lceil K/h\rceil+1,\qquad
C=1+2K\Delta\sum_{j=0}^{2r+1}\Delta^j .
$$

Indeed each removed block uses a different edge near the selected
block. For such separated blocks whose union fits in $H$, the legal
projection is the product of the individual ones. If a small
component has boundary touching $j\ge2$ of the blocks, it contains
$j$ disjoint radius-$r$ balls around respective boundary endpoints,
each of size at least $r+1$ by connectivity. Its cut then has more
than $jK$ edges. Thus every small component's cut is already tested
in one block alone, proving the product assertion.

### Constructing the trees without sampling

Use natural logarithms. Put

$$
\beta=h/128,\quad \theta=\beta/(4\Delta),\quad
\alpha=(\theta/p)^K/C,\quad
\tau_K=h/(1000K),\quad
\tau_{i-1}=\frac{\alpha\tau_i}{8K\log p}\quad(i=K,\dots,2).
$$

For every monomial build a tree on source edge values. Treat its
factors as bit tests. At each path ignore illegal settings. A fully
exposed false factor closes the path at zero. Drop factors forced
true on every legal extension of the path to their individual
scopes. With no remaining factors return one. Use the constant one
tree for the empty product.

At stage $i=1,\ldots,K$ the remaining factors have at most
$K-i+1$ unknown edges each. For each such factor fix a falsifying
setting on its nonempty unknown part legal together with the path.
Take a maximal collection of pairwise disjoint unknown parts.

* With fewer than $\tau_i n$ parts, query their union, costing
  less than $K\tau_i n$ in depth. Every remaining unknown part
  loses at least one edge. Continue on every branch, processing
  the final fully assigned factors after stage $K$.
* Otherwise select at least $\tau_i n/C$ separated parts from
  that collection. Record their falsifying patterns and mark the
  path as a pending zero leaf. Stop there. There is no random
  choice of restriction yet.

At stage $i$ the earlier depth $d_i$ is at most
$Kn\sum_{j<i}\tau_j$, hence $d_i\log p\le\alpha\tau_i n/4$.
The ratio of successive thresholds backwards is less than $1/2$.
Total depth $d$ is at most $2Kn\tau_K$. Each factor's possible
falsifier depends on its path alone. The pending leaves,
including all their patterns, are fixed before any sampling.

### One simultaneous hit

Include each source edge in $T$ independently with probability
$\theta$. Abort if $|T|>\beta n$, with probability at most $1/4$
by expectation. Otherwise choose $\rho$ uniformly in $A(T)$.
For a fixed pending leaf, conditional on the selected set $T$
of allowed size, its recorded parts fully included in $T$ have
independent uniform legal values by projection and separation.
Each recorded pattern belongs to the corresponding legal set
by projection from its path. Each fully included part therefore
hits with probability at least $p^{-K}$. No compatibility with
the path is imposed on the random draw.

Average the bound for a miss over the independent inclusions of
the disjoint parts, dropping the non-abort indicator only from
the upper bound. This gives

$$
\Pr[\text{no abort and miss on this leaf}]
\le (1-(\theta/p)^K)^{\tau_i n/C}
\le \exp(-\alpha\tau_i n).
$$

We even ask for a hit on paths that may later become inconsistent.
All the hit requirements were fixed before this one draw, so
there are no earlier restriction values to condition on.

For $S$ distinct monomials, at most $S p^{d_i}$ paths can be
pending at stage $i$. With $\delta=\alpha\tau_1/4$ and
$S<\exp(\delta n)$, the probability of some miss without abort
is at most $K\exp(-\alpha\tau_1 n/2)$. In fact

$$
\log(1/\delta)=\log(4/\tau_K)+K\log(1/\alpha)
                  +(K-1)\log(8K\log p)=O(K^2),
$$

since $\log C=O(K)$. For $K\le c\sqrt{\log n}$ with $c$ small
enough, $\delta n\ge n^{2/3}$. Thus there exists one non-aborting
draw hitting all pending leaves. On every path consistent with
$\rho$, a hit fixes a whole false factor together with the path.
Previous one verdicts persist by projection. Ignore inconsistent
paths and prune fixed queries. For large $n$, $|T|+2d+2K\le H$.
On a legal combined setting of $T$ and a path consistent with
$\rho$, a zero leaf has a fully assigned false factor. At a one
leaf each factor is true on every legal extension to its own
scope, tested separately. The empty product has a one-leaf tree.
Complete the trees arbitrarily on inconsistent branches.

### Why this suffices for arbitrary axiom arity

We use small-support relations inspired by
[Buss, Grigoriev, Impagliazzo and Pitassi, Sections 6–7](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/lineargaps/journalfinal.pdf).
Write $X^*$ for the bit table of a formal variable $X$.
Adjoin a primitive $p$-th root $\zeta$ to the coefficient field.
On characters $\chi_y(x)=\zeta^{y\cdot x}$ with support at most $H$,
use one basis vector per equivalence class, with the relations

$$
[\chi_y]=\zeta^{u\cdot b}[\chi_z]\quad
\text{if }y-z=B_0^\top u,\quad |\operatorname{supp}u|<n/2.
$$

The small witness is unique since the kernel consists of constants.
By the cut of its support it has size at most $2H/h$, so two such
witnesses add to one of size less than $n/2$. This gives consistent
phases and transitivity. On a common edge scope $U$ of size at most
$H$, a function maps to zero exactly when it vanishes on $A(U)$.
Indeed the annihilator of the projected incidence kernel consists
of gradients supported on $U$. Normalize the potential to zero
on the giant, so its support is small and the phase uses the
original charges. The other character classes restrict independently
by finite Fourier inversion since the characteristic differs from
$p$. For sums on different scopes, multiplication by a character
preserves a zero image whenever all shifted labels fit, as it
preserves the displayed relations and phases.

Map a monomial $P$ to $[I_\rho T_P]$, using the restriction indicator
and the sum of indicators of the tree's one paths. Extend linearly.
For a checked axiom compare each tree to the actual product on
each path plus the restriction and the axiom's **joint** edge
support. This costs $|T|+d+K$, regardless of how many formal
variables occur. Their difference vanishes on the legal projection
after multiplying by the path and restriction indicators. Thus
the checked axiom maps to zero, and so does their linear span.

For multiplication by $X$, overlay the trees for $P$ and $PX$
and include the support of $X^*$. On every legal joint path with
the restriction, a one verdict for $PX$ forces $X^*=1$ and excludes
a fully exposed false factor of $P$. Conversely, if $T_P=X^*=1$,
a zero verdict for $PX$ would expose a false factor. For a factor
of $P$, project to the first path, restriction and just that factor
to contradict its one verdict. Hence

$$
[I_\rho T_{PX}]=[I_\rho T_P X^*].
$$

This costs at most $|T|+2d+K$ per comparison. Formal multiplication
by a variable is injective on monomials, so every pair needed for
that step occurs in the proof. Expand $X^*$ in characters and use
the shift property to preserve zero. Linear combinations preserve
zero and the constant maps to $[I_\rho]\ne0$ by legality. This proves
Lemma 3.

**Consequence without routing.** Apply the physical and window
compilers of Section 5 directly to $\Phi_n$ below. A group of $s$
original target bits needs only $O(s)$ source edges. All original
tables are valid on their legal projections. Therefore every local
identity from Section 2 is true on the legal projection for its
whole group. With $s$ at most a sufficiently small constant times
$\sqrt{\log M}$, Lemma 3 gives $\exp(\Omega(M^{1/3}))$ distinct
monomials, using $M=O(n^2)$. The following routing construction
lets us admit much larger groups.

## 4. Hiding a bit among lanes

### An inconsistent source shared by all fields

For completeness, suitable graphs exist for every large $n$.
Take 20 independent uniform permutations of the vertices, draw
an arc from each vertex to its image for each permutation and drop
loops. If a set of $x\le n/2$ vertices has fewer than $x$ outgoing
arcs, at least $19x$ of its $20x$ images stay inside. For specified
positions this has probability at most $(x/n)^{19x}$ by sampling
without replacement in each permutation. For a fixed size $x\ge1$
the union bound is
$\binom nx\binom{20x}x(x/n)^{19x}\le[20e^2(x/n)^{18}]^x$.
Summing gives less than one. Thus we can take $h=1$. Duplicate
each nonloop edge once with the same orientation. The degree is
at most 80 and there are between $n-1$ and $20n$ pairs. The
duplication is used in Section 8.

On this graph take a unit charge at one vertex, separately modulo 2
and modulo 3. Use a separate Boolean indicator for each edge residue
in each system. Require exactly one per edge and exclude illegal
tuples at each vertex by clauses forbidding the corresponding
simultaneous indicators. Guard **every** clause of the first system
by adding a new switch literal and every clause of the second by
adding its negation. Either switch value activates an inconsistency.
Split wide clauses by a chain as in
[Note 16](16-polynomial-calculus.md#a-hard-source-in-characteristic-two),
recording all-false prefixes. This yields a width-at-most-three
formula $\Phi_n$ with $O(n)$ variables and clauses, since the width
before splitting was bounded by a constant.

For any coefficient field choose a prime among 2 and 3 distinct
from its characteristic, activate that system, set inactive
indicators to constants and compute all links from their prefixes.
Each active indicator tests its own edge. Each variable of $\Phi_n$
is thus a table on at most a fixed $K_0$ source edges and each
clause holds on its legal projection. A whole star can be added
to check a vertex clause, then projected out.

### Routing the data

The following transformation works for any CNF of nonempty clauses
of length at most three. Give every variable $i$ and every clause
$j$ a separate address $A_i$ and $B_j$ of $d$ Boolean bits. Let
$L=2^d$. Use a bank of $L$ bits $Y_{i,l}$ for variable $i$.
The intended original bit is $Y_{i,A_i}$. **Do not introduce a
variable for that lookup.**

For each occurrence of $i$ in $j$, start from the whole bank and
use $d$ stages. At stage $t$ (zero-based, low bit first), compute
the control $c=A_i[t]\oplus B_j[t]$. Each output at lane $l$ copies
the previous lane $l$ if $c=0$ and $l\oplus 2^t$ otherwise. Encode
the XOR by its four forbidden triples. For inputs $x,y$ and output
$z$, the conditional copy uses

$$
(c\vee\neg x\vee z),\ (c\vee x\vee\neg z),\quad
(\neg c\vee\neg y\vee z),\ (\neg c\vee y\vee\neg z).
$$

For each lane of the clause form the flag $[B_j=l]$ by signed
address bits and binary AND gates. Require the original disjunction
on its incoming bits at that lane, with the original signs, if
the flag is true. With three literals use a binary OR gate on the
first two and a final clause on the negated flag, that output and
the last literal. Encode binary gates by their four truth-table
clauses. All new names count as original bits of the resulting
CNF. In particular a proof can read controls, interior lanes and
flags directly.

The composed permutation takes lane $A_i$ to $B_j$. Every solution
therefore projects to an original solution by reading $Y_{i,A_i}$.
Conversely use any addresses, put original values on their addressed
lanes and choose other data arbitrarily. Computing the gates gives
a satisfying extension for any original solution. For the proof
argument **fix all inactive data to zero**. A value at any stage
of an occurrence is now constant zero except at the single lane

$$
\ell_t=(A_i\ \text{with its low }t\text{ bits replaced by those of }B_j)
\qquad (0\le t\le d).
$$

At that lane it is the original source bit. There is no need to
evaluate long chains recursively in the source substitution.
Control and flag bits are constants for fixed addresses. The OR
gate on signed literals can depend on two incoming values. At
inactive lanes its value is constant, possibly one. All lifted
clauses hold on legal projections by their gate identities or the
corresponding original clause. For the latter, enlarge the scope
to include all original literal supports, then use projection as
above. The whole formula has size $O(n L d)$.

## 5. What can one group see?

Pass to any of the three target encodings in Theorem 1. We need
two properties of the transfer from the lifted CNF.

1. Each target bit is a fixed table of at most $D_0$ lifted bits.
   This dependency list is independent of the address **values**.
2. For every fixed choice of addresses the transferred local
   relations are valid on legal projections of their supports.

For the first row the transfer is the identity. For the second,
use the bounded local witness audit in
[Note 16](16-polynomial-calculus.md#the-physical-compiler-has-bounded-local-witness-support)
for the [Note 13 compiler](13-guarded-parity.md#transfer-to-all-promises-at-once). A selector, slack
or companion reads one clause or less. Cubic copies carry the
original bits, the pin chain uses constants and a private bit
reads one retained triple. Swaps and crossings transport original
port values and the matching replacement uses four old ports.
The guard discrepancy is a Boolean XOR. All routing is computed
from the instance, independently of any valuation. The third row
uses Appendix A below. Connect components by tautologies if
necessary. First-true selectors and slacks read one clause,
junctions copy a signal, and a swap reads two original signals.
The signed disks and private pivots use bounded tables of their
own ports. Finitely many such substitutions compose to give
$D_0$. An axiom that needs a bounded number of preceding relations
can be checked on the union of their supports and then projected.
All these bounded unions fit for large $n$. The compiler sizes give

$$
M=O(n L d)\ \text{for CNF},\qquad
M=O((n L d)^2)\ \text{for columns or faces}.
$$

Now choose all addresses independently and uniformly. Each target
bit has a list of at most $2D_0$ possible **occurrence tests** for
dependence on original variables, obtained by unpacking its lifted
inputs. An input bank cell tests $A_i=l$. An intermediate or final
cell tests $\ell_t=l$ for that occurrence. An OR cell contributes
at most two such tests. A dependence is possible only when the
corresponding test succeeds. Each event has probability $1/L$,
since the selected address bits come from independent uniform
addresses. Tests can be highly correlated.

For a fixed group of at most $s$ target bits, let $Z$ count the
**distinct variables of $\Phi_n$ before lifting** with a successful
test. If $Z\ge3r$,
pick one successful test per such variable. At most three selected
tests can use any single clause address because the clause length
is at most three. Keep one per clause and all tests involving only
a variable address. This leaves at least $r$ tests with pairwise
disjoint address inputs. This reasoning allows arbitrary occurrence
degree of a variable and repeated literals. Taking a union bound
over all candidate independent sublists gives

$$
\Pr[Z\ge3r]\le \binom{2D_0s}{r}L^{-r}
               \le (2D_0 s/L)^r .
$$

One can equally retain the formal incidence label for an output
whose lane now depends only on the clause address. Dependence on
the actual source value still belongs to the corresponding original
variable. No independence between different groups is used.

For each group with $Z<3r$ the joint source support of all its
bits has at most $3rK_0$ edges. Every function named on any subset
of this group is a table on that same edge set. Every checked local
identity holds on its legal projection because the original factors
contained in the group hold there simultaneously by projection.
If the identity itself uses fewer edges, extend to the group first.
This establishes the union-of-supports hypothesis of Lemma 3.

## 6. Choosing the parameters and completing the proof

Take $b_*=\lceil 2/\epsilon\rceil$ and
$d=\lceil b_*\log_2 n\rceil$. Then $n^{b_*}\le L<2n^{b_*}$.
Use a constant $A_\epsilon$ with $M\le n^{A_\epsilon}$, for instance
$A_\epsilon=2b_*+4$ for large $n$. In every row of Theorem 1,

$$
\frac{2D_0s}{L}
\le O_\epsilon\!\left(n^{1-\epsilon(1+b_*)}
                            (\log n)^{1-\epsilon}\right)
\le n^{-1/2}.
$$

Indeed the two quadratic compilations have the stronger exponent
$1-2\epsilon$ on $nLd$ in the bound on $s$. Also $M$ tends to
infinity since the lifted clauses are retained at least linearly
by these constructions.

For a proof covered by $M^D$ groups, choose an integer
$r>2DA_\epsilon+2$. With positive probability all these groups
have $Z<3r$. Use these addresses and constant $K$ in Lemma 3,
increasing it as necessary to cover original constant-scope axioms.
This gives the stronger trade-off.

For the unrestricted bound fix a prime as in Section 4. Suppose a
proof uses $S$ distinct monomials. Take the at most $S$ groups of
its basis axioms as in Section 2. With the constant $c$ of Lemma 3,
take

$$
r=\left\lfloor \frac{c\sqrt{\log n}}{6K_0}\right\rfloor .
$$

Suppose $S<n^{r/4}$. The probability that even one chosen group
has $Z\ge3r$ is at most $S n^{-r/2}<1$. Fix successful addresses.
Give names used by the basis their declared functions on the
substituted inputs. This is a common substitution even when a name
occurs in different groups, since each group contains its declared
inputs. Give all other new names constants, respecting complements.
Every original bit has support at most $2D_0K_0$ irrespective of
the draw. The union per original axiom is bounded by a fixed constant
as well. Thus the maximum of these constants and $3rK_0$ is at most
$c\sqrt{\log n}$ for large $n$. All selected axioms pass Lemma 3.
It implies $S\ge\exp(n^{2/3})$, contradicting $S<n^{r/4}$ for large
$n$. Hence

$$
S\ge n^{r/4}=\exp(\Omega((\log n)^{3/2}))
            \ge \exp(\Omega_\epsilon((\log M)^{3/2})).
$$

The choice of addresses depends on the hypothetical proof. All
address variables and all lane constraints are present in the
single instance fixed earlier. No sampling is used to generate
a different instance after seeing the proof. Only two possible
primes are needed, so the smaller of their constants suffices.
This proves Theorem 1.

For example, the physical bound excludes polynomial monomial
refutations even when gates of fan-in two and depth at most
$\lfloor(1/2-\epsilon)\log_2 N\rfloor$ may be named with
their local definitions. Their original support can be as large
as $2^d$ at depth $d$. This is a restriction on the dependence
of the **abbreviations**, not on the number of inference steps.

## 7. Counting lines for a particular resolution system

Use exactly [Segerlind, Buss and Impagliazzo, Definition 2.1](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/resK/resKSIAM.pdf#page=4)
on the original variables. A line is a disjunction of terms of at
most $s$ literals, starting from clauses. Subsumption adds a literal.
AND introduction from the lines $A\vee\ell_i$ gives
$A\vee\bigwedge_i\ell_i$. AND elimination replaces a conjunction
by one constituent. Cut on $\bigwedge_i\ell_i$ and its disjunctive
negation removes the cut expressions and joins the contexts.

In an $R$-line proof at most $R$ distinct nonsingleton terms can
appear. Indeed only AND introduction creates such a term, one
at a time. This bound matters here because the estimate $M^{O(s)}$
on **all possible** terms would be too costly.
For each encountered term give its conjunction a name $y$ with
local defining clauses

$$
\neg y\vee\ell_i,\qquad y\vee\bigvee_i\neg\ell_i .
$$

These axioms are permitted by Section 2. Singleton terms remain
literals. A constant, if included, can use a fixed name and a unit
axiom. After replacing the conjunctions by names, introduction
uses the long clause and successive resolutions against the
premises. Elimination uses the corresponding short clause. For
cut resolve the disjunctive side with the short clauses to obtain
the negated name in its context, then resolve against the first
side. Collect repetitions. If a desired pivot also occurs in the
context, weakening restores the context after resolving. Tautologies
are permitted as Boolean identities or derived by weakening a
complement tautology. This costs a polynomial in $M+R$ since there
are only $O(M+R)$ distinct terms in these proofs and $s\le M$.

Finally use the PCR simulation of resolution. Represent a clause
by the product of its falsifying literals. For parents with opposite
pivot literals, multiply by missing factors to form $Px$ and
$P\bar x$ for the union product $P$, then subtract
$P(x+\bar x-1)$ from their sum. Weakening adds factors. This
takes polynomially many monomials per step. Consequently a proof
with $R$ lines would use at most $(M+R)^{O(1)}$ monomials in our
system. Theorem 1 proves Corollary 2. The line argument uses the
specified syntactic rules, in particular the bound on newly
introduced terms. It does not cover arbitrary semantic DNF rules.

## 8. Where simultaneous support reduction runs out

There is a specific limitation to taking a union bound over groups
in Section 6. We can force failure of the **simultaneous substitution**
at the same order of magnitude of $\log S$, even allowing the choice
of addresses after inspecting the groups.

**Proposition 4.** For any fixed $a>0$, set
$r=\lceil a\sqrt{\log n}\rceil$. One can prescribe
$\exp(\Theta_{a,\epsilon}((\log M)^{3/2}))$ local names, each a
conjunction on just $r$ original literals. For either chosen prime,
any addresses, and any legal fixing $\rho$ of at most $H/2$ source
edges, at least one of these names requires $r$ source edges in
a single table under the specified substitution. This is true even
if the table can choose different source edges from the ones used
in the conjunction. Agreement is required on legal extensions of
$\rho$ to the joint scope of the intended literals and the table.

**Proof.** Use the parallel pairs of Section 4. For each of the
two prime systems and each pair choose the indicator for residue
zero on its first edge. For each such indicator variable take all
$L$ input cells of its bank. In the CNF these are original bits.
In the physical instances a distinct original literal carries each
cell under the substitution. Indeed follow its occurrence in the
companion triple to the matched even column and a residual selector
at that endpoint. Subdivision, swaps and crossings preserve the
endpoint value and the final tile adds only a fixed sign. This is
also a guarded selector label. The distinctness argument of
[Note 13, Section on identifiable inputs](13-guarded-parity.md#a-source-whose-input-bits-remain-identifiable)
works for any number of inputs. In the windows one can use the
corresponding individual variable ring junctions.

For each prime, every set of $r$ pairs and every choice of one
cell per selected bank, include the conjunction of the corresponding
literals, undoing any fixed signs. With $m_0$ pairs this makes
$2\binom{m_0}{r}L^r$ indexed names, of the claimed order since
$\log M=\Theta_\epsilon(\log n)$. The group of each name has size
$r\le s$ for large $n$.

After choosing the prime and fixing $\rho$, choose $r$ pairs
untouched by its edge set. At most $H/2$ pairs were touched. Use
the name selecting the actual addressed cell of each. Its value
is one exactly when all $r$ selected first edges have value zero.
If a candidate table reads fewer than $r$ edges, some pair is
untouched by both the table and $\rho$. The scope combining
$\rho$, the table and all the selected pairs fits in $H$.
Extend $\rho$ legally there. On each pair we may add $t$ to its
first edge and subtract $t$ from its mate without changing any
vertex equation, even the corrected one. First make all selected
first edges zero. Next change only the pair missed by the table
to make its first edge one. The table sees identical values and
the conjunction changes. Reading the $r$ first edges suffices.
This proves the proposition.

Taking $a$ larger than the constant in Lemma 3 defeats a blanket
assignment of small tables to **all** these names. An indexed list
is not a proof. A proof might use only a few of the names, ignore
most definitions, exploit relations between the names or use a
different representation entirely. The proposition gives no general
upper bound and no impossibility result for other restrictions.

## 9. Reproduction and limits

Run these commands from the root of this revision.

~~~sh
python3 research/parity/address_checks.py
python3 research/parity/address_checks.py --physical
~~~

The ordinary checks use Python 3.12.14 with assertions enabled. The physical run
also uses NetworkX 3.7 and takes longer. It streams pairs of set-bit
positions for the exact weights. The decoder allocates arrays
indexed by physical column.

**Transformation.** For 36 formulas the checker considers 35,168
completions with arbitrary inactive data and compares the lifted
clauses with the original selected values. For 26 small instances
it also counts all Boolean solutions directly from the CNFs,
bypassing the gate evaluator. With inactive cells fixed to zero,
exhaustive flips test 104,960 predicted supports of individual
lifted variables. There are 256 strict overestimates from a
tautological disjunction and no missed dependencies.

**Correlations.** On two disjoint ternary clauses with four lanes,
enumerate all 65,536 choices of the eight addresses for each of
four groups. The first group takes the six incoming bits at lane
zero after the last stage. All six can be active together in 4,096
cases. The probability is $1/16$, whereas treating all six events as
independent would give $1/4096$. The checker compares the four
histograms with the bound in Section 5 for $r=1,2$.

**Single restriction.** On five triangles sharing a center,
expose the first two edges of each oriented triangle, with unit
charge at the intervening vertex. The last edge to the center is
always hidden. The center and the five end vertices stay connected.
Legal points on the exposed pairs have the form $(x_i,x_i+1)$
independently. The checker prepares trees with two stages and
small fixed thresholds and enumerates every fair inclusion mask
and full legal point on the ten exposed edges. It checks each
pending leaf's miss bound, and verifies that simultaneous hits
expose false factors. The successful draw counts are 11,832 of
32,768 for $p=2$ and 61,140 of 248,832 for $p=3$. The model
uses direct independence across petals and small illustrative
thresholds. It tests the probability and path arguments, without
claiming the asymptotic separation constants on this graph.

**Obstruction.** With eight doubled spokes, a hub of charge one
and zero charges at the leaves, the corrected solutions have
opposite edge values on every pair. Removing at most six edges
isolates at most three leaves, keeping a giant. For $r=L=2$ use
112 names. For all address choices and zero or one fixed edge,
the checker selects an addressed conjunction and exhibits a clash
for each possible one-edge support. It verifies 135,168 clashes
modulo 2 and 200,704 modulo 3.

**Final physical weights.** These are small controls of the
construction with $L=2$, using the public Note 13 compiler
and the decoder from Notes 17–18. The first formula is a positive
unit, the second adds a negative unit on the same variable.
The decoder receives $N$ and the final pairs with their endpoints
reversed. We check the matching count, parity, strictness, cycle,
and the two-page construction of the physical generator. We
enumerate assignments to the decoded signed CNF.

| Input | Lifted bits | Lifted clauses | Before drawing | Final columns | Decoded satisfying assignments |
|---|---:|---:|---:|---:|---:|
| $(x)$ | 7 | 14 | 19,128 | 16,421,394 | 8 |
| $(x)\land(\neg x)$ | 11 | 28 | 37,716 | 29,319,642 | 0 |

In the first case the two one-bit addresses and the inactive
data cell are free. The last column counts assignments of the
decoded formula. No enumeration of subsets of the final integers
or of complete proof spaces was performed. The physical examples
exercise the new lift and the old compilation together. They are
small controls outside the asymptotic hard family. The window
application rests on the composition proof in Appendix A. The
physical examples above use the other compilation.

**Scope.** These are mathematical proofs with finite checks.
No claim of bibliographic priority or formal verification is made.
The result limits explicitly represented proofs with the stated
support convention. It gives no unconditional time bound for
unrestricted decision, and no separation of P and NP. A further
question is whether one can bypass Section 8 by handling a small
number of poorly reduced factors differently in each proof line
while preserving the common linear invariant across all lines.

## Appendix A. The window transfer and the size of its face parameter

We need a local map from a signed CNF with $m$ clauses to
$O(m^2)$ windows, with $\Theta(m^2)$ faces needed to cover
the fields. Here is the full routing argument for the third row of
Theorem 1. We use the local identities and drawings of
[Note 23, Section 3](23-leaf-fields.md#3-building-a-quadratic-instance-with-isolated-fields).

### From clauses to a plane network

Pad nonempty clauses to three literals by repetition. Connect
incidence components by tautologies $(x\vee\neg x\vee y)$.
Count these in $m$. This costs at most linearly many clauses.
Each variable has a use, including every input cell of Section 4.
For each clause with literals $L_1,L_2,L_3$, impose

$$
E(u_1,u_2,u_3),\qquad E(u_i,\neg L_i,w_i)\quad(1\le i\le3),
$$

where $E$ requires exactly one true literal and all six new bits
are private. This selects a true literal. A local extension selects
the first one and sets $w_i=L_i-u_i$. Triple each constraint
without changing its names.

Each edge in the next graph carries a bit. Each vertex is either
a signed $E$ constraint or an equality junction. Make a separate
ring of junctions for each name, one junction per occurrence with
one spoke to the corresponding constraint. Every ring has at
least three junctions. Lay out the rings along the top of a strip,
with all $u_1$ names before all $u_2$ names. Place the $12m$
constraint vertices along the bottom grouped by clause. Realize
the permutation of the $36m$ spokes by adjacent swaps. Its inversion
count $X$ is at least $\binom m2$ since the $u_2$ of each earlier
clause precedes the $u_1$ of each later clause at the bottom, in
reverse order to the top. Also $X\le\binom{36m}2$.

For a swap with cyclic boundary $a,b,a',b'$ take three XOR gates
$t=a\oplus b$, $a'=t\oplus b$, $b'=a\oplus t$ in that order.
Each XOR $z=x\oplus y$ is the triangle
$E(x,A,B),E(y,B,C),E(\neg z,C,A)$. In input order $00,01,10,11$
the respective private triples $(A,B,C)$ are $010,100,001,000$,
forcing the stated output. Contract the three triangles to
$X_0,X_1,X_2$. Draw the hexagon
$X_0,J_b,X_1,J_t,X_2,J_a$ with chord $X_0J_t$, placing the
external ports at $J_a,J_b,X_1,X_2$. The $J$ vertices are
junctions. Expand each triangle with its required port order.
An output always equals the original signal at the opposite
port. Interior bits depend on two original signals regardless
of how many other swaps either signal traverses.

The resulting connected cubic graph $G_0$ has
$q=12m+9X$ constraint vertices and $j=36m+3X$ junctions.
It is simple. A spoke before routing has an alternative path
via a duplicate constraint, another incident name and the rings.
For any segment of a routed spoke follow the two remaining tails
and such an alternative path, using connected swap interiors.
This walk avoids that segment even if it revisits a swap. Ring
edges and swap interiors lie on cycles. Thus there are no bridges,
and deletion of one vertex leaves a connected graph, since
otherwise a component would have just one of its three attachments.

### From the network to windows

A window on signed bits has its own binary pivot $z$ and the
equation $\ell_1+\ell_2+\ell_3+z=h\bmod 3$. Use the mixed
clause disk of Note 23 at length two for every $E$ vertex.
A junction contributes one free bit. Each edge of $G_0$ becomes
one equality wire between the corresponding junctions or port
terminals $A_i$, including wires directly between disks.

At a disk use the sign of port $i$ on central terminal $F_i$
and outer terminal $U_i$, and the sign of port $i+1$ on $W_i$.
Keep $\neg Z_i$ in the outer triangle. Thus the central triangle
requires the three signed inputs to be not all equal. The three
outer triangles with pinned roots exclude two true literals at
once. Exactly the desired triples extend. Signs change the
triangle couplings and the corresponding subdivision tests by
the rule in Note 23. The equality wires themselves are unchanged.
All internal values are tables of at most the three incident
bits. On a valid window the private pivot is determined, and
any table can be completed arbitrarily off its legal inputs.

Both plane drawings of a disk up to cyclic port order are
available. The pair graph is the length-two subdivision of a
subcubic skeleton with the fields precisely at pendant leaves, by
the identities of Note 23. All free bits and all tests together
number $O(q+j)$. If one also compiles the windows into weights,
[Note 23, Section 6](23-leaf-fields.md#6-transfer-to-the-final-weights)
applies. Each junction has three distinct wires, and each port
has its own disk incidences. Triangle, pin and subdivision rows
distinguish the remaining bits as there. Signs do not change
incidence sets. All free bits have at least two window occurrences
and at least three uses in the split triples since every bit with
only two occurrences is third in both. The private pivots are
therefore recovered before the free bits. We count proof size
on the local window tables.

### Why $f$ grows in every embedding

Use the socket argument of
[Note 23, Section 4](23-leaf-fields.md#4-exactly-how-many-faces-are-needed).
Suppress subdivision paths and contract the triangles and the
split corners in an arbitrary embedding, keeping the pendant
branches. These operations and deletion of resulting loops can
only preserve or merge faces. Each disk reduces to a $K_4$ with
one socket on each rim edge. Removing the pendant at each socket
leaves a demand for one of its incident faces. Because deletion
of a vertex of $G_0$ leaves the exterior connected, the three
attachments of a disk are in the same local face, necessarily
the rim face. Its other three faces are internal and each meets
only one socket.

External faces correspond to the faces of an embedding of $G_0$.
Every face touching an $E$ vertex has a socket in the corresponding
sector. Group sockets by external face. Every such group requires
a distinct covering face because its alternative internal faces
serve no other group. By Euler's formula there are $2+(q+j)/2$
faces of $G_0$. A face avoiding all constraints uses at least
three junction corners, since $G_0$ is simple and bridgeless.
There are only $3j$ junction corners. Hence in every embedding

$$
f\ge 2+(q+j)/2-j=2+3X-12m.
$$

This suffices for large $m$. The upper bound follows by taking
one face per marked leaf. Thus $f=\Theta(m^2)$, proving the
size and incidence estimates used in Sections 5–8 without
needing an optimal embedding as input. For the sharper exact
minimum on this strip layout, see
[Note 24, Section 7](24-local-proof-size.md#the-minimum-face-count).
