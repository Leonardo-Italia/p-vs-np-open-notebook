# Witness parity on a planar alternating cycle with a shared matching

**Proof and reproducible checks.** Based on the [P vs NP Open Research Notebook at
1e1c480](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/1e1c48053d6e091b4731047eeb3c810b088f9409).
This note concerns the whole instance and its conditional counts.
A separate review checked the source bijection, the interfaces between
Notes 10–12, and the two representation arguments. None of these
three theorems is verified in Lean. The parsimony of the
[cubic source](#a-parsimonious-cubic-source-with-12c-clauses), from an
AND/NOT circuit or a signed CNF with clauses of one to three literals,
is; see [Lean coverage](#lean-coverage).

## Scalar parity and two representation questions

**Theorem 1 (one bit of output).** Deciding whether the number of
witnesses is odd is \(\oplus\mathrm P\)-complete under deterministic
polynomial-time many-one reductions. The reduction preserves the
*integer* count from signed 3-CNF, with \(O((n+m)^2)\) columns for
\(n\) variables and \(m\) clauses. The following promises hold together.

* \(N\) is even, with target \(T_N=2(2^N-1)/3\).
* The distinct weights \(2^i+2^j<T_N\) form one simple selector cycle
  through the columns \(0,\ldots,N-1\).
* Its simple union with the numerical path is planar, bipartite and
  subcubic. Their common edges form a matching.

Consequently a uniform polynomial-time reduction of this scalar parity
to polynomial-time linear algebra or Pfaffian evaluation would imply
\(\mathrm P=\oplus\mathrm P\) and \(\mathrm{NP}=\mathrm{RP}\).
These are implications. An unconditional exclusion of a polynomial-time
scalar algorithm would separate complexity classes.

**Theorem 2 (all settings of some pins).** Over every field of
characteristic two, there are promised instances on \(N=12r+6\)
columns, \(r\ge1\), with \(4r\) specified even labels whose complete
conditional parity table requires at least
\[
                         (343/243)^r
\]
summands of the principal-Pfaffian form defined below. The bound
allows arbitrary hidden vertices, independent binary basis changes,
and arbitrary port orders, separately for each summand. This is an
unconditional obstruction to one particular global representation.
The same instances have the easy scalar count \(2^r\).

**Theorem 3 (one marked edge per parameter).** Twelve labels
suffice for a counterexample to a single Pfaffian with one
rank-two alternating update per marker. The proof is a
48-versus-64 obstruction on triples and permits any constant
matrix size.

## Start from the guarded equations

Write \(N=2q\). Every internal numerical column must have a shared
neighbor or its degree would be four. A path matching covering the
interior of an even path either covers both ends or neither. The
highest edge exceeds the target, so the shared pairs are
\((2i-1,2i)\), \(1\le i<q\). Split the selector cycle into two
paths directed from 0 to \(N-1\). Both traverse each of their pairs
low-to-high by bipartiteness. An empty side is permitted.

Use \(s_0\) at the bottom, \(s_i\) for the outgoing selector of pair
\(i\), \(a_i\) for its incoming selector, and \(u,v\) for the two
terminal selectors. Each incoming selector is the preceding even
label on its path. Index the odd-by-even adjacency matrix \(A\) by
odd columns \(2i-1\) and even columns \(2j\). In the notation of
[Note 12, parity and guards](12-subcubic-alternating.md#parity-plus-a-selector-only-binary-formula)
the problem is to count, modulo two,
\[
 A s+\Delta h=\mathbf1,\quad
 h_0=h_q=0,\quad
 (\Delta h)_i=h_{i-1}+h_i,\quad
 s_i\Rightarrow\neg a_i,\quad h_i\Rightarrow a_i,\quad
 \neg(u\land v).
\]
The two implications apply for \(1\le i<q\). Arithmetic in the
display is over \(\mathbb F_2\).

Indeed define \(d_i=s_i+h_i\) and \(d_0=s_0\). The summands are
disjoint by the guards. The parity row gives
\(d_i=1+a_i+d_{i-1}\), and the guards give \(s_i=(1+a_i)d_i\)
and \(h_i=a_i d_i\). Writing \(c=d_{i-1}\) and \(b=s_i\), the
rows \((a_i,c,b,d_i)\) are
\[
                       0011,\quad 0100,\quad 1000,\quad 1101.
\]
The two physical equations are \(a_i+x+c=1+2e\) and
\(x+b+e=2d_i\) over the integers. They have exactly these rows,
with \(x=d_i\), \(e=a_i c\). At the top, parity and the last
guard give \(u+v+d_{q-1}=1\) over the integers. The bottom equation
identifies both initial selectors with \(s_0\). Conversely each
physical solution gives these same data, with its carries unique by
binary addition. In particular \(h\) is already determined by \(s\).
No witness multiplicity comes from scans, visit orders or embeddings.

For an elementary linear obstruction, the 12-column cycle \(B\)
below has three witnesses. On \((s_1,s_2)\) their restrictions
are \(01,10,00\), once each. The odd-fiber support of a single
system \(Lx+My=b\) as a function of pins \(x\) is empty or affine.
All nonempty fibers have size \(2^{\dim\ker M}\), and the feasible
\(x\)'s form an affine projection. This three-point support rules
out such a simultaneous description, even with arbitrary hidden
linear variables. It says little about algorithms free to recompute
a different system for each setting.

## A parsimonious cubic source with 12C clauses

For membership, guess one bit per weight and check the numerical sum.
For hardness use parity of the number of satisfying assignments of
signed CNF of width at most three. For the count-preserving source
steps see [Valiant, 1979, §3, Facts 1–2](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf).
Equivalently start with the polynomial-time predicate on a fixed
length witness in the definition of \(\oplus\mathrm P\). Unroll
its deterministic computation into a polynomial-size Boolean circuit
and constrain each gate output to equal its function of its inputs.
For example \(z=x\land y\) uses
\((\neg z\vee x),(\neg z\vee y),(z\vee\neg x\vee\neg y)\).
A NOT uses two clauses. Require the final output by a unit clause.
All gate bits are forced for each input, so this preserves counts.
Allow declared unused inputs. An empty clause, if present, can be
replaced by two conflicting units on a fresh variable.

**Positive triples.** Use \(E(x,y,z)\) for the equation
\(x+y+z=1\) over binary integers. Recall the first step of
[Note 11](11-planar-bipartite-alternating.md#a-conditional-square-root-running-time-boundary).
Begin with \(E(F,F,T)\), then \(E(x,\bar x,F)\) for each input.
The names \(\bar x\) denote positive companion variables. Pad each
nonempty short clause to length three by repeating the last literal.
For \(L_1\vee L_2\vee L_3\) introduce \(E(u_1,u_2,u_3)\), the
three triples \(E(u_i,\bar L_i,z_i)\) and, for \(j<i\), the three
triples \(E(u_i,L_j,w_{ij})\), all with private slack variables.
The chosen \(u_i\) must indicate the first true literal and then
every slack is forced. This gives \(C=1+n+7m\) triples. In particular
\(T\) occurs exactly once and is forced to one.

The subsequent cubic construction in Note 11 introduces a factor
\(2^{4C}\), which erases parity. We replace that step entirely.
The equality verifier is from [Moore and Robson, §3.2](https://arxiv.org/pdf/math/0003039).
The cyclic organization also occurs in
[Döcker, Dorn, Van Santvliet and Willger, §§3.1–3.2](https://arxiv.org/html/2611.31145v1#S3),
who give a different parsimonious construction with a clause partition.
Here the unused incidence of the forced true bit feeds one sequential
chain. The following proof requires no source counting-hardness
hypothesis for cubic formulas.

**Occurrence copies.** Make a separate variable \(x_p\) for each of
the \(3C\) occurrence positions \(p\), retaining the \(C\) triples
on the copies. For each original variable order its positions
cyclically. Denote the successor of \(p\) by \(p^+\), allowing
a one-element cycle. Write \(\tau\) for the sole position of \(T\).
Use two new variables \(a_p,b_p\) per position and add
\[
 E(x_p,a_p,b_p),\qquad E(x_{p^+},a_p,b_p).
\]
In the second triple for \(\tau\) only, replace \(x_{\tau^+}\)
by a new end bit \(t_C\) specified next. Identical triples at
other one-element cycles are distinct clause **vertices**.
Every triple itself has three distinct variable names.

**Five triples per original clause.** Set \(t_0=x_\tau\).
For each retained clause \(j=1,\ldots,C\), with positions written
\(1,2,3\) locally, introduce fresh \(z_j,w_j,t_j\) and add
\[
\begin{aligned}
 &E(t_{j-1},z_j,w_j),\qquad E(t_j,z_j,w_j),\\
 &E(t_j,a_1,b_3),\qquad E(b_1,b_2,z_j),\qquad E(a_2,a_3,w_j).
\end{aligned}
\]
The subscript on \(a,b\) refers to the occurrence in this clause.
The first two triples equate consecutive \(t\)'s. The two copies of
\(F\) in the first retained clause are equal by the intact \(F\)
cycle. Hence \(x_\tau=1\). All \(t_j=1\), all \(z_j=w_j=0\), and
the special end reconnects consistently. At each clause
\(a_i+b_i=1-x_i\), \(a_1=b_3=0\), \(b_1+b_2=a_2+a_3=1\).
The unique solution for the auxiliaries is
\[
 (a_1,b_1)=(0,1-x_1),\qquad
 (a_2,b_2)=(x_3,x_1),\qquad
 (a_3,b_3)=(1-x_3,0).
\]
Indeed \(x_1+x_3=1-x_2\). This proves existence and uniqueness
for every retained solution. In reverse, equality of all copies
and the retained triples give a source solution.

**Degrees and size.** Every ordinary \(x_p\) has one retained and
two equality incidences. At \(x_\tau\) the outgoing chain replaces
one equality incidence. Each \(a_p,b_p\) has two equality incidences
and one use in the last three triples. Each \(z_j,w_j\) occurs three
times. Each \(t_j\), \(j>0\), has two uses at step \(j\) and one at
the next step or the special end. The totals on the variable and
clause sides are respectively \(3C+6C+3C\) and \(C+6C+5C\).
Thus the incidence graph is simple, bipartite and cubic on
\(M=12C\) vertices per side. Source planarity is unnecessary.

## Transfer to all promises at once

Here are the composition details and parameter bounds. The listed
constant gadgets of Notes 10–12 are also checked independently below.

1. **Bipartite cycle.** Match the \(M\) variable vertices perfectly
   to clause vertices. The three edges leaving each variable give
   \(3|S|\le3|N(S)|\) for every variable set \(S\). If a matching
   is incomplete and an unmatched variable reaches no free clause
   by alternating paths, all its reachable clauses are matched
   back into the reachable variables, omitting at least the start.
   This contradicts the inequality. Augmentation therefore works
   in polynomial time. The remaining degree-two graph has \(k\)
   cycles of length at least four, \(1\le k\le M/2\).

   Place each matched pair numerically in even, odd order. With
   zero carry between pairs the variable equation copies its two
   selector bits onto the matching carry, and the clause equation
   is exact-one. Use [Note 10](10-bipartite-alternating.md)'s
   12-column zero-carry pin in every internal gap between pairs.
   Its selector path can subdivide any residual edge, including
   one at the immediately preceding variable. At the high end
   append \(k-1\) swaps and a final pin. Each swap cuts an
   even-to-odd edge of each of two cycles and reconnects the two
   opposite ends by its two paths. Its arithmetic routes both
   original edge values back to their original endpoints, uniquely.
   The pin transmits the edge value uniquely and excludes the top
   pair in the final selector. Both gadgets have zero carry at
   both ends and preserve alternating vertex colors when oriented
   as in Note 10. The result is one cycle of width
   \[
                L=14M+12(k-1)\le20M-12.
   \]

2. **Planarity.** Use [Note 11](11-planar-bipartite-alternating.md)
   with no prescribed internal carries. Place column \(i\) at
   \((x_i,(2L^3+1)i+x_i^2)\), where \(x_i\) is its selector
   position starting just after the top column. No three points
   are collinear. In the signed area determinant the part from
   \(x_i^2\) is nonzero by the Vandermonde formula and has magnitude
   below \(2L^3+1\). The other part is an integer multiple of that
   quantity. Draw the numerical path monotonically in the vertical
   coordinate and the open selector monotonically in the horizontal
   coordinate. Close the selector outside the rectangle, separating
   shared edges into parallel arcs in small strips. All \(K\)
   crossings are between different layers and
   \(K\le(L-1)^2\). Use the transparent 18-column disk in the
   respective traversal orders along the two layers. It transmits
   carry and selector independently with unique extension. Reverse
   its selector path to fit the endpoint colors and reflect the
   disk as needed. Put the final straight zero pin along the
   outgoing selector ray at the top and a new numerical leaf.
   This keeps one cycle, the alternating phase and strict weights.
   The width is \(P=L+18K+12\).

3. **Matching overlap.** Direct both selector arcs bottom-to-top.
   Replace each interior column by a 16- or 22-column block
   from [Note 12](12-subcubic-alternating.md#planar-hardness-with-a-shared-matching).
   For old target \(t\), numerical input/output \(c,d\), and
   directed selector input/output \(a,b\), encode the four ports as
   \[
     (C,D,A,B)=(c\oplus(1-t),d\oplus t,a\oplus(1-t),b\oplus t).
   \]
   Each block has exactly one completion if \(c+a+b=t+2d\)
   and zero otherwise. Adjacent old vertices have opposite target
   bits, so these encodings agree on every internal wire. The two
   retained endpoint singletons have unmodified data. Up to
   reflection the small block fits orders \(CDBA,CADB\), the
   large one \(CDAB\), covering all rotations. The paths visit
   pairs low-to-high and never step from pair \(j\) to \(j+1\).
   No selector input is at the numerical bottom of a block, no
   output is there either, and the old highest pair is absent.
   Thus exactly the designated pairs are common, the simple degree
   is three, the colors alternate along the single cycle, and
   all weights are distinct. With the top pair excluded, every
   weight is at most \(2^{N-1}+2^{N-3}<T_N\). If \(b_{22}\)
   large blocks are used, the final width is
   \[
      N=16(P-2)+6b_{22}+2\le22(P-2)+2.
   \]
   In particular \(6\mid N\) since \(6\mid M,L,P\).

For a disk certificate the four distinct rim vertices of a wheel
attach in the required order to the ports. The connected block
must lie in the only wheel face incident with all four rim
vertices. This works also for two port arcs at the same vertex.
The finite checks include all five required wheel embeddings.
All local completions are unique, and reading back the boundary
values reverses each stage. A valid selector subset determines
the numerical carries including at every gadget boundary. This
gives a bijection all the way to the guarded equations, proving
Theorem 1. Explicit binary integers have total length \(O(N^2)\).

Over \(\mathbb F_2\) an alternating matrix has
\(\det D=\operatorname{Pf}(D)^2=\operatorname{Pf}(D)\).
Indeed in the determinant expansion a permutation with a cycle of
length at least three cancels with its mate reversing the first
such cycle, and fixed points give zero. Involutions without fixed
points give the squares of matching terms. Thus polynomially many
polynomial-size binary Pfaffians with polynomial-time preprocessing
and combination would put the complete problem in P.
[Valiant and Vazirani](https://ics.uci.edu/~vazirani/ValVaz.pdf)
give a randomized isolation reduction whose unsatisfiable inputs
remain unsatisfiable and whose satisfiable inputs have inverse
polynomial probability of a unique witness. A polynomial-time
parity test would therefore put SAT in RP, giving the stated
consequence. Neither \(\mathrm P\ne\oplus\mathrm P\) nor
\(\mathrm{NP}\ne\mathrm{RP}\) is assumed as a theorem.

For sparse signed 3-CNF a \(2^{o(\sqrt N)}\operatorname{poly}(N)\)
parity algorithm would give \(2^{o(n)}\) time for sparse 3-CNF
parity. A lower bound from this observation requires the corresponding
parity hypothesis. Ordinary decision ETH alone is not used here.
The square-root separator upper bound of Note 11 and the parameter
algorithms of Note 12 apply by reducing exact counts modulo two.

## A whole-instance Pfaffian rank obstruction

For selected even labels \(s_{j_1},\ldots,s_{j_\ell}\), define
\(f(S)\) as the parity of all witnesses for which exactly the
pins indexed by \(S\subseteq[\ell]\) equal one. All other
variables are summed out. This is also the coefficient table of
the multilinear generating polynomial marking those labels.

**Representation model.** A basic term in \(\ell\) ports is
\[
              g(S)=\operatorname{Pf} W[I\cup S],
\]
where \(I\) is an arbitrary set of hidden vertices disjoint
from the ports, and \(W\) is alternating over a field of
characteristic two. Use principal submatrices, odd Pfaffian
zero and empty Pfaffian one. Allow a scalar, a permutation of
ports and arbitrary individual \(2\times2\) linear maps on the
ports of each term. This includes vertex-deletion signatures of
weighted perfect matchings in characteristic two, since keeping
versus deleting a vertex is a bit flip and the signs disappear.
The graph need not be planar. The bound is on the number of such
terms in a sum equal to \(f\).

### A family on 12r+6 columns

Use \(r-1\) copies of the block \(B\) from
[Note 12](12-subcubic-alternating.md#exact-counting-by-connected-chord-components)
and one terminal block \(H\), in consecutive numerical intervals.
The local selector paths are
\[
\begin{aligned}
 B &=(0,9,10,7,8,5,6,3,4,1,2,11),\\
 H &=(0,5,6,3,4,1,2,15,16,13,14,11,12,9,10,7,8,17).
\end{aligned}
\]
Concatenate the translated paths and close the cycle.
The endpoints of each interval have no shared incident edge
inside it. Intervals join by a common edge and the global closing
edge is selector-only. All other common edges are the designated
pairs. The parity and top-pair tests are immediate from the lists.
In the circular selector order draw the nonshared numerical
chords \((2i,2i+1)\) on pages given by \(i\bmod 2\) locally
in each block. The displayed lists show no same-page interlacing
and different intervals are disjoint. This proves all promises.

For a path \(p\) of length \(k\) in vertices, let bit \(j\) of
a mask select the internal edge from \(p_j\) to \(p_{j+1}\).
With numerical and selector input state \((c,l)\) and output
\((d,b)\), the internal weight must be
\(T_k+2^kd-c-l-2^{k-1}b\). The complete nonempty mask lists are

| Block | Input | Output | Internal masks |
|---|---|---|---|
| \(B\) | 00 | 00 | 390, 1560 |
| \(B\) | 01 | 01 | 97 |
| \(B\) | 10 | 01 | 97 |
| \(H\) | 00 | 00 | 24984, 99864 |

These finite identities can be checked by enumerating the
\(2^{11}\) and \(2^{17}\) masks, or by the included two-list
checker. The terminal \(H\) forces the closing bit to zero
and the block immediately before it to end at 00. All preceding
boundaries are thus 00. Each block makes an independent binary
choice. In each \(B\) retain the \(s\)-labels at local **column
numbers** \(2,4,8,10\), and in \(H\) those at \(8,10,14,16\).
The two masks in each 00 row give \(0101,1010\), once each.
All the retained labels are actual outgoing selector bits.
It follows that
\[
 f=(|0101\rangle+|1010\rangle)^{\otimes r}.
\]
For \(B\) closed alone the additional mask 97 gives zeros in
these four positions, proving the earlier two-pin claim.

### A filtration that survives every individual basis in characteristic two

The method is motivated by the filtered-span bounds of
[Wei, Wu, Liu and Liu, Appendix B](https://arxiv.org/html/2610.02172v1)
and [Notes 03](03-matchgate-representations.md) and
[08](08-connected-dual-rank.md). The characteristic-two argument
is given here in full. In particular it uses neither complex
Majoranas nor division by two.

On the vector space with subset basis, let \(C_i\) add \(i\)
when absent, returning zero when present, and \(D_i\) delete
\(i\) when present, returning zero when absent. For a vector
\(v\), let \(V_d(v)\) be the span of all words of length at most
\(d\) in those operators applied to \(v\), including the empty
word. Write \(b_d(v)=\dim V_d(v)\).
Operators on distinct ports commute. On a single port
\(C_i^2=D_i^2=0\) and \(D_i C_i+C_i D_i=1\).

In characteristic two the entire trace-zero matrix space on a
port is \(\operatorname{span}\{1,C_i,D_i\}\). It is invariant
under conjugation by every invertible binary basis change.
Conjugating a word therefore does not increase its filtered
degree. Applying the inverse gives equality of all \(b_d\)
under independent basis changes. Permutations also preserve them.

**Upper bound for a term.** For every basic Pfaffian term,
\[
                    b_d(g)\le\sum_{j=0}^d\binom{\ell}{j}.
\]
The zero term is trivial. Otherwise flip a subset of ports \(R\)
to make \(\alpha=g(\varnothing)\ne0\) in the new coordinates.
Now \(g(S)=p(P\mathbin{\triangle}S)\) with \(P=I\cup R\)
and \(p(U)=\operatorname{Pf} W[U]\).

For any two sets \(X,Y\) we have
\[
  \sum_{j\in X\triangle Y}
       p(X\triangle\{j\})p(Y\triangle\{j\})=0.
\]
To prove it, color the two matchings in each term differently.
The degree-one vertices of the superposition are \(X\triangle Y\).
Exchange the colors along the alternating path from \(j\) to its
other endpoint \(k\) and mark \(k\) instead. This weight-preserving
involution has no fixed point. Parallel edges in the superposition
are distinguished by color. Terms cancel in characteristic two.

Apply the identity with \(X=P\triangle\{i\}\) and
\(Y=P\triangle S\). At coordinate \(S\) it gives exactly
\[
             \alpha D_i g=\sum_{j\ne i}g(\{i,j\}) C_j g .
\]
When \(i\notin S\), the term \(j=i\) contributes
\(\alpha g(S\cup\{i\})\). When \(i\in S\), the term \(j=i\)
is absent and the deletion coordinate is zero. Move a rightmost
deletion past creations using the operator relations and replace
its action on \(g\) by this identity. Induction on the number of
deletions leaves only square-free creation words of length at
most \(d\), proving the bound. Invertible maps preserve it.
For singular local maps replace each by \(M+t\,1\) over the
rational function field. All upper-bound minors vanish there
and hence at \(t=0\).

**Lower bound for the family.** Flip positions to put each
four-port factor in the form \(v=|0000\rangle+|1111\rangle\).
In degree zero there is one vector. Degree one adds the eight
distinct unit vectors of weights one and three. Degree two gives
the six weight-two vectors and separates the two endpoints
using \(D_1 C_1 v\). The cumulative dimensions are \(1,9,16\),
so a basis has degree costs enumerated by \(1+8z+7z^2\).
Products of these basis vectors are independent and the costs
add. Thus \(b_d(f)\) is at least the sum through degree \(d\)
of the coefficients of \((1+8z+7z^2)^r\).

For a sum of \(R\) terms, each word on the sum is a sum of
its images on the terms, so the upper bounds add. Multiply
the cumulative inequalities by \(z^d\) for real \(0<z<1\)
and sum over \(d\ge0\). These are inequalities of ordinary
integer dimensions. Both sides contain the factor \(1/(1-z)\).
With \(\ell=4r\) we obtain
\[
 R\ \ge\
 \left(\frac{1+8z+7z^2}{(1+z)^4}\right)^r
 =\left(\frac{1+7z}{(1+z)^3}\right)^r
 = (343/243)^r\qquad\text{at }z=2/7 .
\]
This proves Theorem 2 even when orders and local maps differ
between summands.

**Optional extra unary contractions.** Allow additional ports
each contracted against an arbitrary covector \((a_i,b_i)\)
for absence and presence. Each such enlarged term reduces to
a sum of at most two basic terms. Keep all additional vertices
as hidden vertices and scale the original weight on each incident
edge by \(b_i\) per such endpoint. Add a second kind of edge
between each pair of additional vertices with weight \(a_i a_j\).
One term uses this graph. The other adds a dummy vertex adjacent
to the additional vertices with weights \(a_i\). Expand using the
two edge types. The additional vertices left unmatched by original
edges contribute the product of their \(a_i\)'s, since exactly
one of the two graphs has the requisite even remaining cardinality
and a complete graph of even order has an odd number of perfect
matchings, including order zero. This allows arbitrarily many extra
unary contractions at a cost of at most a factor two in the bound.

Theorem 2 concerns one binary port per retained label. Its example
is easy if a pin is instead the presence of a marked *edge*. A
cycle on twelve vertices with unit edges except for weights
\(x_1,x_2,x_3,x_4\) on edges \(0,3,6,9\) in cyclic order has
perfect-matching polynomial \(x_1x_3+x_2x_4\). Disjoint copies
give the product in Theorem 2. This motivates a different test.

## Two vertices per parameter

**Theorem 3.** There is a promised instance with twelve specified
\(s\)-labels whose multilinear witness polynomial, over any field
of characteristic two, is not a single Pfaffian of the form
\[
       \operatorname{Pf}\!\left(W+
       \sum_i x_i(u_i v_i^{\mathsf T}+v_i u_i^{\mathsf T})\right).
\]
Here \(W\) is alternating and all constant vectors and matrix
sizes are unrestricted. Even equality of all square-free
coefficients is impossible. This excludes a single marked edge
per variable and also determinants with one rank-one update per
variable, using the alternating block matrix with upper-right
block \(D\), lower-left block \(D^{\mathsf T}\) and zero
diagonal blocks. Its Pfaffian equals \(\det D\) in characteristic
two by the matching expansion.

### A source whose input bits remain identifiable

Partition the twelve indices into three groups of four. Prescribe
the conditional counts \(F(S)\) to be one at the empty set and
at triples that miss at least one group, and zero elsewhere.
Exactly \(1+\binom{12}3-4^3=157\) inputs are accepted.

To obtain an instance use the circuit construction of Theorem 1.
For specificity, let \(G_{i,j}\) test whether the first \(i\)
input bits contain at least \(j\) ones. Use \(G_{i,0}=1\),
\(G_{0,j}=0\) for \(1\le j\le4\), then
\[
 G_{i,j}=G_{i-1,j}\lor (y_i\land G_{i-1,j-1}).
\]
Let \(R\) be the AND of the three within-group ORs. Accept
\(\neg G_{12,1}\lor(G_{12,3}\land\neg G_{12,4}\land\neg R)\).
Use fan-in two and units for constants. A gate equivalence has a
unique output, so fixing the original twelve bits leaves precisely
the specified count.

In the positive translation follow each input's occurrence in
\(E(y_i,\bar y_i,F)\), then its individual occurrence copy.
At that copy's even variable column of the matched core, choose
one residual selector incidence. Its bit is exactly the copy bit.
Every pin subdivision, swap and crossing retains that value at
the old endpoint. Follow that endpoint through the last block
replacement. The boundary edge there still carries the same
bit up to the fixed interface XOR. It is a nonshared selector
edge, hence is labeled by one of the \(s_j\)'s. The chosen edges
are distinct because they touch different old even variable
columns and originally went to odd clause columns. They stay
distinct under subdivision and the inserted swaps. No two chosen
edges can use the two copies of the bottom label. In fact only
the bottom variable itself can have a chosen incidence at the
bottom, since the other old variable columns also have even
parity. Thus the table on twelve physical pins is \(F\) up to
fixed bit complements. The proof below allows any such complements.

### A necessary condition on triples

Introduce a fresh pair of ports per variable. Join its first
vertex to the original vertices with weights \(u_i\), and
its second with weights \(v_i\). Keep \(W\) on the original
vertices and no edges between ports. For \(S\) let \(U_S\)
be the union of its pairs. The square-free coefficient on \(S\)
in the claimed Pfaffian is the principal Pfaffian on the
original vertices together with \(U_S\). Indeed using the
\(i\)-th update once chooses two distinct old vertices. The
two ways of attaching the pair to them sum to the corresponding
update entry. Different updates use disjoint old vertices, and
the rest are matched with \(W\). In fact, terms with a repeated marker
cancel. Fix the vertices covered by edges from that update.
For four or more such vertices their matching sum is a Pfaffian
of a matrix of rank at most two, hence zero by the determinant
identity. The polynomial is multilinear, so equality just on
the Boolean cube would already force equality of coefficients.

Consequently, after undoing bit complements, we would have
\(F(S)=p(P\triangle U_S)\) for a fixed reference set \(P\)
and principal Pfaffians \(p\) of one alternating matrix. Allowing
an overall nonzero scalar has no effect after normalization.
Since \(F(\varnothing)=1\), the reference value is nonzero.
Define
\[
             K_{ab}=p(P\triangle\{a,b\})/p(P)
             \quad(a\ne b), \qquad K_{aa}=0
\]
on the 24 ports. The path-exchange identity in Theorem 2 gives
\(p(P\triangle U)/p(P)=\operatorname{Pf}K[U]\) for every
even port set \(U\). To see it, choose \(a\in U\) and apply
the identity to \(P\triangle\{a\}\) and
\(P\triangle(U\setminus\{a\})\). After division by \(p(P)^2\)
this is precisely the Pfaffian expansion at \(a\), with empty
value one.

Group \(K\) into two-by-two blocks indexed by the pins.
Every singleton value is zero, so every diagonal block is zero.
Each pair value is then \(\det K_{ij}=0\). Every pair belongs
to a permitted triple, and a matching across three two-vertex
groups without within-group edges uses exactly one edge between
each two groups. Thus no \(K_{ij}\) vanishes for \(i\ne j\).
Each has rank one. Write
\(K_{ij}=v_{ij}v_{ji}^{\mathsf T}\) with both vectors nonzero.
The triple value is
\[
  F(\{i,j,k\})=
  \det[v_{ij},v_{ik}]\,
  \det[v_{ji},v_{jk}]\,
  \det[v_{ki},v_{kj}].
\]
Indeed at each group the two incident edges use its two
vertices in either order. The eight independent choices expand
the three determinants in characteristic two.

A forbidden triple therefore needs a pair of equal projective
directions at some center \(i\) among its three indices.
At center \(i\), neighbors in its own group cannot collide
with anyone, since the resulting triple would be permitted.
Within either other group no two neighbors can collide, for
the same reason. Thus the equalities of directions at \(i\)
form a matching between the two other groups, covering at most
four forbidden triples. All centers together can cover at most
\(12\cdot4=48\), short of \(4^3=64\). This contradiction
proves Theorem 3.

The third theorem concerns a single structured Pfaffian.
It does not exclude general higher-rank parameter dependence,
sums of several such Pfaffians, or unconditioned algorithms.
One concrete next step is to test two marked edges per parameter.
The two-by-two rank-one deduction is exactly where the proof
would need an additional invariant.

## Lean coverage

[CubicSource](../lean/OpenNotebook/CubicSource.lean) verifies the
steps *Occurrence copies* and *Five triples per original clause*. A
source is a list of \(C\) positive exact-one triples in which repeated
slots count with multiplicity. Its first triple is \(E(F,F,T)\) and
\(T\) occurs nowhere else (`Source`). Position \(p=3j+k\) is slot
\(k\) of triple \(j\). The cubic formula `cubic` has the copies
\(x_p\), the variables \(a_p,b_p\), and \(z_j,w_j,t_j\) for
\(1\le j\le C\), with \(t_0=x_\tau\). Its triples are those of the
note, with \(p^+\) the next position of the same variable in
increasing order, cyclically.

`canon_sat` proves that the extension displayed in the note satisfies
every triple. Conversely `sat_canon` proves that every solution is the
extension of the values of the first copies: copies of a variable are
equal along the cyclic successor (`cycle_const`), \(x_\tau=1\), all
\(t_j=1\), all \(z_j=w_j=0\), and the auxiliaries take the displayed
values. For a source on the variables \(0,\ldots,n-1\), all of which
occur, `cubic_parsimonious` gives mutually inverse maps between the
satisfying assignments of the source and of the cubic formula.
The occurrence hypothesis matters. With just \(E(F,F,T)\), declaring
one extra variable doubles the number of source assignments from one
to two without changing the cubic formula. In the CNF translation,
\(E(x,\bar x,F)\) accounts for every declared input, including those
absent from the clauses.
`length_cubic` counts \(12C\) triples, `cubic_vars` places all
variables below \(12C\), and `cubic_distinct` proves that every triple
has three distinct variables. [CubicDegree](../lean/OpenNotebook/CubicDegree.lean)
proves *Degrees and size*: `cubic_degree` shows that every variable below
\(12C\) occupies exactly three slots. Its proof counts each column of the
construction; the successor is a permutation of the positions
(`succ_inj`, `succ_surj`) fixing \(\tau\), so `second_copy` shows that the
second equality triples hold every copy once except \(x_\tau\), whose
place goes to \(t_C\). Thus the incidence graph is simple, bipartite and
cubic on \(12C\) vertices per side.

[CnfTriples](../lean/OpenNotebook/CnfTriples.lean) verifies the step
*Positive triples*. A signed CNF on the inputs \(0,\ldots,n-1\) is a
list of \(m\) clauses, each nonempty, with at most three literals on
these inputs (`WellFormed`). The formula `positive` lists
\(E(F,F,T)\), the triples \(E(x,\bar x,F)\) and, for each clause
padded by repeating its last literal, the seven triples of the note on
nine private variables; `length_positive` counts \(C=1+n+7m\)
triples. `clause_forced` proves that in every solution the chosen
\(u_i\) indicates the first true literal and every slack is forced,
with \(F=0\), \(T=1\) (`sat_T`) and \(\bar x=1-x\). Hence
`positive_parsimonious` gives mutually inverse maps between the models
of the CNF and the solutions of the positive formula. By
`positive_source` this formula is a source in the sense above, with
\(T\) in a single slot, and all its variables occur. Composing the
two bijections, `cnf_cubic_parsimonious` puts the models of the CNF in
bijection with the solutions of a cubic formula of \(12(1+n+7m)\)
triples in which every variable occupies exactly three slots
(`cnf_cubic_degree`).

[CircuitCnf](../lean/OpenNotebook/CircuitCnf.lean) verifies the
passage from circuits. The circuits are those of Note 04, with AND and
NOT gates reading earlier signals. `tseitin` constrains every gate
output by the clauses of the note, requires the output by a unit
clause and may pin the first inputs by unit clauses, which fixes the
instance bits. `tseitin_parsimonious` proves that every gate bit is
forced, so the models correspond one to one to the witnesses, the
values of the free inputs with output one; there are at most
\(3g+k+1\) clauses for \(g\) gates and \(k\) pinned bits
(`tseitin_length`). `circuit_cubic_parsimonious` composes the three
bijections, from the witnesses to the solutions of the cubic formula.
`empty_clause` checks the replacement of an empty clause by two
conflicting units on a fresh variable: both formulas have no models.

[GuardedRows](../lean/OpenNotebook/GuardedRows.lean) verifies the
local steps of *Start from the guarded equations*, with the parity row
taken in its derived form \(d_i=1+a_i+d_{i-1}\). `guard_row` shows
that the guards and this row hold exactly on the four rows
\((a_i,c,b,d_i)\), with \(h_i=a_id_i\) and disjoint summands of
\(d_i\). `physical_row` shows that the two physical equations have
exactly these rows, with the unique carries \(x=d_i\) and
\(e=a_ic\), and `top_row` gives the integer equation
\(u+v+d_{q-1}=1\) at the top. Along the pairs
\(1\le i<q\), `guarded_chain_iff` and `physical_chain_iff` prove
that both systems have exactly one solution for given incoming
selectors and \(s_0\), and `chain_correspondence` that they carry
the same data. The reduction of the parity row to its derived form
uses the adjacency of the cycle and is not formalized.

[PinBlocks](../lean/OpenNotebook/PinBlocks.lean) verifies the finite
identities of *A family on 12r+6 columns*. `tableB` and `tableH` give
the complete nonempty mask lists of \(B\) and \(H\) for every input
and output state. The \(2^{17}\) masks of \(H\) are not enumerated
one by one: only the edge from \(2\) to \(15\) crosses the
numerical gap between the columns \(6\) and \(7\), so `H_split`
reduces the sum to a low half of \(2^6\) masks and a high half of
\(2^{10}\) masks joined by one binary carry. `retained_B` and
`retained_H` show that the retained labels are outgoing selector bits
and read \(0101,1010\) on the two masks of each 00 row and
\(0000\) on the mask 97. `closedB` shows that \(B\) closed alone has
exactly the three witnesses 390, 1560 and 97, with bits \(01,10,00\)
at the columns \(2,4\) (`closedB_pins`).
[OddFibers](../lean/OpenNotebook/OddFibers.lean) verifies the
elementary linear obstruction for a system \(Lx+My=b\) over
\(\mathbb F_2\) with any number of hidden variables.
`fiber_eq_kernel` shows that every nonempty fiber has the size of the
solution set of \(My=0\), a power of two (`kernel_pow_two`).
`feasible_affine` and `odd_affine` show that the feasible pins and the
pins with odd fibers are closed under \(x_1+x_2+x_3\). Hence
`three_point`: no such system has odd fibers exactly at
\(01,10,00\). With `pinCount_B`, which counts the witnesses of
\(B\) closed alone by their bits at the columns \(2,4\),
`no_linear_B` excludes a linear description of \(B\).
[TripleObstruction](../lean/OpenNotebook/TripleObstruction.lean)
verifies the finite parts of Theorem 3. `accepted_count` counts the
157 accepted inputs of the prescribed table, with 64 forbidden among
the 220 triples (`forbidden_count`). `G_count` shows that
\(G_{i,j}\) tests for at least \(j\) ones and `accept_eq` that
the acceptance gate computes the table. `no_directions` proves the
final count: directions at the centers that differ on every permitted
triple cannot agree at some center of every forbidden triple, since
each center covers at most four of the 64. The directions take values
in an arbitrary type.
[PfaffianTriples](../lean/OpenNotebook/PfaffianTriples.lean) derives
these directions over every field of characteristic two, where the
Pfaffian is the matching sum expanded without signs.
`no_pfaffian_table` proves that no symmetric matrix \(K\) on the 24
ports has principal Pfaffians equal to the table on the ports of every
set of one, two or three pins. The matching sums ignore the diagonal
entries of \(K\), so one may first set them to zero as in the main
proof. Zero singleton values then give zero diagonal blocks.
Zero pair values give blocks of determinant zero, which factor as
\(K_{ij}=v_{ij}v_{ji}^{\mathsf T}\) (`factor2`), and `triple_formula`
gives the triple value as the product of the three determinants at the
centers. Permitted triples make every \(v_{ij}\) nonzero, and
`det_zero_iff` turns vanishing determinants into equal projective
directions, which contradicts `no_directions`. The passage from the
claimed single Pfaffian to these principal Pfaffians, through the
square-free coefficients, the reference set \(P\) and the
path-exchange identity, and the instance with its twelve pins are not
formalized.
[PinFamily](../lean/OpenNotebook/PinFamily.lean) concatenates the
translated paths of \(r-1\) copies of \(B\) and of \(H\) and closes
the cycle on \(12r+6\) columns. `family_sum` and `chain` split its
sum at every block boundary with a binary carry, so a selection meets
\(T_N\) exactly when the blocks satisfy their local equations.
`family_witnesses` shows that \(H\) forces the closing bit to zero
and every boundary to 00, with the masks 390 or 1560 in every \(B\)
and 24984 or 99864 in \(H\). `family_choice` and `choice_labels`
give one independent binary choice per block, with retained labels
\(0101\) or \(1010\), so the witnesses correspond to the \(2^r\)
choices and \(f=(|0101\rangle+|1010\rangle)^{\otimes r}\).
[PinSelection](../lean/OpenNotebook/PinSelection.lean) connects this
description to arbitrary lists of edge bits. With \(m=r-1\),
`famSel_surjective`, `famSel_length` and `famSel_eq_iff` give a unique
decomposition on block indices \(0,\ldots,m\) of every list of length
\(12m+18\). The theorem `flat_witness_iff` identifies each list of
that length meeting the numerical target with exactly one function
from \(\mathrm{Fin}(m+1)\) to bits. The theorem `flat_count` counts
exactly \(2^{m+1}\) such lists, including the bit of the closing edge.
`family_weights` proves that the cycle visits every column once and
that its weights are distinct and smaller than \(T_N\).
`family_union` proves that the columns alternate in parity along the
cycle, so the parity coloring is proper on the simple union, and that
the edges of the cycle between consecutive columns are exactly the
designated pairs \((2i+1,2i+2)\) with \(2i+2\le N-2\). These form a
matching that covers every column except \(0\) and \(N-1\).
`family_pages` and `chords_not_common` prove that the nonshared
numerical edges \((2i,2i+1)\) are chords of the cycle and that two
chords on the same page \(i\bmod 2\) never interlace along it.
`family_degree` proves that every column has at most three neighbors
in the simple union, from `degree_le_three`: a column of a simple
cycle with at most one successor and one predecessor, which is an end
of the numerical path or shares a cycle edge with a numerical
neighbor. The planar drawing obtained from the two pages, the rank
bounds of Theorem 2 and the Pfaffian identities of Theorem 3 are not
formalized.

Not formalized: the unrolling of a polynomial-time predicate into a
circuit, which needs a model of computation, the cited source steps of
Valiant, the transfer to the promises, and Theorems 1–3.

## Reproduction and scope of the checks

From the repository root use Python 3.10 or newer with assertions
enabled. The first script needs only the standard library.
The optional integration test used Python 3.12.14 and NetworkX 3.7.

~~~sh
python3 research/parity/check.py
python3 research/parity/audit.py
python3 research/parity/integration.py
~~~

* [Finite and arithmetic checks](parity/check.py) compare 144 signed
  formulas against direct truth tables and a generic exact-one
  search on both translations. There were 40 odd cases and 716
  witnesses in total. A further 729 pairs of positive clauses
  were tested with repetitions. Exact projections are compared
  with multiplicities. The checker also verifies the constant
  gadget tables by integer subset sums and compares the guarded
  equations with integer counts on all 38 promised layouts
  through width 14 up to cycle reversal, seven positive.
* The \(B,H\) family is checked by an unsegmented numerical
  frontier count for \(r=1,\ldots,10\), by the guarded system
  at widths 12, 18 and 30, and by direct integer enumeration for
  each individual block. Binary elimination checks the filtered
  dimensions on one through three factors and 1,288 Pfaffian
  signatures, with Pfaffians computed by recursive matching.
* The twelve-input circuit is checked on all 4,096 assignments.
  The code checks the collision budget and all 729 choices of
  six nonzero binary directions in the triple identity. The
  construction for this circuit is by composition, with no large
  physical cycle for the twelve-bit example materialized.
* [Integration checks](parity/integration.py) verify all five
  wheel embeddings, then build actual cycles using exact rational
  crossing orders. An independently checked two-page certificate
  establishes planarity of every final instance. All seven lifted
  witnesses are checked as binary integer sums and against the
  guarded equations. The test follows a distinct physical label
  for every cubic variable and checks the interface XOR on each lift. The large final instances were not exhaustively
  recounted. Absence of additional witnesses follows from the
  inverse maps and local tables in the proof.

| Source triples \(C\) | Source solutions | \(L\) | \(K\) | \(P\) | 16-column blocks | 22-column blocks | \(N\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 168 | 133 | 2,574 | 1,728 | 844 | 46,218 |
| 2 | 2 | 336 | 334 | 6,360 | 4,282 | 2,076 | 114,186 |
| 2 | 3 | 360 | 388 | 7,356 | 4,952 | 2,402 | 132,078 |
| 2 | 0 | 372 | 406 | 7,692 | 5,138 | 2,552 | 138,354 |
| 9 | 1 | 1,524 | 4,276 | 78,504 | 52,584 | 25,918 | 1,411,542 |

The choice of plane embedding may affect the last three columns.
The last source is the one-literal CNF \((x)\), with its short
clause padded. The test stores the linear-size selector order and
packs the endpoints of selected edges into two binary integers
before adding them. It avoids materializing the quadratic-length
list of all weights. These are finite checks, independent of the
complexity implications.

### Independent reproduction

The second review reproduced both checkers and the repository's
`verify.py`, and checked the composition against the original block
tables and port orders. A separate [exact-cover audit](parity/audit.py)
branched on the clause vertices of the compiled cubic incidence graph,
not on variable assignments. It compared each projected witness and
its multiplicity against a signed-CNF truth table: 96 formulas and
556 lifted witnesses, including unused variables and contradictory or
repeated literals. The integration checks verify lifted witnesses
and the structure of the large instances; they do not count all
witnesses in those instances. The bijection supplies the reverse map.
