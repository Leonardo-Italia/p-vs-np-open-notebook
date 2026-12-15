# A polynomial-calculus degree lower bound for planar shared matchings

There is an infinite family of infeasible alternating subset-sum
instances on \(N\) columns, with distinct two-bit weights forming one
bipartite selector cycle, a planar simple column graph of degree at most
three, and the shared edges forming a matching, for which polynomial
calculus over \(\mathbb F_2\) requires degree \(\Omega(\sqrt N)\).
This is for the local Boolean column-and-carry encoding, or the sparse
guarded encoding of [Note 13](13-guarded-parity.md), not an arbitrary
encoding of the decision problem.

A local encoding here has a variable for each selector and carry wire,
Boolean axioms, pinned outside carries, and equations whose common
Boolean zeros at column \(i\) are the exact integer relation
\(c+x+y=t_i+2d\). For example one can use its parity equation and the
quadratic carry equation of [Note 12](12-subcubic-alternating.md#count-by-the-residual-quadratic-span).
The degree lower bound still holds with any fixed set of bounded-degree
polynomial axioms valid under the relations at a bounded number of
columns, with the axiom using only their wires. Thus it is not just a
limitation of the restricted cancellation experiments in
[Note 15](15-balanced-decision.md).

## The transfer condition

Let \(S\) be a polynomial system and \(T\) an encoding of a target
instance over the same field. Suppose each target variable is
substituted by a polynomial of degree at most \(k\) in source variables,
and each substituted target axiom can be derived from \(S\) in degree
at most \(D\), with \(k,D\) independent of instance size. Then a
degree-\(d\) proof of \(1\) for \(T\) gives a proof of \(1\) for \(S\)
in degree at most \(max(D,kd)\). Addition and scalar multiplication
are unchanged. To simulate multiplication by a variable, expand its
image into monomials, multiply successively by their source variables,
and add. The premise before multiplication has degree at most \(d-1\).
This is the standard substitution argument (see Lemma 1 of
[Buss, Grigoriev, Impagliazzo and Pitassi](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/lineargaps/journalfinal.pdf)
and the general CSP treatment of
[Atserias and Ochremiak](https://arxiv.org/abs/1711.07320)).
If a substitution is composed in several constant-degree stages, use
this argument successively.

A useful sufficient condition for the axiom proofs is *bounded local
witness support*. For variables restricted to a fixed finite set of
field elements \(U\), an arbitrary table in \(j\) variables has a
polynomial representative of degree at most \((|U|-1)j\). To prove a
polynomial consequence \(f=0\) of local equations on \(j\) variables,
use the product basis \(\delta_a\) indicating individual assignments
\(a\in U^j\). For each assignment with \(f(a)\ne0\), pick a local
axiom \(g_a\) with \(g_a(a)\ne0\). Modulo the univariate domain
equations, \(f=\sum_a f(a)g_a\delta_a/g_a(a)\). The equality follows
because both sides agree on \(U^j\), and the remainder of degree
less than \(|U|\) in each variable is uniquely determined by that
grid. Division by the monic domain equations never increases total
degree. Expand the multipliers and use the domain equations to remove
the difference. This gives a degree bound depending only on \(j\),
\(|U|\), and the degrees of the local axioms and \(f\). For Boolean
stages \(U={0,1}\). For a table specified only on locally legal port
values, extend it arbitrarily elsewhere; no global solution is needed.

## A hard source in characteristic two

Use the mod-three Tseitin systems \(TS_n(3)\) of the cited Buss et al.
paper, on a fixed-degree expander family with total charge one modulo
three (in their all-one presentation take \(n\equiv1\bmod3\)).
Over \(\mathbb F_4\), with a primitive cube root \(\omega\), these
have variables \(Y_e\) on the directed edges, domain equations
\(Y_e^3=1\), reverse-port equations \(Y_eY_{\bar e}=1\), and vertex
equations requiring the product of outgoing variables to equal the
vertex charge in the root-of-unity representation. Theorem 15 of
that paper gives degree \(\Omega(n)\) over this field. The system is
inconsistent, since multiplying the vertex equations gives the
product of the reverse-port equations on the left but \(\omega\)
on the right.

Use three Boolean indicator bits per directed edge for its residues.
Express exactly-one, reversed-residue agreement, and each local
charge by forbidding the disallowed Boolean tuples. The arities are
constant because graph degree is fixed; the number of clauses is
\(O(n)\). Under substitution the \(j\)-th indicator becomes
\[
  \delta_j(Y_e)=1+\omega^{-j}Y_e+\omega^{-2j}Y_e^2.
\]
It is 1 exactly on \(\omega^j\) within the root domain, since
\(3=1\) in \(\mathbb F_4\). Every clause equation after substitution
is implied by the relevant edge or vertex equation and the domain
equations on its incident edges. The local argument above derives it
in constant degree, as well as the substituted Boolean axioms.

Split the bounded-width clauses into ordinary width-three clauses
using the usual chain of auxiliary bits. For a clause
\(L_1\vee\cdots\vee L_k\), a chain bit on the link after the first
\(j+1\) literals is the indicator that those literals are all false.
With this choice every small clause is either an identity or follows
from the original clause. Only the original clause variables are
used; the chain is a constant-size table with a fixed degree proof.
The final width-three formula still has \(O(n)\) variables and clauses.

## The physical compiler has bounded local witness support

Apply the compiler of [Note 13](13-guarded-parity.md) to that Boolean
formula. Its parsimoniousness alone would not prove a degree
statement. The following additional audit concerns the maps on
individual wires. Between stages, take the intermediate Boolean
encoding with the exact local relations as axioms, expressed by
forbidding disallowed tuples and adding the Boolean domains. Each
case below checks the hypotheses of the transfer condition.

1. **Signed clauses to positive triples.** Set \(F=0,T=1\), use
   \(1-x\) for companion bits, and use the indicator for the first
   true literal to set each of the three choice bits. The slack
   of a triple with two prescribed bits is the complementary
   remainder on legal values. Each resulting axiom is either
   unconditional or follows from just its own width-three clause.
2. **Cubic positive triples.** Set occurrence bits to their original
   variables and set the pin chain \(t_j=1, z_j=w_j=0\).
   In each retained triple the auxiliaries are
   \((a_1,b_1)=(0,1-x_1)\),
   \((a_2,b_2)=(x_3,x_1)\),
   \((a_3,b_3)=(1-x_3,0)\), using Note 13's notation.
   The retained and equality triples then use only that retained
   triple's relation or hold identically; the special replaced
   equality uses the one pin triple as needed. No auxiliary is
   obtained by recursively evaluating the entire pin chain.
3. **Bipartite alternating cycle.** Each original residual selector
   incidence carries its variable bit. Between matched
   variable–clause pairs the carries are zero; inside the matched
   pair the carry is that variable bit. The clause column is
   valid under one cubic exact-one relation. Every pin table has
   one signal input and every swap table has two. Their internal
   carries, as well as selectors, are determined by those inputs
   and the fixed numerical boundary carries. Successive swaps
   preserve the signal attached to each original incidence at the
   corresponding ends: the next gadget takes that *original bit*,
   not a composed function of previous internal wires. This holds
   for the terminal pin also.
4. **Planarization.** At a crossing the numerical and selector
   signals are their corresponding old wire values. The four
   port values are the two old bits copied across independently.
   Each internal selector and internal numerical carry in that
   disk is therefore a function of just those two bits. Multiple
   crossings on an old wire do not increase its support: by
   transparency its outgoing value is the same old value. The
   original column equations still use the corresponding original
   relation, with the adjacent wire segments wired to the same
   values. The terminal zero-carry pin is a one-bit table.
5. **Shared-matching replacement.** Each block sees the four old
   ports with the fixed phase flips of Note 13. Its internal
   wires are functions of those four bits and its boundary is
   valid whenever the corresponding single old column is valid.
   The flips agree on every common wire even for reversed
   selector traversal. The retained bottom and top columns have
   unflipped incident data and still follow their old relations.

In the block cases, an internal numerical carry can be recovered
as a finite truth table by scanning the at-most-22 columns using
the port assignment and the unique local selector completion.
The port checks in `research/parity/pc_local.py` independently
replay those arithmetic equations on every admitted row. The
bounded-local-axiom property follows from this wiring and the
displayed source formulas, not by testing a large unsatisfiable
instance. For the guarded encoding one can further substitute
the outgoing physical selector for \(s_i\) and \(d_i+s_i\) for
\(h_i\); each guarded axiom follows from its shared pair or its
top or bottom singleton, as in Note 13. Reversed directional
choices and duplicated carry/selector arcs are already covered
by the same local tests.

## Consequence and limits

A degree-\(d\) refutation of the resulting physical or guarded
instance over \(\mathbb F_2\) is also a refutation over
\(\mathbb F_4\). The constant-degree substitutions would give
a refutation of \(TS_n(3)\) in degree \(O(d+1)\); the source
degree bound forces \(d=\Omega(n)\). The compiler has \(O(n)\)
columns before planarization, at most quadratically many
crossings, and constant final block size, so \(N=O(n^2)\).
This gives the stated \(\Omega(\sqrt N)\) bound. All arithmetic
and planarity promises are unchanged from Note 13. This is a
worst-case degree bound, not an unconditional time lower bound
for arbitrary decision algorithms, not a superpolynomial proof
size claim for the planar family, and not a resolution of P vs NP.

Reproduce the finite checks from the repository root with
`python research/parity/pc_local.py` and the existing full
routing checks with `python research/parity/integration.py`
(NetworkX required for the latter). The local tests cover
132,858 conditional identities over \(\mathbb F_4\), 38 admitted
port rows across phases and directions, and 4,092 truth vectors
for clause splitting.


## Matching upper bound by bag indicators

For the local Boolean and guarded encodings, the planar degree bound
above is tight in the worst case: every infeasible instance has a
polynomial-calculus refutation of degree \(O(\sqrt N)\), over any
field, with \(N^{O(1)}2^{O(\sqrt N)}\) proof lines. The argument
works directly with the indicator polynomials for a separator
dynamic program. It does not assert that every infeasible instance
requires that degree.

**Bags on the wires.** By the
[Lipton–Tarjan separator theorem](https://epubs.siam.org/doi/10.1137/0136016),
recursively partition the remaining planar column graph by an
\(O(\sqrt n)\)-vertex separator into sides of at most \(2n/3\).
A bag consists of the current separator and those on its ancestor
path; at a leaf use the remaining constant-size set. Each column
occurs in a connected subtree, every graph edge is covered, and the
sum of separator sizes along a path is \(O(\sqrt N)\) by a geometric
series. There are \(O(N)\) bags, and the recursion is constructible
in polynomial time. In the local encoding replace each column in a
bag by its incident variables (at most four); include each endpoint
pin in its own column scope if it was not already specialized.
This covers every local scope. The bags containing a wire are the
union of the subtrees of its two adjacent columns, intersecting
in a bag that covers the edge; parallel wires do not change this.

For the guarded encoding instead first contract the numerical
edges of the shared pairs, keeping the endpoints as singletons.
The resulting simple graph is planar. Place each pair's parity row
and guards at its contracted node and the terminal rows at the top
singleton. The parity row uses only the incoming and outgoing
selector labels and the previous numerical selector and discrepancy,
together with the outgoing discrepancy. Thus a variable \(s_i\)
can occur at its own node and at the next node on a numerical or
selector wire, and \(h_i\) only at successive nodes in numerical
order. More explicitly, attach \(s_i\) at its own node and at all
endpoints where it is used, including the bottom \(s_0\) at both
selector successors if needed. Attach \(h_i\) at its two numerical
nodes. Each attachment set is a connected star, even if a path is
empty, and each node carries only a constant number of attached
variables. Expanding bags by these attachments again makes each
variable's bags connected and contains every axiom's scope.

**Certificate on a tree decomposition.** Assign every factor to a
bag containing its whole scope. Root the tree. For each assignment
\(a\) to a bag \(B\) that has no extension satisfying the factors
in its subtree, derive the zero polynomial equation for its
assignment indicator \(I_{B,a}\): multiply \(x\) for each one
in \(a\), and \(1-x\) for each zero. There are two cases.

1. If \(a\) violates an assigned factor, derive the indicator on that
   factor's scope from the local equations by the finite-domain
   argument above, then multiply by the remaining literal factors
   in \(B\). The initial degree for the local proof is constant.
2. Otherwise some child bag \(C\) has no admissible extension of
   \(a\) restricted to \(B\cap C\). If all children had such an
   extension, connectedness of variable occurrence would let us
   combine them with \(a\). By induction all the child indicators
   extending that overlap assignment have already been derived.
   Sum them: for every child-only variable the two factors sum
   to \(x+(1-x)=1\). This gives exactly the overlap indicator,
   without using multiplication during projection. Then multiply
   by the remaining factors of \(B\). A multiplication by \(1-x\)
   is simulated by one multiplication by \(x\) and subtraction.

At the root of an infeasible instance all indicators are available;
their sum is \(1\). The proof degree is at most the maximum bag
size, or the constant local derivation bound if that is larger.
Writing out a separate proof for every required overlap sum and
every bad bag assignment uses at most \(N^{O(1)}2^{O(w)}\) lines
for maximum bag size \(w\). Each polynomial also has at most
\(2^{O(w)}\) monomials in this construction. These estimates give
the upper bound. Combined with the preceding transfer, the
worst-case degree over \(\mathbb F_2\) is \(\Theta(\sqrt N)\)
on the constructed lower-bound family, in the sense that all
instances have the upper bound and the family attains its order.
It remains a statement about one proof system, not a lower bound
for arbitrary algorithms.

The finite checker `node research/parity/pc_upper.mjs`
compares the two encodings to unrestricted integer
meet-in-the-middle on 219 shared-matching layouts. On 59 of
them it also checks the indicator projection and multiplication
identities symbolically over the binary field (126,689 rejected
bag assignments). The finite checker uses a simple decomposition
heuristic, not the general planar separator algorithm.
