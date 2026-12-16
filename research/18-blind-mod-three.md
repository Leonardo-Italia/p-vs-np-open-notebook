# Recovering a mod-three refutation from the final integers

Proof and executable checks against
[bae0ee75bb72a60569d80bae0c2c488f1554d238](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/bae0ee75bb72a60569d80bae0c2c488f1554d238).
This continues [Note 17](17-decoding-the-compiler.md) on the family
of [Note 16](16-polynomial-calculus.md). No source graph, charges,
matching, crossing list, drawing or variable names are input.

**Result.** There is a deterministic polynomial-time refutation
algorithm on the weights. It finds a checkable sum of local affine
consequences over \(\mathbb F_3\) with conclusion \(0=1\) on every
impossible instance of the specified Tseitin family. The checker
cannot certify a satisfiable instance. On the promised family this
gives a decision algorithm. Outside it, failure to produce a
certificate means **unknown**.

The extraction has two separable parts. First the unlabeled cubic
verifier reveals the signed clauses, even after arbitrary relabeling
and reordering. Second the affine argument works without finding
out which residue a particular Boolean bit means. A verifier can even
skip both of these parts and replay the proposed affine equations on
the recovered cubic triples by Boolean propagation.

There is also a proof-system consequence for the original weights.
With Boolean forbidden-tuple axioms for the actual local relations,
the family has bounded-degree Polynomial Calculus refutations over
\(\mathbb F_3\) for fixed source degree, including after the final
physical compilation. This coexists with the characteristic-two
degree lower bound of Note 16. None of these results gives a solver
for arbitrary cubic exact-one systems or for the whole NP-complete
physical class.

## Precise image and certificate

Take a nonempty finite loopless graph without isolated vertices, with charges
\(b_v\in\mathbb F_3\). Parallel edges may have independent ports.
For each undirected edge use one three-bit indicator triple at each
end. Exactly one bit per triple is true. The two residues at opposite
ports sum to zero. The outgoing residues at a vertex sum to its
charge. We use the following conventions of Notes 13 and 16.

* Encode each relation by clauses excluding wrong Boolean tuples on
  its full scope. For a port triple exclude the five non-one-hot
  tuples. For the other relations one may omit tuples already excluded
  by the port domains, provided every wrong tuple of **valid** ports
  is excluded. In particular both the full and the one-hot-restricted
  encodings are covered. All positions of a scope are distinct.
* Split each clause of width greater than three by the usual chain
  with private link variables, one positive and one negative use per
  link. Literal orders and signs chosen for the links may vary.
* Apply [Note 13's positive and cubic constructions](13-guarded-parity.md#a-parsimonious-cubic-source-with-12c-clauses)
  and its [specified physical compiler](13-guarded-parity.md#transfer-to-all-promises-at-once)
  as in Note 17. In particular the pin triple comes first, with
  the special end convention, and the physical end cap is present.

This includes the fixed-degree expanders with total charge one and
their balanced-charge counterparts. The linear proof will also
detect a nonzero component charge when the total over all components
is zero. The construction makes no assumption that the clause list
or the numerical ordering of the matched pairs reveals the source
order. The promise concerns a particular encoding. Arbitrary CNF
optimizations, other verifiers and other gadgets need separate proofs.

For \(N\) weights the target is the usual \(2(2^N-1)/3\).
The verifier first recovers cubic triples with \(M\) variables,
numbered from zero in numerical pair order. Each certificate term is
a JSON list
\[
                 [\,\mu,\ S,\ a,\ h\,].
\]
Here \(S\) lists distinct variable representatives from the occurrence
quotient below, \(a\) is a coefficient list of equal length, and
\(\mu\in\{1,2\}\), \(h\in\{0,1,2\}\). It claims
\(\sum_i a_i x_{S_i}=h\) modulo three. Zero coefficients can
keep necessary local assumptions in \(S\). The verifier checks each
equation separately, then requires
\[
        \sum \mu a=0,\qquad \sum \mu h=1
\]
with coefficient lists placed on their named coordinates.
The scope and verification cost have explicit upper bounds
in the section on complexity.

## From the two set bits to triples

[mod3_weights.py](parity/mod3_weights.py) implements the full
inverse, including the residual incidence wiring. It accepts the
integers in any order. Sending their two set-bit positions instead
is a lossless sparse representation of exactly the same input.
There are no extra fields for the two directions of a wire.

Build the degree-two selector adjacency, checking one simple cycle,
alternating colors, the range of indices and exclusion of the highest
pair. Use the induced interval tests of Note 17. The uniqueness
argument there ensures success on the image. For soundness when
given an unrelated input, the following checks matter.

1. **Matching layer.** Between the two singletons require a complete
   tiling by the 16- and 22-column paths. Treat the first listed
   selector vertex as the input and the last as the output. Check
   that the bottom feeds inputs, every internal output feeds an
   input or the top, and contraction gives a single even-width
   bipartite cycle in the contracted numerical order. The number
   of ports and the degree checks use all external links. Each
   numerical tile starts in phase one. At an old column of
   phase \(t\), invert the two input flips by \(1-t\) and the
   two output flips by \(t\). Opposite old colors make these flips
   agree on each wire. The retained singletons have unchanged
   incident data.
2. **Crossings and cap.** Require the final phase-zero cap. Erase
   disjoint induced 18-column crossing paths and the cap, keeping
   the cyclic order of the surviving selector vertices. Each
   crossing transmits both signals separately in either phase.
   The cap forces the ordinary zero final carry. Removing whole
   even intervals preserves the old phases. Recheck the cycle.
3. **Core.** Require consecutive numerical pairs separated by
   the 12-column zero pins, followed by zero or more swaps and
   one final pin. Check their phases and induced paths. Follow
   the external selector edges from the two contacts of each
   odd core vertex, crossing a pin straight through and a swap
   from the start of one path to the end of the other. Require
   every walk to end at an even core vertex and account for
   every gadget terminal once. The numerical carry inside a pair
   is the third incidence. The two outside carries of each core
   pair are zero. At an even vertex the three bits agree, at an
   odd vertex they sum to one. Require three different variable
   names in each resulting row.

These local replacements use the exhaustive port tables of
[Notes 10](10-bipartite-alternating.md#two-small-blocks),
[11](11-planar-bipartite-alternating.md#a-bipartite-crossover)
and [12](12-subcubic-alternating.md#planar-hardness-with-a-shared-matching).
For example a path template has all its internal edges present
and one external neighbor at each path endpoint. Degree two
then excludes additional edges inside its interval. It is
unnecessary to trust a guessed history of the drawing. Every
accepted sequence of local inverses sends any physical solution
to a cubic solution. The decoder needs no planarity test for
this implication. On the image the inverses are the actual
bijections. A failed structural check returns unknown.

## Seeing through the cubic verifier

Write \(E(a,b,c)\) for the exact-one relation on bits, retaining
multiplicity of positions. Keep distinct clause vertices even for
identical triples. For each unordered pair of names \(a,b\), index
the third names in all rows containing this pair. If two third
names \(u,v\) are **distinct**, mark both of them and impose
\(u=v\). The equality follows by subtracting the two row sums.
Compute the transitive equivalence classes. Use the smallest
original name in a class as its representative.

**Mark before quotienting.** Keep a row when at least two of
its positions were marked in the original incidence structure.
Only then replace its entries by representatives. On this image
the result is exactly the positive system before cubicization,
up to renaming. In particular it is unnecessary to discover a
cyclic order of the occurrences.

Here is a proof of the marking rule. Let \(C>1\) be the number
of positive triples, let \(x_p\) denote the copy at occurrence
\(p\), and use the auxiliary names of Note 13. The only pairs of
**nonidentical** rows sharing two variables are
\[
  (x_p,a_p,b_p),\ (x_{p^+},a_p,b_p),\qquad
  (t_{j-1},z_j,w_j),\ (t_j,z_j,w_j)
\]
with \(t_C\) replacing the second \(x\) at the exceptional
position \(\tau\), and \(t_0=x_\tau\).

To check exhaustiveness, retained rows have disjoint copy sets
and meet every other row in at most one copy. Different occurrence
gadgets have disjoint private pairs, as do different chain steps.
The remaining three rows per step
\[
       (t_j,a_1,b_3),\quad(b_1,b_2,z_j),\quad(a_2,a_3,w_j)
\]
are mutually disjoint, including across steps. Each uses at most
one member of any private pair. The exceptional row containing
\(t_C\) uses the private pair of the **first** step, while the
side row using \(t_C\) is at the **last** step. This is why
\(C>1\) was specified. The occurrence and chain rows can also
meet each other in a single \(t\). Identical rows at a one-element
occurrence cycle supply no distinct third names for any pair.

Consequently the marked names are exactly the copies of variables
with multiple occurrences, together with \(x_\tau,t_1,\ldots,t_C\).
The equivalence classes on copies are precisely the old variables,
with the \(t\)'s in the true class. No verifier row has more than
one marked name. Every retained row has at least two.

* \(E(F,F,T)\) has three. In \(E(x,\bar x,F)\) at least one
  companion occurs elsewhere, since every CNF variable is used.
* The three first-true choices occur 2, 3 and 4 times respectively.
  Their central row has three marks.
* Each choice/literal/slack row has two marks. Its literal also
  occurs in a companion row and its slack is private.

The no-unused-variable condition holds here for every port bit and
every link. For a general signed source an unused companion pair
may be lost by this rule, so this statement need not preserve the
count for arbitrary declared unused variables.

### Recovering signs and removing the clause chains

The unique repeated name within one projected row is \(F\), in
\(E(F,F,T)\). Its other rows identify the disjoint complementary
pairs. In each pair choose the smaller representative as a Boolean
coordinate and the other as its negation. The real source convention
may differ by independently flipping any of these coordinates.

After removing rows containing \(F\), a row with no companion
names is a central choice row. For a choice \(u_i\), collect the
multiset of companion names in its other rows. Its size identifies
\(i=1,2,3\), and the multiset is
\[
                   \{\bar L_i,L_1,\ldots,L_{i-1}\}.
\]
Remove previously decoded literals with multiplicities and take
the companion of the remaining name. This recovers the signed
clause, including repetitions. The unused slack names never
have to be recognized individually.

In the resulting signed width-three list, every original port bit
occurs in at least five clauses from its own exactly-one table.
Every private chain bit occurs in exactly two distinct clauses
with opposite signs. This distinguishes the two types before
any eliminations. Connect clauses sharing a chain bit. Each
component is a path or a single clause. Resolving away the links
recovers the union of the other literals in that component.
Indeed \((A\lor t)\land(\neg t\lor B)\) projected off \(t\)
is \(A\lor B\). Repeated resolution on leaves gives the claim
without choosing which end of the path is first. The code checks
the weaker sufficient tree condition. On the promised image all
these scopes consist of distinct port coordinates.

## Extract the charge without identifying any graph vertex

Group the recovered clauses by their exact variable set \(S\).
For each such set take all its clauses and all clauses whose
scope is a proper subset of \(S\) of size at most three.
In particular all three-bit port domain tables contained in
an edge or vertex scope are present. Enumerate its allowed
assignments \(A_S\subseteq\{0,1\}^S\). Find a basis of the
kernel of the matrix with rows \((u,1)\) for \(u\in A_S\)
over \(\mathbb F_3\). Each kernel vector \((a,-h)\) gives one
local equation. An empty table also permits \(0=1\).

For small examples with degree-one vertices, charges and domains
can have the same three-bit scope. As an optional preference the
code first tries nonempty relaxations on a six-bit scope with
two disjoint three-bit subscopes. It takes the six-bit clauses
and every pair of one-hot domain tables present among the two
groups of smaller clauses, allowing independent polarity flips.
These are subsets of the constraints already used. This can
exhibit cancellation among nonempty local tables even when the
full six-bit table is empty. The ordinary tables are always
included if no earlier proof is found.

Reduce the equations by Gaussian elimination, maintaining the
combination of original rows forming each pivot. If the variable
part vanishes and the right side is nonzero, normalize it to one.

**Why this must succeed.** For the proof alone let \(I_{e,j}\)
be the port bit of residue \(j\) on the directed edge \(e\) in
its original polarity. In the recovered coordinates each is
some \(x\) or \(1-x\). Define the affine form
\[
                   R_e=I_{e,1}+2I_{e,2}\quad\text{over }\mathbb F_3 .
\]
A reverse-port scope implies \(R_e+R_{\bar e}=0\). A vertex
scope implies \(\sum_{e\text{ leaving }v}R_e=b_v\).
This holds for both versions of forbidden tables, because their
domains have already been intersected. In particular all these
equations are in the respective kernel spans, whatever bases
the algorithm happened to choose. Summing the vertex equations
of a connected component and subtracting its reverse-port
equations cancels **each affine form including its constant**.
The result is \(0=\sum_v b_v\) on that component. A nonzero
component charge forces Gaussian elimination to expose a
contradiction. The algorithm never needs to know the forms
\(R_e\), the pairing or the charges.

Conversely a zero total on each component gives a solution.
Set non-tree edges to zero and process a spanning tree from its
leaves, choosing each remaining port to satisfy that vertex and
the opposite port by negation. The root equation then follows
from the total. Set the indicators accordingly and extend the
clause chains. The first-true choices, verifier and physical maps
of Note 13 all admit extensions. This proves the promised
decision statement including its satisfiable controls.

## An independent check of the local equations

The proof verifier in [mod3.py](parity/mod3.py) shares the
physical decoder and the occurrence equality rule with the
extractor. It does not call the signed parser, identify a link,
choose a domain table, compute a nullspace or run elimination.
It can drop any quotient rows, and uses the marked-position
filter for speed. Every remaining row follows from the original
cubic instance.

For each proposed equation on \(S\), try every Boolean assignment
to \(S\) on which the equation is **false**. Require a conflict
by the following rules applied to the quotient triples.

* A name repeated in one triple is zero.
* A one forces the other two entries to zero.
* Two zeroes force the remaining entry to one.
* Opposite facts for the same name give a conflict.

The implementation runs many assignments in parallel by masks
and pools the falsifying assignments for identical ordered scopes.
The final check is the modular sum specified at the start.
All propagations are necessary in any solution. Thus a physical
witness would satisfy every checked equation, contradicting their
sum. This proves soundness also for inputs outside the compiler
image that pass the structural checks.

**Why the extractor's equations pass.** On the image, the pin
gives \(F=0\). The companion pairs now propagate in both
directions. If literal \(L_i\) is false then
\(E(u_i,\bar L_i,z_i)\) forces \(u_i=0\). Two false literals in
a width-three clause therefore force its remaining choice by the
central triple, and hence the remaining literal. Three false
literals give a conflict. These implications work regardless of
the position of the literal. Additional first-true conditions
can only give further consequences or an earlier conflict.

A falsified projected clause has every non-link literal of its
chain false. Start at either end. The first link is forced,
making its opposite occurrence false. Continue down the chain
to a fully false clause. A falsifying assignment for a local
equation must violate at least one of the projected clauses used
to obtain that equation. All their coordinates lie in its listed
scope, including coordinates of coefficient zero. This proves
the propagation test succeeds, even for an equation of a weaker
table. The test does not assume that propagation alone can refute
the unconditioned cubic system.

## Complexity

Let \(\Delta\) be the maximum source degree and \(w\) the
largest recovered scope on the image. Then
\(w\le\max(6,3\Delta)\). No bound on \(\Delta\) is supplied to
the code. It allows a scope of size \(k\) only when
\[
                      2^k\le 64(M+1)^2 .
\]
This includes every promised scope even when the source degree
varies. At a vertex of degree \(d\ge 1\) there are at least
\(2\cdot3^{d-1}\) wrong assignments of valid ports. Each costs
at least one clause and hence \(M\ge 2\cdot3^{d-1}\).
Thus \(2^{3d}=8^d\le 9^d\le(3M/2)^2\).
The budget also prevents exponential enumeration on a spurious
scope outside the image.

There are \(O(M)\) clauses and scopes. A scope produces at most
\(k+1\) basis rows per table, with at most a constant number of
extra six-bit tables. Enumerating the assignments and checking
even a full scan of the clauses per assignment is polynomial.
Gaussian elimination can use dense arrays with \(M+1\) entries
per row and track combinations of the original pivot-generating
equations. Only equations that created a pivot and the final
inconsistent equation can contribute. Thus there are at most
\(M+1\) terms, each with at most \(w\) names. For fixed degree
the certificate has \(O(M\log(M+1))\) bits. Single-assignment
propagation can use occurrence lists and a queue in \(O(M)\)
word operations after quotienting. Each variable gets at most
two facts. The mask version uses only polynomially many bits.

The physical scans use linear space and a linear number of adjacency
operations in \(N\) after reading the weights. Sorting can
replace dictionary indexing with a polynomial bound. Integer
reading and finding the two bits also take polynomial time in
the input length. As usual \(N\) denotes the actual list length.
The streaming interface takes this length as its first field.

## A consequence for Polynomial Calculus in characteristic three

For fixed source degree, the same family has **constant-degree**
Polynomial Calculus refutations over \(\mathbb F_3\) in the
physical and guarded Boolean encodings. In particular, the
characteristic-two lower bound in Note 16 depends on the field.
Here use Boolean axioms \(x^2-x=0\), endpoint pins, and for each
local relation the indicators of disallowed Boolean tuples set
to zero. For the guards use the actual Boolean parity relation
of Note 13 together with its implications and top guard.
Interpreting a binary parity polynomial unchanged modulo three
would change its Boolean zeros.

For the physical encoding a sufficient bound is
\[
                         D=\max(46,w+3).
\]
We give the proof since the semantic inverse of the compiler
alone would not imply this degree statement.

1. **Eliminate a constant block.** For each forbidden boundary
   assignment sum the full assignment indicators over its
   extensions to the block. Each extension violates a local
   relation, so its indicator is obtained by multiplying a
   forbidden tuple by missing factors. Summation removes each
   hidden bit by \(x+(1-x)=1\). Multiplication by \(1-x\)
   is implemented by multiplication by \(x\) and subtraction.
   Endpoint pins work the same way. A path block of length \(l\)
   uses at most \(l+1\) numerical and \(l+1\) selector bits with
   both boundaries, at most 46 for the matching tiles. A crossing
   uses at most 38 and a two-path swap at most 27. Each stage
   works on the boundary equations already derived in the previous
   stage. Complemented ports are just literals in the underlying
   physical variables, and adjacent conventions agree.
2. **Pass along wires.** Local forbidden indicators give any
   valid affine equation on their bits by weighting the indicators
   by its values on the cube and summing. In particular derive
   pins, copy equalities, and both transmitted equalities of a
   crossing or swap. Add successive differences to identify the
   ends of an arbitrarily long wire. Replacing a literal in a
   forbidden product uses its linear difference times the other
   factors. This telescopes with degree at most the product
   arity. Thus the core gives cubic exact-one indicators, and
   its row sums give the occurrence equalities by subtraction.
   Apply the same literal replacement to pass to representatives.
   Coincident factors may be reduced with Boolean axioms. An
   inconsistent repeated assignment has identically zero indicator
   modulo those axioms. These steps involve no multiplication of
   two large block proofs.
3. **Simulate one local check.** For an assignment \(\alpha\)
   falsifying a proposed equation, let \(I\) be its indicator.
   Carry a forced fact \(v=b\) as \(I(v-b)=0\). The initial
   facts follow from the Boolean axioms. To justify a propagation
   on \(r\le3\) distinct row bits, partition by their \(2^r\)
   assignments. For every assignment inconsistent with the
   premises, multiply its contradicted fact by the missing
   \(r-1\) factors, up to sign. For one violating the row, use
   its forbidden indicator times \(I\). In both cases the
   resulting product is zero. All other assignments satisfy
   the conclusion. Summing with weights given by the conclusion
   polynomial derives the new fact in degree at most \(w+3\).
   A conflict gives \(I=0\) by subtraction. Finally sum these
   indicators weighted by the affine discrepancy on the entire
   scope. Boolean interpolation gives exactly that affine
   polynomial, since the other assignments have weight zero.
   Combine the checked equations to derive a nonzero constant.

All expansions take polynomially many lines for fixed \(\Delta\).
For the guarded system substitute the Note 13 expressions into
the physical proof. Put \(d_0=s_0\), \(d_i=s_i+h_i\),
\(c=d_{i-1}\), shared selector \(x=d_i\), internal carry
\(e=a_i c\), outgoing selector \(s_i\), and use the two bottom
copies of \(s_0\). The two summands of \(d_i\) are disjoint by
the guards. These expressions have degree at most two. Each
substituted column or Boolean axiom follows from a constant
number of neighboring local relations, including the preceding
guards where needed for disjointness. To see the degree bound
directly, multiply out on that constant Boolean cube, reduce
powers using the Boolean axioms, and write the multilinear
remainder as a sum of assignment indicators weighted by its
values. Every nonzero term violates one of the local constraints.
The cost in degree is absolute. Simulating multiplication by a
physical variable uses the monomials of its degree-two image,
giving degree at most the maximum of that absolute cost and
\(2D\). This is the substitution argument of
[Note 16](16-polynomial-calculus.md#the-transfer-condition)
and [Buss, Grigoriev, Impagliazzo and Pitassi, Lemma 1](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/lineargaps/journalfinal.pdf).

There is consequently another weights-only algorithm if a fixed
degree bound is known. Start with the span of the physical axioms
in degree at most \(D\). Intersect the current span with degree at
most \(D-1\) by elimination, multiply a basis of that intersection
by each variable and enlarge the span. At stabilization this
contains every degree-\(D\) derivation by induction on its lines.
The number of increases is bounded by the number of monomials,
polynomial for fixed \(D\). Test membership of \(1\).
This argument needs no gadget recognition. The executable method
above recovers a much smaller certificate and does not need to
know the source degree.

## Reproduce the checks

Use Python 3.10 or newer from the repository root with assertions
enabled. The extractor, the verifier and the tests at the cubic
interface use the standard library. For the physical test generator
the versions used here were Python 3.12.14 and NetworkX 3.7.

~~~sh
python3 research/parity/mod3_checks.py
python3 research/parity/mod3_checks.py --full
python3 research/parity/mod3_physical.py --small
python3 research/parity/mod3_physical.py 0
python3 research/parity/mod3_physical.py 1
~~~

The second command includes the first. The full cubic test and the
two large physical tests each need substantial memory. Run them
sequentially. The finite checks for the original local gadgets and
overlap tests can also be repeated.

~~~sh
python3 research/parity/check.py
python3 research/parity/pc_local.py
node research/parity/inverse_compiler.js
~~~

**Cubic tests.** [mod3_checks.py](parity/mod3_checks.py) uses the
existing forward positive and cubic maps, shuffles variable names,
clause vertices and positions, and gives only the resulting triples
to the algorithm. The test oracle uses the withheld permutation
to compare the entire signed clause multiset before and after
chain projection to the generator's clauses, ignoring repeated
literals within a single disjunction. Seventy additional signed
formulas included repeated literals, tautologies and short clauses.
Their exhaustive truth tables gave 212 satisfying assignments in
total across the tests.

The separate Tseitin oracle enumerates all assignments of residues
to undirected edges. Thirty small tests included paths, parallel
edges, a triangle and a disconnected graph. Fifteen were feasible.
An additional two-component example with charges (0,1,0,2) has
global sum zero and was refuted. Forged certificates with either a
changed constant or the unsupported sole term claiming an empty
scope contradiction were rejected on these Tseitin tests.

| Graph | Forbidden tuples | Cubic rows | Terms for balanced charges | Terms after adding one |
|---|---|---:|---:|---:|
| Triangle | full | 138,900 | 0 | 12 |
| K4 | valid ports only beyond domain | 66,396 | 0 | 17 |
| K4 | full | 1,469,556 | 0 | 16 |

Here balanced charges are (0,1,2) or (0,1,2,0), and the change
is at vertex zero. Zero terms means no refutation. For each
inconsistent test with minimum degree at least two, the check
also requires multiple different scopes and a nonzero variable
coefficient in every equation. In these graphs the individual
edge and vertex tables with their port domains are all nonempty.
The inconsistency needs the combination.

**Physical tests.** [mod3_physical.py](parity/mod3_physical.py)
uses the drawing of Note 13. To generate larger examples it sweeps
the numerical edges in order. A selector segment spans a unit
horizontal interval and a numerical edge lies between consecutive
vertical levels. For nonincident segments a crossing occurs exactly
when the unit interval is strictly inside the numerical horizontal
range and the selector endpoints straddle the numerical levels.
Indeed the numerical segment stays vertically between the selector
endpoints throughout that horizontal interval and crosses from one
side to the other. Thus crossings along a numerical edge are ordered
by horizontal intervals and along a selector edge by vertical levels.
The generator checks its two-page coloring of the numerical edges
in selector order by a nesting stack per page, then chooses the
matching blocks by the local cyclic orders of the ports.

The small mode compares this sweep with the exact rational drawing
and checks the generated final layouts with the existing layout
test. It exercises a stream of actual integers on 51,630 columns
and pairs of set-bit positions on 1,624,302 columns, reversing
and rotating the traversal. These two smoke tests use an empty
signed formula and contradictory signed units.

For the larger physical tests take one undirected edge and charges
(0,0) or (0,1), with the valid-port restriction. Both have 3,492
cubic rows and 52,764 columns before planarization. Only the final
weights, streamed as pairs of bit positions, and their number cross
the decoding interface. The generated and recovered cubic incidence
multisets agree exactly. The two final widths observed were
63,009,966 and 63,007,398 respectively. The first gave no proof.
For the second, one run gave the following five-term certificate
on the common ordered scope (44,52,162,170,185,197).

| Multiplier | Coefficients in scope order | Right side |
|---:|:---:|---:|
| 1 | 1 0 2 1 0 0 | 0 |
| 1 | 0 2 0 0 1 1 | 0 |
| 2 | 0 1 0 0 1 1 | 2 |
| 1 | 0 2 2 0 0 0 | 2 |
| 2 | 1 0 1 1 0 0 | 2 |

Their weighted right sides sum to 10, hence to one modulo three.
At degree one the full joint scope already has no legal assignment.
The five rows illustrate the optional relaxations. Evidence of a
genuinely multi-scope sum comes from the higher-degree cubic tests.
Layout choices can change the reported sizes, labels and proofs.
No large expander was physically materialized and the Polynomial
Calculus argument is a proof on paper. There is no Lean claim.

**Own input.** Put the number of weights on the first line, then
one hexadecimal integer with a 0x prefix or two zero-based bit
positions per line. No template, label or direction fields are
accepted.

~~~sh
python3 research/parity/mod3_weights.py weights.txt > proof.json
python3 research/parity/mod3_weights.py weights.txt --verify proof.json
~~~

Run the second command when the first exits successfully. Otherwise
the search reports UNKNOWN. This interface makes no claim to decide
whether an arbitrary input belongs to the promised image.

## Independent review

The review checked the two-variable-overlap criterion before the
occurrence quotient, the distinction between port coordinates and
signed chain links, the scope budget, and the degree bounds for
physical-to-guarded substitution. Its key soundness check is
separate from recognition: each proposed affine equation is
verified as a consequence of the recovered triples, and every
physical solution maps to a solution of those triples. Completeness
uses the stated compiler-image promise; absence of a certificate
outside that promise does not imply satisfiability.

In [the independent checker](parity/mod3_independent.py), the source
oracle enumerates edge residues directly, without the signed parser
or affine derivation. It agrees on 24 further instances (15 feasible,
9 infeasible), with independently permuted indicator names, signed
chain polarities, and relabeled cubic rows. The cases include
parallel edges and inconsistent components with zero *global*
charge. A separate scalar implementation derives the equality
classes and replays 705 falsifying assignments for a bounded subset
of the certificate terms, without calling the bit-mask propagator.
All 24 altered or deliberately invalid certificate requests fail.
There is no claim of Lean verification.

~~~sh
python3 research/parity/mod3_independent.py
~~~

The review also reran both full cubic K4 cases (1,469,556 rows
each) and both large physical cases (63,009,966 and 63,007,398
columns), in addition to the smaller physical checks. In the large
physical runs all 3,492 recovered cubic triples matched the forward
generator. The feasible case gave no certificate; the infeasible
case reproduced the displayed five terms exactly. A column here is
a position in the sparse weight representation, not a byte or an
independent Boolean search variable.

## A Boolean split can succeed where the affine search fails

This is a limit of the search, not of the certificate format or of the theorem
above. Take a cycle of Boolean variables with a disequality on each edge,
encoded by the two signed clauses on that edge. For odd length, alternating
Boolean values around the cycle is impossible. But the local affine equation
on each uncomplemented edge is $u+v=1$ over $\mathbb F_3$, so the system
has the solution with every variable equal to 2. Complementing a variable
acts over the field by $u\mapsto1-u$ and fixes 2. Thus independently
relabeling or complementing the cycle variables does not remove this
affine solution. These signed formulas are outside the Tseitin promise.

Use the same equality quotient and the same Boolean propagator as the
verifier. For each surviving variable $v$, test the two assignments
$v=0$ and $v=1$. If both conflict under propagation, the existing
certificate term `[[1,[v],[0],1]]` is valid: its local equation
$0\cdot v=1$ is validated by rejecting both Boolean assignments, while
its global sum is already $0=1$. No change to the checker is needed.
Each one-bit trial uses a two-bit assignment mask; the number of row
incidences processed per trial is linear in the quotient size. This
extra search is optional and its failure still means unknown. It is
not an algorithm for arbitrary cubic exact-one instances.

[Executable checks](parity/mod3_probe_checks.py): the independent
Boolean oracle enumerates each signed formula directly. For 12 choices
of signs and ordering at each cycle length 3 through 7, the affine
search returned no proof; the one-bit split produced checked proofs for
all 36 odd controls and none of the 24 satisfiable even controls.
A bogus certificate was rejected on each even control. For seed 5 at
lengths 3 and 4, the physical compiler produced respectively 6,084,402
and 8,944,230 columns. From unannotated two-bit positions in a rotated
and reversed traversal, the decoder recovered all 552 and 732 cubic
rows, and the proof replay accepted only the odd cycle. This checks an
extension beyond the signed Tseitin promise, not completeness on a
broader NP-complete family. No new Lean certification is claimed.

Run from the root with Python and NetworkX (NetworkX is only needed for
the optional physical round trips):

```sh
python research/parity/mod3_probe_checks.py
python research/parity/mod3_probe_checks.py --physical 3 4
```

## Adaptive branches can be smaller than a fixed Boolean scope

This is ordinary case splitting with unit propagation, not a new
general SAT algorithm. Compare only two restricted ways to use the
same quotient propagator: a fixed scope whose every assignment
conflicts, and a binary tree that may choose different variables in
its two branches.

Take two disjoint triangles of disequalities, with a single selector
\(g\). Guard every clause of the first triangle with \(g\), and every
clause of the second with \(\neg g\). In the source system a local
table contains a full plane of assignments when its guard makes the
clauses vacuous, plus points off that plane when the corresponding
edge has its two bits unequal. Its affine hull over \(\mathbb F_3\)
is full, so these scope tables give no affine contradiction. The
Boolean formula is impossible: each value of \(g\) requires a
different odd cycle of disequalities. Splitting on \(g\), then on
one vertex of just the active triangle, gives four propagation
leaves at depth two.

More generally, with \(k\) selector bits, give each of their
\(2^k\) assignments a disjoint triangle. For each triangle clause
add the disjunction of selector literals saying that the selector
differs from that triangle's assignment. There is a source-CNF
case-split tree of depth \(k+1\): assign the selector, then one
vertex of the chosen triangle. Conversely, if a fixed scope misses
all variables of some triangle, choose that triangle's selector
and give any compatible values to the remaining variables of the
scope. Even adding the entire chosen selector as extra information
leaves only unpinned binary disequalities in the chosen triangle;
all other guards are true. There is no unit conflict. Therefore
a successful fixed scope in this source encoding must meet all
\(2^k\) triangles. This lower bound does **not** apply to other
proof systems, to algorithms that derive binary implications, or
automatically to the auxiliary variables of larger compilations.

[The optional depth-two checker](parity/mod3_adaptive.py) validates a
tree from recovered quotient names alone. Each internal node splits
a new variable into 0 and 1, and each leaf must conflict under the
assignment on its own path. Thus the four leaves need not share one
scope of size two. For this compiled example one can also take
the union of the two branches' variables and use the original
fixed-scope format, but it tests eight assignments instead of four.
Neither format replaces the existing affine checker.

[Checks](parity/mod3_adaptive_checks.py): five permutations and sign
changes for each of the 3+3, 3+4, 4+4 and 5+5 guarded cycles. The
depth-two procedure refuted all ten unsatisfiable inputs and none
of the ten satisfiable controls (checked by direct source
enumeration); the affine search returned no proof on all twenty.
On each 3+3 compilation, every fixed scope of size at most two
failed, even allowing **all** names exposed by the quotient
propagator, not only source variables. The source-only
two-selector check separately tests 470 scopes of size below four.
The weights-only physical test recovered 1,104 cubic triples from
18,622,182 columns and replayed the adaptive tree on the unannotated
weights. No new Lean certification or runtime lower bound is claimed.

```sh
python research/parity/mod3_adaptive_checks.py
python research/parity/mod3_adaptive_checks.py --physical
```

### Exponential fixed-scope gap on the compiled quotient

The preceding source-level gap survives the specified compilation
and the exact propagator of this note, even when a fixed scope can
choose auxiliary names. This is a restriction on *one* all-assignments
UP test, not on combinations of scoped affine equations, other SAT
methods, or the complexity of the decision problem.

Use k ≥ 1 selector bits and m = 2^k separate triangles. For
each selector word j, prepend to every clause of triangle j
the ordered list of literals that are all false exactly on word j.
Reduce a clause of width greater than three by replacing
`(a,b,rest...)` by `(a,b,z)` followed by `(-z,rest...)`, with a
fresh z for each split. Put the selector literals before the two
edge literals. Apply the existing signed-to-positive and cubic
compilers to this 3-CNF.

**The quotient in this claim.** In the canonical cubic construction
the wire rows sharing their two auxiliaries identify the copies of
each positive-source name, including the rerouted true constant with
the chain of true copies. In the retained rows (original triple has
at least two marked outer occurrences), only the positive-source
triples remain. To see the pair pattern, the wire pair consists of
the two auxiliaries of the same occurrence; the chain pair consists
of the two private auxiliaries of the same true-chain link. The
remaining three rows per source triple use respectively one true
name and two different occurrences' wire auxiliaries, two wire
auxiliaries of the second kind and one chain auxiliary, and two of
the first kind and the other chain auxiliary. None repeats a pair
of another row. Each wire row has at most one outer occurrence;
each true-chain row has exactly one; the three remaining rows have
at most one. A positive-source triple has at most one singleton
name: its private slack, the unused polarity in a complement row,
or the initial true constant (also linked via its chain). All
non-singleton source names are marked by their wire pairs.
This argument concerns the displayed canonical compiler image, not
arbitrary cubic instances.

**Adaptive upper bound.** Branch on the selectors, then on one vertex
of the active triangle. The active 3-CNF links propagate true in
order, leaving the paired disequality clauses. Each assignment to
the vertex forces an alternating coloring and conflicts. The
exact-one positive gadget simulates source clause UP: when all but
one literal are false they cannot be chosen, the remaining witness
must be one, and that witness enforces its literal. If every literal
is false all witnesses are zero and conflict. The two polarities
of each name are connected by their exact-one row with zero. Thus
the quotient admits a depth-k+1 adaptive tree with 2m leaves.
This is a mathematical tree bound; the optional public depth-two
tree verifier above has not been widened.

**Fixed-scope lower bound.** Assign the selectors to activate a
block j missed by the scope. Such a block exists for any scope
of fewer than m names: private vertices, chain variables and
positive witness/slack names each belong to one block, and constants
and selectors need not be charged to any block. Set vertices in
inactive blocks arbitrarily. In each guard chain set its outgoing
link to true exactly when both literals preceding it in its own
ternary clause are false. With this choice the inactive final
clauses are satisfied regardless of their vertex values, and the
active final clause reduces to its last two literals. Extend the
inactive gadgets and all guard-chain gadgets to satisfying local
assignments. For each active final gadget fix only values common
to all of its local satisfying assignments. Both values of either
vertex occur in those local assignments, so no disagreement
arises when the local restrictions meet at a shared vertex or
its complement. Each retained row can still be satisfied locally;
each of its free names can attain both values in that row. Thus the
resulting partial assignment is UP-stable, contains values for
every name outside block j, and witnesses one nonconflicting
assignment to the given scope by monotonicity of UP. Therefore at
least 2^k names are needed for a single fixed scope that closes
on every branch.

[The executable check](parity/mod3_guarded_scope_checks.py) verifies
the relabeled quotient and these stable partial assignments at
(k=1,2,3,4), with a SAT control replacing the final triangle by
an even cycle at each size. It also checks the adaptive leaf
patterns with the unmodified quotient propagator; on SAT controls
the even branch does not close. The largest control has 37,104
cubic triples and 4,224 retained names. These are cubic-quotient
tests, not additional physical weight replays.

### Summing arbitrary one-block affine equations still fails

The preceding fixed-scope lower bound does not itself rule out
the affine verifier, which can add many independently justified
equations. Here is a narrower obstruction that does apply to such
sums. For k ≥ 2, no sum of UP-justified F3 affine equations can
refute the all-odd family if each equation uses only the common
names and private names from at most one block. Common names are
the selectors with their complements and the constants. The
restriction is on support, not width: a row could use every
private auxiliary of its one block. This does not claim that a
particular extractor always obeys the restriction.

Fix block j. At each selector word different from j, fill the
inactive block with a genuine Boolean assignment (including its
chain and gadget auxiliaries). Such values are compatible with a
UP-stable partial assignment of the whole quotient: fill every
other inactive block, and leave the one active block locally
consistent as above. Therefore no equation supported on block j
and the common names can be accepted by the UP justification if
it fails on any of these inactive witnesses.

The selector parts of the inactive witnesses affinely span F3^k.
In coordinates obtained by flipping the one bits of j, take the
k unit vectors and the sum of the first two. The unit vectors
span the affine hyperplane with coordinate sum one, and their
sum lies outside it. Thus the affine hull of the witnesses has
a point above **any** common F3 selector vector. Choose the same
vector for every block, with complementary coordinates set
accordingly and the constants fixed. The resulting block lifts
fit together because the private names are disjoint. They
satisfy every one-block affine equation simultaneously, so no
linear combination of those equations can give 0 = 1.

[The check](parity/mod3_guarded_affine_checks.py) constructs
these points above the all-zero selector vector on relabeled
cubic quotients with k from 2 through 4, using both the all-odd
instances and the even-cycle SAT controls. An independent scalar
UP routine checks that each complete inactive-block witness
with its selector word survives on the entire quotient. The
assembled point is checked on every retained triple. The
adaptive refutations above nevertheless close the all-odd
cases. No result here rules out affine equations mixing private
variables from multiple blocks, nonlinear certificates, or
general SAT algorithms.

### A cross-block affine row closes the two-selector case

The one-block restriction above is necessary. For the existing
k = 2 compiled all-odd family, the **unmodified** affine verifier
accepts a five-equation certificate after the addition of one
cross-block row. This is a result for the specified compiler and
two selectors, not a general width bound for multiple selectors.

In each block j, consider the initial split clause (g,h,z)
of one guarded edge clause, where the guard literals g and h
are both false precisely when j is active. The positive compiler's
third first-satisfied witness u_j is true precisely when the two
guard literals are false: if either is true the first true
literal must be chosen; if neither is true only the third
witness remains and its choice requires z. The quotient UP
rules justify this Boolean truth table under pins on the guards
and the witness. Therefore under all four selector words the
four u_j have exactly one true member.

This gives the affine row u_0 + u_1 + u_2 + u_3 = 1.
Include the two selectors in the justification scope with
zero coefficients, so UP can check each falsifying assignment
directly. The remaining four rows are u_j = 0, each checked
with zero coefficient on a vertex of its block: pinning
u_j to one activates the triangle, and either Boolean value
of its vertex then conflicts by UP. Add twice each of those
four rows over F3 to obtain 0 = 1. In the control in which
one block is an even cycle, the corresponding witness is
allowed to be true, and the five-row proof does not exist by
this construction.

[The extractor](parity/mod3_guarded_proxies.py) does not
use compiler names or a witness table in its input. It gets
the selectors from the intersection of projected signed
clause name sets, then identifies candidates by their UP
signatures under the four selector words. Each candidate
is tested with a vertex of its residual block. The independent
verifier checks the actual conflicting assignments and
affine sum on the quotient, not the extractor's interpretation.

[Tests](parity/mod3_guarded_proxy_checks.py) include eight
relabeled and shuffled all-odd instances and eight SAT controls
with a constructed witness. The general extractor above finds
no certificate on these fixtures; the specialized search
refutes all eight UNSAT cases and no control. An independent
scalar UP implementation replays the falsifying assignments
for one accepted certificate. This test begins with unlabeled
cubic data, without a new physical-layout benchmark.

### A modified encoding admits a constant-scope certificate

The two-selector construction above does not automatically
scale by taking the last link of each original clause split.
Those links encode one-way implications, not exact prefix
indicators. Indeed an inactive block can have that last link
true in a satisfying assignment: activate the even control
block, set all intermediate links of one inactive clause to
true, and satisfy its final edge separately. The other
clauses of the inactive block need not share those settings.
This only rules out reading those links as exact indicators.

For a separate encoding of the same guarded-cycle decision
instances, introduce a shared Boolean indicator for each
selector prefix. At depth one use the first selector and
its complement. For each prefix p and next selector bit g,
introduce l iff (p and not g) and r iff (p and g), using
the usual two binary clauses and one ternary clause for each
biconditional. Guard the disequality clauses of each block
by the negation of its leaf indicator. This modified 3-CNF
is equisatisfiable: every selector word extends uniquely
to all prefix indicators and activates exactly its block.
Apply the same positive and cubic compilers as before.

The unmodified quotient verifier accepts the following:
- For each internal prefix use l + r − p = 0, with g
  included as a zero-coefficient name for UP justification.
  Under either bit for g, UP fixes one child to zero and
  enforces equality of the other child with p.
- For each leaf use p = 0, verified under both bits of
  a vertex of its block: a true leaf activates the odd cycle,
  whose alternating coloring then conflicts in either case.

The internal rows telescope: their left sides sum to the
sum of the leaves minus the sum of the two depth-one
indicators, which is the constant one. Adding twice each
leaf row gives 0 = 1 over F3. There are 2^(k+1)−2 rows and
at most four names in each justification scope, independent
of k. This number of rows is linear in the number of blocks
already explicit in the input. This is a property of the
modified encoding, not an upper bound for the old
clause-by-clause split or a result about arbitrary inputs.

[The extractor](parity/mod3_guard_tree.py) recognizes
AND-gate clauses in the signed reconstruction, looks for
a shared selector split on each frontier, and uses quotient
UP to find the leaf pivots. It tries finitely many first
selector candidates and refuses ambiguous next levels, rather
than searching arbitrary layouts. A returned proof is
independently verified on the original quotient. The
[test](parity/mod3_guard_tree_checks.py) covers k from 2 to 6,
15 shuffled and relabeled all-odd fixtures and 15 controls
with a constructed even-cycle witness. The largest refuted instance
has 67,380 cubic triples and 126 proof rows. It also checks
the old-link counterassignment for k from 3 to 6. These
are tests on unlabeled cubic data, not physical-weight replays.
