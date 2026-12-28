# Global binary sums and a change of alphabet in polynomial calculus

Note 28. Base [45bbaadc6b7c59a703f1b1e42598295de206cc15](https://github.com/Leonardo-Italia/p-vs-np-open-notebook/tree/45bbaadc6b7c59a703f1b1e42598295de206cc15).
[Finite checks](parity/phase_checks.py), [explicit PCR derivations](parity/phase_pcr.py)
and [independent replay](parity/phase_verify.py).

## 1. A separation on the same instances

What happens to the notebook's lower bounds if we let a proof name
a sum of **all** the bits? Sections 1–6 work in characteristic two.
Write $K=\mathbb F_4=\mathbb F_2[\omega]/(\omega^2+\omega+1)$.
A proof may use all coefficients in $K$ on either side of the
comparison.

* Even with names for every parity of the original bits, some
  planar instances require exponentially many distinct monomials
  in the square root of the column count.
* On the very same instances it suffices to add names for
  $x+\omega$ on individual bits to get polynomial-size proofs.
  Each such name has two nonzero values. A product can record
  addition modulo three.
* There is a quantitative obstruction. With both kinds of names,
  every short proof must have **one monomial** in which the number
  of uncancelled shifts grows at least linearly in the source size.

We also combine global binary sums with the growing Boolean gate
depth and large local names of [Note 27](27-gate-depth.md).
The two types of auxiliary variables can occur together in arbitrary
products and proof lines. The permitted dependencies in their
definitions matter. Section 7 then classifies, over each fixed
finite field, which bounded-arity functions suffice to give short
proofs on a family chosen independently of those functions.

**Proof rules.** Use explicit polynomial calculus with resolution
(PCR). A line is an ordinary polynomial equated to zero. Start
with Boolean and formal complement equations for the input bits
and the falsifying monomials of their local tables. Infer linear
combinations and multiplication by one formal variable. End with
$1=0$. Count $S$, the number of distinct formal monomials in the
whole proof after collecting coefficients, including the used
axioms. There is no free substitution or reduction of powers.

For a fixed integer $r\ge1$ add any number of formal variables $Z$
with initial equation

$$
Z-H_Z(x)=0,\qquad H_Z\in K[x],\qquad \deg H_Z\le r .
$$

Here $x$ are the original input bits. There is no support bound.
The degree bound is syntactic, measured on the written polynomial
after collecting like terms and **before** using any identities.
Formal complements may occur, with degree one each. Interpret
them as $1-x_i$ when evaluating functions. Each name has a single
fixed definition. For Boolean-valued definitions on the full input
cube also allow
Boolean and complement axioms, treating the complementary name as
defined by $1-H_Z$. The other variables are field-valued and have
no Boolean axioms. The equation $Z^4-Z=0$ may be used for any
of these names. A definition remains fixed even when its equation
is unused. Section 5 specifies extra rules for a second result.

**Measuring the nonzero values.** Use the unique multilinear
polynomial of a function on the Boolean cube, denoted by
$\operatorname{ml}$. Write each definition on that cube as

$$
H_Z=b_Z u_Z,\qquad b_Z=\operatorname{ml}(H_Z^3)\in\mathbb F_2[x],
\qquad u_Z(x)\in K^\times.
$$

Thus $b_Z$ detects nonzero values. Choose $u_Z$ once for each name,
agreeing with $H_Z$ at nonzeros and of multilinear degree at most
$3r$. Such a choice always exists by taking
$\operatorname{ml}(H_Z+1-H_Z^3)$. For a scalar times a Boolean
function take the constant nonzero scalar, using 1 for the zero
function. For a formal monomial $M$ put

$$
U_M=\operatorname{ml}\left(\prod_Z u_Z^{e_Z(M)}\right),\qquad
\delta=\max_M \deg U_M ,
$$

where $e_Z(M)$ is its exponent and the maximum is over the proof.
Call this the phase degree. Original bits and Boolean literals have
unit part 1. The measure uses independent input bits, before any
restriction to clauses. The lower bound holds for every permitted
consistent choice, so one may minimize over the choices.

**Theorem 1 (direct compilation).** Take the two-prime expander
family of [Note 24, Section 6](24-local-proof-size.md#6-a-uniform-hard-family-and-the-physical-instance)
on $n$ vertices. Use its width-three CNF, either of its compiled
physical encodings, or the [Note 25, Appendix A](25-addressed-proofs.md#appendix-a-the-window-transfer-and-the-size-of-its-face-parameter)
window compilation of that CNF, with or without private pivots.
For fixed $r$ every proof above satisfies

$$
\log S+\delta=\Omega_r(n).
$$

On each of these families there are proofs of polynomial total
monomial size with just the extra definitions $Z_x=x+\omega$
for certain individual input bits. They have $\delta=O(n)$.

The physical instances have $N=O(n^2)$ columns and all the
[Note 13](13-guarded-parity.md) promises, including one selector
cycle, alternating target, strict distinct two-bit weights,
planar bipartite subcubic union and matching overlap. For windows
the minimum field-face cover satisfies $f=\Theta(n^2)$. The CNF
size is $\Theta(n)$. Thus for binary definitions alone we get
$2^{\Omega_r(\sqrt N)}$ in the physical case and
$2^{\Omega_r(\sqrt f)}$ for windows. In particular these bounds
apply over $\mathbb F_2$ with arbitrary affine definitions.
The ground field for the lower bound may already be $K$.
It is permission to use **field-valued factors** that changes
the upper bound here.

**A concrete reading of the trade-off.** Allow arbitrary binary
definitions and the shifts $x+\omega$. A shift cubed is 1 on the
cube. Its first and second powers are nonconstant affine functions.
The degree of the product after multilinearization is exactly
the number of distinct shifted bits with total exponent nonzero
modulo three. Indeed each contributes one nonzero leading
coefficient in a separate variable. Shifting a complemented bit
just negates the exponent modulo three. Thus $\log S=o(n)$ forces
$\Theta(n)$ such bits together in some monomial on the CNF
family, and $\Omega(n)$ on both compiled families. The upper
construction needs only $O(n)$ of them. The conclusion counts
surviving powers in a product, even if a proof introduces far
more shifts or uses large exponents.

## 2. A product comparison using a common multiplier

The algebraic input is [Pang, Theorem 4.3, version 2](https://arxiv.org/pdf/2610.00837v2#page=8),
building on the common-multiplier idea in
[Braun, Section 7](https://arxiv.org/pdf/2609.23015v2).
Pang applies it to resolution over polynomials. Here we need a
single linear assignment of images to **formal monomials**, so
that even cancellation between unrelated terms in a PCR line
is respected. Related lower bounds for semantic depth-three and
depth-four polynomial calculus over $\mathbb F_2$ appear in
[Alekseev, Gryaznov, Itsykson, Pitassi, Robere and Tzameret](https://www.doc.ic.ac.uk/~itzamere/Reslin_Simplification.pdf).
We use syntactic inferences and do not claim a result for their
semantic rules.

Use $v$ Boolean variables $y$ and a polynomial system $Q$ over
$\mathbb F_2$ containing their Boolean axioms. Let $C_D$ be the
linear space of consequences derivable in ordinary polynomial
calculus of degree at most $D$, and assume $1\notin C_D$.
Write $\equiv$ for equality modulo this **space**, extending
scalars to $K$ when needed. Zero membership over $K$ of a
binary polynomial is unchanged, by taking its two binary
coordinates in the basis $1,\omega$. If $A\equiv0$ then
$AB\equiv0$ whenever $\deg A+\deg B\le D$. Derive the
products term by term. This also holds after scalar extension
by splitting into coordinates. Boolean multilinearization is valid
up to the degree of the expression being reduced. We will not
use a quotient ring with unrestricted multiplication.

**Input from Pang.** Put $N_v(k)=\sum_{j=0}^k\binom vj$. Given
at most $S$ lists of binary polynomials $g_{M,i}$ of degree at
most $d$, choose integers $k,\ell$ with

$$
d\le k\le v,\qquad k+d+\ell d\le D,\qquad
S(1-\eta)^\ell<1,\qquad
\eta=\frac{N_v(k-d)}{2N_v(k)} .
$$

Then there is a common binary $F$ of degree at most $k$ with
$F\not\equiv0$ and, per list, an approximator

$$
P_M=\prod_{j=1}^\ell (1-q_{M,j}),\qquad
q_{M,j}\in\operatorname{span}_{\mathbb F_2}\{g_{M,i}\}_i,
\qquad F P_M g_{M,i}\equiv0\quad\text{for all }i.
$$

This is Theorem 4.3 specialized to characteristic two. Its
hypothesis on $Q$ is just the Boolean axioms and $1\notin C_D$.
For an empty list take 1. Write $a=\ell d$. Telescoping gives
$1-P_M=\sum_i V_{M,i}g_{M,i}$ with $\deg V_{M,i}\le a-d$.
For lists of length at most $\ell$ we may instead take the exact
product $\prod_i(1-g_{M,i})$ by using each $g$ once and padding
with zero forms. The error conditions then hold by Boolean
multilinearization at degree at most $k+a+d$.

**Lemma 2.** Suppose each list consists of the failure bits
$g_Z=1-b_Z$ of the factors of a monomial, counting repetitions.
For two occurring monomials $M,MZ$ whose lists differ by the
appended factor $Z$, if $k+2a+2d\le D$ then

$$
F P_{MZ}\equiv F P_M b_Z .
$$

Indeed $F P_{MZ}(1-P_M)\equiv0$ by the error conditions for
the inherited factors, and $F P_{MZ}(1-b_Z)\equiv0$ by the new
one. Conversely $F P_M b_Z(1-P_{MZ})\equiv0$ by the old
error conditions and $b_Z(1-b_Z)\equiv0$. The telescoping
coefficients above fit the stated degree limit. Both sides
therefore agree with $F P_M P_{MZ} b_Z$. We can use a fixed
ordering, since only inclusion with multiplicity matters. Use
the same $P$ for identical lists, indexing the application by
distinct lists. This removes any need for a union bound over
inferences or lines.

## 3. The bottom equations

We recall a convenient degree certificate, including the extra
local axioms needed in Section 5. Take a connected oriented
bounded-degree loopless expander on $n$ vertices with edge
expansion at least one, counting parallel edges. Existence for
all large $n$ follows from the permutation construction of
[Note 25, Section 4](25-addressed-proofs.md#an-inconsistent-source-shared-by-all-fields).
Use incidence $D_G$ positive at tails, edge values in $\mathbb F_3$
and charges $q$ of total one. Represent each edge by three Boolean
indicators $y_{e,j}$. There are $v=\Theta(n)$ variables. Set
$D=\lfloor n/16\rfloor$.

On any set of at most $D$ edges use the legal projection of
[Note 24, Section 2](24-local-proof-size.md#2-legal-projections-of-an-inconsistent-system).
Correct the imbalance at one vertex of the giant remaining on
deleting these edges, solve the corrected system and project.
These sets extend surjectively to larger scopes up to $D$, in
the sense that every legal smaller assignment extends. A fully
read star satisfies its own uncorrected row.

Use as $Q$ the Boolean axioms and all binary polynomials of
degree at most $D$ supported on at most $D$ edges and zero on
their legal projections. This finite system includes equations
enforcing one-hot encodings. It is an auxiliary system for the
lower bound. It need not be efficiently listed. The justification
that $1\notin C_D$ is the character map of
[Note 26, Section 4](26-switching-local-proofs.md#4-a-common-linear-map-for-all-proof-lines).
Here are details for this choice of $Q$.

Evaluate a degree-$D$ monomial on one-hot inputs and expand it
over $K$ in characters $\chi_l(z)=\omega^{l\cdot z}$ supported
on its at most $D$ edges. Identify labels $l,l'$ when
$l-l'=D_G^\top u$ with $u$ supported on fewer than half the
vertices, identifying their vectors with phase $\omega^{u\cdot q}$.
The potential is unique by connectivity and has support at most
$2D$ by expansion. Two witnesses add to a small witness since
$4D<n/2$. This gives consistent classes with one nonzero basis
vector per class.

On a common small edge set the annihilator of the projected
incidence kernel consists of gradients supported there. Indeed
extend the label by zero and take the orthogonal complement of
the full kernel. Normalize its potential to vanish on the giant,
so its phase uses the uncorrected charges. The other classes
restrict to independent characters up to nonzero scalars, by
Fourier inversion on a group of order a power of three. Thus
each axiom maps to zero. Multiplying a zero image by an edge
indicator shifts all labels by the same single-edge characters
and preserves their relations and phases, provided the terms
fit in degree $D$. Linear combinations preserve zero as well.
The constant one has nonzero image. This proves the required
degree certificate, uniformly in the charges.

Represent a Boolean table of $j$ edges by summing the products
of $j$ indicators for the accepted tuples. This gives a binary
polynomial of degree at most $j$ and a total Boolean function even
on malformed Boolean encodings. Equality on legal assignments on a
common scope of at most $D$ edges now gives $\equiv$ whenever
the compared polynomials have degree at most $D$. The same
holds over $K$ by taking the two coordinates separately.

## 4. Proof of the direct lower bound

Activate the ternary branch of the guarded two-prime formula.
Fix the unused indicators and compute the prefix links directly.
Use the bounded-support substitution of [Note 24, Section 6](24-local-proof-size.md#6-a-uniform-hard-family-and-the-physical-instance)
and [Note 25, Section 5](25-addressed-proofs.md#5-what-can-one-group-see).
Thus each target bit becomes a table of at most $J$ bottom edges,
for a fixed constant $J$, including in the physical and window
compilations. Each original table is valid on the legal projection
of its transferred scope. In particular long wire sequences copy
the original signals. Substituting gates one after another without
this support control would not suffice.

Write $X_i(y)$ for the resulting binary polynomials, with
complements represented by $1-X_i$. For the analysis include
original literals among the factors in Lemma 2, using their
transferred values as binary parts, with unit part 1. For each
other factor substitute $X$ into $b_Z,u_Z$ and multilinearize
on the bottom cube. Denote the results by $b_Z^*,u_Z^*$.
Their degrees are at most $d=3rJ$. The $b_Z^*$ have binary
coefficients. The field-valued literal has exact value
$H_Z^*=\operatorname{ml}(H_Z(X))$ of degree at most $d$.
Define

$$
U_M^*=\operatorname{ml}(U_M(X)),\qquad \deg U_M^*\le J\delta.
$$

This bound uses cancellation **before** substitution. The
identity $U_{MZ}^*=\operatorname{ml}(U_M^*u_Z^*)$ holds on the
entire bottom Boolean cube because $X$ is Boolean there. It
requires only small degrees to compare the two representatives,
regardless of the number of factors in $M$.

Suppose $\log S$ and $\delta$ are both sufficiently small
multiples of $n$. Use

$$
k=\lfloor D/8\rfloor,\quad \ell=\lfloor D/(16d)\rfloor,
\quad a=\ell d,\quad J\delta\le D/16 .
$$

For fixed $d$ and large $n$, $N_v(k-d)/N_v(k)$ is bounded
below by a positive constant. For example
$N_v(j-1)/N_v(j)\ge j/(v+1)$ for $1\le j\le v$ by the
ratio of consecutive binomial coefficients. Thus the hypotheses
in Section 2 hold for small enough $\log S/n$. For all subsequent
comparisons we have room even for

$$
k+2a+2J\delta+6d\le D .
$$

Use the single $F$ from Section 2. Map each occurring monomial
linearly to the class of

$$
F P_M U_M^* .
$$

For multiplication by $Z$, Lemma 2 and the unit-part identity give

$$
F P_{MZ} U_{MZ}^*\equiv F P_M U_M^* H_Z^* .
$$

In detail, first use the lemma and multiply the resulting
difference by $U_{MZ}^*$. Then use Boolean multilinearization
to compare $b_Z^* U_{MZ}^*$ with $U_M^* H_Z^*$, and multiply by
$F P_M$. The same argument applies to original literals.
Multiplication by one formal variable is injective on monomials,
so all pairs required by an inference occur in the proof.
If a line has zero image, multiplying its representative by
$H_Z^*$ preserves zero within the degree bound. This handles
arbitrary cancellations in addition and multiplication.

Every individual axiom monomial has bounded length, so take
exact $P_M$ there. The image of each axiom is $F$ times its
ordinary transferred evaluation modulo the allowed reductions.
Original axioms vanish by legality. Definitions, their Boolean
and complement axioms where applicable, and fourth-power equations
hold on the full bottom Boolean cube. All these checks have bounded
degree before multiplication by $F$. But 1 maps to $F\not\equiv0$.
This proves the lower bound of Theorem 1.

**Growing degree.** The same calculation gives constants
$c_0,c_1,c_2>0$ such that for $1\le r\le c_0\log n$,

$$
\delta\ge c_1 n \quad\text{or}\quad
\log S\ge (n/r)\exp(-c_2 r).
$$

Indeed $d=3Jr$, $\ell=\Omega(n/r)$ and
$\eta\ge\tfrac12((k-d+1)/(v+1))^d$. The exact lists needed for
axioms have length $O(r+1)\le\ell$ and evaluating their factors
uses $O_r(1)$ degree, at most $O(r^2)$ even by multiplying the
individual representatives. This fits the spare margin for the
given range. Taking $c_0$ small gives a stretched exponential
size bound for binary definitions.

## 5. Combining the two kinds of extensions

**Theorem 3.** Use the growing-depth construction of
[Note 27, Sections 3–4](27-gate-depth.md#3-iteration-and-the-lower-bound)
with fixed $0\le\alpha<1$. Choose its small depth constant
$\eta_0$ small enough below. Use its notation

$$
B\in\{\text{CNF size},\sqrt N,\sqrt f\},\quad
s=\lfloor B^\alpha\rfloor,\quad
b=\left\lfloor n/(\log n)^2\right\rfloor,\quad
n=\Theta_\alpha(\log B\log\log B).
$$

Here $n$ counts vertices on the **bottom** graph, and $b$ has
order $\log B/\log\log B$. Use the following proof system.

1. The ordinary part has exactly the original bits, local Boolean
   names of support at most $s$, local group identities and $b$
   levels of AND and OR definitions of [Note 27, Section 1](27-gate-depth.md#1-a-depth-interval-on-the-same-instances).
2. In parallel allow all the global definitions of Section 1 of
   this note for fixed $r$. Their arguments are original target
   bits. Optionally include also the lookup bits specified below
   among these arguments.
3. Neither the global names nor the optional lookups feed into
   the local identities or the AND and OR definitions. The global
   definitions do not use local names, Boolean gates or one
   another. All variables can mix freely in proof monomials,
   linear combinations and multiplication steps.

Use $\delta$ from Section 1 for the global factors only, treating
the permitted arguments as independent bits. Then

$$
\log S+\delta=\Omega_{\alpha,r}(\log B\log\log B).
$$

In particular binary global definitions preserve the
$B^{\Omega_{\alpha,r}(\log\log B)}$ lower bound even with
the optional lookups. With those lookups and one-bit shifts
there are polynomial-size proofs, without using the $b$ layers
or the local names. Their phase degree is bounded above by a
constant times the number of **top** edges, so here we do not
claim a matching bound on the phase degree itself.

### The optional lookups

For the power-of-two address routing of [Note 25, Section 4](25-addressed-proofs.md#routing-the-data)
let $A_i$ be the variable address and $Y_{i,l}$ its data bank.
When $R>1$ allow one extra Boolean variable per pre-routing bit

$$
X_i^\#=\sum_{l=0}^{R-1} [A_i=l]Y_{i,l}.
$$

This is an explicit initial equation using signed address products,
with the usual Boolean and complement equations for the lookup.
For $R=1$ use the original representative directly. The bank
and address entries on the right are input literals. In the
physical encodings choose the original selector representatives,
up to fixed signs, as in [Note 13, identifiable bits](13-guarded-parity.md#a-source-whose-input-bits-remain-identifiable).
For windows choose a ring junction per variable. These choices
are made by construction. The result requires no decoder for
arbitrary layouts.

### Two simultaneous substitutions

Assume $\log S,\delta$ are sufficiently small multiples of $n$.
First run the address selection and switching argument of Note 27
**only on the ordinary part**. For every proof monomial keep its
ordinary subproduct $A$, including original literals. At most $S$
such subproducts occur. Select a basis from the used extra
ordinary axioms as in Note 27. This costs at most $S$ groups or
marked gates in total. Assign constants to unused names and
unmarked gates as there. This is safe because the global definitions
and the lookup equations do not read them. Switch the marked
levels, then the ordinary subproducts, retaining the traces.
The same union bounds apply since there are at most $S$ objects
at each stage. The subproducts themselves need not occur as
standalone monomials.

Activate the ternary system. After all choices each original
bit has a bounded table on at most $J$ bottom edges, uniformly
in $b$. Each chosen address literal is constant and each chosen
data representative carries its designated signal under the
forward substitution. This can be imposed even off legal
assignments by prescribing the transmitted signal at the
representative, as in the direct wire construction. Thus each
lookup also has a table of at most $J$ edges, increasing $J$
by a constant if necessary. Only these bounded tables are
substituted into the global definitions.

Write $T_A$ for the sum of the one-path indicators of the final
tree for $A$, each path a product of the three-way edge indicators.
Take $T_1=1$ and the original full table tree for an original
literal. All trees have depth at most $t=\lfloor\eta_0 n\rfloor$.
Choose $\eta_0$ to satisfy Note 27 and also $t\le D/32$.
Use the auxiliary space $C_D$ from Section 3 on this final graph
with its actual residual charges. We need the following properties
in that space.

* $T_{AX}\equiv T_A T_X$ for every required multiplication by
  an ordinary variable $X$.
* Every selected ordinary axiom maps to zero under $A\mapsto T_A$,
  as does each original axiom.
* For a product of original literals of joint transferred scope
  at most $t$, its tree agrees modulo $C_D$ with the table of
  their product on that scope.

For the first two, the path comparisons are precisely those
of [Note 26, Section 8](26-switching-local-proofs.md#verifying-all-gates-on-the-final-graph).
A zero of an AND fixes a false input path, and a one has no
compatible legal false input path. Complement for OR. For the
third, overlay the product tree with the whole joint scope.
A zero supplies a false literal and a one rules out any such
literal on the legal overlay. In each comparison multiply the
difference of leaf values by the joint path indicator, adding
a table on the small joint scope when needed. Each summand is
zero on its own legal scope and fits degree $D$, hence belongs
to $C_D$ by Section 3. Summing recovers the desired polynomial
comparison. Here sums of all path indicators are 1 modulo the
one-hot equations by induction at each query. Any extra paths
used to verify the verdicts can be filled by legal projection
as in Note 26. The comparisons use at most $3t$ edges or the
$2t+2\Delta t$ allowance of Note 27. For complements, a literal
tree can be replaced by its direct table representation modulo
the one-hot equations on its small scope.

Now write $M=A L$ with $L$ consisting of global and lookup
factors. For $L$ use Section 2 after the switches, with the
bounded transfer tables just fixed. Count at most $S$ distinct
lists, use a single $F$, and put

$$
M\longmapsto F T_A P_L U_L^* \pmod{C_D}.
$$

The choices of $k,\ell,d$ are as in Section 4. The spare margin
allows a further $3t$ in the degree inequality there. Multiplication
by an ordinary variable uses the first tree comparison with
$F P_L U_L^*$ fixed. Multiplication by a global or lookup variable
uses Lemma 2 and the phase comparison with $T_A$ fixed.
The common factor then used for the entire line is $T_X$ or
$H_Z^*$ respectively. This explains why a proof can multiply
the two kinds of variables together without any limit on the
length of the products.

For the ordinary axioms multiply the verified equalities by
$F$, using linearity for the omitted axioms. Global definitions
have bounded-length terms. On their ordinary subproducts use
the third tree comparison and on their other factors the exact
short-list choice. Thus they vanish by the defining polynomial
identities. The same applies to the Boolean, complement and
fourth-power equations as appropriate. For the long lookup
equation each address product times its cell has joint transferred
scope at most $J$ because the address is fixed. The third comparison
therefore applies term by term, and the sum equals the selected
cell. This verifies every initial equation. The constant again
maps to the nonzero class of $F$, proving the lower bound.

## 6. The polynomial upper bounds

We give the proof over $K$ with shifts alone in Theorem 1 and
with the explicit lookups and shifts in Theorem 3. No new
multiplication rule is used.

### Reaching the guarded clauses

Use the reverse derivation in [Note 27, Section 5](27-gate-depth.md#5-recovering-the-source-clauses-inside-a-proof).
It projects bounded-size port relations, chains equalities and
eliminates the constant-size clause gadgets. Keep the specific
representatives from Section 5 above. We spell out two details
to avoid using extra gate definitions.

* In the guarded physical encoding, the auxiliary selectors and
  carries used in the reverse argument are fixed Boolean functions
  of boundedly many original bits. For example $d_i=s_i\oplus h_i$
  and the within-pair carry is $a_i d_{i-1}$. In the bounded-width
  part of the reverse derivation replace each relation by all
  forbidden rows on the union of those bounded supports. Every
  bounded projection and every single equality propagation step
  still uses only boundedly many bits and follows by a truth
  table. This eliminates the auxiliary formulas entirely. Stop
  at the routed CNF on actual representative literals.
* For routing, branch as in Note 27 on at most four addresses
  per clause. In each branch the lookup equation implies equality
  to the active cell. In PCR, multiply the equation by the branch
  indicator. Multiply by additional missing literals as needed
  and use the complement and Boolean equations to eliminate each
  incompatible term and repeated factor. This is polynomial in
  $R$ since there are $R$ terms and $O(\log R)$ address bits.
  The conditional-copy clauses and flags then give the original
  clause on lookup bits under that indicator. Resolve back on
  the addresses. Equivalently combine the two complementary
  branch products by their sum and the complement equation.
  There are at most $R^4$ branches. For Theorem 1 skip this step.

Eliminate the bounded splitting chains. These steps use the
resolution-to-PCR simulation of [Note 24, Section 6](24-local-proof-size.md#6-a-uniform-hard-family-and-the-physical-instance).
All that follows uses the resulting guarded clauses for moduli
2 and 3. Work under each active literal $G$ by retaining it as
a factor on the equations for that branch.

### Recording the ternary values

On an original or lookup bit $x$ introduce $Z_x=x+\omega$.
If a representative is the opposite literal, use $Z_x^2$ for
its shift, since $(x+\omega)^2=\bar x+\omega$ on bits. Thus
only one shift per underlying bit is needed. The identity
$Z_x^3=1$ follows unconditionally from the definition and the
Boolean axiom. For a ternary edge with residue indicators
$X_{e,j}$, write the following **monomial**, with the convention
for opposite literals just given,

$$
A_e=Z_{X_{e,1}} Z_{X_{e,2}}^2 .
$$

Since $\omega+1=\omega^2$, its values on valid one-hot inputs
for $0,1,2$ are $1,\omega,\omega^2$ respectively. Write $q_v$
for the source charges and put

$$
P_v=\prod_{e\ {\rm out\ of}\ v} A_e
    \prod_{e\ {\rm into}\ v} A_e^2 .
$$

The incident tables give $G(P_v-\omega^{q_v})=0$. These local
derivations have bounded cost. Explicitly one may replace each
shift occurrence in the local polynomial by its definition using
monomial multiples of the defining equation, one occurrence at
a time. For the remaining Boolean polynomial use the complete
assignment indicators on the bounded scope. A forbidden assignment
is killed by the corresponding clause, and on every other one the
guarded polynomial evaluates to zero. Summing the indicators
recovers the polynomial by the Boolean and complement equations.
This argument works also for the unguarded cube identity.

In vertex order derive
$G(\prod_{v\le j}P_v-\omega^{\sum_{v\le j}q_v})=0$.
Multiply the previous line by the next monomial by successive
single-variable steps, then add a scalar multiple of the next
local line. The final product contains exactly $A_e^3$ per
edge, including for parallel edges. Remove these with monomial
multiples of the unconditional cube identities. This gives
$G(1-\omega)=0$, hence $G=0$. All prefix products are written
in the original shift names. There is no prefix name or free
factoring. The telescope and the cancellations take at most
quadratically many single-variable steps in the top graph size,
each with boundedly many terms.

For the other active literal, the binary vertex equations are
already linear over $K$ in the value-one indicators. Derive
them with that literal as factor by local tables and sum them.
Each edge occurs twice and the total charge is one, killing
the other literal. Adding both results and using complementation
finishes the proof. Only a constant number of shifts per top edge
is needed. The top graph has bounded degree, and all address and
layout costs are polynomial in the indicated final scales.
This completes both upper bounds.

**Why the lower-bound method stops here.** The approximators in
Section 2 test whether any factor vanishes. The two values of
$x+\omega$ never vanish. Thus this test is constant even for a
product recording a nontrivial ternary character. The missing
information is in $U_M$. In particular replacing every field-valued
name by its nonzero indicator would invalidate the local
multiplication comparison. The explicit short proofs also exclude
a universal superpolynomial size bound on these families with
unrestricted affine definitions over $K$.

## 7. A classification of allowed functions over any fixed finite field

The preceding construction gives a dichotomy if an allowed function
can be applied to arbitrary literals and constants. In this section
only, let $K$ be **any fixed finite field** of order $Q_0>2$
and characteristic $p$. Set $m=Q_0-1$. The hard family will depend
on the field, but will be fixed before the choice of allowed
functions.

**Theorem 4.** For this field there is a direct family on
$n$ source vertices in each of the CNF, physical and window
rows of Theorem 1 with the following property. Allow any fixed
degree bound $r$ for global Boolean-valued definitions on the input
bits. Also fix a library of functions
$H:\{0,1\}^j\longrightarrow K$ with bounded arity. Allow fresh
variables for any application of these functions to original
literals and Boolean constants, including repetitions, using the
explicit multilinear table polynomial with the indicated inputs.
These definitions are parallel. Use the same syntactic PCR rules,
with $Z^{Q_0}-Z=0$ in place of the fourth-power axiom if desired,
and Boolean axioms for Boolean-valued names only.

* If the image of each library function contains at most one
  nonzero value, every proof needs $\exp(\Omega(n))$ distinct
  monomials, with constants allowed to depend on the field and
  degree and arity bounds.
* If some library function has two distinct nonzero values,
  there are polynomial-size proofs using just that function on
  constants and literals of one bit at a time, without the global
  Boolean definitions.

The image condition is per function. Two different scalar
multiples of Boolean functions can use different nonzero scalars
and still fall in the first case. Over $\mathbb F_4$ this same
classification works on the original two-prime family itself
by Theorem 1 and the argument below, keeping the other guard
as in Section 6. Over $\mathbb F_2$ only the first case is
possible and Theorem 1 supplies a family.

### The source and lower bound

On the same type of expanders use a **single** incidence system
over the cyclic group $\mathbb Z/m\mathbb Z$ with total charge
one. One-hot edge indicators and forbidden star tuples give a
bounded-width formula. Split and compile as in Section 4.
All constants can depend on $m$. The local transfer uses only
copies, bounded tables and original clauses, so is unchanged.
There are still $\Theta(n)$ CNF variables plus clauses and
$O(n^2)$ physical columns. The window parameter is still
$\Theta(n^2)$. No guard is required in this family.

The proof of Section 3 works for this cyclic group, including
composite $m$. For precision, the following facts suffice.

1. Tree elimination of a balanced charge uses only coefficients
   $1,-1$. It works in any abelian group, including on each
   component after fixing some edges. Thus the legal projections
   and their extension property persist.
2. There is an element $\zeta\in K^\times$ of order $m$. Indeed
   the least common multiple of the element orders is realized
   by multiplying elements of coprime prime-power orders obtained
   by powering. It divides $m$ and must be at least $m$ by the
   root bound for a polynomial vanishing on all of $K^\times$
   of the form $X^d-1$. Characters $\zeta^{l\cdot z}$ give a
   basis by geometric summation since $p$ does not divide $m$.
3. A label annihilating the incidence kernel is a gradient even
   over this ring. Match the label on a spanning tree by choosing
   a potential successively. On every remaining edge subtract
   the gradient and test the resulting label against the unit
   circulation on its fundamental cycle. Its remaining entry
   must be zero. Support, normalization on the giant and the
   small-potential bounds use equality of endpoint values only.
   Distinct restricted characters are independent by summing
   their pairwise ratios over the projected kernel. Its order
   divides a power of $m$, hence is invertible in $K$.

Use the auxiliary space over $\mathbb F_p$ and extend scalars
to $K$ by taking coordinates in an $\mathbb F_p$-basis. For the
transfer to indicator bits, complete each local Boolean table
to a Boolean function **also on malformed inputs**. For example
use full bit-pattern indicators on all $m$ bits of each edge in
the table, with default zero. This costs a constant factor in
degree. Just summing products of positive indicators could take
non-Boolean values in odd characteristic on malformed inputs.

In the first case each factor is a scalar times a Boolean
function. Include zero by using scalar 1 and the zero function.
Its binary-valued part has multilinear coefficients in
$\mathbb F_p$ by Boolean interpolation, and bounded degree
after transfer. Here and below Boolean values mean 0 and 1
even when $p$ is odd. Take $d$ a common fixed degree bound.
In Pang's Theorem 4.3 use

$$
P_M=\prod_{j=1}^{\ell}(1-q_{M,j}^{p-1}),\qquad
a=(p-1)\ell d,\qquad
\eta=(1-1/p)\frac{N_v(k-d)}{N_v(k)} .
$$

Take $k=\lfloor D/8\rfloor$ and
$\ell=\lfloor D/(16(p-1)d)\rfloor$. Again $\eta$ is bounded
below and $k+2a+2d\le D$ eventually. The failure polynomials
$g_i$ are Boolean, so $g_i^{p-1}=g_i$ on the cube. For short
lists use their exact products of $1-g_i$ as in Section 2.
In general $1-P_M$ is a sum of multiples of the $g_i$ with
coefficients of degree at most $a-d$, by factoring one copy of
$q_{M,j}$ in the telescope. Thus Lemma 2 applies verbatim.
The only remaining factor $U_M$ is a scalar. Section 4 now
gives the exponential lower bound.

### The other direction

Choose two input strings on which the allowed function has
values $a,b\ne0$, $a\ne b$. In each position put $0,1,x$ or
$\bar x$ according to the ordered pair of bits $00,11,01$ or
$10$ there. The resulting definition $Z(x)$ has $Z(0)=a$,
$Z(1)=b$. Put $\rho=b/a$. We have $\rho\ne1$ and $\rho^m=1$.
It need not be a generator.

For indicators $X_{e,j}$ of a single edge let

$$
A_e=a^{-\sum_{j=1}^{m-1}j}\prod_{j=1}^{m-1} Z(X_{e,j})^j .
$$

This is a scalar times a formal monomial. It has value $\rho^j$
on a valid edge of residue $j$, including $j=0$. On all Boolean
settings $A_e^m=1$. At each vertex use $A_e$ at tails and
$A_e^{m-1}$ at heads. The product equals $\rho^{q_v}$ by the
local row. All local derivations cost a bounded number of steps
as in Section 6, using the actual defining polynomials even if
inputs repeat. Telescope over vertices and cancel the $m$th
powers to derive $1-\rho=0$. Scale by its nonzero inverse.
This proves Theorem 4. The construction uses the independence
of the family from the library, and the freedom to identify
inputs of a template is essential to this particular proof.

## 8. Reproduction and limits

Use Python 3.10 or later with assertions enabled. All three scripts
use the standard library. The recorded runs used Python 3.12.14.

~~~sh
python3 -B research/parity/phase_checks.py
python3 -B research/parity/phase_pcr.py
~~~

**Products.** The first script checks all 243 reduced exponent
patterns on five shifted bits by multilinear inversion, then
the binary and unit parts of all 256 affine forms on three bits
over $\mathbb F_4$. A second example uses seven binary coordinates with
one linear equation and five factors of the form
$(1+g_i)(\omega+x_i)$ with affine $g_i$.

For each of the 32 subsets of factors it chooses two parity tests,
each time searching the full available span to minimize the
remaining error rank. The rank is computed by evaluating all
degree-at-most-three monomials on the error points in the allowed
half of the cube. The union of error points has rank 32, compared
with 42 on the whole allowed half. Gaussian elimination gives
a common degree-three multiplier nonzero at a simultaneous
success. All 5,120 weighted single-factor comparisons hold on
the allowed points, with 256 nonzero results. Removing the
multiplier breaks 440 comparisons. Even with the multiplier
106 comparisons fail outside the allowed half.

This is a small example of the identities in Lemma 2 in a
function space. It uses a satisfiable equation and does not
test Pang's asymptotic parameter inequality or replace the
degree certificate of Section 3.

**Other fields.** The first script also checks every function of
two bits over the fields of orders $3,5,7,9$, a total of 9,668
tables. It tries all 16 substitutions by constants and signed
literals of one bit. For every ordered pair of distinct nonzero
values it checks the scalar normalization and all triples at
a vertex with two outgoing and one incoming edge. Over the field
of order 9 this includes 24 pairs with nonprimitive ratio.
On a triangle with a parallel edge it compares the gradients
with the annihilator of the circulations by enumeration, including
the composite cyclic orders 4, 6 and 8.

**Explicit upper proofs.** The second script starts at the
guarded, unsplit source clauses and generates instructions on
line numbers. A separate replay routine reconstructs the
polynomial at every step from the fixed input axioms, retaining
powers and formal complements. The only instructions are a
linear combination and multiplication by one variable. The
only axioms for shifts are their defining equations. Both
branches are present, with one unit of charge at the last
vertex. Some indicators deliberately use complemented input
representatives.

| Vertices | Directed edges | Axioms | Inferences | Distinct monomials including all axioms | Maximum phase degree |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 96 | 2,406 | 1,424 | 4 |
| 5 | 6 | 209 | 11,392 | 6,844 | 6 |

Both replays end with the constant 1. Removing the last
inference fails the check. The second graph includes parallel
edges. To save the instructions as JSON use a **new** directory.

~~~sh
python3 -B research/parity/phase_pcr.py --export phase-proofs
python3 -B research/parity/phase_verify.py phase-proofs/phase3.json phase-proofs/phase5.json
~~~

The independent replay program from the review regenerates the
axioms without importing the generator. It represents each formal
variable by a distinct prime and each monomial by the product of
its primes. It uses a separate field multiplication table. It
finds 7,377 and 40,249 total monomial occurrences including all
initial rows, and rejects both proofs if the final second
coefficient is changed to zero.

Line indices start at zero with the axioms in the insertion order
of the function `axioms`. Each instruction appends one line.
The instruction $[+,i,j,c]$ means line $i$ plus $c$ times line
$j$, with integers $0,1,2,3$ encoding $0,1,\omega,\omega^2$.
The instruction $[\ast,i,x]$ multiplies line $i$ by variable $x$.
Negative IDs are formal complements. The scripts do not run the
physical compiler or generate full PCR proofs from the final
weights. The reverse projections and the lower bounds are
mathematical arguments.

**Scope.** The result distinguishes two rules for introducing
new factors in explicit PCR. The lower bound allows arbitrary
products and cancellations in that system. It does not handle
unrestricted nesting between the two kinds of definitions or
arbitrary semantic inferences. The short proofs use a specific
modular source. A possible next test is a family where no
nontrivial character of the source group takes values in the
chosen coefficient field, but each variable still has more
than two field values available. The character product in
Section 6 would then need a replacement. No conclusion about
such families, unrestricted decision algorithms or P versus NP
is asserted. No priority claim or formal verification is intended.
