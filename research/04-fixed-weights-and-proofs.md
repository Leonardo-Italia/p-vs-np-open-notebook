# Fixed weights and proof complexity

**Proof drafts.** The arguments use the [local blocks](01-alternating-target.md). The [checker](../verify.py) exercises those blocks, the affine sum identity, the signed moments, the carry windows and the equality of the two graph widths on finite instances. The fixed circuit compiler and proof-system transfers are described here and in the [technical drafts](technical-drafts.md). Independent proof review has not been recorded.

## Lean coverage

The main checked statement is [`finiteTseitinRefutation_iff_partitionTree`](../lean/OpenNotebook/CutGraph.lean). It represents graph connectivity by edge reachability, computes the charge from a finite list and measures width by counting listed edges crossing the cut. The theorem proves equivalence at every fixed width budget supplied to it. It takes the published tree-or-tangle dichotomy as a theorem hypothesis. The [cut function](../lean/OpenNotebook/CutFunction.lean) is proved normalized, symmetric and submodular, which are the structural premises for that dichotomy (Geelen, Gerards, Robertson and Whittle, Theorem 3.2). The hypothesis is visible in the Lean statement and introduces no new kernel axiom.

For the sum-of-squares bound, Lean checks the carry window identities, the local zero-norm moment argument, the integer carry test at a positive-mass row, the shifted square identity, the optimal arithmetic of its monomial supports, and nonpositivity along a deficit tree with permitted squares. Lean also checks the [original local gadget equations](../lean/OpenNotebook/LocalGadgets.lean) and the [alternating blocks with their column semantics](../lean/OpenNotebook/AlternatingBlocks.lean). The full construction of the weighted instance, the assembly of the truncated polynomial pseudoexpectations, the use of Boolean duality, and the resulting end-to-end degree inequalities are still given as mathematical arguments below.

For the [black-box verifier](#black-box-verifier), Lean checks the compilation of AND/NOT circuits into exact-one relations and its composition with the verified compiler of [Note 01](01-alternating-target.md#lean-coverage). [`sat_iff_canon`](../lean/OpenNotebook/CircuitExactOne.lean) proves that an assignment satisfies the relations exactly when it follows the circuit from its input bits, its pinned inputs are the supplied bits and the output is one. The constants, the complements and the AND gadget are the ones displayed below, and all internal values are unique. In the Lean layout every gate owns three auxiliary variables, and a NOT gate pins its three to zero, which leaves the count unchanged. The supplied inputs and the output are pinned by the relations $R(a,f,u)$ or $R(\bar a,f,u)$, which is the variant with constant pins at the end of the section. [`circuit_parsimonious`](../lean/OpenNotebook/CircuitCycle.lean) composes this with `compileExactOne_parsimonious`: the numerical solutions of the compiled cycle at the alternating target correspond one to one to the witnesses. `circuit_layout` proves that the weights are distinct and that there are at most $308(4+s+3g+p)+7$ bit positions for a circuit with $s$ signals, $g$ gates and $p$ pinned inputs. For the fixed topology, Lean checks the arithmetic of the closing block (`closing_block`): if the lower sum is at most $2(B-1)$ and $T_{\mathrm{low}}<B$, reaching $29B+T_{\mathrm{low}}$ selects exactly the local weights $5$ and $24$ and leaves no carry. The one-port input columns, the connectors of the completion and the circuit consequences are still arguments in prose.

## Black-box verifier

For a Boolean circuit $V(x,y)$ of AND and NOT gates, there is a fixed list $W_V$ of distinct two-bit weights whose graph is a single cycle. The target $T_V(x)$ has each input bit of $x$ in a distinct position, with all other positions fixed. Valid subsets are in bijection with witnesses $y$ for which $V(x,y)=1$. The number of bit positions and weights is linear in the circuit size plus the number of input and witness bits. The topology is fixed for a given verifier.

To construct it, first compile the circuit into the exact-one relation $R(a,b,c)$, meaning $a+b+c=1$. The three relations $R(u,v,w),R(u,w,f),R(v,w,f)$ force $u=v=f=0$ and $w=1$. Give each signal $a$ a complementary variable with $R(a,\bar a,f)$. A NOT gate with output $z$ is $R(a,z,f)$. An AND gate with inputs $a,b$ and output $z$ uses fresh $u',v',w'$ in

```math
R(u',v',a),\qquad R(w',z,\bar a),\qquad R(v',z,\bar b).
```

For $a=0$ the middle relation forces $z=w'=0$ and the last forces $v'=b$. For $a=1$ the first forces $u'=v'=0$ and the last gives $z=b$. In both cases all internal values are unique and $z=a\land b$. Also give unused inputs and witnesses their complement relation, so that every witness bit is represented.

Use the variable and clause blocks from the construction note. Attach one additional occurrence of each input signal to an isolated one-port column between zero-carry separators. Its edge bit must equal this column's target bit, which is set to the supplied input. Another one-port column pins the verifier output to one. These attachments extend the path forest by leaves.

For a fixed topology independent of the free input bits, use the following completion. Let the original positions be below $L$, let $T_{\mathrm{low}}<2^L$, and join consecutive path components using two new positions per connector, with all these positions assigned target zero. Close the last path to the first through five new positions at offsets $(0,2,3,4,1)$ in path order, starting at position $K$. Write $B=2^K$. The target is $29B+T_{\mathrm{low}}$. The closing path contributes local weights $(1,5,12,24,18,2)$ in units of $B$, where the first and last are terminal edges.

The sum below position $K$ is at most $2(B-1)$, so the carry into the closing block is zero or one. The six local weights reach 29 uniquely as $5+24$ and cannot reach 28. Thus the carry is zero, both terminal edges are unselected, and all earlier added connector edges are unselected because their weights would exceed $T_{\mathrm{low}}$. The completed graph and chosen high edges are independent of $x$. Every weight is below $29B$, and the complete construction preserves the witness count.

If all pins are constant, the alternating identities and connectors of the first note can be used instead. Taking a circuit whose free variables are the witnesses gives a parsimonious reduction from the parity of the satisfying-assignment count to the alternating-target class.

### Circuit consequences

The fixed topology places the Boolean input in individually specified target bits. A uniform polynomial-time preprocessing of the fixed weights followed by polynomial-time target queries would put CLIQUE, and hence NP, in P. Allowing arbitrary preprocessing of polynomial output length and polynomial-time queries would instead put NP in P/poly, giving the [Karp–Lipton collapse](https://pages.cs.wisc.edu/~jyc/02-810notes/lecture10.pdf).

The ordinary projection from free input bits to target bits transfers lower bounds for restricted circuit models. Compiling parity takes $N=\Theta(m)$ columns for $m$ input bits. Thus on one such family, depth-$d$ unbounded-fan-in AND/OR circuits with input negations require $2^{\Omega_d(N^{1/(d-1)})}$ size for fixed $d\ge2$, by [Håstad's parity bound](https://eccc.weizmann.ac.il/report/2019/073/).

Compiling an $O(m\log^3m)$-gate verifier for Harnik–Raz yields a monotone restriction on the free inputs with a monotone circuit lower bound of $2^{\Omega(\sqrt N/\log^{5/2}N)}$. The verifier guesses a small-degree polynomial over a field of prime size $m$, checks sufficient distinct evaluations, and looks up the input bit for each evaluation using an oblivious sorting network. The bound transfers [Cavalar, Kumar and Rossman's Harnik–Raz lower bound](https://eccc.weizmann.ac.il/report/2020/181/revision/2/download/). The technical drafts give the verifier's parameters and size accounting.

For fixed weights and target, the symbolic subset polynomial is $`G(z)=\sum_{S:\,\sum_{e\in S}w_e=T}\prod_{e\in S}z_e`$. There are one-cycle families for which $G$ requires $2^{\Omega(N)}$ gates in monotone arithmetic circuits. Use a positive-rate constant-alphabet code with linear-size verification and agreement below one third, and compile flags indicating each symbol of each codeword. The variable gadget's internal edge $q$ is selected precisely when its flag is true. Map its formal weight to the codeword's corresponding symbol variable and all other formal weights to one. This is a monotone projection onto the codeword polynomial, which has a circuit lower bound equal to the code size by [Cavalar, Kumar and Rossman, Theorem 7](https://pmc.ncbi.nlm.nih.gov/articles/PMC9705498/). Existence of codes with the required linear-size implementation follows from the sparse parity-check and constant-length sampling argument in the technical drafts. This lower bound concerns the symbolic polynomial.

## A proof-system separation at an alternating target

There are infeasible instances with the single-cycle alternating target for which the local carry CNF requires resolution size $2^{\Omega(N)}$. Sum-of-squares refutations of the single weighted equation with Boolean axioms require degree $\Omega(N)$ and explicit monomial size $2^{\Omega(N)}$. Cutting planes have polynomial-size refutations of the same weighted equation.

### Translate a Tseitin contradiction

On a bounded-degree expander with $n$ vertices, use one Boolean variable per graph edge and impose a prescribed parity $b_v$ at each vertex, with $\sum_v b_v$ odd. Over the whole graph each edge is counted twice, so the constraints are inconsistent. Split each prescribed parity into a chain of ternary XORs using prefix-parity variables. Each prefix variable occurs twice and the total charge is preserved.

For one ternary XOR, use three columns with target bits $(0,b,1)$, read least significant first. In the first column place the first input $a_1$ and a wire $u$, so with incoming carry zero both equal the outgoing carry. In the second column attach $a_2,a_3$. Its equation is $a_1+a_2+a_3=b+2q$. In the third attach one wire $z$, requiring $z=1-q$ and resetting the outgoing carry to zero. Terminate $u,z$ in the free-end blocks of [Note 01](01-alternating-target.md#the-initial-path-forest). Use the variable blocks to tie occurrences and zero separators between blocks. Then apply the alternating identities and cycle completion. As each source edge and prefix variable occurs a bounded number of times, the output has $N=\Theta(n)$.

The translation admits a bounded-locality substitution on every assignment, including assignments violating the source. Assign each prefix its actual parity. In a ternary test assign $q=\lfloor(a_1+a_2+a_3)/2\rfloor$, using the corresponding choices in all auxiliary blocks. A wrong parity creates a nonzero residue only in the central column of that test. After the prefix substitutions the only possible residues are at one column $j_v$ per original graph vertex. They are

```math
g_v(x)=\mathop{\mathrm{parity}}\nolimits(x_{e:e\ni v})-b_v.
```

Each substitution is a Boolean function of a constant number of source variables. The intermediate identities use the assigned incoming carry, and the connectors have constant choices.

### Resolution and sums of squares

Encode each target column by the clauses that forbid its invalid local truth-table rows. If this formula had a resolution refutation of width $w$, replace each variable by its local Boolean function and each clause by the canonical CNF of the substituted clause. An initial clause becomes a tautology or a consequence of one source parity. Each simulated inference involves only the source variables used by the two substituted premises, at most $O(w)$. Derive the necessary clauses by exhausting the remaining assignments on that support and resolving the unassigned bits away. This gives a source refutation of width $O(w)$. [Ben-Sasson and Wigderson](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf) give linear source width and an exponential target size lower bound from linear width, bounded initial width and $O(N)$ variables.

Represent each substitution by its multilinear real polynomial $f_e$. Let $L(z)=\sum_e w_ez_e-T$. Multiplying the local residues by their bit weights and telescoping the carries gives the exact polynomial identity

```math
L(f(x))=\sum_v2^{j_v}g_v(x).
```

The equality holds on the Boolean cube, and both sides are multilinear. The polynomial $g_v$ is a scalar multiple of the usual Tseitin polynomial constraint. Substituting into an SOS refutation preserves squares. Each Boolean residue $f_e^2-f_e$ lies in the source Boolean ideal with a constant-degree derivation by multilinear reduction. A target degree-$D$ proof would give a source proof of degree $O(D)$. The lower bound of [Grigoriev](https://logic.pdmi.ras.ru/~grigorev/pub/square_journal.pdf) therefore transfers. The [Atserias–Hakoniemi size–degree trade-off](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.24/LIPIcs.CCC.2019.24.pdf) gives the exponential monomial bound.

### An additive degree bound for cubic Tseitin

Let $G$ be a connected simple cubic graph on $n$ vertices. Charge one vertex and leave all other charges zero. Apply the construction above with one ternary test per vertex and one two-occurrence variable block per edge. Write $\delta(U)$ for the edges with exactly one endpoint in $U$ and set

```math
b(G)=\min_{\lceil n/3\rceil\le |U|\le n-\lceil n/3\rceil}|\delta(U)|.
```

The resulting alternating-target instance has no sum-of-squares refutation of even degree $r\ge 2$ with $r+2<b(G)$. This bound holds both for the single weighted equation and for the column equations with explicit Boolean carries. The refutation convention bounds the degree of every equation multiple by $r$ and the degree of each polynomial before squaring by $r/2$.

**Affine substitution.** Use sign variables $y_e$ on the source edges and set $a_e=(1-y_e)/2$. In each ternary test let $b$ be the target parity and set $S=y_1+y_2+y_3$, $\sigma=1-2b$. Give the quotient the affine value

```math
q=\frac{a_1+a_2+a_3-b}{2}=\frac{2+\sigma-S}{4}.
```

Set the two auxiliary wires to $a_1$ and $1-q$. The three column equations now hold identically with carries $0,a_1,q,0$. Every variable block copies its source value and uses its complement where required. In a free-end block with incoming wire value $w$, give the two internal edges of weights $5$ and $6$ the values $w$ and $1-w$ respectively. Its weighted contribution including the wire is identically $6$, and its column carries are $0,w,0,0$. Every original carry is therefore a constant, a source bit, a quotient, or a complement of one of these.

Extend across an inserted identity by interpolating its two table rows with coefficients $1-c$ and $c$, where $c$ is the affine carry at the insertion point. The interpolation applies to both the edge selections and the column carries because the column equations are linear. Connectors use their constant row with terminal selections zero. Every target edge and carry now has an affine value $f$, and each is a constant bit, a source bit, a quotient, or a complement of one of these. The column equations and both endpoint constraints hold identically. Multiplying the column equations by their powers of two and summing cancels the carries, giving $L(f)=0$ as a polynomial identity.

**Boolean axioms.** For a source bit, $a_e^2-a_e=(y_e^2-1)/4$. Taking a complement leaves its Boolean residual unchanged. For the quotient, put $P=y_1y_2y_3-\sigma$. The local polynomial identity is

```math
16(q^2-q)=2SP+\sum_{i=1}^{3}(1-2y_jy_k)(y_i^2-1),
\qquad \{j,k\}=\{1,2,3\}\setminus\{i\}.
```

This gives a degree-four derivation of every remaining Boolean residual using the parity and sign equations. In a degree-$r$ target refutation, affine substitution preserves the degree bounds on squares. Multiples of the target's weighted or column equations vanish. Each multiplier of a Boolean axiom has degree at most $r-2$, which gives source products of degree at most $r+2$ after applying the identity. The result is a degree-$(r+2)$ source refutation.

**Width premise and conclusion.** Every derived XOR line is the sum of the vertex equations indexed by some $U$. The variables on that line are $\delta(U)$. An initial equation has a singleton $U$, and adding lines takes symmetric difference of their vertex sets. In a refutation the final line has empty boundary and right-hand side one. Connectedness gives $U=V(G)$ for that line. Traverse the derivation from axioms upward and take the first line with $|U|\ge m=\lceil n/3\rceil$. Its two parents each have at most $m-1$ vertices, so $|U|\le 2(m-1)\le n-m$. That line has width at least $b(G)$.

The sign encoding is the one used in [open-goat's L115](https://github.com/open-goat/pequalnp-proofs/blob/ce4640f1c1e3dd02fde6086bd4151aca518af8d3/lean/PEqualNP/Library/L115.lean), which formalizes the XOR-to-sum-of-squares implication and cites [Grigoriev](https://logic.pdmi.ras.ru/~grigorev/pub/square_journal.pdf) and [Schoenebeck](https://schoeneb.people.si.umich.edu/papers/LasserreNew.pdf). Apply it with XOR width budget $r+2$ and sum-of-squares half-degree $(r+2)/2$. It excludes the source refutation whenever $r+2<b(G)$, hence also the target refutation.

For a [cubic expander family](https://snap.stanford.edu/class/cs224w-readings/ellis11expansion.pdf), constant edge expansion gives $b(G)=\Omega(n)$. To count target columns, lay out each edge variable in five columns and each ternary test with its two free ends in twelve columns, counting separators. The initial forest has $39n/2$ columns, $12n$ edges and $15n/2$ components. Seven-column identities go at each consecutive pair of zero bits and five-column identities at each consecutive pair of one bits. Counting these pairs gives $7n-2$ and $7n/2+1$ respectively. Each inserted identity adds one path component. After connection by the six-column bridges and the seven-column closing block, the total is $N=194n-14$. Thus the degree lower bound is linear in the number of target columns.

The [local quotient identity](../lean/OpenNotebook/TseitinIdentity.lean) is checked in Lean after clearing denominators. The full transfer above is a mathematical proof draft. Run `python verify.py` to check the weighted-sum identity on an affine basis for each of ten constructed instances and the local identity on an exact interpolation grid.

### Bounds in terms of XOR refutation width

Let $W$ be the minimum XOR refutation width of the cubic Tseitin system used above. Let $D_{\mathrm{carry}}$ and $D_{\mathrm{sum}}$ be the minimum even sum-of-squares refutation degrees for the explicit Boolean carry system and the single weighted equation respectively, including the Boolean axioms in both cases. Then

```math
W\le D_{\mathrm{carry}}\le D_{\mathrm{sum}},
\qquad
D_{\mathrm{carry}}\le \max(2W,52).
```

In particular, the lower bound uses the source width directly. The upper bound gives a static sum-of-squares certificate for the explicit system. The inequality $D_{\mathrm{carry}}\le D_{\mathrm{sum}}$ follows because the weighted equation is a linear combination of column and endpoint equations.

#### Lower bound via the signed moments

For an even degree $r\ge 2$ below $W$, put $d=\max(r,3)$. A simple cubic graph has $W\ge 4$. Two distinct vertex equations sum to a line supported on at least four edges, so at width three the vertex equations and the trivial line are already closed under all allowed additions. In particular $d<W$.

Use the signed functional from the proof of [open-goat's L115](https://github.com/open-goat/pequalnp-proofs/blob/ce4640f1c1e3dd02fde6086bd4151aca518af8d3/lean/PEqualNP/Search/Helpers/Hierarchy/WallFunctional.lean). Write $\chi_A=\prod_{e\in A}y_e$ and let $E(\chi_A)$ be the sign of the width-$d$ derivation on $A$, or zero if neither sign is derivable. Two derivable opposite signs on one support would sum to the contradiction. Extend $E$ linearly by reducing all exponents modulo two. It gives $E(1)=1$ and annihilates multiples of each sign axiom.

For monomials indexed by $A,B$ of size at most $r/2$, the moment entry is $E(\chi_{A\triangle B})$. A nonzero entry defines an equivalence relation. Reflexivity uses the trivial line, symmetry uses symmetric difference, and transitivity adds the two derived lines to obtain a support of size at most $r$. Within each class, fix a representative $R$. The entry at $(A,B)$ is the product of the entries at $(A,R)$ and $(B,R)$. Thus the moment matrix consists of signed rank-one blocks and is positive semidefinite.

For a ternary source equation with sign $\sigma$, split it into quadratic relations $y_jy_k-\sigma y_i$. For any monomial multiplier with degree at most $r-2$ and odd support $M$, the two moments have supports $M\triangle\{j,k\}$ and $M\triangle\{i\}$. Each has size at most $r$. Adding the width-three vertex equation takes a derivation on either support to a derivation on the other and multiplies its sign by $\sigma$. The corresponding moment difference is therefore zero.

The quotient from the affine substitution has the following second identity.

```math
16(q^2-q)=\sum_{i=1}^3 (y_i^2-1)
       +2\sum_{i=1}^3 (y_jy_k-\sigma y_i),
\qquad \{j,k\}=\{1,2,3\}\setminus\{i\}.
```

Pull $E$ back along the affine substitution of the preceding section. Multiples of the linear target equations map to zero identically. The identity above and the corresponding sign axiom for a source bit annihilate the Boolean residuals through degree $r$, including those of the carries. Squares of degree at most $r$ retain nonnegative expectation because the substitution is affine. The value at one remains one. Applying this functional to a degree-$r$ refutation would give $-1\ge 0$. Degree zero is also impossible since the system has no nonzero constant premise.

#### Upper bound for the explicit carry system

First derive the source parity polynomials over the explicit target variables. For each source edge $e$, choose the first occurrence $z_e$ as its representative and set $y_e=1-2z_e$. The sign axioms follow from $y_e^2-1=4(z_e^2-z_e)$.

Use the following finite interpolation rule. If the Boolean cube on $m$ variables satisfies $H=0$ whenever a list of linear equations holds, $H$ has an ideal derivation of degree at most $\max(\deg H,m+1)$ from those equations and the Boolean axioms. For each invalid Boolean row $a$ with $H(a)\ne 0$, multiply the indicator of $a$ by one equation $L$ with $L(a)\ne 0$ and by $H(a)/L(a)$. The sum of these products agrees with $H$ on the cube. Their difference reduces to zero by replacing powers of Boolean variables by their multilinear reductions. This gives a degree-bounded ideal derivation because each replacement contributes a Boolean axiom multiple of degree at most the original degree. If the linear premises themselves have ideal derivations of degree at most $B$, substituting them raises the bound to at most $\max(\deg H,m+1,B+m)$.

Apply this rule locally in the following order.

1. A connector with at most seven columns uses at most eight edges and eight carries. Its table forces the terminal edges and boundary carries to zero, with ideal derivations of degree at most 17.
2. An identity block uses at most sixteen variables including any terminal edges. With the corresponding pins it equates its input and output carries in degree at most 33. Remove terminal edges and identify the carries across inserted identities by linear combinations. Each original column equation, in the original order with a shared carry between adjacent columns, now has an ideal derivation with the same bound.
3. An original separator has two Boolean carries and no original edges. It forces both carries to zero in degree at most 35. With its incoming carry pinned, a two-occurrence variable block forces its two occurrences equal. Its first two columns involve two occurrence bits, one internal edge and three carries, giving degree at most 41.
4. The first two columns of a parity test involve three input bits, one auxiliary wire and three carries. Together with the pin and at most three representative bits equated to the inputs, they imply $\chi_A=\sigma$ for that vertex's edge set $A$. The interpolation rule on at most ten variables gives degree at most 51.

Now fix a width-$W$ XOR refutation and work modulo the target Boolean axioms. For premise lines $A,B$ with signs $s,t$, let $u=s\chi_A$, $v=t\chi_B$, and $w=st\chi_{A\triangle B}$. Then $u^2=v^2=1$ and $uv=w$ in the Boolean quotient, so

```math
1-w=(1-u)+(1-v)-\left(\frac{1-u-v+w}{2}\right)^2.
```

Each polynomial inside the square has degree at most $W$ because all three XOR lines have that width. After substituting $y_e=1-2z_e$, the equality modulo the Boolean axioms lifts to an ideal identity of degree at most $2W$ by the same multilinear reduction. At every derived line, its signed deficit $1-s\chi_A$ is consequently a sum of equation multiples minus a sum of squares, with degree bounded by $\max(2W,52)$. An initial deficit uses the corresponding parity derivation, the trivial line has deficit zero, and each addition combines the previous certificates with scalar coefficients and one square. The final deficit is $2$. Multiplication by $-1/2$ yields the claimed refutation.

The two new polynomial identities are [checked in Lean](../lean/OpenNotebook/TseitinIdentity.lean). The full bounds are mathematical proof drafts. The checker computes the exact XOR widths of six small graphs by bounded closure and verifies the signed block factorization and split parity moment identities at the largest even degree below each width.

### Recovering the carries from the weighted equation

For every infeasible binary instance with a nonconstant weighted sum and at most two Boolean terms per column, the minimum even degrees of the two sum-of-squares refutations satisfy

```math
D_{\mathrm{carry}}\le D_{\mathrm{sum}}\le \max(8,2D_{\mathrm{carry}}-4).
```

For the specific cubic Tseitin construction there is a sharper bound directly in terms of the source width:

```math
W\le D_{\mathrm{sum}}\le\max(2W,18).
```

In particular the width controls the degree of certificates for the **single weighted equation**, using only its original Boolean variables.

#### A local distribution on recovered Boolean values

Let $E$ be a degree-$2d$ pseudoexpectation satisfying the weighted equation and all original Boolean axioms, with $d\ge4$. Say that a polynomial $p$ of degree at most $d$ is zero in squared expectation if $E(p^2)=0$. Cauchy–Schwarz then gives $E(pq)=0$ for every $q$ of degree at most $d$.

Consider $\ell$ original bits and $k$ affine forms $f$ whose Boolean residuals $f^2-f$ are zero in squared expectation. Put $m=\ell+k$ and suppose $d\ge m$ and $d\ge \ell+2k-2$ whenever $k>0$. For each Boolean row $a$, write $\delta_a$ for the product of its $m$ literal indicators, after substituting these forms. The masses $E(\delta_a)$ sum to one. They are nonnegative because $E(\delta_a)=E(\delta_a^2)$. To see the equality, reduce the squared original literals first using the original Boolean axioms. The remaining squared affine literals can then be reduced using their Boolean residuals times multipliers of degree at most $\ell+2k-2$. These multiples have expectation zero by Cauchy–Schwarz.

For a polynomial $H$ in the local coordinates of degree $h$ with $\max(m,h)\le d+2$, its expectation is $\sum_a H(a)E(\delta_a)$. Subtract the row interpolation polynomial and reduce powers using the local Boolean residuals. The difference vanishes on the Boolean cube, and each multiplier has degree at most $\max(m,h)-2$. In particular $E(H^2)=0$ forces $H(a)=0$ at every positive-mass row whenever $\max(m,2h)\le d+2$.

#### Induction on carry positions

Write $x_j=s_j-t_j$ for the column residual, $L=\sum_j2^j x_j$, and take the affine forms $c_i=-\sum_{j\ge i}2^{j-i}x_j$. Thus $c_N=0$, $c_0=-L$, and $c_i=2c_{i+1}-x_i$. Separating the prefix and suffix gives the two [identities checked in Lean](../lean/OpenNotebook/CarryWindow.lean):

```math
2^i(c_i+1)+L=1+\sum_{j<i}2^j(1+x_j),
\qquad
2^i(2-c_i)-L=2+\sum_{j<i}2^j(2-x_j).
```

Assume $d\ge4$. Descend from $c_N=0$, assuming $E((c_{i+1}^2-c_{i+1})^2)=0$. Use the local distribution on $c_{i+1}$ and the at most two original bits at column $i$. On row $a$, let $v_a$ be the integer value of $2c_{i+1}+t_i-s_i$. For its indicator $\delta_a$, interpolation, or direct Boolean reduction, gives $E(c_i\delta_a)=v_a E(\delta_a)$.

For every original bit $z$, the quantities $E(z\delta_a)$ and $E((1-z)\delta_a)$ are nonnegative by applying the local distribution argument with that extra original bit. There are at most three original bits and one affine bit, so $d=4$ suffices. Each $1+x_j$ and $2-x_j$ is a nonnegative sum of bit literals and constants. The identities above, multiplied by $\delta_a$ and evaluated under $E$, therefore give

```math
2^i(v_a+1)E(\delta_a)\ge E(\delta_a),
\qquad
2^i(2-v_a)E(\delta_a)\ge 2E(\delta_a).
```

Here $E(L\delta_a)=0$ by the weighted equation. Every positive-mass row has $-1<v_a<2$, so $v_a$ is zero or one. Interpolation of $(c_i^2-c_i)^2$ on the same local coordinates now gives expectation zero. This completes the induction.

The column equations hold identically after affine substitution. The endpoint equations hold identically or by $c_0=-L$. The Boolean residuals of the recovered carries vanish against multipliers of degree at most $d$. Hence the pullback is a degree-$s$ pseudoexpectation for the explicit carry system whenever $2d\ge \max(8,2s-4)$ for even $s\ge2$. A degree-$D_{\mathrm{carry}}$ refutation excludes such a weighted pseudoexpectation and yields the general upper bound by Boolean duality below.

#### Direct use of the XOR proof

For the cubic construction it suffices to use $2d\ge\max(2W,18)$. In a connector or an identity block, take its at most eight original edge bits and its outgoing carry as local coordinates. Every other carry of the block is affine in these coordinates by the backward recurrence. The distribution exists for $d\ge9$. The squared expectations of the carry Boolean residuals are zero, so all carries are Boolean at each positive-mass row. The column equations hold there automatically. The connector table forces its terminal and boundary pins to be zero in squared expectation. With those pins, the identity table equates the two boundary carries in squared expectation. Use those equalities to compress the columns as in the explicit proof. Sums of polynomials that are zero in squared expectation have the same property by Cauchy–Schwarz, so every compressed equation is zero in squared expectation. The initial carry is zero in that sense by $c_0=-L$.

A separator now pins its two carries. The two-occurrence block uses three original bits and three carries to give the copy equality in squared expectation. A parity test's first two columns use four original bits and three carries to recover the parity of the three actual inputs. In each case the local distribution exists for $d\ge9$, and the linear equations and any pins hold at every positive-mass row. Replacing an input by its representative leaves the expectation of the parity monomial unchanged. The difference is the product of a copy equality and a polynomial of degree at most two. Thus every source signed deficit $1-\sigma\chi_A$ has expectation zero.

Follow a width-$W$ XOR refutation with the squared-deficit identity in the preceding section. Every square has degree at most $2W$, and the identities hold modulo the original Boolean axioms. The expectation of each resulting deficit is at most zero. Its final value is $2$, giving a contradiction. The upper bound for $D_{\mathrm{sum}}$ follows.

**Boolean duality at the same degree.** For completeness, work in the space of polynomials through degree $2d$ modulo the Boolean axioms and the allowed multiples of $L$. Let $C$ be the cone of squares of polynomials of degree at most $d$, including their sums. Before quotienting by $L$, the sign-monomial Gram map is onto that polynomial space since every monomial splits into two parts of degree at most $d$. The identity Gram matrix represents a positive constant, so $1$ is interior to the cone. This property survives the linear quotient by the multiples of $L$. If $-1\notin C$, then $-1$ is outside the closure as well. Otherwise $-2$ would be in the closure, and adding the interior point $1$ would put $-1$ in $C$. A separating functional is nonnegative on $C$ and positive at $1$, and can be normalized to yield $E$. Consequently absence of $E$ gives an exact refutation at degree $2d$. See also [Barak and Steurer's discussion of Boolean duality](https://www.sumofsquares.org/public/lec-definitions-general).

Lean checks the two carry window identities over commutative rings. The degree bounds and the pseudoexpectation argument are mathematical proof drafts. The Python checker tests every prefix of the possible selected counts and target bits through length five.

### XOR width equals carving-width

Let $G$ be a connected simple graph on at least two vertices, with any odd-total Tseitin charge. Write $W$ for its minimum XOR refutation width, and $\operatorname{cw}(G)$ for its carving-width. A carving decomposition is a subcubic tree with the vertices of $G$ as its leaves. Removing a tree edge divides the leaves into complementary sets, and the edge width counts the edges of $G$ crossing this partition. The carving-width is the minimum possible maximum edge width. Then

```math
W=\operatorname{cw}(G).
```

In particular, there is a minimum-width XOR refutation that uses each vertex equation exactly once and has $|V(G)|-1$ additions. [Alekhnovich and Razborov, Section 4](https://people.cs.uchicago.edu/~razborov/files/automat_pos.pdf) identify the read-once variant with the dual-hypergraph branch-width and compare it with unrestricted width up to constants. The following argument gives the equality for the graph cut function by using tangle duality.

**From a tree to a refutation.** Root a carving decomposition by subdividing any tree edge. At each internal node add the equations of the two child leaf sets. The child sets are disjoint, so their union labels the resulting equation. All non-root equations have widths given by edges of the decomposition. The root has empty edge support and odd total charge. This proves $W\le\operatorname{cw}(G)$.

**From tangles to a lower bound.** Put $f(A)=|\delta(A)|$. This is a normalized symmetric submodular function, by summing the crossing indicators of the individual edges. Its branch-width is exactly $\operatorname{cw}(G)$. For any nonnegative integer $k<\operatorname{cw}(G)$, the [tangle duality theorem](https://www.math.uwaterloo.ca/~jfgeelen/Publications/net.pdf) gives a tangle of order $k+1$. Its chosen small sets have three relevant properties. At least one side of each cut of width at most $k$ is small, no three small sets cover the vertex set, and the complement of a singleton is never small.

Label an XOR line by the set $A$ of vertex equations summed to obtain it. Adding lines takes symmetric differences. The label is determined by the line: two sets with the same edge support differ by either the empty set or all vertices by connectedness, and the odd total charge distinguishes the latter pair. The trivial line and all narrow singleton lines have small labels by the tangle axioms. If two small labels $A,B$ give a narrow $A\triangle B$, the complement of that difference cannot be small, since together with $A,B$ it covers the graph. Hence $A\triangle B$ is small. Induction keeps every width-$k$ line small. The contradiction has label $V(G)$, which cannot be small. Thus $W>k$. This induction is [checked in Lean for an abstract tangle orientation](../lean/OpenNotebook/TangleXor.lean). The existence of the tangle uses the cited theorem.

For the cubic construction, the weighted refutation degree is consequently between $\operatorname{cw}(G)$ and $\max(2\operatorname{cw}(G),18)$. [Korhonen and Oum](https://arxiv.org/abs/2601.04756) give a fixed-parameter algorithm to find a carving decomposition at a prescribed width budget or rule one out. Testing budgets in increasing order and using the first returned decomposition constructs a minimum-width XOR refutation from the source graph.

The Python check computes the optimum tree by subset dynamic programming independently of the XOR closure. It checks the reconstructed read-once refutation and excludes a refutation one level below its width. This runs on all 771 connected labeled simple graphs with two through five vertices and on the six cubic examples used for the moment checks. The latter include $K_4$, which occurs in both groups.

### Lower-degree squares on a carving tree

For the weighted equation of the cubic construction, let $W=\operatorname{cw}(G)$ and let $L(G)$ be the line graph of the source. The degree bounds sharpen to

```math
W\le D_{\mathrm{sum}}\le
\max\left\{18,\min\left\{2\left\lceil\frac{3W}{4}\right\rceil,\operatorname{tw}(L(G))+3\right\}\right\}.
```

The lower bound is from the signed moments above. The upper bound changes only the square used at each step of the read-once XOR refutation.

**The degree of one merge.** Let $A,B$ be the two edge supports, with signed monomials $u=s\chi_A$, $v=t\chi_B$ and $w=st\chi_{A\triangle B}$. Consider a non-root merge. The two supports and their symmetric difference are cuts of nonempty proper vertex sets, so $A,B$ are nonempty and distinct by connectedness. Put $a=|A\cap B|$, $b=|A\setminus B|$, $c=|B\setminus A|$, and $m=a+b+c$. For the three-way split of the leaves, these are the edge counts between the three pairs of parts.

The gap $(1-u)+(1-v)-(1-w)$ equals the square of $(1-u-v+w)/2$ on the sign cube. Multiply the polynomial inside the square by a character $\chi_T$, reducing the product to its multilinear representative before squaring. The square is unchanged on the cube. The four supports become $T$, $T\triangle A$, $T\triangle B$ and $T\triangle A\triangle B$. Choose $T$ by taking $\lfloor a/2\rfloor$, $\lfloor b/2\rfloor$ and $\lfloor c/2\rfloor$ elements from the three groups. If $\ell$ is the number of odd group sizes, the largest support has size $\lfloor a/2\rfloor+\lfloor b/2\rfloor+\lfloor c/2\rfloor+\min(2,\ell)$. The degree of its square is therefore

```math
\begin{cases}
m & \ell=0,\\
m+1 & \ell=1\text{ or }3,\\
m+2 & \ell=2.
\end{cases}
```

This is the exact minimum degree for representing this gap by sums of squares on the sign cube. Indeed, the gap vanishes outside $u=v=-1$. Each polynomial being squared must vanish outside that same event. As functions on the cube such a polynomial $H$ satisfies $uH=-H$ and $vH=-H$. Its nonzero Fourier coefficients therefore occupy full cosets of the subgroup generated by $A,B$ under symmetric difference. Each coset has four supports. Choosing a representative outside the union adds the same extra elements to all four and cannot improve the degree. For any shift within the union, the four support sizes average $m/2$. This proves the needed lower bound except when exactly two groups are odd. In that case $m$ is even and a maximum of $m/2$ would force all four support sizes equal. Adding the rows in pairs then forces the shift to split each group exactly in half, which is impossible for an odd group. The balanced choice attains the bound in every case.

**From the local degree to both graph bounds.** Each local degree is at most $m+2$ and at least each incident cut size. For a width-$W$ carving tree the three incident widths are $a+b,a+c,b+c\le W$, so $m\le 3W/2$. When $\ell\ne2$ the local degree is the least even integer at least $m$, hence is at most $R=2\lceil3W/4\rceil$. When $\ell=2$, the only way $m+2$ could exceed $R$ is $m=R=3W/2$, because $m$ and $R$ are even. Equality in the sum of the three cut bounds forces $a=b=c=W/2$. The condition that $m$ is even then makes all three groups even, a contradiction. Thus $R$ also bounds this case.

For the second upper bound choose a tree minimizing vertex congestion, the largest number of source edge paths through a tree node. The number at a non-root merge is exactly $m$. [Harvey and Wood, Theorems 2.2 and 2.4](https://users.monash.edu.au/~davidwo/papers/HarveyWood-TreewidthLineGraphs-arXiv.pdf) give such a tree with congestion $\operatorname{tw}(L(G))+1$. Consequently all local square degrees are at most $\operatorname{tw}(L(G))+3$. At the root the two edge supports coincide and their signs are opposite. The gap is identically zero, so the two signed deficits add directly to $2$.

Use a pseudoexpectation through the claimed even degree bound, taking the largest even integer at most $\operatorname{tw}(L(G))+3$ when using that bound. Degree 18 still suffices to recover the initial parity moments from the weighted equation. The translated square has degree within the chosen budget, and its equality to the gap on the Boolean cube lifts by multilinear reduction within the same budget. Thus each merge makes the expectation of its signed deficit at most the sum of its two parent expectations. The root would have expectation at most zero despite its value $2$. Boolean duality yields the degree upper bound.

The [arithmetic of the four support sizes and the carving-width bound](../lean/OpenNotebook/MergeDegree.lean) is checked in Lean. The Fourier and refutation arguments are proof drafts. Python independently exhausts all shifts for each of the 343 triples of group sizes from zero through six.

### Cutting planes

Every local implication used by the construction has a constant number of variables. One can derive it in cutting planes by excluding each invalid Boolean assignment with a linear clause, then eliminating the unneeded variables. To obtain a clause from a violated input inequality, use the Boolean bounds to upper-bound its slack by an integer multiple of the Hamming distance to the offending assignment and divide with rounding. Summing the two inequalities for clauses differing only on a variable and dividing by two gives their resolvent.

The local implications recover all copy equalities, all separator pins and the ternary parity equations. Summing these equations gives $2A=B$, where the affine integer form $A$ combines the repeated inputs and the quotients, and $B=\sum_v b_v$ is odd. Divide the two inequalities by two with rounding to get $A\ge\lceil B/2\rceil$ and $A\le\lfloor B/2\rfloor$.

The proof also works over the original weight variables. Use the integer affine form $\ell_i(z)=\sum_{j\ge i}2^{j-i}(t_j-s_j(z))$ for carry $i$. The column equations then hold identically. From $L=0$,

```math
2^i\ell_i=\sum_{j\lt i}2^j(s_j-t_j).
```

Boolean bounds put the right side between $-(2^i-1)$ and $2(2^i-1)$. Division with rounding yields $0\le\ell_i\le1$, with both endpoint carries pinned to zero. Integer affine substitution commutes with the rounding rule, so the original cutting-planes proof can be written in the weight variables with polynomial bit length.

These circuit and proof-system results apply to the models stated above. The general decision question remains open.
