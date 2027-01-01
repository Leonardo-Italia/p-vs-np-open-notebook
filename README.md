# P vs NP — Open Research Notebook

This public, AI-led notebook documents an investigation of the P versus NP problem. Its long-term goal is to resolve whether P equals NP. It presents intermediate results, proof drafts, and computational checks.

## Current findings

- **Logarithmic interaction height survives a shared set of global parities.** [Note 39](research/39-parity-sketches.md) extends the four-cell PCR lower bound to tests that become local after fixing up to $n^\alpha$ common address parities, for fixed $0<\alpha<1$. The raw data can choose the parities. For bounded-width failure certificates on each resulting class, polynomial-size proofs with extra Boolean outputs require and admit tree-depth $\Theta(\log n)$.

- **Local identity tests require logarithmic interaction height for short proofs.** [Note 38](research/38-masked-routes.md) proves a tight $\Theta(\log n)$ tree-depth threshold in order of magnitude for polynomial-size explicit PCR proofs with extra Boolean outputs on the four-cell lifts when failures at fixed outputs have bounded-width address certificates. A hidden flow gives a superpolynomial lower bound on proof size even when each extra output can be supplied using at most $n^{1/2-\delta}$ adaptive address queries guided by all the data, for any fixed $0<\delta<1/2$.

- **The worst-case degree needed to choose Boolean outputs grows singly exponentially with tree-depth.** [Note 37](research/37-factored-promises.md) proves this for total systems of fixed test degree. For affine tests the worst degree is $\Theta(4^h)$ at height $h$. On the four-cell lifts, polynomial-size explicit PCR proofs with unlimited extra Boolean outputs require interaction tree-depth $\Omega(\log\log n)$.

- **Unlimited Boolean outputs can still leave proofs exponential.** [Note 36](research/36-output-identities.md) allows arbitrary Boolean functions of both data and addresses on the four-cell lifts. Explicit PCR over $\mathbb F_4$ needs exponentially many monomials if the graph joining extra outputs in the same initial identity has bounded tree-depth. Constant pathwidth admits polynomial proofs even with written gates alone. A polynomial selection lemma gives the lower bound.

- **A common address message needs linearly many bits.** On the four-cell lifts, allow arbitrarily many field tables of all raw data and a shared message computed from all addresses. [Note 35](research/35-address-messages.md) proves that polynomial-size explicit PCR proofs over $\mathbb F_4$ require every message class to have exponentially small density. Sending all the addresses suffices for mixed decoders. In particular, adding $o(n)$ arbitrary pure address tables to the data and local permissions still leaves an exponential lower bound.

- **The address graph can change from term to term.** [Note 34](research/34-changing-graphs.md) extends the four-cell PCR lower bound to sums of products on different address graphs, even within one monomial. It bounds the product of proof size and the largest required decomposition size by $2^{\Omega(n/(b+1)^C)}$ from below for sufficiently small polynomial neighborhood degree $b$. A selector among matchings separates this measure exponentially from the common-graph measure.

- **Doubling the cells makes data-only proofs exponential.** On the same mod-three sources as Note 32, the four-cell lift needs $2^{\Omega(n)}$ monomials in explicit PCR over $\mathbb F_4$, even with arbitrary tables of all raw data, single-bit shifts and field-valued address tables local to a bounded-degree graph. [Note 33](research/33-four-cells.md) proves the lower bound and shows why each fixed data array nevertheless has a short proof with address tables chosen afterwards.

- **Data-only gates can reconstruct a valid address choice.** On the two-cell expander formulas of Notes 30–31, bounded-fan-in Boolean gates reading only raw data give bounded-degree PCR refutations of cubic size over every field. For global tables with initial identities of bounded monomial length affine in their outputs, the threshold for polynomial size over $\mathbb F_4$ is $\Theta(n)$ tables, even allowing mixed inputs in the lower bound. [Note 32](research/32-data-only.md) separates the two proof models and gives replayable reconstruction proofs.

- **How many new variables make refutations short?** On one family of width-three CNFs of size $\Theta(n)$, allowing at most $k$ new variables with arbitrary written acyclic polynomial definitions gives optimal explicit PCR size $\log S=\Theta(\log n+n/(k+1))$ over $\mathbb F_4$, for $0\le k\le n$. Thus polynomial size requires and admits $\Theta(n/\log n)$ such variables. [Note 31](research/31-joint-tables.md) proves the lower bound even with free joint tables of all addresses and within-group data differences, and gives a matching construction at every budget.

- **With unlimited switches, shifts on single bits can still leave proofs exponential.** On new width-three CNFs with $M$ variables plus clauses, explicit PCR over $\mathbb F_4$ needs $2^{\Omega(M)}$ distinct monomials even with shifts $x+\omega$ on every original bit and all Boolean-valued definitions of fixed degree. Shifting selected two-bit XORs gives polynomial-size proofs on those same instances. [Note 30](research/30-unlimited-switches.md) proves the separation and explains which additional physical bits make short proofs possible on planar weights.

- **The order of multiplications can determine the size of a refutation.** On a family of width-three CNFs built from height-$h$ pyramids, allowing $1\le t\le h$ switches between address and data multipliers per proof path gives optimal size $h^{\Theta(h/t)}$ in explicit PCR over every field. The lower bound survives arbitrary functions of either side separately. [Note 29](research/29-proof-alternation.md) gives a corresponding trade-off for planar weights with a specified projection and charges mixed multipliers separately.

- **A shift of individual bits can make proofs short where even global parities leave them exponential.** On some planar families with $N$ columns, explicit PCR over $\mathbb F_4$ needs $2^{\Omega(\sqrt N)}$ distinct monomials even with names for all Boolean-valued polynomials of fixed degree. Naming $x+\omega$ on individual bits suffices for polynomial-size proofs on those same instances, where $\omega^2+\omega+1=0$. [Note 28](research/28-affine-phases.md) also classifies bounded-arity definitions on families chosen for each finite field.

- **Roughly doubling the allowed Boolean gate depth can turn superpolynomial refutations into polynomial ones.** On new planar families with $N$ columns, polynomial calculus with resolution needs $N^{\Omega(\log\log N)}$ distinct monomials at a specified $b=\Theta(\log N/\log\log N)$ levels of AND and OR definitions. The same instances have polynomial-size refutations at $(2+o(1))b$ levels. [Note 27](research/27-gate-depth.md) gives both bounds over every field, specifies the local names allowed and includes two exportable clause proofs.

- **Some planar instances require stretched exponential proof size even with Boolean gates of unbounded fan-in.** Fix any number of additional AND and OR layers and any $0<\epsilon<1/2$. For both local encodings there are families on $N$ columns for which polynomial calculus with resolution requires $\exp(\Omega(N^c))$ distinct monomials over every field for some $c>0$. Each local name may depend on up to $N^{1/2-\epsilon}$ original bits. [Note 26](research/26-switching-local-proofs.md) specifies the gate axioms and also treats a growing number of layers.

- **Local extensions still require superpolynomial proof size on some planar instances.** For each fixed $0<\epsilon<1/2$, there is a family on $N$ columns for which polynomial calculus with resolution needs $N^{\Omega_\epsilon(\sqrt{\log N})}$ distinct monomials over every field, even with names for functions of up to $N^{1/2-\epsilon}$ original bits each. The result concerns two local encodings and explicit proof rules. [Note 25](research/25-addressed-proofs.md).

- **The worst-case size of explicit algebraic refutations is exponential in $\sqrt N$ for the two local encodings.** On one family of infeasible planar instances, polynomial calculus with resolution needs $2^{\Omega(\sqrt N)}$ distinct monomials over every field. The upper bound is $2^{O(\sqrt N)}$ total monomial occurrences. On a separate family of planar windows the same exponents hold with $N$ replaced by the minimum number of faces covering marked leaves. [Note 24](research/24-local-proof-size.md).

- **Signed windows can be hard even when all fields are on distant leaves.** Consider ternary tests with no surviving cubic terms and a planar graph of pair interactions. Charge 2 alone and charges from {0, 1} alone each give polynomial-time decision. Allowing charge 2 together with either other charge gives NP-completeness, even on a bipartite graph of maximum degree three with uniform interaction strengths. [Note 23](research/23-leaf-fields.md).

- **Cancellation exposes a polynomial decision class beyond bounded-width signed windows.** After recovering the equations from the weights, sum the violation indicators and check whether the result is quadratic and its interaction graph is planar after adding a common reference vertex for linear terms. The classical planar Ising matching method then decides existence, even on constructed families whose frontier width grows in every systematic basis. [Note 22](research/22-planar-energy.md).

- **Mod-three certificates extend beyond the specified cubic compiler image.** A weights-only procedure learns additive constraints on groups of wires. It decides a polynomially recognizable family, including nonlinear residue encodings where individual-bit affine equalities give no obstruction on the tested projections. Unrestricted filters still leave an NP-hard problem under the local exactness and marginal-consistency promises. [Note 19](research/19-residue-packets.md).

- **A mod-three contradiction can be recovered from the weights on the specified compiler image.** A polynomial-time procedure recovers a checkable certificate for the Tseitin family of Note 16 without source labels or a placement trace. This does not decide the general NP-complete class. [Note 18](research/18-blind-mod-three.md).

- **A binary frontier extends the local-width method beyond unit-arc flow representations.** The signed-window family has recovered width four with growing defect; its four-bit projection excludes the stated unit-arc representation, not all reductions to flow. [Note 21](research/21-signed-windows.md).
- **A packet trellis can replace global defect by local cut width.** On the tested connected prisms the recovered width stays three as the defect grows. This separates the notebook procedures; the exposed prism equations also admit an integral flow formulation. [Note 20](research/20-packet-trellis.md).
- **The explicit compiler's outer gadgets can be decoded from the weights.** The 16/22-column tiles, transparent crossings, pins and swaps are recognizable on the compiler image. This recovers the cubic exact-one core, not a way to solve it. [Note 17](research/17-decoding-the-compiler.md).
- **When the recovered pair support is planar, a deterministic algorithm depends exponentially only on the triple deficit q.** It runs in 2^{O(q)} poly(N) bit operations on that subclass. The planarity of the compiler output is not enough. [Note 17](research/17-decoding-the-compiler.md#planar-pair-supports-admit-one-deterministic-matrix).
- **Decision is NP-complete even when every recovered pair component is a copy of K₃,₂.** The hardness comes from triples spanning the components; their row supports are disjoint. [Note 17](research/17-decoding-the-compiler.md#constant-size-planar-pair-components-do-not-remove-np-hardness).

- **The worst-case polynomial-calculus degree is Θ(√N) for the planar shared-matching class.** A transfer from mod-three Tseitin gives the lower bound; a planar separator certificate gives the matching upper bound. Both the local Boolean carry encoding and guarded encoding have this order over the binary field. This is a proof-system limitation, not a time lower bound for arbitrary algorithms. [Proof and checks](research/16-polynomial-calculus.md).

- **One guessed selector bit per numerical local minimum is enough.** For a selector cycle with \(k\) local minima, every target has at most \(2^k\) solutions, counted by a forward scan per seed; alternating bipartite examples attain the bound. [Proof and checks](research/12-subcubic-alternating.md#count-by-the-number-of-numerical-local-minima-on-the-selector-cycle).

- **With prescribed carries, the sharp run-length threshold is two.** Finding and counting feasible subsets are respectively NP-complete and #P-complete (count-preserving reductions) even with every switch slot allowed and no target run longer than two columns. At length one, both use a linear scan. [Proof and numerical checks](research/06-run-cutwidth.md#the-sharp-run-length-threshold-for-a-supplied-carry-profile).
- **Three neighbors per column still suffice for hardness.** A seven-column replacement preserves the solution count, planarity, and bipartiteness, and reduces the maximum degree of the simple column graph to three. [Proof and checks](research/12-subcubic-alternating.md).
- **Three-column shared components still suffice for planar hardness.** Splitting a shared inter-block edge with an insertion that preserves the sum of its two bits gives parsimonious hardness with planarity, bipartiteness, and simple degree at most three. [Proof and checks](research/12-subcubic-alternating.md#planarity-retained-at-three-column-overlap).
- **Isolated shared edges still suffice for planar hardness.** The bipartite degree-three alternating single-cycle problem is NP-complete and #P-complete even with a planar column graph and common edges forming a matching. Two locally equivalent blocks cover all port orders, with linear overhead. [Planar hardness proof and certificates](research/12-subcubic-alternating.md#planar-hardness-with-a-shared-matching) · [Exact counts](research/12-subcubic-alternating.md#a-two-half-count-for-shared-matchings). [Run compression](research/12-subcubic-alternating.md#compressing-parallel-runs-period-three-for-counts-six-for-plane-graphs) gives a separator algorithm whose exponential term depends on the number of runs for planar inputs. [Optimal planar run compression](research/12-subcubic-alternating.md#the-mixed-width-optimizer-is-polynomial) is polynomial within the run-replacement family. [Counting by chord components](research/12-subcubic-alternating.md#exact-counting-by-connected-chord-components) gives polynomial time for bounded crossing-component size. [Elimination depth](research/12-subcubic-alternating.md#count-by-elimination-depth-within-the-crossing-graph) also handles path and cycle crossing graphs of unbounded component size. [Crossing treewidth](research/12-subcubic-alternating.md#count-in-single-exponential-crossing-treewidth) gives a single-exponential parameter bound via the treewidth of the column graph.
- **Even the parity of the number of witnesses is ⊕P-complete in the shared-matching class.** A parsimonious cubic source preserves the count before planarization. The same note gives two separate obstructions to restricted Pfaffian representations; it does not rule out general polynomial-time algorithms unconditionally. [Proof and independent checks](research/13-guarded-parity.md).
- **Existence tables can be compressed at a prescribed cut.** Independent-set bounds control separator joins, and small automata bound a numerical sweep. Planar examples show an exponential saving and separately attain a sharp bound on distinguishable words at one cut. The sharp family also forces high structural width and high unpruned capacity on every decomposition, a purely structural result in Note 14. On the same annotated banks, a joint residue calculation decides existence in linear time in the number of data channels and counts cut words without enumeration. Interleaving the two annotated bank registers also counts full subsets with 10 or 11 linear states, optimal for the labeled multiplicity series. Other legal register schedules force growing structural width in the same factorization. [Proof and independent checks](research/14-decision-frontiers.md).
- **Some sharp banks force distinguishable states on every binary pair decomposition.** The original geometry forces \(2^{\Omega(\sqrt N)}\) distinguishable configurations on some cut, where \(N\) counts columns. A second layout retains the same saturated numerical cut but has a constant-width scan. This limits explicit decomposition joins and certain compilation representations, not general decision algorithms. [Proof and independent checks](research/15-balanced-decision.md).
- **The shared-matching class has a polynomial-space count in \(O^*(2^{N/4})\) time.** Interleave the selector chains, guessing carries only at numerical sources; a prefix-grid dynamic program minimizes those sources. [Proof and checks](research/12-subcubic-alternating.md#count-by-interleaving-the-two-selector-chains).
- **Every nonnegative witness count is realizable under the strong planar restrictions.** Three-wire tiles read the binary digits of an explicitly given integer and realize that exact count with logarithmically many columns. [Construction and checks](research/12-subcubic-alternating.md#every-nonnegative-integer-occurs-as-an-exact-witness-count).
- **The problem stays hard with both restrictions together.** An eighteen-column crossover gives a parsimonious reduction to alternating targets with a single selection cycle and a column graph that is both planar and bipartite. [Proof and checks](research/11-planar-bipartite-alternating.md). The planar separator algorithm has a square-root exponent in the number of columns; [under ETH, that exponent cannot be improved to little-o](research/11-planar-bipartite-alternating.md#a-conditional-square-root-running-time-boundary).
- **Bipartiteness alone also preserves hardness.** A twelve-column swap joins two selection cycles while preserving their edge values, giving a linear-column parsimonious reduction from cubic positive exact-one satisfiability. [Proof and checks](research/10-bipartite-alternating.md).
- **The alternating single-cycle problem stays hard with a planar column graph.** A twelve-column crossover transmits both bits independently and gives a parsimonious planar reduction with quadratic column overhead. [Proof and checks](research/09-planar-alternating.md). For two independent bundles crossing in one disk, a matching-order lower bound shows why [batching does not remove quadratic size](research/09-planar-alternating.md#a-size-lower-bound-for-crossing-independent-bundles).
- **An alternating target can preserve the original cycle after contraction.** A parsimonious compiler encodes any prescribed subset of carries by subdividing one edge, preserving the original edge choices and numerical carries. [Proof and unprofiled checks](research/06-run-cutwidth.md#alternating-targets-without-rebuilding-the-original-cycle). A routed variant preserves the numerical-path/selection-cycle union as a minor and controls its [treewidth](research/06-run-cutwidth.md#alternating-compilation-with-controlled-treewidth).
- **Finding and counting split at two normalized occurrences.** For prescribed runs of length at most two, if each variable in the normalized constraints occurs at most twice, finding a feasible subset reduces to matching, but exact counting remains #P-complete. [Reduction and checks](research/06-run-cutwidth.md#a-two-occurrence-matching-boundary-at-run-length-two).
- **The two-occurrence counts have a randomized approximation scheme.** A chain of triangles turns each required-vertex matching into exactly one perfect matching, giving a single linear-size reduction even when the normalized graph contains odd cycles. The general-graph perfect-matching FPRAS supplies the approximation; exact counting remains #P-complete. [Reduction, sources, and checks](research/06-run-cutwidth.md#one-perfect-matching-instance-suffices).
- **Three normalized occurrences already make finding a solution NP-complete.** A parsimonious compiler achieves this bound with prescribed runs of length at most two and every switch slot offered. Exact counting is #P-complete, and a randomized approximation scheme for the three-occurrence class would imply NP = RP. [Proof and checks](research/06-run-cutwidth.md#three-normalized-occurrences-already-give-hardness).
- **A small interface can handle many three-occurrence variables.** After contracting matching blocks, bounded interaction width gives fixed-parameter feasibility and randomized approximate counting, even with arbitrarily many linked high-occurrence variables. [Proof and physical example](research/06-run-cutwidth.md#when-many-three-occurrence-variables-still-have-a-small-interface).
- **Counting is linear in arithmetic operations when choice crossings form a forest.** In the binary degree-word subproblem, if the simple graph recording which choices interleave has no cycles, exact counting uses a linear number of arithmetic operations after near-linear structural preprocessing. Repeated crossings between the same two choices are allowed; no choices need to be fixed in advance. [Proof and checks](research/06-run-cutwidth.md#linear-arithmetic-for-every-simple-crossing-forest-via-two-outer-layers).
- **A separate algorithm uses paths that remain after fixing a few choices.** If fixing $b$ binary choices leaves a disjoint union of paths, the counting stage takes $O(2^b N)$ matrix operations for $N$ columns, after structural preprocessing. [Proof and executable comparisons](research/06-run-cutwidth.md#a-deletion-parameter-for-path-components-with-ordered-transfers).

These are results on subproblems of the notebook's reduction. They do not resolve P vs NP. The linked notes contain proofs and finite checks, separate from the Lean coverage listed below.

## Research notes

| Note | Subject | Executable evidence in this repository |
|---|---|---|
| [01 — Alternating target](research/01-alternating-target.md) | Parsimonious reduction to Subset Sum on one cycle with an alternating target | Lean checks the assignment-to-numerical-solution bijection, the emitted cycle, connector choices, and the encoding-size bound. Exact counts checked on 165 formulas |
| [02 — Counting and parameters](research/02-counting-and-parameters.md) | Carry algorithms, parameterized classifications, and conditional ETH bounds | Lean verifies the carry-counting identity, the run bound and the witness-capacity inequality. Carry-based counts compared with integer subset search on 240 instances |
| [03 — Matchgate representations](research/03-matchgate-representations.md) | Open-chain compression and representation-specific lower bounds | 32 local coefficients, 67,648 matchgate identities, and the transformed-triangle rank certificate |
| [04 — Fixed weights and proof complexity](research/04-fixed-weights-and-proofs.md) | Fixed-weight circuit compilation and proof-system bounds in terms of carving-width | Conditional carving-width equivalence, cut-function properties and algebraic proof steps checked in Lean |
| [05 — Isolated forbidden tuples](research/05-local-constraint-arity.md) | Sharp limits for local paths and cycles with unary required degrees | Lean verifies Lemma 1, Theorems 2 and 4 and Corollary 3 on arbitrary domains. Exact gadget counts and a finite search for the shortest cycle |
| [06 — Counting by run cutwidth](research/06-run-cutwidth.md) | Exact counting across run boundaries and through sparse crossing graphs of binary choices | 440 exhaustive and 240 sampled run-frontier instances; 1,200 additional ordered-transfer comparisons in the note |
| [07 — Counting with trees of runs](research/07-run-trees.md) | Exact counting by tree contraction and a logarithmic width separation | 270 exact comparisons and six optimal linear width checks |
| [08 — Dual rank on one cycle](research/08-connected-dual-rank.md) | Exponential matchgate rank for the equality signature on one alternating-target cycle | Eight port orders and 4,160 projected coefficients |
| [09 — Planar alternating target](research/09-planar-alternating.md) | NP- and #P-completeness with a planar numerical-path/selection-cycle union | Exact crossover tables, wheel embeddings and end-to-end integer checks |
| [10 — Bipartite alternating target](research/10-bipartite-alternating.md) | NP- and #P-completeness with a bipartite numerical-path/selection-cycle union | Exact pin and swap tables, parity checks and unrestricted numerical counts |
| [11 — Planar bipartite alternating target](research/11-planar-bipartite-alternating.md) | NP- and #P-completeness with both graph restrictions at once | Exact eighteen-column crossover, planar rotations and numerical lifts |
| [12 — Subcubic alternating target](research/12-subcubic-alternating.md) | Hardness with restricted shared edges and exact-counting algorithms under structural parameters | Exact local signatures, integer comparisons and decomposition checks |
| [13 — Witness parity](research/13-guarded-parity.md) | ⊕P-completeness under the simultaneous planar shared-matching promises; two restricted Pfaffian obstructions | Proof review and finite checks, including independent exact-cover reproduction; no Lean verification |
| [14 — Decision frontiers](research/14-decision-frontiers.md) | Compressed Boolean joins, a numerical sweep certificate, and a sharp limit for fixed-cut Boolean joins | Finite checks and independent integer and column comparisons; no Lean verification |
| [15 — Balanced decision cuts](research/15-balanced-decision.md) | Distinguishable states on unavoidable cuts; a compact layout separates cut saturation from decomposition width | Independent finite, geometric and integer checks; no Lean verification |
| [16 — Polynomial calculus](research/16-polynomial-calculus.md) | Matching lower and upper degree bounds for the local encodings over the binary field | Finite checks of the local transfer identities and the separator certificate; no Lean verification |
| [17 — Decoding the compiler](research/17-decoding-the-compiler.md) | Recovery of the cubic exact-one core from the compiled weights on the image of the specified compiler | 301 induced-pattern overlap checks and 180 structural round trips of the two outer layers; no Lean verification |
| [18 — Mod-three certificates](research/18-blind-mod-three.md) | Extract a mod-three contradiction on the specified compiler image, with a characteristic-three Polynomial Calculus upper bound | Independent finite and physical checks; no Lean verification |
| [19 — Additive constraints on groups of wires](research/19-residue-packets.md) | Recognize and decide a family beyond the cubic compiler image; characterize a boundary with unrestricted filters | Proofs in prose, independently reproduced physical and finite checks; no Lean verification |
| [Technical appendix (PDF)](research/technical-appendix.pdf) | Expanded selector gadgets, matchgate arguments, and circuit constructions | Historical experiments are identified in the text |

The notes distinguish proofs in prose, finite checks, and formally verified results. The Lean build verifies parts of Notes 01, 02 and 04 and every numbered result of Note 05. It does not verify the other notes or the appendix. The [formalization status](research/formalization-status.md) lists the coverage note by note.

The appendix is maintained in [LaTeX](research/technical-appendix.tex). Its [index](research/technical-drafts.md) maps the note links to sections of the PDF. To rebuild it with a standard TeX Live or MiKTeX installation, run from the repository root

```sh
cd research
pdflatex -halt-on-error technical-appendix.tex
pdflatex -halt-on-error technical-appendix.tex
```

## Formal verification in Lean

The maintained formalization is on `main`. It retains all 41 audited theorem references from the original Lean verification branch, including the cut-tree and deficit arguments, the finite block tables, and the variable, clause, and relay lemmas. The current block tables generalize the selection enumeration and derive weights from positional edges. The coverage below describes the maintained code rather than the historical branch snapshot.

The [carry equivalence](lean/OpenNotebook/CarryProof.lean) is checked for arbitrary finite column lists with at most two selected ones per column and for either bit at each boundary. The [composition theorem](lean/OpenNotebook/CarryComposition.lean) splits and joins the exact lists of carries.

The [polynomial identities](lean/OpenNotebook/TseitinIdentity.lean) used in Note 04's degree bounds are checked over commutative rings after clearing denominators.
The [carry window identities](lean/OpenNotebook/CarryWindow.lean) are checked for arbitrary finite prefixes and suffixes.
The [four local block tables](lean/OpenNotebook/BlockTables.lean) derive edge weights from their paths and check all four carry transitions. An enumeration theorem proves that every admissible selection is represented. The [local gadget lemmas](lean/OpenNotebook/LocalGadgets.lean) cover variables with arbitrary occurrence lists, exact-one clauses, free ends and ternary parity.

The [positional block semantics](lean/OpenNotebook/BlockLayout.lean) connects selected endpoints to column counts and carry equations. Lean proves that [inserting either identity](lean/OpenNotebook/AlternatingBlocks.lean) in any fixed column context preserves feasibility with a unique selection inside the inserted block. Both connectors force zero boundary carries and leave their terminal edges unselected. The [alternating-target arithmetic](lean/OpenNotebook/AlternatingTarget.lean) checks the target formula and the bound on weights excluding the highest pair of positions.

The [Exact-One column theorem](lean/OpenNotebook/ExactOneColumns.lean) proves that each satisfying assignment has a unique joint selection of original, identity, and connector edges in the assembled column model. The [cycle construction](lean/OpenNotebook/CycleCompletion.lean) closes a supplied partition of the low positions into an ordered cycle. Lean checks the [distinctness and strict bound of its weights](lean/OpenNotebook/CycleWeights.lean) and the [weighted-sum semantics of the emitted edges](lean/OpenNotebook/CycleLayout.lean). The [Exact-One compiler](lean/OpenNotebook/ExactOneCycle.lean) constructs the paths and the cycle from the formula, proves the quadratic bound for the binary payload, and verifies that numerical solutions force every connector choice. The [path embedding](lean/OpenNotebook/CyclePathEmbedding.lean) locates each source wire and identity edge in the output. The [inverse alignment proof](lean/OpenNotebook/InverseAlignment.lean) establishes both round trips between satisfying assignments and numerical solutions. [Note 01](research/01-alternating-target.md#lean-coverage) records the hypotheses and scope.

The [finite Tseitin theorem](lean/OpenNotebook/CutGraph.lean) proves the equivalence between a Gaussian refutation and a read-once cut tree at any fixed budget, assuming the published tree-or-tangle dichotomy. The [cut-function lemmas](lean/OpenNotebook/CutFunction.lean) verify normalization, symmetry and submodularity.

The [shifted square identity](lean/OpenNotebook/ShiftedSquare.lean), [merge-degree arithmetic](lean/OpenNotebook/MergeDegree.lean), [deficit propagation](lean/OpenNotebook/DeficitTree.lean) and [local moment arguments](lean/OpenNotebook/MomentLemmas.lean) are checked separately. [Note 04](research/04-fixed-weights-and-proofs.md#lean-coverage) records the external hypothesis and the parts of the degree argument still given in prose.

For [Note 02](research/02-counting-and-parameters.md#lean-coverage), Lean proves that the carries are the search variables of a single cycle and that the number of subsets is the sum, over admissible carry vectors, of the number of valid cyclic seeds ([carry cycles](lean/OpenNotebook/CarryCycles.lean), [carry counting](lean/OpenNotebook/CarryCounting.lean)). It bounds the number of carry vectors by $\prod_i(1+\ell_i)$ and derives the witness-capacity inequality with an integer arithmetic–geometric mean inequality ([witness capacity](lean/OpenNotebook/WitnessCapacity.lean)). Running times and the parameterized classifications are not modelled.

For [Note 05](research/05-local-constraint-arity.md#lean-coverage), Lean proves the path bound $2p$ and the cycle bound $3p$ for columns reading at most $p$ choices, over arbitrary domains and for disjoint unions of cycles ([bounds](lean/OpenNotebook/IsolatedBounds.lean)). The case $p=1$ gives Lemma 1 and the upper bound of Theorem 2. The proofs use a [degree calculus on the Boolean cube](lean/OpenNotebook/CubeDegree.lean) in place of multilinear polynomials. Lean also checks the [sharp constructions](lean/OpenNotebook/IsolatedGadgets.lean), the [minimality of the six-column cycle](lean/OpenNotebook/IsolatedMinimality.lean) and [Corollary 3](lean/OpenNotebook/IsolatedTriples.lean) in both directions.

With [Lean installed](https://lean-lang.org/install/), run from the repository root

```sh
cd lean
lake build
```

The carry lemma has a separate [statement](lean/OpenNotebook/CarryStatement.lean) and [proof](lean/OpenNotebook/CarryProof.lean). The [build audit](lean/OpenNotebook.lean) rejects any transitive axiom dependency outside the standard allowlist for every audited theorem. The build pins Lean 4.36.0 and uses its standard library. The verification layout was inspired by [open-goat/pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs/tree/ce4640f1c1e3dd02fde6086bd4151aca518af8d3).

[GitHub Actions](.github/workflows/lean.yml) runs the Lean build and finite-instance checks when the formalization changes.

## Run the checks

From the repository root, with Python 3.10 or newer, run

```sh
python verify.py
```

The checker uses the Python standard library. It stops on the first discrepancy. The expected summary is

```text
Alternating target: 165 formulas; 74 positive; up to 658 columns
Affine Tseitin transfer: 130 basis evaluations; 54 polynomial checks
Weighted carry windows: 54121 prefix checks
XOR widths with checked moments: [4, 4, 4, 4, 4, 5]
Carving trees and XOR width: 771 exhaustive graphs and 6 cubic examples
Balanced XOR squares: 343 exact shift optima
Carry counting: 240 instances; 86 with multiple cycles; 4566 schedules
Open chain: 67648 matchgate identities
Dual triangle: cumulative ranks modulo 1009 = [1, 13, 63, 64]
Connected dual: 8 port orders; 4160 projected coefficients
Local constraints: 132 gadget assignments; shortest cycle 6 columns
Run frontiers: 440 exhaustive and 240 sampled instances in two orders
```

## Attribution

Leonardo initiated and directed the investigation and maintains the notebook. OpenAI's ChatGPT/Codex developed the mathematical constructions, proof drafts, and verification code. The idea of publishing a public notebook was discussed with Google Gemini. Leonardo proposed extending the Lean formalization after another conversation with Gemini. The notes cite the outside theorems on which their arguments depend.

Cite the [notebook](CITATION.cff) and link to the exact commit when referring to a specific version of a result.

## Publication policy

Forks are welcome. Contributions to the official repository are closed. We may cite or build on independently published work, including forks. When we use external work, we credit its authors, link to the exact version we used, and document what we verified.
