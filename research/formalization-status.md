# Formalization status

This page records, note by note, which statements are verified in Lean and which are still proofs in prose, finite checks, conjectures or open questions. It is updated with every change to the Lean library. A statement counts as **verified** only if its Lean theorem builds with `lake build` in [`lean/`](../lean) and passes the axiom audit in [`OpenNotebook.lean`](../lean/OpenNotebook.lean), which allows only `propext`, `Classical.choice` and `Quot.sound`. No verified theorem uses `sorry`, `admit`, `native_decide` or an added axiom.

Status labels:

- **Verified**: every numbered statement of the note has a Lean theorem with the same content.
- **Partial**: some statements are verified; the rest are listed.
- **Prose**: proofs and finite checks exist in the note, but none of its statements is formalized yet.
- **Open**: the note itself states that the question is unresolved. Lean cannot verify these.

| Note | Status | Verified in Lean | Not yet formalized |
|---|---|---|---|
| [01](01-alternating-target.md) | Partial | Parsimonious Exact-One compiler: assignment/solution bijection, emitted cycle, connectors, encoding-size and lookup-cost bounds ([coverage](01-alternating-target.md#lean-coverage)) | Compiler running time; sparse 4-CNF encoding; sections on source incidence, decision frontiers, deficiency slack and matching signatures |
| [02](02-counting-and-parameters.md) | Partial | Carries as search variables, the carry-counting identity, at most two subsets per carry vector, run monotonicity and the bound $\prod(1+\ell_i)$, the trace formula, single- and multi-cycle penalty criteria, the doubled carry vectors, the padded Exact-One count $3^mS_0+2^mS_1$, the witness-capacity inequality $r^r2^m\le2(r+N)^r$ with integer AM–GM, the crossing example $m,m+1,m-1,\ldots,1,2m$ of interval contraction ([coverage](02-counting-and-parameters.md#lean-coverage)) | Connectedness of the padded incidence graph, asymptotic corollaries, all running-time statements, interval contraction, W[1] and #W[1] classifications, ETH bounds; the single-cycle ETH gap is open |
| [03](03-matchgate-representations.md) | Partial | The joint column transformation $2(1+y)e^{ax+xd}$ in a four-generator exterior algebra, and the matchgate identities of the open chain through three columns ([coverage](03-matchgate-representations.md#lean-coverage)) | The matchgate characterization itself, the product formula for all lengths, all rank and Majorana-span bounds, the dual triangle certificate, and the later sections |
| [04](04-fixed-weights-and-proofs.md) | Partial | Tseitin refutation ⇔ partition tree at each fixed budget (with the published tree-or-tangle dichotomy as a hypothesis), cut-function properties, carry window identities, local moment, shifted-square and deficit lemmas ([coverage](04-fixed-weights-and-proofs.md#lean-coverage)) | Assembly of the weighted instance and of the pseudoexpectations, Boolean duality, end-to-end degree bounds, cutting planes |
| [05](05-local-constraint-arity.md) | Verified | Lemma 1, Theorem 2 (upper bound, sharp six-column cycle, minimality of six), Corollary 3 (necessity and sufficiency), Theorem 4 (bounds $2p$ and $3p$ and their attainment), the remark on interior tuples in the threshold model ([coverage](05-local-constraint-arity.md#lean-coverage)) | — |
| [06](06-run-cutwidth.md) | Partial | The width-three family (every proper prefix cut is crossed by two selection wires and one carry wire) and the degree-balance lemma for two runs, with the monotonicity of the carries in each run ([coverage](06-run-cutwidth.md#lean-coverage)) | The counting theorem and its complexity, the run transfers and table algorithm, the ETH lower bound, the exact two-run counter, and all later sections |
| [07](07-run-trees.md) | Partial | $W_*\le2L_*$ and $L_*\le W_*\lfloor\log_2 r\rfloor$ for every multigraph; the linear cutwidth $\lceil h/2\rceil$ lower bound for complete binary trees; on the run graph of the separation family, $W_*=6q+2$ for $h\ge2$ and $L_*\ge2q\lceil h/2\rceil+1$ for $h\ge1$ ([coverage](07-run-trees.md#lean-coverage)) | Correctness and cost of the tree contraction; the Subset Sum instance of the separation family and the identification of its run graph; the bound in the number of runs alone is open |
| [08](08-connected-dual-rank.md) | Partial | The subset count of the bit-order family: two subsets when $3\mid m$, none otherwise; the numerical base $1.89$ ([coverage](08-connected-dual-rank.md#lean-coverage)) | Gaussian slicing, rank certificates, the Majorana span bound and the rank lower bound $R>1.89^m$ |
| [09](09-planar-alternating.md) | Partial | The seven local tables in both phases with unique completions, the crossing words, and the top-pair condition of the suffixes. The insertion theorem: a transparent block or crossing preserves the count, a pin keeps the solutions with its carry, degrees stay at most two, and any sequence of transparent insertions preserves the count; inserted targets and the phase of even blocks. Carries survive insertions, so any sequence of crossings and pins with prescribed carries turns the prescribed count into the plain count of the output ([coverage](09-planar-alternating.md#lean-coverage)) | Disk embeddings, the geometric planarization and the choice of insertions, parity bookkeeping of the whole construction, width bound, minimality search, size lower bound for crossing bundles |
| [10](10-bipartite-alternating.md) | Partial | The pin, swap and odd-inverter tables with unique completions, the mod-three congruence and its consequences for transmitted bits and for the length $n\equiv0\pmod6$, the target $T_M=2(2^M-1)/3$, the weight bound and the output width; the count preservation of pin and swap insertions, with prescribed carries, and of any sequence of them ([coverage](10-bipartite-alternating.md#lean-coverage)) | The bipartite core and its perfect matching, the joining of the cycles into one, the assembly of the reduction, weight distinctness, hardness and membership |
| [11](11-planar-bipartite-alternating.md) | Partial | The eighteen-column crossing and the two pins in both phases with unique completions, the target $174762$, the crossing words, parity alternation and the top-pair condition; the insertion theorems of Note 09 for these blocks, including chains of crossings and pins with prescribed carries ([coverage](11-planar-bipartite-alternating.md#lean-coverage)) | Disk embeddings, composition with the bipartite compiler, the choice of insertions, width formula, the conditional running-time boundary |
| [12](12-subcubic-alternating.md) | Partial | The seven-column replacement: its local signature with unique words, in both forms, the width $7N-6$ and the top-pair bound; the bound of $2^k$ solutions for $k$ numerical local minima on the selector cycle, with the sharp family checked for $r=2,3$; existence of the numerical sequence of $N-1$ replacements for columns of degree two without loops, preserving the count and the selection degree bound of two ([coverage](12-subcubic-alternating.md#lean-coverage)) | The explicit bijection, the degree bound three in the simple union, planarity and bipartiteness, running times, the sharp family for general $r$, and the other later sections (shared matchings, overlap components, other counting algorithms, parity and matchgate obstructions) |
| [13](13-guarded-parity.md)–[20](20-packet-trellis.md) | Prose | — | All statements |
| [21](21-signed-windows.md) | Partial | The paired controls of Section 3: the path semantics of the row matrices, the displayed products, the infeasibility of $A^qB$ for every $q$ and its feasibility after deleting any one constraint, with the 30 listed witnesses, the projection $R$ of $A^qC$ for $q\ge1$ and its failure at $q=0$. With rows $00$, projection $R$ at every window and no Cartesian splitting for $r\ge3$, and at least $2^{\lfloor r/3\rfloor}$ solutions for $r\ge2$; the four-vertex digraph step of Section 4; the trace of weighted transfer matrices as a sum over cyclic words, the weighted block $A$, its Cayley–Hamilton identity, the trace formula $2^{3q+1}+2^{q+5}-4q-22$ for every $q$ and the zero weighted trace of the negative control ([coverage](21-signed-windows.md#lean-coverage)) | Sections 1–2, the flow reduction of Section 4, the identification of the packet weight with the decoded tables, the packet counter and the physical controls |
| [22](22-planar-energy.md)–[39](39-parity-sketches.md) | Prose | — | All statements |
| [Appendix](technical-appendix.tex) | Partial | Section *Contracting cycles of selection edges*: $f^2(i)=i+N/2$, $f(i+1)=f(i)+a$, $f(x+ay)=y+ax+s$ and the invariance of residues modulo $s$ (`contractionMap_twice`, `contractionMap_succ`, `contractionMap_grid`, `contractionMap_mod`). Section *Sums with cancellation*: the two selections of the weights $1,1,2,4$ with sum $4$ and their form $0000$, $1111$ after flipping (`cancellation_block`, `cancellation_flip`). Section *Limit on combining threshold checks*: the lemma *One fixed endpoint* (`one_fixed_endpoint`) and the proposition *Cycle count* (`ThresholdPairs.pairs_need_cycles`), with the degree condition stated as `Unisolating` | Treewidth bounds and the layer decomposition of the contracting family, the carry contraction of the cancellation block and all rank arguments; all other sections |

## Corrections found during formalization

The Note 07 coverage text now distinguishes a lower bound from equality. Counting the preorder carry path raises the lower bound from 10 to 11 in the example. For Note 12, permuting ordered edge pairs alone need not expose the next column as the first endpoint of both of its edges. The new reorientation rule and `note12_inOrder` justify consecutive replacements. The README now restricts the positive projection in Note 21 to $q\ge1$. The axiom audit includes both local target evaluations cited in Note 10.

The following clarifications concern the scope of the statements. The Lean statements of Note 05 are slightly more general than the text: degree functions may take any natural value and cycles may have length one or two. The text's model already restricts degrees to $\{0,1,2\}$, so no argument in the note needs to change.

Some Lean statements state a hypothesis that the text leaves implicit. None of them excludes a case that the notes use.

- Note 06, `degree_balance`: the switch positions are read from the carry vector of the solution, which exists and is unique by `cycleSolution_iff` and `cycleSolution_carries_unique`.
- Note 10, `output_width`: the number $k$ of residual cycles satisfies $1\le k\le m$, since each residual cycle has at least two of the $2m$ vertices. `top_weight_lt_target` assumes an even width $M\ge6$; the constructions have $M\ge14$.
- Note 12, `solutions_le_pow`: the cycle has at least two columns.
- Notes 09–12: the block tables are checked in the path model of `CrossoverBlocks`, where terminal edges contribute only their endpoint inside the block, as in Note 10.
- Notes 09–11, `insert_count`: the block path is a permutation of the block columns (checked for every template by `templates_perm`), the local target is below $2^n$, and the old endpoints below the gap weigh less than $2^{g+1}$. The last condition holds whenever every column is an endpoint of at most two selection edges (`lowTotal_le`), as on the selection cycles of the notes, and `insert_degree` shows that insertions keep this property.
- Note 12, `substitute_count`: the replaced column is an endpoint of exactly two selection edges and of no other edge, as every column of a selection cycle is; the same low-weight condition holds, and `substitute_degree` shows that replacements keep degrees at most two.
- Note 10, `two_count`: the two swap paths together are a permutation of the block columns (`swap_perm`), and the two cut edges are distinct entries of the edge list. `note10_swap_top` assumes that every old column lies below the block and that the old target is below $2^N$, as for a block appended at the high numerical end.
- Note 07, `binaryTree_linearWidth`: the order is any list containing every vertex; repetitions are allowed, which only strengthens the bound.

## Roadmap

The remaining statements need mathematical infrastructure that the library does not have yet. The intermediate goals below are ordered by dependency; each one ends with theorems that build and pass the audit.

| Goal | Content | Unlocks | State |
|---|---|---|---|
| R1 | Selection instances as edge lists; invariance under reordering; splitting a sum at a numerical gap | Notes 09–12 composition | Done (`Instances`) |
| R2 | Insertion of a one-path block at a gap: count preservation, pins, degrees, chains of transparent insertions, inserted targets | Notes 09–11 arithmetic composition | Done (`BlockInsertion`, `InsertionChains`) |
| R3 | Carries at the other gaps through an insertion, so that pins at several gaps combine; endpoint blocks at the gaps $0$ and $N$ | Note 09 and 11 bijections (arithmetic part) | Done (`CarryTracking`) |
| R4 | Column substitution (the seven-column replacement of Note 12) | Note 12 arithmetic composition | Done (`ColumnReplacement`, `OrderedReplacement`) |
| R4b | Two-path blocks (the swap of Note 10) | Note 10 composition | Done (`TwoPathInsertion`) |
| R5 | Finite graphs, cuts and cutwidth; binary trees | Note 07 separation, Note 06 algorithms | Partly done (`TreeCutwidth`, `SeparationFamily`: the optimal tree width and linear width lower bound of the Note 07 separation family); the Note 06 algorithms remain |
| R6 | Matrices over finite fields and the rationals, rank and rank certificates | Notes 03, 08, 14–16, appendix rank arguments | Planned |
| R7 | Planar embeddings as rotation systems; the wheel criterion | Disk embeddings of Notes 09 and 11 | Planned |
| R8 | General exterior algebra and Gaussian states | Notes 03 and 08 beyond finite tables | Planned |
| R9 | A model of computation with running time | Complexity statements of Notes 01, 02, 06, 07, 12 | Planned |
| R10 | Integral flows with bounds, residual walks, augmentation, circulations and cuts | Note 21 Section 4 (the flow reduction) | In progress (`FlowNetworks`: augmenting one unit along a closed residual walk with distinct sources stays feasible; every walk shortens to one with distinct sources avoiding its endpoint; the cut identity for circulations; conformal reachability, i.e. if a circulation is positive on an arc, its head reaches its tail along arcs it increases or decreases). The projection argument itself remains |

Notes 13–39 are surveyed for finite statements that can be checked without new infrastructure, in parallel with these goals. The first result of this survey is the Boolean and weighted transfer-matrix argument of Note 21 (`SignedWindows`, `SignedWindowCounts`, `SignedWindowDeletions`, `SignedWindowZero`).

## Work in progress

The next intermediate goal is the flow reduction of Note 21 Section 4, on top of `FlowNetworks`. Precisely: for every network with arbitrary integral bounds and balances and every choice of four arcs, the set of bit vectors $y$ for which some feasible flow takes the value $y_i$ on arc $i$ is not $R$. The proof in the note needs, in order:

1. the baseline flow with value $0$ on the four arcs, and the facts that the four arcs are distinct and that each can be raised by one;
2. the digraph on the four arcs, with $i\to j$ when the head of $i$ reaches the tail of $j$ by hidden residual steps of the baseline;
3. no loops and no opposite pairs: a shortened closed walk through one or two designated arcs gives, by `augment_feasible`, a feasible flow of weight one or two on the four arcs, which is not in $R$;
4. a cyclic triangle on each triple: the difference between a flow realizing the triple and the baseline is a circulation, `conformal_reach` gives a closed walk through the arcs it changes, and the minimality of the triple forces the walk through all three arcs;
5. the contradiction of `four_triples`.

Bit complements (reversing an arc with bounds $[1-h,1-\ell]$ and adjusted balances) are then a separate lemma. Until this is done, the flow reduction stays in the *Not formalized* list of Note 21.

## Reproducing the checks

```sh
cd lean
lake build
```

The build prints `#print axioms` for every audited theorem and fails on any other axiom. The finite checks run separately with `python verify.py` from the repository root.
