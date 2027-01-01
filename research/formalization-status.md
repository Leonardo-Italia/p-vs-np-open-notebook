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
| [07](07-run-trees.md) | Partial | $W_*\le2L_*$ and $L_*\le W_*\lfloor\log_2 r\rfloor$ for every multigraph ([coverage](07-run-trees.md#lean-coverage)) | Correctness and cost of the tree contraction, the separation family and the cutwidth lower bound for binary trees; the bound in the number of runs alone is open |
| [08](08-connected-dual-rank.md) | Partial | The subset count of the bit-order family: two subsets when $3\mid m$, none otherwise; the numerical base $1.89$ ([coverage](08-connected-dual-rank.md#lean-coverage)) | Gaussian slicing, rank certificates, the Majorana span bound and the rank lower bound $R>1.89^m$ |
| [09](09-planar-alternating.md) | Partial | The seven local tables in both phases with unique completions, the crossing words, and the top-pair condition of the suffixes ([coverage](09-planar-alternating.md#lean-coverage)) | Disk embeddings, planarization, composition and bijection, width bound, minimality search, size lower bound for crossing bundles |
| [10](10-bipartite-alternating.md) | Partial | The pin, swap and odd-inverter tables with unique completions, the mod-three congruence and its consequences for transmitted bits and for the length $n\equiv0\pmod6$, the target $T_M=2(2^M-1)/3$, the weight bound and the output width ([coverage](10-bipartite-alternating.md#lean-coverage)) | The bipartite core, the pin and swap insertions, the composition into the bijection, weight distinctness, hardness and membership |
| [11](11-planar-bipartite-alternating.md) | Partial | The eighteen-column crossing and the two pins in both phases with unique completions, the target $174762$, the crossing words, parity alternation and the top-pair condition ([coverage](11-planar-bipartite-alternating.md#lean-coverage)) | Disk embeddings, composition with the bipartite compiler, width formula, bijection, the conditional running-time boundary |
| [12](12-subcubic-alternating.md) | Partial | The seven-column replacement: its local signature with unique words, in both forms, the width $7N-6$ and the top-pair bound; the bound of $2^k$ solutions for $k$ numerical local minima on the selector cycle, with the sharp family checked for $r=2,3$ ([coverage](12-subcubic-alternating.md#lean-coverage)) | The composition and its bijection, degree, planarity and bipartiteness, running times, the sharp family for general $r$, and the other later sections (shared matchings, overlap components, other counting algorithms, parity and matchgate obstructions) |
| [13](13-guarded-parity.md)–[39](39-parity-sketches.md) | Prose | — | All statements |
| [Appendix](technical-appendix.tex) | Partial | Section *Contracting cycles of selection edges*: $f^2(i)=i+N/2$, $f(i+1)=f(i)+a$, $f(x+ay)=y+ax+s$ and the invariance of residues modulo $s$ (`contractionMap_twice`, `contractionMap_succ`, `contractionMap_grid`, `contractionMap_mod`). Section *Sums with cancellation*: the two selections of the weights $1,1,2,4$ with sum $4$ and their form $0000$, $1111$ after flipping (`cancellation_block`, `cancellation_flip`). Section *Limit on combining threshold checks*: the lemma *One fixed endpoint* (`one_fixed_endpoint`) and the proposition *Cycle count* (`ThresholdPairs.pairs_need_cycles`), with the degree condition stated as `Unisolating` | Treewidth bounds and the layer decomposition of the contracting family, the carry contraction of the cancellation block and all rank arguments; all other sections |

## Corrections found during formalization

None so far: no formalized statement required a change to the text. The Lean statements of Note 05 are slightly more general than the text: degree functions may take any natural value and cycles may have length one or two. The text's model already restricts degrees to $\{0,1,2\}$, so no argument in the note needs to change.

Some Lean statements state a hypothesis that the text leaves implicit. None of them excludes a case that the notes use.

- Note 06, `degree_balance`: the switch positions are read from the carry vector of the solution, which exists and is unique by `cycleSolution_iff` and `cycleSolution_carries_unique`.
- Note 10, `output_width`: the number $k$ of residual cycles satisfies $1\le k\le m$, since each residual cycle has at least two of the $2m$ vertices. `top_weight_lt_target` assumes an even width $M\ge6$; the constructions have $M\ge14$.
- Note 12, `solutions_le_pow`: the cycle has at least two columns.
- Notes 09–12: the block tables are checked in the path model of `CrossoverBlocks`, where terminal edges contribute only their endpoint inside the block, as in Note 10.

## Reproducing the checks

```sh
cd lean
lake build
```

The build prints `#print axioms` for every audited theorem and fails on any other axiom. The finite checks run separately with `python verify.py` from the repository root.
