import OpenNotebook.ExactOneEdges
import OpenNotebook.AlignedPlacement
import OpenNotebook.ConnectorProjection

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

private theorem index_map_range {α : Type} [BEq α] [LawfulBEq α] (vertices : List α)
    (distinct : vertices.Nodup) : vertices.map (vertices.idxOf ·) = List.range vertices.length := by
  apply List.ext_getElem
  · simp
  · intro i inMap inRange
    rw [List.getElem_map, List.getElem_range]
    exact distinct.idxOf_getElem i _

private theorem original_readback (positions : List Nat) :
    (List.range positions.length).map (fun i => positions[i]?.getD 0) = positions := by
  apply List.ext_getElem
  · simp
  · intro i inMap inPositions
    simp [List.getElem_range, List.getElem?_eq_getElem inPositions]

structure ExactOnePlacement where
  low : AlignedPlacement
  paths : List (List Nat)

def placedCorePosition {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (vertex : CoreVertex n formula.length) : Nat :=
  let vertices := coreVertices formula headPort
  let placed := placeAligned true 0 (vertices.map CoreVertex.target)
  placed.original[vertices.idxOf vertex]?.getD 0

def exactOnePlacement {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) : ExactOnePlacement :=
  let vertices := coreVertices formula headPort
  let placed := placeAligned true 0 (vertices.map CoreVertex.target)
  let numbered := (corePaths formula headPort).map (List.map (placedCorePosition formula headPort))
  ⟨placed, numbered ++ placed.identities⟩

theorem exactOnePlacement_original {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    (coreVertices formula headPort).map (placedCorePosition formula headPort) =
      (exactOnePlacement formula headPort).low.original := by
  let vertices := coreVertices formula headPort
  let placed := placeAligned true 0 (vertices.map CoreVertex.target)
  let position := placedCorePosition formula headPort
  have sizes : placed.original.length = vertices.length := by
    simpa only [placed, List.length_map] using placeAligned_original_length true 0 (vertices.map CoreVertex.target)
  have indexed : vertices.map position = placed.original := calc
    vertices.map position = (vertices.map (vertices.idxOf ·)).map (fun i => placed.original[i]?.getD 0) := by
      rw [List.map_map]; rfl
    _ = placed.original := by
      rw [index_map_range vertices (coreVertices_nodup formula headPort sound), ← sizes, original_readback]
  exact indexed

/-- The placed paths, including the inserted identities, partition all low
bit positions. The input labels are converted to concrete natural indices. -/
theorem exactOnePlacement_partition {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    let p := exactOnePlacement formula headPort
    p.paths.flatten.Perm (List.range p.low.width) := by
  let vertices := coreVertices formula headPort
  let placed := placeAligned true 0 (vertices.map CoreVertex.target)
  let position := placedCorePosition formula headPort
  have indexed := exactOnePlacement_original formula headPort sound
  have existing : ((corePaths formula headPort).map (List.map position)).flatten.Perm placed.original := by
    have relabel := (corePaths_partition formula headPort sound).map position
    rwa [List.map_flatten, indexed] at relabel
  have combined := (existing.append_right placed.identities.flatten).trans
    (placeAligned_partition true 0 (vertices.map CoreVertex.target))
  simpa only [exactOnePlacement, List.flatten_append, List.range_eq_range'] using combined

private theorem exactOnePlacement_path_count {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) :
    let p := exactOnePlacement formula headPort
    p.paths.length = 4 * formula.length + n + p.low.identities.length := by
  simp [exactOnePlacement, corePaths_count]

theorem flatten_headD_tail {α : Type} (paths : List (List α)) :
    paths.headD [] ++ paths.tail.flatten = paths.flatten := by
  cases paths <;> rfl

/-- The positional Subset Sum instance emitted by the compiler. -/
def exactOneCycle {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) : CarryLayout :=
  let p := exactOnePlacement formula headPort
  completedCycleLayout p.low.width (p.paths.headD []) p.paths.tail

/-- Variables are numbered densely and occur in the input. The output has
at most 308 times the number of clauses plus 7 bit positions. -/
theorem exactOneCycle_width_le {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    (exactOneCycle formula headPort).bits.length ≤ 308 * formula.length + 7 := by
  let p := exactOnePlacement formula headPort
  have original := coreVertices_length_le formula headPort sound
  have occurring := usedVariables_le_occurrences formula headPort sound
  have paths := exactOnePlacement_path_count formula headPort
  change p.paths.length = 4 * formula.length + n + p.low.identities.length at paths
  have align := placeAligned_size true 0 ((coreVertices formula headPort).map CoreVertex.target)
  change p.low.width ≤ 8 * ((coreVertices formula headPort).map CoreVertex.target).length ∧
    p.low.identities.length ≤ ((coreVertices formula headPort).map CoreVertex.target).length at align
  simp only [List.length_map] at align
  have tail : p.paths.tail.length ≤ p.paths.length := by simp
  change (alternatingBits (closingOffset p.low.width p.paths.tail + 7) false).length ≤ _
  rw [alternatingBits_length]
  unfold closingOffset
  omega

theorem exactOneCycle_fits {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    (exactOneCycle formula headPort).Fits := by
  let p := exactOnePlacement formula headPort
  apply completedCycleLayout_fits
  rw [flatten_headD_tail]
  exact exactOnePlacement_partition formula headPort sound

theorem exactOneCycle_distinctWeights {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    ((exactOneCycle formula headPort).edges.map positionWeight).Nodup := by
  let p := exactOnePlacement formula headPort
  change (cyclicWeights (completedCycleOrder p.low.width (p.paths.headD []) p.paths.tail)).Nodup
  apply completedCycle_distinctWeights
  rw [flatten_headD_tail]
  exact exactOnePlacement_partition formula headPort sound

theorem exactOneCycle_edge_count {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    (exactOneCycle formula headPort).edges.length = (exactOneCycle formula headPort).bits.length := by
  let p := exactOnePlacement formula headPort
  have part : (p.paths.headD [] ++ p.paths.tail.flatten).Perm (List.range p.low.width) := by
    rw [flatten_headD_tail]
    exact exactOnePlacement_partition formula headPort sound
  have width := (completedCycleOrder_perm p.low.width (p.paths.headD []) p.paths.tail part).length_eq
  change (cyclicEdges (completedCycleOrder p.low.width (p.paths.headD []) p.paths.tail)).length =
    (alternatingBits (closingOffset p.low.width p.paths.tail + 7) false).length
  simpa only [alternatingBits_length, cyclicEdges_length, List.length_range] using width

private theorem binaryValue_lt_pow (bits : List Bool) : binaryValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit rest ih =>
    cases bit <;> simp only [binaryValue, Bool.toNat_false, Bool.toNat_true, List.length_cons, Nat.pow_succ] <;> omega

private theorem weight_lt_pow_of_distinct (width a b : Nat) (al : a < width) (bl : b < width) (different : a ≠ b) :
    2 ^ a + 2 ^ b < 2 ^ width := by
  have ordered (low high : Nat) (lo : low < high) (hi : high < width) :
      2 ^ low + 2 ^ high < 2 ^ width := by
    have powLo : (2 : Nat) ^ low < 2 ^ high := Nat.pow_lt_pow_right (by decide) lo
    have powHi : (2 : Nat) ^ (high + 1) ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at powHi
    omega
  by_cases order : a < b
  · exact ordered a b order bl
  · rw [Nat.add_comm]
    exact ordered b a (by omega) al

private theorem cyclicEdge_distinct (order : List Nat) (distinct : order.Nodup) (large : 2 ≤ order.length)
    (edge : List Nat) (present : edge ∈ cyclicEdges order) : ∃ a b, edge = [a, b] ∧ a ≠ b := by
  obtain ⟨index, inEdges, eq⟩ := List.mem_iff_getElem.mp present
  have inOrder : index < order.length := by simpa only [cyclicEdges_length] using inEdges
  have next := cyclicNext_lt inOrder
  refine ⟨order[index], order[cyclicNext order.length index], eq.symm.trans (cyclicEdges_getElem order index inOrder), ?_⟩
  intro same
  have impossible := distinct.eq_of_getElem_eq inOrder next same
  unfold cyclicNext at impossible
  split at impossible <;> omega

theorem exactOneCycle_weight_lt_pow {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v)
    (edge : List Nat) (present : edge ∈ (exactOneCycle formula headPort).edges) :
    positionWeight edge < 2 ^ (exactOneCycle formula headPort).bits.length := by
  let p := exactOnePlacement formula headPort
  let order := completedCycleOrder p.low.width (p.paths.headD []) p.paths.tail
  have part : (p.paths.headD [] ++ p.paths.tail.flatten).Perm (List.range p.low.width) := by
    rw [flatten_headD_tail]
    exact exactOnePlacement_partition formula headPort sound
  have perm := completedCycleOrder_perm p.low.width (p.paths.headD []) p.paths.tail part
  have width := perm.length_eq
  have large : 2 ≤ order.length := by
    change order.length = (List.range _).length at width
    rw [List.length_range] at width
    omega
  obtain ⟨a, b, same, different⟩ := cyclicEdge_distinct order (perm.symm.nodup List.nodup_range) large edge present
  have fits := exactOneCycle_fits formula headPort sound
  have aPresent : a ∈ (exactOneCycle formula headPort).edges.flatten :=
    List.mem_flatten.mpr ⟨edge, present, by simp [same]⟩
  have bPresent : b ∈ (exactOneCycle formula headPort).edges.flatten :=
    List.mem_flatten.mpr ⟨edge, present, by simp [same]⟩
  simpa only [same, positionWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using
    weight_lt_pow_of_distinct _ a b (fits.inBounds a aPresent) (fits.inBounds b bPresent) different

/-- The bit payload of the explicit binary weights and target; zero is
represented by a single bit. -/
def binaryPayloadSize (layout : CarryLayout) : Nat :=
  ((layout.edges.map fun edge => (positionWeight edge).log2 + 1).sum) + (binaryValue layout.bits).log2 + 1

private theorem binaryWidth_le {value width : Nat} (positive : 0 < width) (fits : value < 2 ^ width) :
    value.log2 + 1 ≤ width := by
  by_cases zero : value = 0
  · simpa [zero] using Nat.succ_le_of_lt positive
  · have bound := (Nat.log2_lt zero).mpr fits
    omega

private theorem sum_length_mul_of_bound (values : List Nat) (width : Nat) (bounds : ∀ val ∈ values, val ≤ width) :
    values.sum ≤ values.length * width := by
  induction values with
  | nil => simp
  | cons v rest ih =>
    have first := bounds _ List.mem_cons_self
    have tail := ih (fun w h => bounds w (List.mem_cons_of_mem _ h))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The explicit bit payload is quadratic in the clause count. -/
theorem exactOneCycle_encoding_le {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    binaryPayloadSize (exactOneCycle formula headPort) ≤ (308 * formula.length + 8) * (308 * formula.length + 7) := by
  let layout := exactOneCycle formula headPort
  let width := layout.bits.length
  have positive : 0 < width := by
    let p := exactOnePlacement formula headPort
    change 0 < (alternatingBits (closingOffset p.low.width p.paths.tail + 7) false).length
    rw [alternatingBits_length]
    omega
  have weightBounds : ∀ val ∈ layout.edges.map (fun edge => (positionWeight edge).log2 + 1), val ≤ width := by
    intro val mem
    obtain ⟨edge, present, rfl⟩ := List.mem_map.mp mem
    exact binaryWidth_le positive (exactOneCycle_weight_lt_pow formula headPort sound edge present)
  have targetBound := binaryWidth_le positive (binaryValue_lt_pow layout.bits)
  have sumBound := sum_length_mul_of_bound _ width weightBounds
  simp only [List.length_map] at sumBound
  have edges : layout.edges.length = width := exactOneCycle_edge_count formula headPort sound
  rw [edges] at sumBound
  have widthBound : width ≤ 308 * formula.length + 7 := exactOneCycle_width_le formula headPort sound
  calc
    binaryPayloadSize layout ≤ (width + 1) * width := by
      simp only [binaryPayloadSize, Nat.add_mul, Nat.one_mul]
      omega
    _ ≤ (308 * formula.length + 8) * (308 * formula.length + 7) :=
      Nat.mul_le_mul (by omega) widthBound

theorem exactOnePlacement_odd_width {n : Nat} (formula : ExactOneFormula n) (nonempty : formula ≠ [])
    (headPort : Fin n → Occurrence formula.length) :
    (exactOnePlacement formula headPort).low.width % 2 = 1 := by
  change (placeAligned true 0 ((coreVertices formula headPort).map CoreVertex.target)).width % 2 = 1
  rw [placeAligned_parity, coreVertices_lastTarget formula nonempty headPort]
  rfl

/-- The nonempty source always yields an even-width alternating target. -/
theorem exactOneCycle_even_width {n : Nat} (formula : ExactOneFormula n) (nonempty : formula ≠ [])
    (headPort : Fin n → Occurrence formula.length) :
    (exactOneCycle formula headPort).bits.length % 2 = 0 := by
  let p := exactOnePlacement formula headPort
  change (alternatingBits (closingOffset p.low.width p.paths.tail + 7) false).length % 2 = 0
  rw [alternatingBits_length]
  have odd : p.low.width % 2 = 1 := exactOnePlacement_odd_width formula nonempty headPort
  unfold closingOffset
  omega

theorem exactOneCycle_weight_lt_target {n : Nat} (formula : ExactOneFormula n) (nonempty : formula ≠ [])
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v)
    (edge : List Nat) (present : edge ∈ (exactOneCycle formula headPort).edges) :
    positionWeight edge < binaryValue (exactOneCycle formula headPort).bits := by
  let p := exactOnePlacement formula headPort
  let first := p.paths.headD []
  let rest := p.paths.tail
  have part : (first ++ rest.flatten).Perm (List.range p.low.width) := by
    change (p.paths.headD [] ++ p.paths.tail.flatten).Perm _
    rw [flatten_headD_tail]
    exact exactOnePlacement_partition formula headPort sound
  have odd : p.low.width % 2 = 1 := exactOnePlacement_odd_width formula nonempty headPort
  let pairs := p.low.width / 2
  have width : p.low.width = 2 * pairs + 1 := by dsimp [pairs]; omega
  let order := completedCycleOrder p.low.width first rest
  have weights : ∀ weight ∈ cyclicWeights order, weight < binaryValue (alternatingBits order.length false) := by
    dsimp [order]
    rw [width]
    exact completedCycle_weights_lt_target pairs first rest (width ▸ part)
  have size := (completedCycleOrder_perm p.low.width first rest part).length_eq
  change order.length = (List.range _).length at size
  rw [List.length_range] at size
  change positionWeight edge < binaryValue (alternatingBits (closingOffset p.low.width rest + 7) false)
  rw [← size]
  exact weights _ (List.mem_map.mpr ⟨edge, present, rfl⟩)

/-- The executable entry point numbers variables densely and chooses the
first occurrence of each variable as its port. -/
def compileExactOne {n : Nat} (formula : ExactOneFormula n)
    (used : ∀ v, ∃ port, occurrenceVariable formula port = v) : CarryLayout :=
  exactOneCycle formula (firstOccurrence formula used)

theorem exactOnePlacement_first_nonempty {n : Nat} (formula : ExactOneFormula n)
    (nonempty : formula ≠ []) (headPort : Fin n → Occurrence formula.length) :
    (exactOnePlacement formula headPort).paths.headD [] ≠ [] := by
  cases h : corePaths formula headPort with
  | nil =>
    have count := corePaths_count formula headPort
    rw [h] at count
    have noClauses : formula.length = 0 := by simp at count; omega
    exact False.elim (nonempty (List.length_eq_zero_iff.mp noClauses))
  | cons first rest =>
    have firstMem : first ∈ corePaths formula headPort := by rw [h]; exact List.mem_cons_self
    have firstNonempty := corePaths_nonempty formula headPort first firstMem
    change ((((corePaths formula headPort).map (List.map (placedCorePosition formula headPort))) ++ _).headD []) ≠ []
    simpa [h] using firstNonempty

/-- In the compiled numerical instance all bridge selections and the
wrapped closing selection are uniquely forced. -/
theorem exactOneCycle_connectors_forced {n : Nat} (formula : ExactOneFormula n) (nonempty : formula ≠ [])
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v)
    (chosen : List (List Nat)) (allowed : BlockSelection (exactOneCycle formula headPort).edges chosen)
    (solution : (chosen.map positionWeight).sum = binaryValue (exactOneCycle formula headPort).bits) :
    let p := exactOnePlacement formula headPort
    (∀ j < p.paths.tail.length, projectEdges (p.low.width + 6 * j) 6 chosen = connectorSelection false) ∧
      projectEdges (closingOffset p.low.width p.paths.tail) 7 chosen = connectorSelection true := by
  intro p
  have first := exactOnePlacement_first_nonempty formula nonempty headPort
  have odd := exactOnePlacement_odd_width formula nonempty headPort
  have part : (p.paths.headD [] ++ p.paths.tail.flatten).Perm (List.range p.low.width) := by
    rw [flatten_headD_tail]
    exact exactOnePlacement_partition formula headPort sound
  exact ⟨fun j bound => completedCycle_forces_bridge _ _ _ first part odd j bound chosen allowed solution,
    completedCycle_forces_closing _ _ _ first part odd chosen allowed solution⟩

end OpenNotebook
