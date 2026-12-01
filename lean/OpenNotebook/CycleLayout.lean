import OpenNotebook.CycleWeights

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

theorem alternatingBits_length (length : Nat) (bit : Bool) : (alternatingBits length bit).length = length := by
  induction length generalizing bit with
  | zero => rfl
  | succ length ih => simp [alternatingBits, ih]

def completedCycleLayout (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat)) :
    CarryLayout :=
  ⟨alternatingBits (closingOffset prefixWidth remaining + 7) false,
    cyclicEdges (completedCycleOrder prefixWidth first remaining)⟩

theorem completedCycleLayout_fits (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat))
    (forest : (first ++ remaining.flatten).Perm (List.range prefixWidth)) :
    (completedCycleLayout prefixWidth first remaining).Fits := by
  have perm := completedCycleOrder_perm prefixWidth first remaining forest
  constructor
  · intro p present
    have endpoints := (cyclicEdges_positions_perm (completedCycleOrder prefixWidth first remaining)).mem_iff.mp present
    have inOrder := (List.mem_append.mp endpoints).elim id id
    have bound := List.mem_range.mp (perm.mem_iff.mp inOrder)
    simpa [completedCycleLayout, alternatingBits_length] using bound
  · change ∀ column ∈ columnsOfPositions (alternatingBits (closingOffset prefixWidth remaining + 7) false)
      ((cyclicEdges (completedCycleOrder prefixWidth first remaining)).flatten), column.selected ≤ 2
    apply columnsOfPositions_bounded_of_counts
    intro p bound
    rw [alternatingBits_length] at bound
    rw [completedCycle_degree_two prefixWidth first remaining forest p bound]
    exact Nat.le_refl 2

private theorem positionWeight_flatten (edges : List (List Nat)) :
    positionWeight edges.flatten = (edges.map positionWeight).sum := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    have append (a b : List Nat) : positionWeight (a ++ b) = positionWeight a + positionWeight b := by
      simp [positionWeight, List.sum_append]
    simp only [List.flatten_cons, append, ih, List.map_cons, List.sum_cons]

/-- For the actual edge list of the closed order, the numerical Subset Sum
equation is equivalent to the carry equations of the selected columns. -/
theorem completedCycleLayout_weighted_iff (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat))
    (forest : (first ++ remaining.flatten).Perm (List.range prefixWidth))
    (chosen : List (List Nat)) (allowed : BlockSelection (completedCycleLayout prefixWidth first remaining).edges chosen) :
    let layout := completedCycleLayout prefixWidth first remaining
    (chosen.map positionWeight).sum = binaryValue layout.bits ↔ HasCarrySegment (layout.columns chosen) false false := by
  let layout := completedCycleLayout prefixWidth first remaining
  have admissible : BlockSelection layout.edges chosen := allowed
  have sem := layout.mem_solutions_iff
    (completedCycleLayout_fits prefixWidth first remaining forest) chosen false false
  simpa only [CarryLayout.solutions, List.mem_filter, mem_allBlockSelections, decide_eq_true_eq, admissible,
    true_and, Bool.toNat_false, Nat.add_zero, Nat.mul_zero, positionWeight_flatten] using sem

end OpenNotebook
