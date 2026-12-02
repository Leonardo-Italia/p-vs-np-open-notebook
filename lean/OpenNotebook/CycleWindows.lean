import OpenNotebook.CycleLayout

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

def rebasedEndpoint (offset width p : Nat) : Option Nat :=
  if offset ≤ p ∧ p < offset + width then some (p - offset) else none

def projectEdge (offset width : Nat) (edge : List Nat) : Option (List Nat) :=
  let kept := edge.filterMap (rebasedEndpoint offset width)
  if kept.isEmpty then none else some kept

/-- Edges fully outside the bit window disappear, and other edges are clipped
and rebased. In particular crossing edges contribute one endpoint here. -/
def projectEdges (offset width : Nat) (edges : List (List Nat)) : List (List Nat) :=
  edges.filterMap (projectEdge offset width)

theorem projectEdges_selection {edges chosen : List (List Nat)} (chosenWellFormed : BlockSelection edges chosen)
    (offset width : Nat) : BlockSelection (projectEdges offset width edges) (projectEdges offset width chosen) := by
  induction chosenWellFormed with
  | nil => exact .nil
  | skip edge h ih =>
    cases result : projectEdge offset width edge with
    | none => simpa [projectEdges, result] using ih
    | some localEdge => simpa [projectEdges, result] using BlockSelection.skip localEdge ih
  | take edge h ih =>
    cases result : projectEdge offset width edge with
    | none => simpa [projectEdges, result] using ih
    | some localEdge => simpa [projectEdges, result] using BlockSelection.take localEdge ih

private theorem projectEdges_flatten (offset width : Nat) (edges : List (List Nat)) :
    (projectEdges offset width edges).flatten = edges.flatten.filterMap (rebasedEndpoint offset width) := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    cases out : edge.filterMap (rebasedEndpoint offset width) <;>
      simp [projectEdges, projectEdge, out, show (rest.filterMap (projectEdge offset width)).flatten =
        rest.flatten.filterMap (rebasedEndpoint offset width) from ih]

private theorem projectEdges_count (offset width : Nat) (edges : List (List Nat)) (i : Nat) (bound : i < width) :
    (projectEdges offset width edges).flatten.count i = edges.flatten.count (offset + i) := by
  rw [projectEdges_flatten, List.count_filterMap, List.count_eq_countP]
  congr 1
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  by_cases inside : offset ≤ p ∧ p < offset + width
  · simp [rebasedEndpoint, inside]
    omega
  · have off : p ≠ offset + i := by omega
    simp [rebasedEndpoint, inside, off]

/-- Clipping selected edges to a bit window gives exactly the corresponding
slice of the full column list, including any crossing endpoints. -/
theorem projectEdges_columns (bits : List Bool) (chosen : List (List Nat)) (offset width : Nat)
    (windowFits : offset + width ≤ bits.length) :
    columnsOfPositions ((bits.drop offset).take width) (projectEdges offset width chosen).flatten =
      ((columnsOfPositions bits chosen.flatten).drop offset).take width := by
  have localLength : ((bits.drop offset).take width).length = width := by
    simp only [List.length_take, List.length_drop]
    omega
  apply List.ext_getElem
  · simp only [columnsOfPositions_length, localLength, List.length_take, List.length_drop]
    omega
  · intro i inLocal inFull
    have bound : i < width := by simpa only [columnsOfPositions_length, localLength] using inLocal
    rw [columnsOfPositions_getElem _ _ i (by rwa [localLength])]
    simp only [List.getElem_take, List.getElem_drop]
    rw [columnsOfPositions_getElem bits chosen.flatten (offset + i) (by omega), projectEdges_count _ _ _ _ bound]

/-- A feasible global subset satisfies each local projected carry equation. -/
theorem projectEdges_carry_window (layout : CarryLayout) (chosen : List (List Nat)) (offset width : Nat)
    (windowFits : offset + width ≤ layout.bits.length)
    (valid : HasCarrySegment (layout.columns chosen) false false) :
    ∃ incoming outgoing, HasCarrySegment
      (columnsOfPositions ((layout.bits.drop offset).take width) (projectEdges offset width chosen).flatten)
      incoming outgoing := by
  let cols := layout.columns chosen
  have decomposition : cols.take offset ++ (((cols.drop offset).take width) ++ ((cols.drop offset).drop width)) = cols := by
    rw [List.take_append_drop, List.take_append_drop]
  have expanded : HasCarrySegment
      (cols.take offset ++ (((cols.drop offset).take width) ++ ((cols.drop offset).drop width))) false false := by
    rw [decomposition]
    exact valid
  have split := (hasCarrySegment_append_iff (cols.take offset)
    (((cols.drop offset).take width) ++ ((cols.drop offset).drop width)) false false).mp expanded
  obtain ⟨incoming, _, suffix⟩ := split
  obtain ⟨outgoing, window, _⟩ := (hasCarrySegment_append_iff _ _ incoming false).mp suffix
  rw [projectEdges_columns _ _ _ _ windowFits]
  exact ⟨incoming, outgoing, window⟩

/-- For any connector window whose available edges match the connector table,
every global solution excludes its terminal edges and has zero boundary carries. -/
theorem projectEdges_forced_connector (layout : CarryLayout) (chosen : List (List Nat)) (offset : Nat)
    (closing : Bool) (widthFits : offset + (connectorLayout closing).bits.length ≤ layout.bits.length)
    (target : (layout.bits.drop offset).take (connectorLayout closing).bits.length = (connectorLayout closing).bits)
    (edges : projectEdges offset (connectorLayout closing).bits.length layout.edges = (connectorLayout closing).edges)
    (allowed : BlockSelection layout.edges chosen) (valid : HasCarrySegment (layout.columns chosen) false false) :
    let row := projectEdges offset (connectorLayout closing).bits.length chosen
    row = connectorSelection closing ∧
      HasCarrySegment ((connectorLayout closing).columns row) false false := by
  intro row
  have projected := projectEdges_selection allowed offset (connectorLayout closing).bits.length
  rw [edges] at projected
  obtain ⟨incoming, outgoing, projectedCarry⟩ :=
    projectEdges_carry_window layout chosen offset (connectorLayout closing).bits.length widthFits valid
  rw [target] at projectedCarry
  obtain ⟨first, final, forced⟩ := (connectorLayout_carry_iff closing incoming outgoing row).mp ⟨projected, projectedCarry⟩
  rw [first, final] at projectedCarry
  exact ⟨forced, projectedCarry⟩

end OpenNotebook
