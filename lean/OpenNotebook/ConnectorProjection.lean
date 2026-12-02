import OpenNotebook.CycleWindows

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

private def stepEndpoints (left right : Option Nat) : Option (List Nat) :=
  match left, right with
  | none, none => none
  | some a, none => some [a]
  | none, some b => some [b]
  | some a, some b => some [a, b]

private theorem projectEdge_pair (offset width a b : Nat) :
    projectEdge offset width [a, b] = stepEndpoints (rebasedEndpoint offset width a) (rebasedEndpoint offset width b) := by
  cases ha : rebasedEndpoint offset width a <;> cases hb : rebasedEndpoint offset width b <;>
    simp [projectEdge, ha, hb, stepEndpoints]

private theorem projectZip (offset width : Nat) (left right : List Nat) :
    projectEdges offset width (left.zipWith (fun a b => [a,b]) right) =
      ((left.map (rebasedEndpoint offset width)).zipWith stepEndpoints
        (right.map (rebasedEndpoint offset width))).filterMap id := by
  induction left generalizing right with
  | nil => rfl
  | cons a rest ih =>
    cases right with
    | nil => rfl
    | cons b tail =>
      simp only [projectEdges, List.zipWith_cons_cons, List.map_cons, List.filterMap_cons, projectEdge_pair, id_eq]
      rw [← ih tail]
      rfl

private def projectedSteps : List (Option Nat) → List (List Nat)
  | a :: b :: rest => (stepEndpoints a b).toList ++ projectedSteps (b :: rest)
  | _ => []

private theorem projectedSteps_zip (order : List (Option Nat)) (first : Option Nat) :
    (order.zipWith stepEndpoints (order.drop 1 ++ [first])).filterMap id = projectedSteps (order ++ [first]) := by
  induction order with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      change (stepEndpoints a first).toList = (stepEndpoints a first).toList ++ []
      rw [List.append_nil]
    | cons b tail =>
      have pulled : ∀ (step : Option (List Nat)) (rest : List (Option (List Nat))),
          List.filterMap id (step :: rest) = step.toList ++ rest.filterMap id := by
        intro step rest
        cases step <;> rfl
      change ((stepEndpoints a b) :: ((b :: tail).zipWith stepEndpoints (tail ++ [first]))).filterMap id =
        (stepEndpoints a b).toList ++ projectedSteps ((b :: tail) ++ [first])
      rw [pulled]
      exact congrArg ((stepEndpoints a b).toList ++ ·) ih

private theorem projectedCyclic (offset width : Nat) (order : List Nat) :
    let positions := order.map (rebasedEndpoint offset width)
    projectEdges offset width (cyclicEdges order) = projectedSteps (positions ++ [positions.headD none]) := by
  cases order with
  | nil => rfl
  | cons a rest =>
    change projectEdges offset width ((a :: rest).zipWith (fun a b => [a,b]) (rest ++ [a])) = _
    rw [projectZip]
    simpa using
      projectedSteps_zip ((a :: rest).map (rebasedEndpoint offset width)) (rebasedEndpoint offset width a)

private theorem projectedSteps_nones (count : Nat) : (projectedSteps (List.replicate count none)) = [] := by
  induction count with
  | zero => rfl
  | succ count ih =>
    cases count with
    | zero => rfl
    | succ k => exact ih

private theorem projectedSteps_inside (a : Nat) (rest : List Nat) (tail : Nat) :
    projectedSteps (some a :: rest.map some ++ List.replicate (tail + 1) none) =
      pathBlockEdges (a :: rest) ++ [[(a :: rest).reverse.headD 0]] := by
  induction rest generalizing a with
  | nil =>
    change [ [a] ] ++ projectedSteps (List.replicate (tail + 1) none) = [[a]]
    rw [projectedSteps_nones, List.append_nil]
  | cons b rest ih =>
    change [a,b] :: projectedSteps (some b :: rest.map some ++ List.replicate (tail + 1) none) =
      [a,b] :: (pathBlockEdges (b :: rest) ++ [[(a :: b :: rest).reverse.headD 0]])
    rw [ih, List.reverse_cons, ← List.reverse_cons]
    have nonempty : (b :: rest).reverse ≠ [] := by simp
    cases eq : (b :: rest).reverse with
    | nil => exact False.elim (nonempty eq)
    | cons last others => simp [eq]

private theorem projectedSteps_connector (a : Nat) (rest : List Nat) (before after : Nat) :
    projectedSteps (List.replicate (before + 1) none ++ (a :: rest).map some ++ List.replicate (after + 1) none) =
      connectorBlockEdges (a :: rest) := by
  induction before with
  | zero =>
    change [a] :: projectedSteps (some a :: rest.map some ++ List.replicate (after + 1) none) = _
    rw [projectedSteps_inside]
    rfl
  | succ before ih => exact ih

private theorem map_rebased_none (offset width : Nat) (vertices : List Nat)
    (outside : ∀ p ∈ vertices, p < offset ∨ offset + width ≤ p) :
    vertices.map (rebasedEndpoint offset width) = List.replicate vertices.length none := by
  induction vertices with
  | nil => rfl
  | cons p tail ih =>
    have pOutside := outside p List.mem_cons_self
    have no : ¬ (offset ≤ p ∧ p < offset + width) := by omega
    simp only [List.map_cons, rebasedEndpoint, no, ite_false, List.length_cons, List.replicate_succ]
    change none :: tail.map (rebasedEndpoint offset width) = _
    rw [ih (fun x mem => outside x (List.mem_cons_of_mem _ mem))]

private theorem map_rebased_some (offset width : Nat) (path : List Nat) (bounds : ∀ p ∈ path, p < width) :
    (path.map (offset + ·)).map (rebasedEndpoint offset width) = path.map some := by
  rw [List.map_map]
  apply List.map_congr_left
  intro p mem
  have pBound := bounds p mem
  have contains : offset ≤ offset + p ∧ offset + p < offset + width := by omega
  simp [rebasedEndpoint, contains]

/-- A connector that appears consecutively in graph order, with all other
positions outside its bit window, projects to its exact local edge table.
The preceding context is nonempty, and the following context may be empty
for the last connector, whose final edge wraps back to the cycle start. -/
theorem projectEdges_cyclic_connector (offset width a : Nat) (path before after : List Nat)
    (nonempty : before ≠ []) (inside : ∀ p ∈ a :: path, p < width)
    (left : ∀ p ∈ before, p < offset ∨ offset + width ≤ p)
    (right : ∀ p ∈ after, p < offset ∨ offset + width ≤ p) :
    projectEdges offset width (cyclicEdges (before ++ (a :: path).map (offset + ·) ++ after)) =
      connectorBlockEdges (a :: path) := by
  rw [projectedCyclic]
  simp only [List.map_append, map_rebased_none offset width before left, map_rebased_none offset width after right,
    map_rebased_some offset width (a :: path) inside]
  cases eq : before.length with
  | zero => exact False.elim (nonempty (List.length_eq_zero_iff.mp eq))
  | succ old =>
    have extra : List.replicate after.length (none : Option Nat) ++ [none] = List.replicate (after.length + 1) none := by
      have singleton : [none] = List.replicate 1 (none : Option Nat) := rfl
      rw [singleton, List.replicate_append_replicate]
    have head : (List.replicate (old + 1) (none : Option Nat) ++
        (a :: path).map some ++ List.replicate after.length none).headD none = none := rfl
    rw [head]
    simpa only [List.append_assoc, extra] using projectedSteps_connector a path old after.length

private theorem connectorContext_outside (offset width : Nat) (path before after : List Nat)
    (positions : path.Perm (List.range width))
    (distinct : (before ++ path.map (offset + ·) ++ after).Nodup) :
    (∀ p ∈ before, p < offset ∨ offset + width ≤ p) ∧
      (∀ p ∈ after, p < offset ∨ offset + width ≤ p) := by
  have covered (p : Nat) (notOutside : ¬ (p < offset ∨ offset + width ≤ p)) :
      p ∈ path.map (offset + ·) := by
    apply List.mem_map.mpr
    exact ⟨p - offset, positions.mem_iff.mpr (List.mem_range.mpr (by omega)), by omega⟩
  have disjointAfter := (List.nodup_append.mp distinct).2.2
  have disjointBefore := (List.nodup_append.mp (List.nodup_append.mp distinct).1).2.2
  refine ⟨?_, ?_⟩
  · intro p present
    apply Classical.byContradiction
    intro outside
    exact disjointBefore p present p (covered p outside) rfl
  · intro p present
    apply Classical.byContradiction
    intro outside
    exact disjointAfter p (List.mem_append.mpr (Or.inr (covered p outside))) p present rfl

private theorem interleaveBridges_split (offset : Nat) (paths : List (List Nat)) (j : Nat)
    (bound : j < paths.length) :
    ∃ before after,
      interleaveBridges offset paths = before ++ bridgePath.map ((offset + 6 * j) + ·) ++ after := by
  induction paths generalizing offset j with
  | nil => simp at bound
  | cons p rest ih =>
    cases j with
    | zero =>
      exact ⟨[], p ++ interleaveBridges (offset + 6) rest, by simp only [interleaveBridges, Nat.mul_zero,
        Nat.add_zero, List.nil_append, List.append_assoc]⟩
    | succ j =>
      have nextBound : j < rest.length := by simpa using bound
      obtain ⟨before, after, split⟩ := ih (offset + 6) j nextBound
      have index : offset + 6 * (j + 1) = offset + 6 + 6 * j := by omega
      exact ⟨(bridgePath.map (offset + ·)) ++ p ++ before, after, by
        simp only [interleaveBridges, split, index, List.append_assoc]⟩

theorem completedCycle_project_bridge (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat))
    (nonempty : first ≠ []) (forest : (first ++ remaining.flatten).Perm (List.range prefixWidth))
    (j : Nat) (bound : j < remaining.length) :
    projectEdges (prefixWidth + 6 * j) 6 (cyclicEdges (completedCycleOrder prefixWidth first remaining)) =
      connectorBlockEdges bridgePath := by
  obtain ⟨before, after, split⟩ := interleaveBridges_split prefixWidth remaining j bound
  let rest := after ++ closingPath.map (closingOffset prefixWidth remaining + ·)
  let offset := prefixWidth + 6 * j
  have concrete : completedCycleOrder prefixWidth first remaining =
      (first ++ before) ++ bridgePath.map (offset + ·) ++ rest := by
    simp only [completedCycleOrder, split, offset, rest, List.append_assoc]
  have noRepeats := (completedCycleOrder_perm prefixWidth first remaining forest).symm.nodup List.nodup_range
  rw [concrete] at noRepeats ⊢
  have matchPositions : bridgePath.Perm (List.range 6) := by decide
  have outside := connectorContext_outside offset 6 bridgePath (first ++ before) rest matchPositions noRepeats
  exact projectEdges_cyclic_connector offset 6 0 [3, 2, 5, 1, 4] (first ++ before) rest
    (fun h => nonempty (List.append_eq_nil_iff.mp h).1)
    (fun p h => List.mem_range.mp (matchPositions.mem_iff.mp h)) outside.1 outside.2

theorem completedCycle_project_closing (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat))
    (nonempty : first ≠ []) (forest : (first ++ remaining.flatten).Perm (List.range prefixWidth)) :
    projectEdges (closingOffset prefixWidth remaining) 7 (cyclicEdges (completedCycleOrder prefixWidth first remaining)) =
      connectorBlockEdges closingPath := by
  let before := first ++ interleaveBridges prefixWidth remaining
  let offset := closingOffset prefixWidth remaining
  have noRepeats : (before ++ closingPath.map (offset + ·) ++ []).Nodup := by
    simpa only [List.append_nil, before, offset, completedCycleOrder, closingPath] using
      (completedCycleOrder_perm prefixWidth first remaining forest).symm.nodup List.nodup_range
  have matchPositions : closingPath.Perm (List.range 7) := by decide
  have outside := connectorContext_outside offset 7 closingPath before [] matchPositions noRepeats
  have projected := projectEdges_cyclic_connector offset 7 0 [2, 3, 1, 5, 4, 6] before []
    (fun h => nonempty (List.append_eq_nil_iff.mp h).1)
    (fun p h => List.mem_range.mp (matchPositions.mem_iff.mp h)) outside.1 outside.2
  simpa only [List.append_nil, before, offset, completedCycleOrder, closingPath] using projected

private theorem alternatingBits_split (low high : Nat) (bit : Bool) :
    alternatingBits (low + high) bit = alternatingBits low bit ++
      alternatingBits high (if low % 2 = 0 then bit else !bit) := by
  induction low generalizing bit with
  | zero => simp [alternatingBits]
  | succ low ih =>
    rw [show low + 1 + high = (low + high) + 1 by omega]
    simp only [alternatingBits, List.cons_append, List.cons.injEq, true_and, ih (!bit)]
    by_cases parity : low % 2 = 0
    · have flipped : ¬ (low + 1) % 2 = 0 := by omega
      simp [parity, flipped]
    · have flipped : (low + 1) % 2 = 0 := by omega
      simp [parity, flipped]

private theorem alternatingBits_odd_window (total offset width : Nat) (fits : offset + width ≤ total)
    (odd : offset % 2 = 1) :
    ((alternatingBits total false).drop offset).take width = alternatingBits width true := by
  have split : total = offset + (width + (total - (offset + width))) := by omega
  conv => lhs; rw [split, alternatingBits_split offset]
  have neq : ¬ offset % 2 = 0 := by omega
  simp only [neq, ite_false, Bool.not_false]
  rw [List.drop_left' (alternatingBits_length offset false), alternatingBits_split width]
  exact List.take_left' (alternatingBits_length width true)

/-- Every solution of a completed cycle projects to the unique canonical
row of each six-column bridge. Its two terminal choices are excluded. -/
theorem completedCycle_forces_bridge (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat))
    (nonempty : first ≠ []) (forest : (first ++ remaining.flatten).Perm (List.range prefixWidth))
    (odd : prefixWidth % 2 = 1) (j : Nat) (bound : j < remaining.length)
    (chosen : List (List Nat)) (allowed : BlockSelection (completedCycleLayout prefixWidth first remaining).edges chosen)
    (solution : (chosen.map positionWeight).sum = binaryValue (completedCycleLayout prefixWidth first remaining).bits) :
    projectEdges (prefixWidth + 6 * j) 6 chosen = connectorSelection false := by
  let layout := completedCycleLayout prefixWidth first remaining
  let offset := prefixWidth + 6 * j
  have fits : offset + 6 ≤ closingOffset prefixWidth remaining + 7 := by
    simp only [closingOffset, offset]
    omega
  have phase : offset % 2 = 1 := by dsimp [offset]; omega
  have carry := (completedCycleLayout_weighted_iff prefixWidth first remaining forest chosen allowed).mp solution
  exact (projectEdges_forced_connector layout chosen offset false
    (by simpa [layout, completedCycleLayout, connectorLayout, alternatingBits_length] using fits)
    (alternatingBits_odd_window _ offset 6 fits phase)
    (completedCycle_project_bridge prefixWidth first remaining nonempty forest j bound) allowed carry).1

/-- The wrapped closing connector is forced by the numerical equation in
exactly the same way as the six-column bridges. -/
theorem completedCycle_forces_closing (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat))
    (nonempty : first ≠ []) (forest : (first ++ remaining.flatten).Perm (List.range prefixWidth))
    (odd : prefixWidth % 2 = 1)
    (chosen : List (List Nat)) (allowed : BlockSelection (completedCycleLayout prefixWidth first remaining).edges chosen)
    (solution : (chosen.map positionWeight).sum = binaryValue (completedCycleLayout prefixWidth first remaining).bits) :
    projectEdges (closingOffset prefixWidth remaining) 7 chosen = connectorSelection true := by
  let layout := completedCycleLayout prefixWidth first remaining
  let offset := closingOffset prefixWidth remaining
  have phase : offset % 2 = 1 := by dsimp [offset, closingOffset]; omega
  have carry := (completedCycleLayout_weighted_iff prefixWidth first remaining forest chosen allowed).mp solution
  exact (projectEdges_forced_connector layout chosen offset true (by simp [layout, completedCycleLayout, connectorLayout,
    alternatingBits_length, offset])
    (alternatingBits_odd_window _ offset 7 (Nat.le_refl _) phase)
    (completedCycle_project_closing prefixWidth first remaining nonempty forest) allowed carry).1

end OpenNotebook
