import OpenNotebook.AlternatingTarget

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

private theorem bridgePath_perm : bridgePath.Perm (List.range 6) := by decide

private theorem closingPath_perm : closingPath.Perm (List.range 7) := by decide

/-- Every remaining path gets its own six-column bridge immediately before it
in the graph order. The high bit positions are allocated in the same order. -/
def interleaveBridges (offset : Nat) : List (List Nat) → List Nat
  | [] => []
  | path :: rest => (bridgePath.map (offset + ·)) ++ path ++ interleaveBridges (offset + 6) rest

def closingOffset (prefixWidth : Nat) (remaining : List (List Nat)) : Nat :=
  prefixWidth + 6 * remaining.length

/-- The first path is supplied separately. The closing connector goes last
in graph order, so its final vertex links back to the first path. -/
def completedCycleOrder (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat)) :
    List Nat :=
  first ++ interleaveBridges prefixWidth remaining ++
    (closingPath.map (closingOffset prefixWidth remaining + ·))

theorem interleaveBridges_perm (offset : Nat) (paths : List (List Nat)) :
    (interleaveBridges offset paths).Perm (paths.flatten ++ List.range' offset (6 * paths.length)) := by
  induction paths generalizing offset with
  | nil => rfl
  | cons path rest ih =>
    have bridgePerm : (bridgePath.map (offset + ·)).Perm (List.range' offset 6) := by
      rw [List.range'_eq_map_range]
      exact bridgePath_perm.map _
    have firstStep := bridgePerm.append
      ((ih (offset + 6)).append_left path)
    have reorder :
        (List.range' offset 6 ++ (path ++ (rest.flatten ++ List.range' (offset + 6) (6 * rest.length)))).Perm
          ((path ++ rest.flatten) ++ (List.range' offset 6 ++ List.range' (offset + 6) (6 * rest.length))) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := List.range' offset 6) (l₂ := path ++ rest.flatten)).append_right
          (List.range' (offset + 6) (6 * rest.length))
    have widthEq : 6 + 6 * rest.length = 6 * (path :: rest).length := by simp; omega
    simpa only [interleaveBridges, List.flatten_cons, List.append_assoc,
      List.range'_append_1, widthEq] using firstStep.trans reorder

private theorem range_append_fresh (start count : Nat) :
    List.range start ++ List.range' start count = List.range (start + count) := by
  simpa only [List.range_eq_range', Nat.zero_add] using
    (List.range'_append_1 (s := 0) (m := start) (n := count))

/-- The cyclic order uses the original vertices and each fresh connector
position exactly once. This represents one simple cycle when joined cyclically. -/
theorem completedCycleOrder_perm (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat))
    (forest : (first ++ remaining.flatten).Perm (List.range prefixWidth)) :
    (completedCycleOrder prefixWidth first remaining).Perm
      (List.range (closingOffset prefixWidth remaining + 7)) := by
  have withBridges :
      (first ++ interleaveBridges prefixWidth remaining).Perm
        (List.range (closingOffset prefixWidth remaining)) := by
    have orderPerm :
        (first ++ interleaveBridges prefixWidth remaining).Perm
          ((first ++ remaining.flatten) ++ List.range' prefixWidth (6 * remaining.length)) := by
      simpa only [List.append_assoc] using (interleaveBridges_perm prefixWidth remaining).append_left first
    simpa only [closingOffset, range_append_fresh] using
      orderPerm.trans (forest.append_right (List.range' prefixWidth (6 * remaining.length)))
  have closingPerm :
      (closingPath.map (closingOffset prefixWidth remaining + ·)).Perm
        (List.range' (closingOffset prefixWidth remaining) 7) := by
    rw [List.range'_eq_map_range]
    exact closingPath_perm.map _
  simpa only [completedCycleOrder, range_append_fresh] using withBridges.append closingPerm

def cyclicEdges : List Nat → List (List Nat)
  | [] => []
  | first :: rest => (first :: rest).zipWith (fun a b => [a, b]) (rest ++ [first])

private theorem pairedEndpoints_perm (left right : List Nat) (lengths : left.length = right.length) :
    ((left.zipWith (fun a b => [a, b]) right).flatten).Perm (left ++ right) := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons b tail => simp at lengths
  | cons a rest ih =>
    cases right with
    | nil => simp at lengths
    | cons b tail =>
      change (a :: b :: (rest.zipWith (fun v w => [v, w]) tail).flatten).Perm
        (a :: (rest ++ b :: tail))
      have tailPerm := ih tail (by simpa using lengths)
      exact ((tailPerm.cons b).cons a).trans (List.perm_middle.symm.cons a)

theorem cyclicEdges_positions_perm (order : List Nat) :
    (cyclicEdges order).flatten.Perm (order ++ order) := by
  cases order with
  | nil => rfl
  | cons first rest =>
    have positions := pairedEndpoints_perm (first :: rest) (rest ++ [first]) (by simp)
    have rotated : (rest ++ [first]).Perm (first :: rest) := by
      simpa only [List.append_nil] using
        (List.perm_middle (a := first) (l₁ := rest) (l₂ := []))
    exact positions.trans (rotated.append_left (first :: rest))

theorem completedCycle_degree_two (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat))
    (forest : (first ++ remaining.flatten).Perm (List.range prefixWidth))
    (v : Nat) (present : v < closingOffset prefixWidth remaining + 7) :
    (cyclicEdges (completedCycleOrder prefixWidth first remaining)).flatten.count v = 2 := by
  rw [(cyclicEdges_positions_perm _).count_eq, List.count_append,
    (completedCycleOrder_perm prefixWidth first remaining forest).count_eq, List.count_range]
  simp [present]

end OpenNotebook
