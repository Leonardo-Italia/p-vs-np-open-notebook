import OpenNotebook.ExactOneCycle

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

private theorem adjacentPairs_append_left {α : Type} (xs ys : List α) :
    (adjacentPairs xs).Sublist (adjacentPairs (xs ++ ys)) := by
  induction xs with
  | nil => exact List.nil_sublist _
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nil_sublist _
    | cons b tail => exact ih.cons_cons (a, b)

private theorem adjacentPairs_append_right {α : Type} (xs ys : List α) :
    (adjacentPairs ys).Sublist (adjacentPairs (xs ++ ys)) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons a rest ih =>
    cases eq : rest ++ ys with
    | nil => simpa only [eq, List.cons_append, adjacentPairs] using ih
    | cons b tail =>
      rw [eq] at ih
      simpa only [List.cons_append, eq, adjacentPairs] using ih.cons (a, b)

private theorem adjacentPairs_map {α β : Type} (f : α → β) (vertices : List α) :
    adjacentPairs (vertices.map f) = (adjacentPairs vertices).map (fun p => (f p.1, f p.2)) := by
  induction vertices with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      change (f a, f b) :: adjacentPairs ((b :: tail).map f) = _
      rw [ih]
      rfl

private theorem pathBlockEdges_eq_adjacentPairs (vertices : List Nat) :
    pathBlockEdges vertices = (adjacentPairs vertices).map (fun p => [p.1, p.2]) := by
  induction vertices with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      change [a, b] :: pathBlockEdges (b :: tail) = _
      rw [ih]
      rfl

private theorem zipWith_adjacent_close (vertices : List Nat) (first : Nat) :
    vertices.zipWith (fun a b => [a,b]) (vertices.drop 1 ++ [first]) =
      pathBlockEdges (vertices ++ [first]) := by
  induction vertices with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      change [a,b] :: ((b :: tail).zipWith (fun x y => [x,y]) (tail ++ [first])) =
        [a,b] :: pathBlockEdges ((b :: tail) ++ [first])
      rw [← ih]
      rfl

theorem pathBlockEdges_sublist_cycle {path order : List Nat} (inside : path <:+: order) :
    (pathBlockEdges path).Sublist (cyclicEdges order) := by
  obtain ⟨before, after, eq⟩ := inside
  have sub := (adjacentPairs_append_left path after).trans
    (adjacentPairs_append_right before (path ++ after))
  have within : (pathBlockEdges path).Sublist (pathBlockEdges order) := by
    rw [pathBlockEdges_eq_adjacentPairs, pathBlockEdges_eq_adjacentPairs, ← eq]
    simpa only [List.append_assoc] using sub.map (fun p => [p.1, p.2])
  apply within.trans
  cases order with
  | nil => exact List.Sublist.refl _
  | cons first rest =>
    change (pathBlockEdges (first :: rest)).Sublist
      ((first :: rest).zipWith (fun a b => [a, b]) ((first :: rest).drop 1 ++ [first]))
    rw [zipWith_adjacent_close, pathBlockEdges_eq_adjacentPairs, pathBlockEdges_eq_adjacentPairs]
    exact (adjacentPairs_append_left _ _).map _

private theorem interleaveBridges_contains (start : Nat) (paths : List (List Nat))
    (path : List Nat) (present : path ∈ paths) : path <:+: interleaveBridges start paths := by
  induction paths generalizing start with
  | nil => contradiction
  | cons first rest ih =>
    change path <:+: bridgePath.map (start + ·) ++ first ++ interleaveBridges (start + 6) rest
    rcases List.mem_cons.mp present with rfl | inTail
    · exact ⟨bridgePath.map (start + ·), interleaveBridges (start + 6) rest, rfl⟩
    · exact List.infix_append_of_infix_right (ih (start + 6) inTail)

theorem completedCycle_contains_path (width : Nat) (first path : List Nat) (remaining : List (List Nat))
    (present : path ∈ first :: remaining) :
    (pathBlockEdges path).Sublist (cyclicEdges (completedCycleOrder width first remaining)) := by
  apply pathBlockEdges_sublist_cycle
  rcases List.mem_cons.mp present with rfl | inTail
  · exact ⟨[], interleaveBridges width remaining ++ (closingPath.map (closingOffset width remaining + ·)),
       by simp [completedCycleOrder, List.append_assoc]⟩
  · apply List.infix_append_of_infix_left
    exact List.infix_append_of_infix_right (interleaveBridges_contains width remaining path inTail)

/-- Connector insertion keeps every existing internal path edge. -/
theorem exactOneCycle_contains_path {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (path : List Nat)
    (present : path ∈ (exactOnePlacement formula headPort).paths) :
    (pathBlockEdges path).Sublist (exactOneCycle formula headPort).edges := by
  let p := exactOnePlacement formula headPort
  apply completedCycle_contains_path
  change path ∈ p.paths.headD [] :: p.paths.tail
  change path ∈ p.paths at present
  cases h : p.paths with
  | nil => simp [h] at present
  | cons first rest => simpa only [h, List.headD_cons, List.tail_cons] using present

/-- An edge in an inserted identity path occurs with exactly its placed endpoints
in the output edge list. -/
theorem exactOneCycle_contains_identity_edge {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (path edge : List Nat)
    (pathMem : path ∈ (exactOnePlacement formula headPort).low.identities)
    (edgeMem : edge ∈ pathBlockEdges path) : edge ∈ (exactOneCycle formula headPort).edges := by
  have placed : path ∈ (exactOnePlacement formula headPort).paths := List.mem_append.mpr (Or.inr pathMem)
  exact (exactOneCycle_contains_path formula headPort path placed).subset edgeMem

/-- Every named source wire appears as a physical edge of the emitted cycle. -/
theorem exactOneCycle_contains_core_wire {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v)
    (wire : CoreWire n formula.length) :
    let edge := wire.endpoints headPort
    let pos := placedCorePosition formula headPort
    [pos edge.1, pos edge.2] ∈ (exactOneCycle formula headPort).edges ∨
      [pos edge.2, pos edge.1] ∈ (exactOneCycle formula headPort).edges := by
  intro edge pos
  obtain ⟨oriented, seen, same⟩ := List.mem_map.mp (corePathWires_covers formula headPort sound wire)
  rcases oriented with ⟨tag, direction⟩
  change tag = wire at same
  subst tag
  have adjacency : directedWire headPort (wire, direction) ∈ (corePaths formula headPort).flatMap adjacentPairs := by
    rw [corePathWires_adjacent]
    exact List.mem_map.mpr ⟨_, seen, rfl⟩
  obtain ⟨path, pathMem, neighbors⟩ := List.mem_flatMap.mp adjacency
  let mapped := path.map pos
  have mappedMem : mapped ∈ (exactOnePlacement formula headPort).paths :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨path, pathMem, rfl⟩))
  have physical : [pos (directedWire headPort (wire, direction)).1, pos (directedWire headPort (wire, direction)).2] ∈
      pathBlockEdges mapped := by
    rw [pathBlockEdges_eq_adjacentPairs, adjacentPairs_map]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, neighbors, rfl⟩, rfl⟩
  have inCycle := (exactOneCycle_contains_path formula headPort mapped mappedMem).subset physical
  cases direction with
  | false => exact Or.inr inCycle
  | true => exact Or.inl inCycle

end OpenNotebook
