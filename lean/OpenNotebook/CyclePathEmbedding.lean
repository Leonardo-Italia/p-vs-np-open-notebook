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


/-- Physical orientation in the low forest, before connector insertion. -/
def placedWireEdge {n : Nat} (formula : ExactOneFormula n)
    (port : Fin n → Occurrence formula.length) (w : CoreWire n formula.length × Bool) : List Nat :=
  let e := directedWire port w
  [placedCorePosition formula port e.1, placedCorePosition formula port e.2]

theorem placed_internal_edges {n : Nat} (formula : ExactOneFormula n)
    (port : Fin n → Occurrence formula.length) :
    (exactOnePlacement formula port).paths.flatMap pathBlockEdges =
      (corePathWires formula port).map (placedWireEdge formula port) ++
      (exactOnePlacement formula port).low.identities.flatMap pathBlockEdges := by
  let pos := placedCorePosition formula port
  let pack := fun (p : CoreVertex n formula.length × CoreVertex n formula.length) => [pos p.1, pos p.2]
  have step (vs : List (CoreVertex n formula.length)) :
      pathBlockEdges (vs.map pos) = (adjacentPairs vs).map pack := by
    rw [pathBlockEdges_eq_adjacentPairs, adjacentPairs_map, List.map_map]
    rfl
  change (((corePaths formula port).map (List.map pos)) ++ _).flatMap _ = _
  rw [List.flatMap_append, List.flatMap_map]
  congr 1
  change (corePaths formula port).flatMap (fun vs => pathBlockEdges (vs.map pos)) = _
  simp only [step, ← List.map_flatMap, corePathWires_adjacent, List.map_map]
  rfl

theorem selection_sublist {α : Type} {xs ys : List α} :
    BlockSelection xs ys ↔ ys.Sublist xs := by
  constructor
  · intro h
    induction h with
    | nil => exact .slnil
    | skip a _ ih => exact ih.cons a
    | take a _ ih => exact ih.cons_cons a
  · intro h
    induction h with
    | slnil => exact .nil
    | cons a _ ih => exact .skip a ih
    | cons_cons a _ ih => exact .take a ih

inductive SelectedRows {α : Type} : List (List α) → List (List α) → Prop
  | nil : SelectedRows [] []
  | cons {r b : List α} {rs bs : List (List α)} : r.Sublist b → SelectedRows rs bs → SelectedRows (r :: rs) (b :: bs)

theorem select_rows {α : Type} (blocks : List (List α)) (ys : List α) :
    ys.Sublist blocks.flatten ↔ ∃ rows, SelectedRows
      rows blocks ∧ rows.flatten = ys := by
  induction blocks generalizing ys with
  | nil =>
    constructor
    · intro h
      have e : ys = [] := by simpa using h
      exact ⟨[], .nil, e.symm⟩
    · rintro ⟨rs, h, rfl⟩
      cases h
      exact .slnil
  | cons b bs ih =>
    constructor
    · intro h
      obtain ⟨l, r, eq, hl, hr⟩ := List.sublist_append_iff.mp h
      obtain ⟨rs, hrs, rfl⟩ := (ih r).mp hr
      exact ⟨l :: rs, .cons hl hrs, by simpa using eq.symm⟩
    · rintro ⟨rows, rel, rfl⟩
      cases rel with
      | cons hl hr => exact hl.append ((ih _).mpr ⟨_, hr, rfl⟩)

/-- Read back or assemble an arbitrary selection of the placed internal edges.
The rows follow identity-path order, including empty selected rows. -/
theorem placed_selection_iff {n : Nat} (formula : ExactOneFormula n)
    (port : Fin n → Occurrence formula.length) (chosen : List (List Nat)) :
    BlockSelection ((exactOnePlacement formula port).paths.flatMap pathBlockEdges) chosen ↔
      ∃ wires rows, BlockSelection (corePathWires formula port) wires ∧
        SelectedRows rows
          ((exactOnePlacement formula port).low.identities.map pathBlockEdges) ∧
        chosen = wires.map (placedWireEdge formula port) ++ rows.flatten := by
  rw [selection_sublist, placed_internal_edges]
  constructor
  · intro h
    obtain ⟨l, r, eq, hl, hr⟩ := List.sublist_append_iff.mp h
    obtain ⟨ws, hw, he⟩ := List.sublist_map_iff.mp hl
    obtain ⟨rows, hrows, rfl⟩ := (select_rows _ r).mp (by simpa [List.flatMap_def] using hr)
    exact ⟨ws, rows, selection_sublist.mpr hw, hrows, by simpa [he] using eq⟩
  · rintro ⟨ws, rows, hw, hr, rfl⟩
    exact ((selection_sublist.mp hw).map _).append (by simpa [List.flatMap_def] using (select_rows _ _).mpr ⟨rows, hr, rfl⟩)

/-- Delete every edge with at least one endpoint outside the low part. -/
def lowEdges (width : Nat) (edges : List (List Nat)) :=
  edges.filter (fun e => e.all (fun x => decide (x < width)))

private theorem low_path_join (w : Nat) (xs : List Nat) (b : Nat) (ys : List Nat)
    (boundary : ∀ a, xs.getLast? = some a → w ≤ a ∨ w ≤ b) :
    lowEdges w (pathBlockEdges (xs ++ b :: ys)) =
      lowEdges w (pathBlockEdges xs) ++ lowEdges w (pathBlockEdges (b :: ys)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      rcases boundary a rfl with h | h <;> simp [lowEdges, pathBlockEdges, Nat.not_lt.mpr h]
    | cons c tail =>
      have h := ih (by simpa using boundary)
      change lowEdges w ([a,c] :: pathBlockEdges ((c :: tail) ++ b :: ys)) =
        lowEdges w ([a,c] :: pathBlockEdges (c :: tail)) ++ _
      simp only [lowEdges, List.filter_cons] at h ⊢
      split <;> simp only [List.cons_append, List.cons.injEq, true_and] <;> exact h

private theorem low_path_all (w : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < w) :
    lowEdges w (pathBlockEdges xs) = pathBlockEdges xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have t := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      change lowEdges w ([a,b] :: _) = [a,b] :: _
      simpa [pathBlockEdges, lowEdges, h a (by simp), h b (by simp)] using congrArg (List.cons [a,b]) t

private theorem low_bridge_suffix (w off : Nat) (paths : List (List Nat)) (z : Nat) (suffix : List Nat)
    (high : w ≤ off) (hz : w ≤ z) (lows : ∀ p ∈ paths, ∀ x ∈ p, x < w) :
    lowEdges w (pathBlockEdges (interleaveBridges off paths ++ z :: suffix)) =
      paths.flatMap pathBlockEdges ++ lowEdges w (pathBlockEdges (z :: suffix)) := by
  induction paths generalizing off with
  | nil => rfl
  | cons p ps ih =>
    let rest := interleaveBridges (off+6) ps ++ z :: suffix
    obtain ⟨b, bs, hb, he⟩ : ∃ b bs, w ≤ b ∧ rest = b :: bs := by
      cases ps with
      | nil => exact ⟨z, suffix, hz, rfl⟩
      | cons q qs => exact ⟨_, _, by dsimp; omega, rfl⟩
    have splitP := low_path_join w p b bs (fun _ _ => Or.inr hb)
    rw [← he, low_path_all w p (lows p (by simp))] at splitP
    have after := ih (off+6) (by omega) (fun q h => lows q (by simp [h]))
    change lowEdges w (pathBlockEdges (((bridgePath.map (off + ·) ++ p) ++ _) ++ _)) = _
    simp only [List.append_assoc]
    change lowEdges w (pathBlockEdges (bridgePath.map (off + ·) ++ (p ++ rest))) = _
    obtain ⟨c, cs, hc⟩ : ∃ c cs, p ++ rest = c :: cs := by
      cases p with
      | nil => exact ⟨b,bs,he⟩
      | cons c cs => exact ⟨_,_,rfl⟩
    rw [hc, low_path_join w _ c cs (by intro a ha; simp [bridgePath] at ha; omega), ← hc, splitP]
    have empty : lowEdges w (pathBlockEdges (bridgePath.map (off + ·))) = [] := by
      simp [bridgePath, lowEdges, pathBlockEdges, List.zipWith, show ¬ off < w by omega,
        show ¬ off + 3 < w by omega, show ¬ off + 2 < w by omega, show ¬ off + 5 < w by omega,
        show ¬ off + 1 < w by omega]
    rw [empty, List.nil_append]
    simpa [rest, List.append_assoc] using congrArg (List.append (pathBlockEdges p)) after

theorem completedCycle_low_edges (w a : Nat) (as_ : List Nat) (ps : List (List Nat))
    (firstLow : ∀ x ∈ a :: as_, x < w) (restLow : ∀ p ∈ ps, ∀ x ∈ p, x < w) :
    lowEdges w (cyclicEdges (completedCycleOrder w (a :: as_) ps)) =
      pathBlockEdges (a :: as_) ++ ps.flatMap pathBlockEdges := by
  let k := closingOffset w ps
  have hk : w ≤ k := by simp [k, closingOffset]
  let suffix := [k+2,k+3,k+1,k+5,k+4,k+6,a]
  let tail := interleaveBridges w ps ++ k :: suffix
  have closed : cyclicEdges (completedCycleOrder w (a :: as_) ps) =
      pathBlockEdges ((a :: as_) ++ tail) := by
    unfold completedCycleOrder
    change (a :: _).zipWith (fun x y => [x,y]) ((a :: _).drop 1 ++ [a]) = _
    rw [zipWith_adjacent_close]
    simp [tail, suffix, closingPath, List.append_assoc, k]
  obtain ⟨b, bs, hb, eq⟩ : ∃ b bs, w ≤ b ∧ tail = b :: bs := by
    cases ps with
    | nil => exact ⟨_,_,hk,rfl⟩
    | cons p ps => exact ⟨_,_,by dsimp; omega,rfl⟩
  rw [closed, eq, low_path_join w _ b bs (fun _ _ => Or.inr hb), ← eq, low_path_all _ _ firstLow]
  unfold tail
  rw [low_bridge_suffix w w ps k suffix (Nat.le_refl _) hk restLow]
  have empty : lowEdges w (pathBlockEdges (k :: suffix)) = [] := by
    simp [lowEdges, suffix, pathBlockEdges, List.zipWith, show ¬ k < w by omega,
      show ¬ k+2 < w by omega, show ¬ k+3 < w by omega, show ¬ k+1 < w by omega,
      show ¬ k+5 < w by omega, show ¬ k+4 < w by omega, show ¬ k+6 < w by omega]
  rw [empty, List.append_nil]

theorem exactOneCycle_low_edges {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v) :
    let p := exactOnePlacement f port
    lowEdges p.low.width (exactOneCycle f port).edges = p.paths.flatMap pathBlockEdges := by
  intro p
  have ne := exactOnePlacement_first_nonempty f hne port
  change p.paths.headD [] ≠ [] at ne
  have lows (q : List Nat) (hq : q ∈ p.paths) (x : Nat) (hx : x ∈ q) : x < p.low.width :=
    List.mem_range.mp ((exactOnePlacement_partition f port sound).mem_iff.mp
      (List.mem_flatten.mpr ⟨_,hq,hx⟩))
  change lowEdges _ (cyclicEdges (completedCycleOrder _ (p.paths.headD []) p.paths.tail)) = _
  cases h : p.paths with
  | nil => simp [h] at ne
  | cons path ps =>
    cases path with
    | nil => simp [h] at ne
    | cons a rest =>
      exact completedCycle_low_edges _ a rest ps (lows _ (by simp [h]))
        (fun q hq => lows q (by simp [h,hq]))

private theorem no_connector_singleton (edges : List (List Nat)) (off len : Nat) (closing : Bool)
    (forced : projectEdges off len edges = connectorSelection closing) (edge : List Nat)
    (he : edge ∈ edges) (a : Nat) : projectEdge off len edge ≠ some [a] := by
  intro eq
  have bad : [a] ∈ projectEdges off len edges := List.mem_filterMap.mpr ⟨edge, he, eq⟩
  rw [forced] at bad
  cases closing <;> simp [connectorSelection] at bad

/-- A selected pair has both endpoints on the same side of the low/high boundary. -/
theorem exactOneCycle_pair_side {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (chosen : List (List Nat)) (allowed : BlockSelection (exactOneCycle f port).edges chosen)
    (solution : (chosen.map positionWeight).sum = binaryValue (exactOneCycle f port).bits)
    (a b : Nat) (hab : [a,b] ∈ chosen) :
    let w := (exactOnePlacement f port).low.width
    a < w ↔ b < w := by
  let p := exactOnePlacement f port
  let w := p.low.width
  let m := p.paths.tail.length
  change a < w ↔ b < w
  have forced := exactOneCycle_connectors_forced f hne port sound chosen allowed solution
  have bounds (x : Nat) (hx : x ∈ [a,b]) : x < w + 6*m + 7 := by
    have inCycle := (selection_sublist.mp allowed).subset hab
    have h := (exactOneCycle_fits f port sound).inBounds x (List.mem_flatten.mpr ⟨_,inCycle,hx⟩)
    simpa only [exactOneCycle, completedCycleLayout, alternatingBits_length, closingOffset] using h
  have window (x : Nat) (hx : x ∈ [a,b]) (high : w ≤ x) :
      ∃ off len, w ≤ off ∧ off ≤ x ∧ x < off + len ∧
        ∀ i, projectEdge off len [a,b] ≠ some [i] := by
    by_cases h : x < w + 6*m
    · let j := (x-w)/6
      have hj : j < m := by dsimp [j]; omega
      exact ⟨w+6*j,6,by omega,by dsimp [j]; omega,by dsimp [j]; omega,
        no_connector_singleton chosen _ _ false (forced.1 j hj) _ hab⟩
    · exact ⟨w+6*m,7,by omega,by omega,bounds x hx,
        no_connector_singleton chosen _ _ true forced.2 _ hab⟩
  constructor
  · intro ha
    apply Nat.lt_of_not_ge
    intro hb
    obtain ⟨off,len,ho,hb₁,hb₂,bad⟩ := window b (by simp) hb
    exact bad (b-off) (by simp [projectEdge, rebasedEndpoint, show ¬ off ≤ a by omega, hb₁,hb₂])
  · intro hb
    apply Nat.lt_of_not_ge
    intro ha
    obtain ⟨off,len,ho,ha₁,ha₂,bad⟩ := window a (by simp) ha
    exact bad (a-off) (by simp [projectEdge, rebasedEndpoint, show ¬ off ≤ b by omega, ha₁,ha₂])

theorem cycle_edge_pair (order : List Nat) (e : List Nat) (he : e ∈ cyclicEdges order) :
    ∃ a b, e = [a,b] := by
  cases order with
  | nil => contradiction
  | cons a rest =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [cyclicEdges, List.getElem_zipWith]
    exact ⟨_,_,rfl⟩

theorem low_count_of_pair_side (w i : Nat) (hi : i < w) (edges : List (List Nat))
    (pairs : ∀ e ∈ edges, ∃ a b, e = [a,b] ∧ (a < w ↔ b < w)) :
    edges.flatten.count i = (lowEdges w edges).flatten.count i := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b,rfl,side⟩ := pairs e (by simp)
    have tail := ih (fun x hx => pairs x (by simp [hx]))
    by_cases ha : a < w
    · have hb := side.mp ha
      simpa [lowEdges, ha,hb,List.count_cons] using congrArg (fun n => [a,b].count i + n) tail
    · have hb : ¬ b < w := fun h => ha (side.mpr h)
      have ai : a ≠ i := by omega
      have bi : b ≠ i := by omega
      simpa [lowEdges, ha, List.count_cons_of_ne ai, List.count_cons_of_ne bi] using tail

/-- Read a numerical solution in forest order and compute all its low
multiplicities from the recovered wires and the per-identity rows. -/
theorem exactOneCycle_read_low {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (chosen : List (List Nat)) (allowed : BlockSelection (exactOneCycle f port).edges chosen)
    (solution : (chosen.map positionWeight).sum = binaryValue (exactOneCycle f port).bits) :
    let p := exactOnePlacement f port
    ∃ wires rows, BlockSelection (corePathWires f port) wires ∧
      SelectedRows rows (p.low.identities.map pathBlockEdges) ∧
      lowEdges p.low.width chosen = wires.map (placedWireEdge f port) ++ rows.flatten ∧
      ∀ i < p.low.width, chosen.flatten.count i =
        (wires.map (placedWireEdge f port)).flatten.count i + rows.flatten.flatten.count i := by
  intro p
  have sub := (selection_sublist.mp allowed).filter (fun e => e.all (fun x => decide (x < p.low.width)))
  change (lowEdges p.low.width chosen).Sublist (lowEdges p.low.width (exactOneCycle f port).edges) at sub
  rw [exactOneCycle_low_edges f hne port sound] at sub
  obtain ⟨ws,rows,hw,hr,eq⟩ := (placed_selection_iff f port _).mp (selection_sublist.mpr sub)
  refine ⟨ws,rows,hw,hr,eq,?_⟩
  intro i hi
  rw [low_count_of_pair_side p.low.width i hi chosen, eq, List.flatten_append, List.count_append]
  intro e he
  obtain ⟨a,b,rfl⟩ := cycle_edge_pair _ e ((selection_sublist.mp allowed).subset he)
  exact ⟨a,b,rfl,exactOneCycle_pair_side f hne port sound chosen allowed solution a b he⟩

/-- Assemble the chosen internal edges as a physical sublist of the emitted cycle. -/
theorem exactOneCycle_write_low {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (wires : List (CoreWire n f.length × Bool)) (rows : List (List (List Nat)))
    (hw : BlockSelection (corePathWires f port) wires)
    (hr : SelectedRows rows ((exactOnePlacement f port).low.identities.map pathBlockEdges)) :
    BlockSelection (exactOneCycle f port).edges (wires.map (placedWireEdge f port) ++ rows.flatten) := by
  have sel := (placed_selection_iff f port _).mpr ⟨wires,rows,hw,hr,rfl⟩
  have sub := selection_sublist.mp sel
  rw [← exactOneCycle_low_edges f hne port sound] at sub
  exact selection_sublist.mpr (sub.trans List.filter_sublist)

def CoreWire.chosen {n m : Nat} (s : CoreSelection n m) : CoreWire n m → Bool
  | .occurrence t => s.occurrence t
  | .internal v => s.internal v
  | .closing v => s.closing v
  | .auxiliary c => s.auxiliary c
  | .capFive c => s.capFive c
  | .capSix c => s.capSix c

theorem recover_filter {α : Type} (key : α → Nat) {xs ys : List α}
    (h : BlockSelection xs ys) (distinct : (xs.map key).Nodup) :
    xs.filter (fun x => (ys.map key).contains (key x)) = ys := by
  induction h with
  | nil => rfl
  | skip a h ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
    have no : key a ∉ _ := fun ha => absent (((selection_sublist.mp h).map key).subset ha)
    rw [List.filter_cons_of_neg (by simpa only [List.contains_iff_mem] using no)]
    exact ih tail
  | take a h ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
    simp only [List.map_cons, List.filter_cons, List.contains_cons, BEq.rfl, Bool.true_or, ite_true,
      List.cons.injEq, true_and]
    apply Eq.trans _ (ih tail)
    apply List.filter_congr
    intro x hx
    have ne : key a ≠ key x := fun eq => absent (eq ▸ List.mem_map.mpr ⟨x,hx,rfl⟩)
    rw [show (key x == key a) = false from beq_eq_false_iff_ne.mpr ne.symm]
    rfl

theorem placedWireKeys_nodup {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v) :
    ((corePathWires f port).map (fun t => positionWeight (placedWireEdge f port (t.1,true)))).Nodup := by
  let key := fun (w : CoreWire n f.length) => positionWeight (placedWireEdge f port (w,true))
  have same (t : CoreWire n f.length × Bool) :
      positionWeight (placedWireEdge f port t) = key t.1 := by
    rcases t with ⟨w,d⟩
    cases d <;> simp [key, placedWireEdge, directedWire, positionWeight, Nat.add_comm]
  have sub : ((corePathWires f port).map (placedWireEdge f port)).Sublist (exactOneCycle f port).edges := by
    have low : (lowEdges (exactOnePlacement f port).low.width (exactOneCycle f port).edges).Sublist
        (exactOneCycle f port).edges := List.filter_sublist
    rw [exactOneCycle_low_edges f hne port sound, placed_internal_edges] at low
    exact (List.sublist_append_left _ _).trans low
  have unique := (sub.map positionWeight).nodup (exactOneCycle_distinctWeights f port sound)
  simp only [List.map_map, Function.comp_def, same] at unique
  exact unique

/-- Recover Boolean wire fields from any internal wire sublist. Physical
weight is an orientation-independent key and the compiler makes it distinct. -/
theorem exactOneCycle_wire_readback {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (ws : List (CoreWire n f.length × Bool)) (hw : BlockSelection (corePathWires f port) ws) :
    ∃ s : CoreSelection n f.length, (corePathWires f port).filter (fun t => t.1.chosen s) = ws := by
  let key := fun (w : CoreWire n f.length) => positionWeight (placedWireEdge f port (w,true))
  have unique := placedWireKeys_nodup f hne port sound
  let marked := fun w => (ws.map (fun t => key t.1)).contains (key w)
  let s : CoreSelection n f.length := ⟨fun p => marked (.occurrence p), fun v => marked (.internal v),
    fun v => marked (.closing v), fun i => marked (.auxiliary i), fun i => marked (.capFive i),
    fun i => marked (.capSix i)⟩
  have flag (w : CoreWire n f.length) : w.chosen s = marked w := by cases w <;> rfl
  exact ⟨s, by simp only [flag]; exact recover_filter _ hw unique⟩

/-- Starting directly with selected weights in emitted order recovers Boolean
wire fields and a row per identity with the correct physical low counts. -/
theorem exactOneCycle_read_weights {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (weights : List Nat) (allowed : BlockSelection ((exactOneCycle f port).edges.map positionWeight) weights)
    (solution : weights.sum = binaryValue (exactOneCycle f port).bits) :
    let p := exactOnePlacement f port
    ∃ chosen s rows, BlockSelection (exactOneCycle f port).edges chosen ∧
      chosen.map positionWeight = weights ∧ SelectedRows rows (p.low.identities.map pathBlockEdges) ∧
      ∀ i < p.low.width, chosen.flatten.count i =
        (((corePathWires f port).filter (fun t => t.1.chosen s)).map (placedWireEdge f port)).flatten.count i +
          rows.flatten.flatten.count i := by
  obtain ⟨edges, sub, rfl⟩ := List.sublist_map_iff.mp (selection_sublist.mp allowed)
  obtain ⟨ws,rows,hw,hr,_,counts⟩ := exactOneCycle_read_low f hne port sound edges
    (selection_sublist.mpr sub) solution
  obtain ⟨s, eq⟩ := exactOneCycle_wire_readback f hne port sound ws hw
  exact ⟨edges,s,rows,selection_sublist.mpr sub,rfl,hr,by simpa only [eq] using counts⟩

end OpenNotebook
