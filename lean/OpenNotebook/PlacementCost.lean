import OpenNotebook.ExactOneCycle

set_option autoImplicit false
set_option warningAsError true
namespace OpenNotebook

/-- Explicit input for the cost model: unary variable count and a zero delimiter,
then three fixed-width, least-significant-first variable identifiers per clause
until end of input. The width is at least one, even for a singleton alphabet. -/
def costInputBits {n : Nat} (f : ExactOneFormula n) : List Bool :=
  let name := fun (v : Fin n) => (List.range ((n-1).log2+1)).map (v.val.testBit ·)
  List.replicate n true ++ [false] ++ f.flatMap (fun c => name c.1 ++ name c.2.1 ++ name c.2.2)

theorem costInputBits_length {n : Nat} (f : ExactOneFormula n) :
    (costInputBits f).length = n+1 + 3*f.length*((n-1).log2+1) := by
  induction f with
  | nil => simp [costInputBits]
  | cons c f ih =>
    simp only [costInputBits,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      List.flatMap_cons,List.length_map,List.length_range,Nat.mul_add,Nat.add_mul,Nat.mul_one] at ih ⊢
    omega

/-- Number of visited cons cells in the short-circuiting equality search. -/
def indexComparisons {α : Type} [BEq α] (key : α) : List α → Nat
  | [] => 0
  | x :: xs => if x == key then 1 else 1 + indexComparisons key xs

theorem indexComparisons_hit {α : Type} [BEq α] [LawfulBEq α] (key : α) (xs : List α)
    (present : key ∈ xs) : indexComparisons key xs = xs.idxOf key + 1 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x = key
    · subst x; simp [indexComparisons]
    · have ht := (List.mem_cons.mp present).resolve_left (Ne.symm h)
      simp [indexComparisons,List.idxOf_cons,h,ih ht,Nat.add_comm]

/-- Charge one equality test per visited vertex in precisely the nested map
of placedCorePosition calls in exactOnePlacement. -/
def placementIndexCost {n : Nat} (f : ExactOneFormula n) (port : Fin n → Occurrence f.length) : Nat :=
  ((corePaths f port).flatten.map (fun x => indexComparisons x (coreVertices f port))).sum

private theorem twiceTriangle (k : Nat) :
    2*((List.range k).map (·+1)).sum = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    change 2*(_ + (k+1)) = (k+1)*(k+1+1)
    rw [Nat.mul_add,ih]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem placementIndexCost_exact {n : Nat} (f : ExactOneFormula n)
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v) :
    let v := (coreVertices f port).length
    2 * placementIndexCost f port = v*(v+1) := by
  let vs := coreVertices f port
  have rearrange := ((corePaths_partition f port sound).map (fun x => indexComparisons x vs)).sum_nat
  have costs : vs.map (fun x => indexComparisons x vs) = (List.range vs.length).map (·+1) := by
    rw [← index_map_range vs (coreVertices_nodup f port sound),List.map_map]
    exact List.map_congr_left (fun x hx => indexComparisons_hit x vs hx)
  change 2 * _ = vs.length * (vs.length+1)
  unfold placementIndexCost
  rw [rearrange,costs,twiceTriangle]

/-- The following successful positional list lookup visits exactly the same
number of cons cells for every original vertex. -/
def positionReadCells {α : Type} : List α → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 1
  | _ :: xs, i+1 => 1 + positionReadCells xs i

theorem positionReadCells_hit {α : Type} (xs : List α) (i : Nat) (hi : i < xs.length) :
    positionReadCells xs i = i+1 := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [positionReadCells,ih i (by simpa using hi),Nat.add_comm]

theorem placementPositionReads_eq {n : Nat} (f : ExactOneFormula n) (port : Fin n → Occurrence f.length) :
    let vs := coreVertices f port
    let placed := (exactOnePlacement f port).low.original
    ((corePaths f port).flatten.map (fun x => positionReadCells placed (vs.idxOf x))).sum = placementIndexCost f port := by
  intro vs placed
  have len : placed.length = vs.length := by
    change (placeAligned true 0 (vs.map CoreVertex.target)).original.length = _
    simp [placeAligned_original_length]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  have hx := coreVertices_mem f port x
  rw [positionReadCells_hit _ _ (len ▸ List.idxOf_lt_length_of_mem hx),indexComparisons_hit _ _ hx]

theorem compileExactOne_indexCost_input_bound {n : Nat} (f : ExactOneFormula n)
    (used : ∀ v, ∃ p, occurrenceVariable f p = v) :
    let b := (costInputBits f).length
    2 * placementIndexCost f (firstOccurrence f used) ≤ (19*b)*(19*b+1) := by
  let port := firstOccurrence f used
  have sound := firstOccurrence_sound f used
  have v := coreVertices_length_le f port sound
  have nle := usedVariables_le_occurrences f port sound
  have size := costInputBits_length f
  have m : f.length ≤ (costInputBits f).length := by
    rw [size,Nat.mul_add,Nat.mul_one]; omega
  rw [placementIndexCost_exact f port sound]
  exact Nat.mul_le_mul (by omega) (by omega)

end OpenNotebook
