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

/-- Trace one direct clause lookup for each evaluation of the filter predicate.
The last field charges the linked-list read performed by occurrenceVariable. -/
def otherOccurrenceTrace {n : Nat} (f : ExactOneFormula n)
    (headPort : Fin n → Occurrence f.length) (v : Fin n) :=
  (occurrences f.length).map (fun p =>
    (p, decide (occurrenceVariable f p = v ∧ p ≠ headPort v), positionReadCells f p.1.val))

theorem otherOccurrenceTrace_result {n : Nat} (f : ExactOneFormula n)
    (headPort : Fin n → Occurrence f.length) (v : Fin n) :
    (((otherOccurrenceTrace f headPort v).filter (fun t => t.2.1)).map Prod.fst) =
      otherOccurrences f headPort v := by
  simp [otherOccurrenceTrace,otherOccurrences,List.filter_map,List.map_map,Function.comp_def]

theorem otherOccurrenceTrace_cost {n : Nat} (f : ExactOneFormula n)
    (headPort : Fin n → Occurrence f.length) (v : Fin n) :
    let trace := otherOccurrenceTrace f headPort v
    trace.length = 3*f.length ∧ 2*(trace.map (fun t => t.2.2)).sum = 3*(f.length*(f.length+1)) := by
  let slots := fun (i : Fin f.length) => [(i,ClauseSlot.first),(i,.second),(i,.third)]
  have chunk (is : List (Fin f.length)) :
      (is.flatMap slots).length = 3*is.length ∧
      (((is.flatMap slots).map (fun p => positionReadCells f p.1.val)).sum) =
        3*(is.map (fun i => i.val+1)).sum := by
    induction is with
    | nil => simp
    | cons i is ih =>
      simp [slots,positionReadCells_hit f i.val i.isLt,Nat.mul_add] at ih ⊢
      omega
  obtain ⟨calls,reads⟩ := chunk (List.finRange f.length)
  have indices : (List.finRange f.length).map (fun i => i.val+1) = (List.range f.length).map (·+1) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  dsimp only
  constructor
  · simpa only [otherOccurrenceTrace,List.length_map,occurrences,List.length_finRange,slots] using calls
  · simp only [otherOccurrenceTrace,List.map_map,Function.comp_def]
    change 2*((((List.finRange f.length).flatMap slots).map _).sum) = _
    rw [reads,indices,Nat.mul_left_comm,twiceTriangle]

/-- One invocation for each declared variable, as in a single construction
of the variable blocks of coreVertices. -/
theorem otherOccurrenceTrace_all_variables {n : Nat} (f : ExactOneFormula n)
    (headPort : Fin n → Occurrence f.length) :
    let scans := (List.finRange n).map (otherOccurrenceTrace f headPort)
    (scans.map List.length).sum = n*(3*f.length) ∧
      2*(scans.map (fun ts => (ts.map (fun t => t.2.2)).sum)).sum =
        n*(3*(f.length*(f.length+1))) := by
  have total (vs : List (Fin n)) :
      (vs.map (fun v => (otherOccurrenceTrace f headPort v).length)).sum = vs.length*(3*f.length) ∧
      2*(vs.map (fun v => ((otherOccurrenceTrace f headPort v).map (fun t => t.2.2)).sum)).sum =
        vs.length*(3*(f.length*(f.length+1))) := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      obtain ⟨hc,hr⟩ := otherOccurrenceTrace_cost f headPort v
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add,hc,hr,ih.1,ih.2]
      constructor <;> omega
  simpa only [List.map_map,Function.comp_def,List.length_finRange] using total (List.finRange n)

def ClauseSlot.ordinal : ClauseSlot → Nat
  | .first => 1
  | .second => 2
  | .third => 3

/-- Cost of the predicate calls up to and including the first successful test. -/
def firstReadCells {n : Nat} (f : ExactOneFormula n) (v : Fin n) : List (Occurrence f.length) → Nat
  | [] => 0
  | p :: ps => positionReadCells f p.1.val +
      (if occurrenceVariable f p = v then 0 else firstReadCells f v ps)

/-- Twice the cost avoids division in the prefix invariant. On a miss the
underlying optional search exhausts the list. -/
theorem firstReadCells_find {n : Nat} (f : ExactOneFormula n) (v : Fin n) :
    2 * firstReadCells f v (occurrences f.length) =
      match (occurrences f.length).find? (fun p => decide (occurrenceVariable f p = v)) with
      | some (i,s) => 3*i.val*(i.val+1) + 2*(s.ordinal*(i.val+1))
      | none => 3*f.length*(f.length+1) := by
  let slots := fun (i : Fin f.length) => [(i,ClauseSlot.first),(i,.second),(i,.third)]
  let test := fun p => decide (occurrenceVariable f p = v)
  let prior := fun i : Nat => 3*i*(i+1)
  have step (i : Nat) : prior (i+1) = prior i + 6*(i+1) := by
    simp only [prior,Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega
  have scan (is : List (Fin f.length)) (k : Nat)
      (ordered : is.map Fin.val = List.range' k is.length) :
      prior k + 2 * firstReadCells f v (is.flatMap slots) =
        match (is.flatMap slots).find? test with
        | some (i,s) => prior i.val + 2*(s.ordinal*(i.val+1))
        | none => prior (k+is.length) := by
    induction is generalizing k with
    | nil => simp [firstReadCells]
    | cons i is ih =>
      change i.val :: is.map Fin.val = k :: List.range' (k+1) is.length at ordered
      obtain ⟨hk,tail⟩ := List.cons.inj ordered
      subst k
      have rest := ih (i.val+1) tail
      have size : i.val + (i :: is).length = i.val+1+is.length := by simp; omega
      rw [size]
      by_cases h₁ : occurrenceVariable f (i,.first) = v <;>
        by_cases h₂ : occurrenceVariable f (i,.second) = v <;>
        by_cases h₃ : occurrenceVariable f (i,.third) = v <;>
        simp [slots,test,firstReadCells,h₁,h₂,h₃,ClauseSlot.ordinal,
          positionReadCells_hit f i.val i.isLt] at ⊢
      all_goals try omega
      rw [step] at rest
      simp [slots,test,ClauseSlot.ordinal] at rest
      omega
  have ordered : (List.finRange f.length).map Fin.val = List.range' 0 (List.finRange f.length).length := by
    rw [List.length_finRange,← List.range_eq_range']
    apply List.ext_getElem <;> simp
  simpa only [prior,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,List.length_finRange,slots,test,occurrences] using
    scan (List.finRange f.length) 0 ordered

theorem firstOccurrence_readCells_exact {n : Nat} (f : ExactOneFormula n)
    (used : ∀ v, ∃ p, occurrenceVariable f p = v) (v : Fin n) :
    let p := firstOccurrence f used v
    firstReadCells f v (occurrences f.length) =
      3*p.1.val*(p.1.val+1)/2 + p.2.ordinal*(p.1.val+1) := by
  intro p
  have found : (occurrences f.length).find? (fun t => decide (occurrenceVariable f t = v)) = some p :=
    (Option.some_get _).symm
  have cost := firstReadCells_find f v
  rw [found] at cost
  change 2 * firstReadCells f v (occurrences f.length) = 3*p.1.val*(p.1.val+1) + 2*(p.2.ordinal*(p.1.val+1)) at cost
  omega

end OpenNotebook
