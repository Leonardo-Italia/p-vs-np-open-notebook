import OpenNotebook.CycleCompletion

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

def cyclicNext (length index : Nat) : Nat :=
  if index + 1 < length then index + 1 else 0

theorem cyclicNext_lt {length index : Nat} (h : index < length) : cyclicNext length index < length := by
  unfold cyclicNext
  split <;> omega

private theorem cyclicNext_ne_self {length index : Nat} (large : 2 ≤ length) (h : index < length) :
    cyclicNext length index ≠ index := by
  unfold cyclicNext
  split <;> omega

private theorem cyclicNext_twice_ne_self {length index : Nat} (large : 3 ≤ length) (h : index < length) :
    cyclicNext length (cyclicNext length index) ≠ index := by
  unfold cyclicNext
  split <;> split <;> omega

theorem cyclicEdges_length (order : List Nat) : (cyclicEdges order).length = order.length := by
  cases order <;> simp [cyclicEdges]

theorem cyclicEdges_getElem (order : List Nat) (i : Nat) (h : i < order.length) :
    (cyclicEdges order)[i]'(by rwa [cyclicEdges_length]) =
      [order[i], order[cyclicNext order.length i]'(cyclicNext_lt h)] := by
  cases order with
  | nil => simp at h
  | cons first rest =>
    simp only [cyclicEdges, List.getElem_zipWith]
    by_cases inTail : i < rest.length
    · have goesOn : i + 1 < (first :: rest).length := by simpa using inTail
      simp only [cyclicNext, ite_eq_left goesOn, List.getElem_append_left inTail]
      rfl
    · have atEnd : i = rest.length := by simp at h; omega
      have wraps : ¬ i + 1 < (first :: rest).length := by simp; omega
      simp only [cyclicNext, ite_eq_right wraps, List.getElem_append_right (by omega : rest.length ≤ i)]
      simp [atEnd]

private theorem ordered_weight_eq {a b c d : Nat} (ab : a < b) (cd : c < d)
    (same : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have abPow : (2 : Nat) ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) ab
  have cdPow : (2 : Nat) ^ c < 2 ^ d := Nat.pow_lt_pow_right (by decide) cd
  have aNonnegative : 0 ≤ (2 : Nat) ^ a := Nat.zero_le _
  have cNonnegative : 0 ≤ (2 : Nat) ^ c := Nat.zero_le _
  have high : b = d := by
    by_cases bd : b < d
    · have next : (2 : Nat) ^ (b + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at next
      omega
    · by_cases db : d < b
      · have next : (2 : Nat) ^ (d + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.pow_succ] at next
        omega
      · omega
  subst d
  have low : (2 : Nat) ^ a = 2 ^ c := by omega
  by_cases ac : a < c
  · have impossible : (2 : Nat) ^ a < 2 ^ c := Nat.pow_lt_pow_right (by decide) ac
    omega
  · by_cases ca : c < a
    · have impossible : (2 : Nat) ^ c < 2 ^ a := Nat.pow_lt_pow_right (by decide) ca
      omega
    · exact ⟨by omega, rfl⟩

/-- Two edges with distinct endpoints give the same binary weight only if
they have the same endpoints, possibly in reverse order. -/
theorem twoBitWeight_eq_unordered {a b c d : Nat} (ab : a ≠ b) (cd : c ≠ d)
    (same : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hab : a < b <;> by_cases hcd : c < d
  · exact Or.inl (ordered_weight_eq hab hcd same)
  · exact Or.inr (ordered_weight_eq hab (by omega) (by simpa [Nat.add_comm] using same))
  · have result := ordered_weight_eq (by omega : b < a) hcd
      (by simpa [Nat.add_comm] using same : 2 ^ b + 2 ^ a = 2 ^ c + 2 ^ d)
    exact Or.inr ⟨result.2, result.1⟩
  · have result := ordered_weight_eq (by omega : b < a) (by omega : d < c)
      (by simpa [Nat.add_comm] using same : 2 ^ b + 2 ^ a = 2 ^ d + 2 ^ c)
    exact Or.inl ⟨result.2, result.1⟩

def cyclicWeights (order : List Nat) : List Nat :=
  (cyclicEdges order).map positionWeight

theorem cyclicWeights_nodup (order : List Nat) (distinct : order.Nodup) (large : 3 ≤ order.length) :
    (cyclicWeights order).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj same
  have iValid : i < order.length := by simpa [cyclicWeights, cyclicEdges_length] using hi
  have jValid : j < order.length := by simpa [cyclicWeights, cyclicEdges_length] using hj
  have iNext := cyclicNext_lt iValid
  have jNext := cyclicNext_lt jValid
  have edgeI : order[i] ≠ order[cyclicNext order.length i] := by
    intro eq
    exact (cyclicNext_ne_self (by omega) iValid) (distinct.eq_of_getElem_eq iValid iNext eq).symm
  have edgeJ : order[j] ≠ order[cyclicNext order.length j] := by
    intro eq
    exact (cyclicNext_ne_self (by omega) jValid) (distinct.eq_of_getElem_eq jValid jNext eq).symm
  simp only [cyclicWeights, List.getElem_map, cyclicEdges_getElem, iValid, jValid, positionWeight,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at same
  rcases twoBitWeight_eq_unordered edgeI edgeJ same with forward | backward
  · exact distinct.eq_of_getElem_eq iValid jValid forward.1
  · have hiNext := distinct.eq_of_getElem_eq iValid jNext backward.1
    have hjNext := distinct.eq_of_getElem_eq iNext jValid backward.2
    have impossible := cyclicNext_twice_ne_self large iValid
    rw [hjNext, ← hiNext] at impossible
    exact False.elim (impossible rfl)

theorem completedCycle_distinctWeights (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat))
    (forest : (first ++ remaining.flatten).Perm (List.range prefixWidth)) :
    (cyclicWeights (completedCycleOrder prefixWidth first remaining)).Nodup := by
  have perm := completedCycleOrder_perm prefixWidth first remaining forest
  apply cyclicWeights_nodup
  · exact perm.symm.nodup List.nodup_range
  · have length := perm.length_eq
    simp at length
    omega

private theorem closingPath_topPair (lower : List Nat) (offset : Nat) (size : lower.length = offset)
    (distinct : (lower ++ closingPath.map (offset + ·)).Nodup) :
    let order := lower ++ closingPath.map (offset + ·)
    [offset + 5, offset + 6] ∉ cyclicEdges order ∧
      [offset + 6, offset + 5] ∉ cyclicEdges order := by
  intro order
  have sizeOrder : order.length = offset + 7 := by simp [order, size, closingPath]
  have atFour : offset + 4 < order.length := by omega
  have atSix : offset + 6 < order.length := by omega
  have beforeLast : cyclicNext order.length (offset + 4) = offset + 5 := by
    simp only [cyclicNext, ite_eq_left (by omega : offset + 4 + 1 < order.length)]
  have wrap : cyclicNext order.length (offset + 6) = 0 := by
    simp [cyclicNext, sizeOrder]
  have highFive : order[offset + 4] = offset + 5 := by
    change (lower ++ closingPath.map (offset + ·))[offset + 4] = _
    rw [List.getElem_append_right (by omega : lower.length ≤ offset + 4), List.getElem_map]
    simp [size, closingPath]
  have highSix : order[offset + 6] = offset + 6 := by
    change (lower ++ closingPath.map (offset + ·))[offset + 6] = _
    rw [List.getElem_append_right (by omega : lower.length ≤ offset + 6), List.getElem_map]
    simp [size, closingPath]
  have nodup : order.Nodup := distinct
  constructor
  · intro edge
    obtain ⟨i, bound, equals⟩ := List.mem_iff_getElem.mp edge
    have index : i < order.length := by simpa only [cyclicEdges_length] using bound
    rw [cyclicEdges_getElem order i index] at equals
    simp only [List.cons.injEq, and_true] at equals
    have firstIndex := nodup.eq_of_getElem_eq index atFour (equals.1.trans highFive.symm)
    have nextIndex := nodup.eq_of_getElem_eq (cyclicNext_lt index) atSix (equals.2.trans highSix.symm)
    rw [firstIndex, beforeLast] at nextIndex
    omega
  · intro edge
    obtain ⟨i, bound, equals⟩ := List.mem_iff_getElem.mp edge
    have index : i < order.length := by simpa only [cyclicEdges_length] using bound
    rw [cyclicEdges_getElem order i index] at equals
    simp only [List.cons.injEq, and_true] at equals
    have firstIndex := nodup.eq_of_getElem_eq index atSix (equals.1.trans highSix.symm)
    have nextIndex := nodup.eq_of_getElem_eq (cyclicNext_lt index) atFour (equals.2.trans highFive.symm)
    rw [firstIndex, wrap] at nextIndex
    omega

theorem completedCycle_topPairExcluded
    (prefixWidth : Nat) (first : List Nat) (remaining : List (List Nat))
    (forest : (first ++ remaining.flatten).Perm (List.range prefixWidth)) :
    let order := completedCycleOrder prefixWidth first remaining
    let offset := closingOffset prefixWidth remaining
    [offset + 5, offset + 6] ∉ cyclicEdges order ∧
      [offset + 6, offset + 5] ∉ cyclicEdges order := by
  let pre := first ++ interleaveBridges prefixWidth remaining
  let offset := closingOffset prefixWidth remaining
  have orderPerm := completedCycleOrder_perm prefixWidth first remaining forest
  have fullLength := orderPerm.length_eq
  have preLength : pre.length = offset := by
    change (pre ++ closingPath.map (offset + ·)).length = (List.range (offset + 7)).length at fullLength
    simp [closingPath] at fullLength
    omega
  exact closingPath_topPair pre offset preLength (orderPerm.symm.nodup List.nodup_range)

/-- The emitted cycle itself satisfies the strict per-weight bound when
the aligned low part has odd width. -/
theorem completedCycle_weights_lt_target (pairs : Nat) (first : List Nat) (remaining : List (List Nat))
    (forest : (first ++ remaining.flatten).Perm (List.range (2 * pairs + 1))) :
    let order := completedCycleOrder (2 * pairs + 1) first remaining
    ∀ weight ∈ cyclicWeights order, weight < binaryValue (alternatingBits order.length false) := by
  intro order weight present
  let offset := closingOffset (2 * pairs + 1) remaining
  let totalPairs := pairs + 3 * remaining.length + 4
  have size := (completedCycleOrder_perm (2 * pairs + 1) first remaining forest).length_eq
  have orderLength : order.length = offset + 7 := by simpa only [List.length_range] using size
  have evenWidth : order.length = 2 * totalPairs := by
    rw [orderLength]
    simp only [offset, totalPairs, closingOffset]
    omega
  have large : 3 ≤ totalPairs := by dsimp [totalPairs]; omega
  have orderPerm := completedCycleOrder_perm (2 * pairs + 1) first remaining forest
  have distinct : order.Nodup := orderPerm.symm.nodup List.nodup_range
  have excluded := completedCycle_topPairExcluded (2 * pairs + 1) first remaining forest
  change [offset + 5, offset + 6] ∉ cyclicEdges order ∧
    [offset + 6, offset + 5] ∉ cyclicEdges order at excluded
  obtain ⟨edge, edgeMem, rfl⟩ := List.mem_map.mp present
  obtain ⟨i, index, equals⟩ := List.mem_iff_getElem.mp edgeMem
  have iValid : i < order.length := by simpa only [cyclicEdges_length] using index
  have nextValid := cyclicNext_lt iValid
  let a := order[i]
  let b := order[cyclicNext order.length i]
  have edgeEq : edge = [a, b] := equals.symm.trans (cyclicEdges_getElem order i iValid)
  have aBound : a < order.length := by
    rw [orderLength]
    exact List.mem_range.mp (orderPerm.mem_iff.mp (List.getElem_mem iValid))
  have bBound : b < order.length := by
    rw [orderLength]
    exact List.mem_range.mp (orderPerm.mem_iff.mp (List.getElem_mem nextValid))
  have unequal : a ≠ b := by
    intro eq
    exact (cyclicNext_ne_self (by omega) iValid) (distinct.eq_of_getElem_eq iValid nextValid eq).symm
  have noTop (low high : Nat) (forward : edge = [low, high] ∨ edge = [high, low]) :
      ¬ (low = 2 * totalPairs - 2 ∧ high = 2 * totalPairs - 1) := by
    rintro ⟨lo, hi⟩
    have loEq : low = offset + 5 := by omega
    have hiEq : high = offset + 6 := by omega
    rcases forward with eq | eq
    · exact excluded.1 (by rwa [eq, loEq, hiEq] at edgeMem)
    · exact excluded.2 (by rwa [eq, loEq, hiEq] at edgeMem)
  rw [edgeEq, evenWidth]
  change 2 ^ a + (2 ^ b + 0) < binaryValue (alternatingBits (2 * totalPairs) false)
  rw [Nat.add_zero]
  by_cases ordered : a < b
  · exact twoBitWeight_lt_alternatingTarget totalPairs a b large ordered (by omega)
      (noTop a b (Or.inl edgeEq))
  · rw [Nat.add_comm]
    exact twoBitWeight_lt_alternatingTarget totalPairs b a large (by omega) (by omega)
      (noTop b a (Or.inr edgeEq))

end OpenNotebook
