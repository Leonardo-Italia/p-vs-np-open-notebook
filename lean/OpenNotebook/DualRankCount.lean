import OpenNotebook.CarryCounting
import OpenNotebook.AlternatingTarget

set_option autoImplicit false
set_option warningAsError true

/-!
# The subset count of the single-cycle rank family (Note 08)

The family of Note 08 has `N = 4m` columns in bit order, the selection cycle through successive
columns and back from the last column to column zero, and the alternating target with bits
`(0,1,0,1)` in increasing order. The internal weights are `3·2^j` for `j ≤ N-2` and the closing
weight is `2^(N-1) + 1`. Each subset has exactly the count stated in the note: two when `m` is a
multiple of three and zero otherwise.

The exponential rank bound of the note concerns Gaussian decompositions of the transformed
equality signature and is not formalized; `rankBase_gt` checks only its final numerical
inequality at `z = 3/10`.
-/

namespace OpenNotebook

/-! ## Enumeration by the last bit -/

theorem countP_allBoolLists_succ (n : Nat) (p : List Bool → Bool) :
    (allBoolLists (n + 1)).countP p =
      (allBoolLists n).countP (fun l => p (false :: l)) +
        (allBoolLists n).countP (fun l => p (true :: l)) := by
  simp only [allBoolLists]
  rw [List.countP_flatMap, countP_eq_sum, countP_eq_sum, ← sum_map_add_nat]
  apply sum_map_congr_nat
  intro l _
  simp only [Function.comp, List.countP_cons, List.countP_nil]
  omega

theorem countP_allBoolLists_snoc (n : Nat) (p : List Bool → Bool) :
    (allBoolLists (n + 1)).countP p =
      (allBoolLists n).countP (fun l => p (l ++ [false])) +
        (allBoolLists n).countP (fun l => p (l ++ [true])) := by
  induction n generalizing p with
  | zero =>
    rw [countP_allBoolLists_succ]
    rfl
  | succ n ih =>
    rw [countP_allBoolLists_succ (n + 1), ih, ih,
      countP_allBoolLists_succ n (fun l => p (l ++ [false])),
      countP_allBoolLists_succ n (fun l => p (l ++ [true]))]
    simp only [List.cons_append]
    omega

/-- Binary expansion: each value below `2^n` has exactly one expansion with `n` bits. -/
theorem count_binaryValue (n k : Nat) :
    (allBoolLists n).countP (fun l => decide (binaryValue l = k)) = if k < 2 ^ n then 1 else 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp [allBoolLists, binaryValue]
  | succ n ih =>
    rw [countP_allBoolLists_succ, Nat.pow_succ]
    have same : ∀ (b : Bool) (j : Nat), b.toNat + 2 * j = k ↔ (k % 2 = b.toNat ∧ j = k / 2) := by
      intro b j
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> constructor <;> intro h <;> omega
    have part : ∀ b : Bool, (allBoolLists n).countP (fun l => decide (binaryValue (b :: l) = k)) =
        if k % 2 = b.toNat then (if k / 2 < 2 ^ n then 1 else 0) else 0 := by
      intro b
      by_cases hk : k % 2 = b.toNat
      · simp only [hk, ↓reduceIte]
        rw [← ih (k / 2)]
        apply List.countP_congr
        intro l _
        simp only [binaryValue, decide_eq_true_eq, same, hk, true_and]
      · simp only [hk, ↓reduceIte]
        apply List.countP_eq_zero.mpr
        intro l _
        simp only [binaryValue, decide_eq_true_eq, same, hk, false_and, not_false_eq_true]
    rw [part false, part true]
    simp only [Bool.toNat_false, Bool.toNat_true]
    repeat' split
    all_goals omega

/-! ## Weights of the cycle in bit order -/

theorem bitOrder_weights_aux (s n : Nat) :
    List.zipWith (fun x y => 2 ^ x + 2 ^ y) (s :: List.range' (s + 1) n) (List.range' (s + 1) n ++ [0]) =
      (List.range' s n).map (fun j => 3 * 2 ^ j) ++ [2 ^ (s + n) + 1] := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.cons_append, List.zipWith_cons_cons, ih (s + 1), List.range'_succ,
      List.map_cons, List.cons_append, Nat.pow_succ, show s + 1 + n = s + (n + 1) by omega]
    congr 1
    omega

/-- Internal weights `3·2^j` and the closing weight `2^n + 1`. -/
theorem bitOrder_cyclicWeights (n : Nat) :
    cyclicWeights (List.range (n + 1)) = (List.range n).map (fun j => 3 * 2 ^ j) ++ [2 ^ n + 1] := by
  rw [List.range_eq_range', List.range'_succ, cyclicWeights_cons, List.range_eq_range']
  have := bitOrder_weights_aux 0 n
  simpa using this

theorem weighted_binary (l : List Bool) (s : Nat) :
    (List.zipWith (fun b w => b.toNat * w) l ((List.range' s l.length).map (fun j => 3 * 2 ^ j))).sum =
      3 * 2 ^ s * binaryValue l := by
  induction l generalizing s with
  | nil => simp [binaryValue]
  | cons b l ih =>
    rw [List.length_cons, List.range'_succ, List.map_cons, List.zipWith_cons_cons, List.sum_cons,
      ih (s + 1), binaryValue, Nat.pow_succ]
    grind

/-- The weight of a subset of the bit-order cycle. -/
theorem bitOrder_cycleSum (init : List Bool) (z : Bool) :
    cycleSum (List.range (init.length + 1)) (init ++ [z]) =
      3 * binaryValue init + z.toNat * (2 ^ init.length + 1) := by
  unfold cycleSum
  rw [bitOrder_cyclicWeights, List.zipWith_append (by simp), List.sum_append]
  have := weighted_binary init 0
  rw [← List.range_eq_range'] at this
  rw [this]
  simp

/-! ## The count -/

theorem pow16_mod9 (m : Nat) :
    (16 ^ m % 9 = 1 ∧ m % 3 = 0) ∨ (16 ^ m % 9 = 7 ∧ m % 3 = 1) ∨ (16 ^ m % 9 = 4 ∧ m % 3 = 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

/-- **Note 08, subset count.** The single-cycle family in bit order with `4m` columns and the
alternating target has two subsets of the target weight when `3 ∣ m` and none otherwise. -/
theorem dualFamily_count (m : Nat) (hm : 0 < m) :
    (allBoolLists (4 * m)).countP (fun sel =>
        decide (cycleSum (List.range (4 * m)) sel = binaryValue (alternatingBits (4 * m) false))) =
      if m % 3 = 0 then 2 else 0 := by
  obtain ⟨n, hn⟩ : ∃ n, 4 * m = n + 1 := ⟨4 * m - 1, by omega⟩
  have scaled := alternatingTarget_scaled (2 * m)
  rw [show 2 * (2 * m) = 4 * m by omega] at scaled
  generalize binaryValue (alternatingBits (4 * m) false) = T at scaled ⊢
  have p16 : 2 ^ (4 * m) = 16 ^ m := by rw [Nat.pow_mul]
  have p2 : 2 ^ (4 * m) = 2 * 2 ^ n := by rw [hn, Nat.pow_succ, Nat.mul_comm]
  have big : 8 ≤ 2 ^ n := by
    have : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have modm := pow16_mod9 m
  rw [hn, countP_allBoolLists_snoc]
  have part : ∀ z : Bool, (allBoolLists n).countP
      (fun l => decide (cycleSum (List.range (n + 1)) (l ++ [z]) = T)) =
        (allBoolLists n).countP (fun l => decide (3 * binaryValue l + z.toNat * (2 ^ n + 1) = T)) := by
    intro z
    apply List.countP_congr
    intro l hl
    have hlen := (mem_allBoolLists n l).mp hl
    have := bitOrder_cycleSum l z
    rw [hlen] at this
    rw [this]
  rw [part false, part true]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
  by_cases h3 : m % 3 = 0
  · simp only [h3, ↓reduceIte]
    have e1 : (allBoolLists n).countP (fun l => decide (3 * binaryValue l = T)) = 1 := by
      rw [List.countP_congr (q := fun l => decide (binaryValue l = T / 3)) (by
        intro l _
        simp only [decide_eq_true_eq]
        constructor <;> intro h <;> omega), count_binaryValue]
      simp only [show T / 3 < 2 ^ n by omega, ↓reduceIte]
    have e2 : (allBoolLists n).countP (fun l => decide (3 * binaryValue l + (2 ^ n + 1) = T)) = 1 := by
      rw [List.countP_congr (q := fun l => decide (binaryValue l = (T - 2 ^ n - 1) / 3)) (by
        intro l _
        simp only [decide_eq_true_eq]
        constructor <;> intro h <;> omega), count_binaryValue]
      simp only [show (T - 2 ^ n - 1) / 3 < 2 ^ n by omega, ↓reduceIte]
    rw [e1, e2]
  · simp only [h3, ↓reduceIte]
    have e1 : (allBoolLists n).countP (fun l => decide (3 * binaryValue l = T)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro l _
      simp only [decide_eq_true_eq]
      omega
    have e2 : (allBoolLists n).countP (fun l => decide (3 * binaryValue l + (2 ^ n + 1) = T)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro l _
      simp only [decide_eq_true_eq]
      omega
    rw [e1, e2]

/-! ## The numerical base of the rank bound -/

/-- At `z = 3/10`, `(1 + 12z + 50z² + z³)/(1 + z)^6 > 1.89`, in cleared denominators. -/
theorem rankBase_gt : 189 * 13 ^ 6 < 100 * (1000 + 12 * 3 * 100 + 50 * 9 * 10 + 27) * 1000 := by
  decide

end OpenNotebook
