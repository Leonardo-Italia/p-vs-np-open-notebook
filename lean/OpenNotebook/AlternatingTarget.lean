import OpenNotebook.AlternatingBlocks

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

/-- In least-significant-first order the target begins with zero. Each pair
adds the low digit value two and shifts the remaining pairs by two positions. -/
theorem alternatingTarget_scaled (pairs : Nat) :
    3 * binaryValue (alternatingBits (2 * pairs) false) + 2 = 2 * 2 ^ (2 * pairs) := by
  induction pairs with
  | zero => decide
  | succ pairs ih =>
    have lengthEq : 2 * (pairs + 1) = (2 * pairs + 1) + 1 := by omega
    rw [lengthEq]
    simp [alternatingBits, binaryValue, Bool.toNat, Nat.pow_succ]
    omega

theorem alternatingTarget_value (pairs : Nat) :
    binaryValue (alternatingBits (2 * pairs) false) = 2 * (2 ^ (2 * pairs) - 1) / 3 := by
  have scaled := alternatingTarget_scaled pairs
  omega

private theorem largestAllowedWeight_lt_target (pairs : Nat) (large : 3 ≤ pairs) :
    2 ^ (2 * pairs - 1) + 2 ^ (2 * pairs - 3) <
      binaryValue (alternatingBits (2 * pairs) false) := by
  have scaled := alternatingTarget_scaled pairs
  have low : (2 : Nat) ^ 3 ≤ 2 ^ (2 * pairs - 3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have widthEq : 2 * pairs = ((2 * pairs - 3) + 1) + 1 + 1 := by omega
  have highEq : 2 * pairs - 1 = ((2 * pairs - 3) + 1) + 1 := by omega
  rw [highEq]
  have widthPower : (2 : Nat) ^ (2 * pairs) = 8 * 2 ^ (2 * pairs - 3) := by
    calc
      (2 : Nat) ^ (2 * pairs) = 2 ^ (((2 * pairs - 3) + 1) + 1 + 1) :=
        congrArg (fun exponent => (2 : Nat) ^ exponent) widthEq
      _ = 8 * 2 ^ (2 * pairs - 3) := by
        simp only [Nat.pow_succ]
        omega
  rw [widthPower] at scaled
  simp only [Nat.pow_succ] at *
  omega

/-- Every two-bit edge weight below the given width is below the alternating
target when the edge does not join the two highest positions. -/
theorem twoBitWeight_lt_alternatingTarget (pairs low high : Nat) (large : 3 ≤ pairs)
    (ordered : low < high) (inBounds : high < 2 * pairs)
    (topPairExcluded : ¬ (low = 2 * pairs - 2 ∧ high = 2 * pairs - 1)) :
    2 ^ low + 2 ^ high < binaryValue (alternatingBits (2 * pairs) false) := by
  have lowBound : low ≤ 2 * pairs - 3 := by omega
  have highBound : high ≤ 2 * pairs - 1 := by omega
  have lowWeight : (2 : Nat) ^ low ≤ 2 ^ (2 * pairs - 3) :=
    Nat.pow_le_pow_right (by decide) lowBound
  have highWeight : (2 : Nat) ^ high ≤ 2 ^ (2 * pairs - 1) :=
    Nat.pow_le_pow_right (by decide) highBound
  have targetBound := largestAllowedWeight_lt_target pairs large
  omega

end OpenNotebook
