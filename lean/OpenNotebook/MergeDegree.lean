import Lean

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

def mergeDegree (a b c : Nat) : Nat :=
  let oddParts := a % 2 + b % 2 + c % 2
  a + b + c + (if oddParts = 2 then 2 else oddParts % 2)

/-- Shifting by a character containing half of each of the three edge groups
gives the stated bound for the degrees of the four shifted monomials. -/
theorem balancedMergeDegree (a b c : Nat) :
    let p := a / 2
    let q := b / 2
    let r := c / 2
    2 * (p + q + r) ≤ mergeDegree a b c ∧
    2 * (a - p + (b - q) + r) ≤ mergeDegree a b c ∧
    2 * (a - p + q + (c - r)) ≤ mergeDegree a b c ∧
    2 * (p + (b - q) + (c - r)) ≤ mergeDegree a b c := by
  unfold mergeDegree
  dsimp
  split <;> omega

/-- An even degree bound for any shift must be at least the bound of the balanced shift. -/
theorem mergeDegree_le_shift (a b c p q r bound : Nat)
    (hp : p ≤ a) (hq : q ≤ b) (hr : r ≤ c) (even : bound % 2 = 0)
    (h0 : 2 * (p + q + r) ≤ bound)
    (h1 : 2 * (a - p + (b - q) + r) ≤ bound)
    (h2 : 2 * (a - p + q + (c - r)) ≤ bound)
    (h3 : 2 * (p + (b - q) + (c - r)) ≤ bound) :
    mergeDegree a b c ≤ bound := by
  unfold mergeDegree
  dsimp
  have total : a + b + c ≤ bound := by omega
  split
  · rename_i oddParts
    by_cases enough : a + b + c + 2 ≤ bound
    · exact enough
    · have ha : a = 2 * p := by omega
      have hb : b = 2 * q := by omega
      have hc : c = 2 * r := by omega
      omega
  · omega

/-- The three incident cut widths bound the degree at their common merge. -/
theorem mergeDegree_le_carving (a b c width : Nat)
    (hab : a + b ≤ width) (hac : a + c ≤ width) (hbc : b + c ≤ width) :
    mergeDegree a b c ≤ 2 * ((3 * width + 3) / 4) := by
  unfold mergeDegree
  dsimp
  split
  · rename_i oddParts
    by_cases enough : a + b + c + 2 ≤ 2 * ((3 * width + 3) / 4)
    · exact enough
    · have hab' : a + b = width := by omega
      have hac' : a + c = width := by omega
      have hbc' : b + c = width := by omega
      omega
  · omega

end OpenNotebook
