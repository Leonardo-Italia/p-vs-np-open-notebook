import OpenNotebook.CapacityBounds

set_option autoImplicit false
set_option warningAsError true

/-!
# The real form of the witness capacity bound (Note 02)

The Note 02 section *Witness capacity of a few-run replacement* states the bound
`2^m ≤ 2(1 + N/r)^r` equivalently as `N ≥ r(2^{(m-1)/r} - 1)`. The library has no real numbers;
`witness_capacity` proves the integer form `r^r 2^m ≤ 2(r + N)^r`. For `m,r ≥ 1` this module proves an integer
inequality for each rational lower approximation of `2^{(m-1)/r}`.

* `rational_form`: for `c > 0`, if `(a/c)^r ≤ 2^{m-1}`, that is `a^r ≤ 2^{m-1} c^r`, then `r·a/c ≤ r + N`,
  that is `r a ≤ c (r + N)`. Taking the supremum over these fractions gives the real form
  `r·2^{(m-1)/r} ≤ r + N`. This last step is in prose.
* `floor_form`: with `q = ⌊(m-1)/r⌋` this gives `N ≥ r(2^q - 1)`.
* `padded_floor_form`: the floor form for the padded instances of `few_run_capacity`.
-/

namespace OpenNotebook.CapacityForms

open OpenNotebook

theorem le_of_pow_le_pow {a b r : Nat} (hr : r ≠ 0) (h : a ^ r ≤ b ^ r) : a ≤ b := by
  apply Classical.byContradiction
  intro hab
  have := Nat.pow_lt_pow_left (show b < a by omega) hr
  omega

/-- The real form for a rational lower approximation `a/c` of `2^{(m-1)/r}`. -/
theorem rational_form (m r N a c : Nat) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (h : r ^ r * 2 ^ m ≤ 2 * (r + N) ^ r) (hac : a ^ r ≤ 2 ^ (m - 1) * c ^ r) :
    r * a ≤ c * (r + N) := by
  have h2 : r ^ r * 2 ^ (m - 1) ≤ (r + N) ^ r := by
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    rw [this] at h
    have e : r ^ r * (2 * 2 ^ (m - 1)) = 2 * (r ^ r * 2 ^ (m - 1)) := by
      rw [Nat.mul_left_comm]
    rw [e] at h
    omega
  apply le_of_pow_le_pow (r := r) (by omega)
  rw [Nat.mul_pow, Nat.mul_pow]
  calc r ^ r * a ^ r ≤ r ^ r * (2 ^ (m - 1) * c ^ r) := Nat.mul_le_mul_left _ hac
    _ = (r ^ r * 2 ^ (m - 1)) * c ^ r := by rw [Nat.mul_assoc]
    _ ≤ (r + N) ^ r * c ^ r := Nat.mul_le_mul_right _ h2
    _ = c ^ r * (r + N) ^ r := Nat.mul_comm _ _

/-- The floor form `N ≥ r(2^{⌊(m-1)/r⌋} - 1)`. -/
theorem floor_form (m r N : Nat) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (h : r ^ r * 2 ^ m ≤ 2 * (r + N) ^ r) : r * (2 ^ ((m - 1) / r) - 1) ≤ N := by
  have hq : (2 ^ ((m - 1) / r)) ^ r ≤ 2 ^ (m - 1) * 1 ^ r := by
    rw [← Nat.pow_mul, Nat.one_pow, Nat.mul_one]
    exact Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ _)
  have := rational_form m r N _ 1 hr hm h hq
  rw [Nat.one_mul] at this
  have hpos : 1 ≤ 2 ^ ((m - 1) / r) := Nat.one_le_two_pow
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- The floor form for a single-cycle instance whose solution count equals that of a padded
satisfiable core. -/
theorem padded_floor_form (n v m : Nat) (f : List (Nat × Nat × Nat)) (hf : InRange n f)
    (hv : v < n) (hsat : 0 < satCount n f) (order : List Nat) (blocks : List (Bool × Nat))
    (hperm : order.Perm (List.range (blockBits blocks).length)) (hne : blockBits blocks ≠ [])
    (hcount : (allBoolLists order.length).countP
        (fun sel => decide (cycleSum order sel = binaryValue (blockBits blocks))) =
      satCount (n + 4 * m) (f ++ padClauses n v m))
    (hr : 1 ≤ blocks.length) (hm : 1 ≤ m) :
    blocks.length * (2 ^ ((m - 1) / blocks.length) - 1) ≤ (blockBits blocks).length :=
  floor_form m _ _ hr hm
    (few_run_capacity n v m f hf hv hsat order blocks hperm hne hcount)

end OpenNotebook.CapacityForms
