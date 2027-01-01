import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# Arithmetic facts of the technical appendix

* Section *Contracting cycles of selection edges*: with `s = 2k`, `a = 2s + 1` and
  `N = a² - 1`, the map `f(i) = a i + s mod N` satisfies `f(f(i)) = i + N/2 mod N`, so the
  selection edges `{i, f(i)}` form four-cycles, `f(i + 1) = f(i) + a mod N`,
  `f(x + a y) = y + a x + s mod N`, and `f` preserves residues modulo `s`.
* Section *Sums with cancellation*: among the weights `1, 1, 2, 4`, exactly two selections sum
  to `4`, and flipping the bit of the weight `4` makes them `0000` and `1111`. The carry
  contraction of the repeated four-column block is not modelled.

The treewidth bounds, the layer decomposition and the rank argument of those sections are not
formalized.
-/

namespace OpenNotebook

/-- `N = a² - 1` for `a = 2s + 1`, and half of it. -/
theorem contraction_modulus (s : Nat) : (2 * s + 1) * (2 * s + 1) - 1 = 2 * (2 * s * (s + 1)) := by
  have : (2 * s + 1) * (2 * s + 1) = 2 * (2 * s * (s + 1)) + 1 := by grind
  omega

/-- The selection permutation of the four-cycle family. -/
def contractionMap (s i : Nat) : Nat :=
  ((2 * s + 1) * i + s) % ((2 * s + 1) * (2 * s + 1) - 1)

/-- **`f² = i + N/2`.** -/
theorem contractionMap_twice (s i : Nat) (hs : 0 < s) :
    contractionMap s (contractionMap s i) =
      (i + 2 * s * (s + 1)) % ((2 * s + 1) * (2 * s + 1) - 1) := by
  unfold contractionMap
  rw [contraction_modulus]
  generalize hN : 2 * (2 * s * (s + 1)) = N
  have hN0 : 0 < N := by
    subst hN
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hdiv := Nat.div_add_mod ((2 * s + 1) * i + s) N
  generalize ((2 * s + 1) * i + s) / N = q at hdiv
  generalize ((2 * s + 1) * i + s) % N = r at hdiv
  -- a * r + s + N * (a q) = a (a i + s) + s = (i + N/2) + N i
  have key : (2 * s + 1) * r + s + N * ((2 * s + 1) * q) = (i + 2 * s * (s + 1)) + N * i := by
    have e : (2 * s + 1) * ((2 * s + 1) * i + s) + s = (i + 2 * s * (s + 1)) + N * i := by
      subst hN
      grind
    rw [← e, ← hdiv]
    grind
  have := congrArg (· % N) key
  simp only [Nat.add_mul_mod_self_left] at this
  exact this

/-- **`f(i + 1) = f(i) + a`.** -/
theorem contractionMap_succ (s i : Nat) :
    contractionMap s (i + 1) =
      (contractionMap s i + (2 * s + 1)) % ((2 * s + 1) * (2 * s + 1) - 1) := by
  unfold contractionMap
  rw [Nat.mod_add_mod, show (2 * s + 1) * (i + 1) + s = (2 * s + 1) * i + s + (2 * s + 1) by grind]

/-- **`f(x + a y) = y + a x + s`.** -/
theorem contractionMap_grid (s x y : Nat) :
    contractionMap s (x + (2 * s + 1) * y) =
      (y + (2 * s + 1) * x + s) % ((2 * s + 1) * (2 * s + 1) - 1) := by
  unfold contractionMap
  rw [contraction_modulus,
    show (2 * s + 1) * (x + (2 * s + 1) * y) + s =
      (y + (2 * s + 1) * x + s) + 2 * (2 * s * (s + 1)) * y by grind,
    Nat.add_mul_mod_self_left]

/-- **Every orbit preserves its residue modulo `s`.** -/
theorem contractionMap_mod (s i : Nat) : contractionMap s i % s = i % s := by
  unfold contractionMap
  rw [contraction_modulus, show 2 * (2 * s * (s + 1)) = s * (4 * (s + 1)) by grind,
    Nat.mod_mul_right_mod, show (2 * s + 1) * i + s = i + s * (2 * i + 1) by grind,
    Nat.add_mul_mod_self_left]

/-- The block of *Sums with cancellation*: exactly two selections of the weights `1, 1, 2, 4`
sum to `4`, namely `4` alone and the other three weights. -/
theorem cancellation_block :
    (allBoolLists 4).countP (fun sel =>
      decide ((List.zipWith (fun b w => b.toNat * w) sel [1, 1, 2, 4]).sum = 4)) = 2 ∧
    ((List.zipWith (fun b w => b.toNat * w) [false, false, false, true] [1, 1, 2, 4]).sum = 4) ∧
    ((List.zipWith (fun b w => b.toNat * w) [true, true, true, false] [1, 1, 2, 4]).sum = 4) := by
  decide

/-- Flipping the bit of the weight `4` turns the two selections into `0000` and `1111`. -/
theorem cancellation_flip (a b c d : Bool) :
    a.toNat + b.toNat + 2 * c.toNat + 4 * d.toNat = 4 ↔ (a = b ∧ b = c ∧ c = !d) := by
  revert a b c d
  decide

end OpenNotebook
