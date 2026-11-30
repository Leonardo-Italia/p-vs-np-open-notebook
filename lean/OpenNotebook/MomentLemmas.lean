import Lean

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

open Std Lean.Grind

section

variable {R : Type} [CommRing R] [LE R] [LT R]
    [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

attribute [local instance] Ring.intCast

/-- Zero squared expectation forces the mixed moment to vanish. The premise
is positivity for all two-term linear combinations after the zero square
term is dropped. -/
theorem mixedMoment_eq_zero (mixed variance : R) (nonnegative : 0 ≤ variance)
    (test : ∀ a b : R, 0 ≤ 2 * a * b * mixed + b * b * variance) : mixed = 0 := by
  by_cases zero : mixed = 0
  · exact zero
  · have sq : 0 < mixed * mixed := by
      simpa only [Semiring.pow_two] using OrderedRing.sq_pos zero
    have one : (0 : R) < 1 := OrderedRing.zero_lt_one
    have positive : 0 < variance + 2 := by grind
    have positiveProduct := OrderedRing.mul_pos sq positive
    have nonnegativeTest := test (-(variance + 1)) mixed
    have bad : 2 * (-(variance + 1)) * mixed * mixed + mixed * mixed * variance =
        -(mixed * mixed * (variance + 2)) := by grind
    rw [bad] at nonnegativeTest
    grind

/-- An integer row with positive mass inside the two strict carry windows
has carry zero or one. The inequalities are the weighted window certificates. -/
theorem integerCarryOfPositiveRow (v : Int) (scale mass : R)
    (scaleNonnegative : 0 ≤ scale) (positiveMass : 0 < mass)
    (lower : mass ≤ scale * ((v + 1 : Int) : R) * mass)
    (upper : 2 * mass ≤ scale * ((2 - v : Int) : R) * mass) :
    v = 0 ∨ v = 1 := by
  have massNonnegative : 0 ≤ mass := Preorder.le_of_lt positiveMass
  by_cases below : v ≤ -1
  · have nonpositive : ((v + 1 : Int) : R) ≤ 0 :=
      OrderedRing.nonpos_intCast_of_nonpos _ (by omega)
    have first := OrderedRing.mul_nonpos_of_nonneg_of_nonpos scaleNonnegative nonpositive
    have second := OrderedRing.mul_nonpos_of_nonpos_of_nonneg first massNonnegative
    grind
  · by_cases above : 2 ≤ v
    · have nonpositive : ((2 - v : Int) : R) ≤ 0 :=
        OrderedRing.nonpos_intCast_of_nonpos _ (by omega)
      have first := OrderedRing.mul_nonpos_of_nonneg_of_nonpos scaleNonnegative nonpositive
      have second := OrderedRing.mul_nonpos_of_nonpos_of_nonneg first massNonnegative
      have one : (0 : R) < 1 := OrderedRing.zero_lt_one
      have two : (0 : R) < 2 := by grind
      have product := OrderedRing.mul_pos two positiveMass
      grind
    · omega

end

/-- The identity used when reducing products of Boolean row indicators. -/
theorem productBooleanResidual {R : Type} [CommRing R] (p q : R) :
    (p * q) * (p * q) - p * q =
      (p * p) * (q * q - q) + (p * p - p) * q := by
  grind

end OpenNotebook
