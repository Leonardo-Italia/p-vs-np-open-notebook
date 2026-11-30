import Lean

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

/-- The parity quotient identity after clearing the denominator. For signs with
σ² = 1, the left side is 16 times the Boolean residual of the affine quotient
q = (2 + σ - (a + b + c)) / 4. -/
theorem tseitinQuotientIdentity
    {R : Type} [Lean.Grind.CommRing R] (a b c σ : R) (hσ : σ * σ = 1) :
    let s := a + b + c
    (2 + σ - s) * (σ - s - 2) =
      2 * s * (a * b * c - σ) +
        (1 - 2 * b * c) * (a * a - 1) +
        (1 - 2 * a * c) * (b * b - 1) +
        (1 - 2 * a * b) * (c * c - 1) := by
  dsimp
  grind

/-- The same residual as a sum of three split parity equations and sign axioms.
Each split parity equation has degree two. -/
theorem tseitinQuotientSplit
    {R : Type} [Lean.Grind.CommRing R] (a b c σ : R) (hσ : σ * σ = 1) :
    let s := a + b + c
    (2 + σ - s) * (σ - s - 2) =
      (a * a - 1) + (b * b - 1) + (c * c - 1) +
        2 * ((b * c - σ * a) + (a * c - σ * b) + (a * b - σ * c)) := by
  dsimp
  grind

/-- Combining two signed XOR lines introduces one square in the Boolean quotient. -/
theorem xorSquareIdentity
    {R : Type} [Lean.Grind.CommRing R] (u v w : R)
    (hu : u * u = 1) (hv : v * v = 1) (hw : w = u * v) :
    4 * ((1 - u) + (1 - v) - (1 - w)) = (1 - u - v + w) * (1 - u - v + w) := by
  subst w
  grind

end OpenNotebook
