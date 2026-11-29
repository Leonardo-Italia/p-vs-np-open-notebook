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

end OpenNotebook
