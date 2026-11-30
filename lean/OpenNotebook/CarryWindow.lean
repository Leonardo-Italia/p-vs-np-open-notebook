import Lean

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

/-- The signed value of least-significant-first column residuals. -/
def weightedColumns {R : Type} [Lean.Grind.CommRing R] : List R → R
  | [] => 0
  | column :: rest => column + 2 * weightedColumns rest

/-- The two positive-slack identities for a carry defined by a weighted suffix.
Each column residual is its selected count minus its target bit. -/
theorem carryWindowIdentities {R : Type} [Lean.Grind.CommRing R] (low high : List R) :
    let scale := (2 : R) ^ low.length
    let carry := -weightedColumns high
    let residual := weightedColumns (low ++ high)
    (scale * (carry + 1) + residual = 1 + weightedColumns (low.map (fun x => x + 1))) ∧
    (scale * (2 - carry) - residual = 2 + weightedColumns (low.map (fun x => 2 - x))) := by
  induction low with
  | nil =>
    simp only [List.length_nil, Lean.Grind.Semiring.pow_zero, List.nil_append, List.map_nil,
      weightedColumns]
    grind
  | cons column low ih =>
    simp only [List.length_cons, Lean.Grind.Semiring.pow_succ, List.cons_append, List.map_cons,
      weightedColumns] at *
    grind

end OpenNotebook
