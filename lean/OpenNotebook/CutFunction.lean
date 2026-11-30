import OpenNotebook.CutGraph

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

universe u v

noncomputable def cutIndicator (holds : Prop) : Nat :=
  @ite Nat holds (Classical.propDecidable holds) 1 0

theorem listedCutSize_cons {E : Type v} (e : E) (rest : List E) (support : E → Prop) :
    listedCutSize (e :: rest) support =
      cutIndicator (support e) + listedCutSize rest support := by
  classical
  by_cases present : support e
  · simp [listedCutSize, cutIndicator, present]
    omega
  · simp [listedCutSize, cutIndicator, present]

theorem listedEdgeCut_empty {V : Type u} {E : Type v}
    (ends : E → V × V) (edges : List E) :
    listedCutSize edges (edgeCut ends (fun _ => False)) = 0 := by
  simp [listedCutSize, edgeCut, symmetricDifference]

theorem listedEdgeCut_symmetric {V : Type u} {E : Type v}
    (ends : E → V × V) (edges : List E) (A : V → Prop) :
    listedCutSize edges (edgeCut ends (fun v => ¬ A v)) =
      listedCutSize edges (edgeCut ends A) := by
  classical
  have supportEq : edgeCut ends (fun v => ¬ A v) = edgeCut ends A := by
    funext e
    apply propext
    by_cases hLeft : A (ends e).1 <;> by_cases hRight : A (ends e).2 <;>
      simp [edgeCut, symmetricDifference, hLeft, hRight]
  rw [supportEq]

theorem listedEdgeCut_submodular {V : Type u} {E : Type v}
    (ends : E → V × V) (edges : List E) (A B : V → Prop) :
    listedCutSize edges (edgeCut ends (fun v => A v ∧ B v)) +
        listedCutSize edges (edgeCut ends (fun v => A v ∨ B v)) ≤
      listedCutSize edges (edgeCut ends A) + listedCutSize edges (edgeCut ends B) := by
  classical
  induction edges with
  | nil => simp [listedCutSize]
  | cons e rest ih =>
    have localBound :
        cutIndicator (edgeCut ends (fun v => A v ∧ B v) e) +
            cutIndicator (edgeCut ends (fun v => A v ∨ B v) e) ≤
          cutIndicator (edgeCut ends A e) + cutIndicator (edgeCut ends B e) := by
      by_cases aLeft : A (ends e).1 <;> by_cases aRight : A (ends e).2 <;>
        by_cases bLeft : B (ends e).1 <;> by_cases bRight : B (ends e).2 <;>
        simp [cutIndicator, edgeCut, symmetricDifference, aLeft, aRight, bLeft, bRight]
    simp only [listedCutSize_cons]
    omega

end OpenNotebook
