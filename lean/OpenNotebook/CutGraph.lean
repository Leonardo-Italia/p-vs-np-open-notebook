import OpenNotebook.TseitinCuts

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

universe u v

/-- Reachability along the undirected edges given by the endpoint map. -/
inductive EdgeReach {V : Type u} {E : Type v} (ends : E → V × V) (start : V) : V → Prop
  | refl : EdgeReach ends start start
  | step {x y : V} (preceding : EdgeReach ends start x) (e : E)
      (dir : ends e = (x, y) ∨ ends e = (y, x)) : EdgeReach ends start y

theorem cutConnected_of_reach {V : Type u} {E : Type v} {ends : E → V × V}
    (start : V) (reach : ∀ v, EdgeReach ends start v) : CutConnected ends := by
  classical
  intro A emptyCut
  have along : ∀ e, A (ends e).1 ↔ A (ends e).2 := by
    intro e
    have absent : ¬ edgeCut ends A e := by simp [emptyCut]
    constructor
    · intro left
      by_cases right : A (ends e).2
      · exact right
      · exact False.elim (absent (Or.inl ⟨left, right⟩))
    · intro right
      by_cases left : A (ends e).1
      · exact left
      · exact False.elim (absent (Or.inr ⟨right, left⟩))
  have invariant : ∀ {v}, EdgeReach ends start v → (A start ↔ A v) := by
    intro v path
    induction path with
    | refl => exact Iff.rfl
    | step _ e dir ih =>
      have localEq := along e
      rcases dir with forward | backward
      · rw [forward] at localEq
        exact ih.trans localEq
      · rw [backward] at localEq
        exact ih.trans localEq.symm
  by_cases present : A start
  · right
    funext v
    exact propext ⟨fun _ => True.intro, fun _ => (invariant (reach v)).mp present⟩
  · left
    funext v
    exact propext ⟨fun hv => present ((invariant (reach v)).mpr hv), False.elim⟩

/-- The parity of a finite list of charged vertices lying in a given set. -/
noncomputable def listedCharge {V : Type u} (charged : List V) (A : V → Prop) : Bool :=
  charged.foldr (fun v acc => Bool.xor (@decide (A v) (Classical.propDecidable (A v))) acc) false

theorem listedCharge_empty {V : Type u} (charged : List V) :
    listedCharge charged (fun _ => False) = false := by
  classical
  induction charged with
  | nil => rfl
  | cons v rest ih => simpa [listedCharge] using ih

theorem listedCharge_full {V : Type u} (charged : List V) :
    listedCharge charged (fun _ => True) = decide (charged.length % 2 = 1) := by
  classical
  induction charged with
  | nil => rfl
  | cons v rest ih =>
    change Bool.xor (@decide True (Classical.propDecidable True))
      (listedCharge rest (fun _ => True)) = decide ((rest.length + 1) % 2 = 1)
    rw [ih]
    have parity : rest.length % 2 = 0 ∨ rest.length % 2 = 1 := by omega
    rcases parity with even | odd
    · have next : (rest.length + 1) % 2 = 1 := by omega
      simp [even, next]
    · have next : (rest.length + 1) % 2 = 0 := by omega
      simp [odd, next]

theorem listedCharge_symmetricDifference {V : Type u} (charged : List V) (A B : V → Prop) :
    listedCharge charged (symmetricDifference A B) =
      Bool.xor (listedCharge charged A) (listedCharge charged B) := by
  classical
  induction charged with
  | nil => rfl
  | cons v rest ih =>
    have cons (S : V → Prop) :
        listedCharge (v :: rest) S =
          Bool.xor (@decide (S v) (Classical.propDecidable (S v))) (listedCharge rest S) := rfl
    rw [cons (symmetricDifference A B), cons A, cons B, ih]
    cases listedCharge rest A <;> cases listedCharge rest B <;>
      by_cases ha : A v <;> by_cases hb : B v <;> simp [symmetricDifference, ha, hb]

/-- The literal cut size from a list of the edges, with multiplicity if repeated. -/
noncomputable def listedCutSize {E : Type v} (edges : List E) (support : E → Prop) : Nat :=
  (edges.filter (fun e => @decide (support e) (Classical.propDecidable (support e)))).length

/-- The finite graph version uses reachability, a list of odd length for the
charged vertices, and the literal number of listed edges in a cut. -/
theorem finiteTseitinRefutation_iff_partitionTree {V : Type u} {E : Type v}
    (ends : E → V × V) (edges : List E) (charged : List V)
    (start : V) (reach : ∀ v, EdgeReach ends start v) (odd : charged.length % 2 = 1)
    (budget : Nat)
    (duality :
      NarrowPartitionTree (fun A => listedCutSize edges (edgeCut ends A) ≤ budget) (fun _ => True) ∨
      Nonempty (SmallCutOrientation (fun A => listedCutSize edges (edgeCut ends A) ≤ budget))) :
    NarrowGaussianDerivable (fun S => listedCutSize edges S ≤ budget)
        (fun v => tseitinLine ends (listedCharge charged) (fun w => w = v))
        ((fun _ => False), true) ↔
      NarrowPartitionTree (fun A => listedCutSize edges (edgeCut ends A) ≤ budget) (fun _ => True) := by
  exact tseitinRefutation_iff_partitionTree ends (listedCharge charged)
    (cutConnected_of_reach start reach) (listedCharge_empty charged)
    (by simp [listedCharge_full, odd]) (listedCharge_symmetricDifference charged)
    (fun S => listedCutSize edges S ≤ budget) duality

end OpenNotebook
