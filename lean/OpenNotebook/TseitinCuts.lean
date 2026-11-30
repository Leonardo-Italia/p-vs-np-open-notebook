import OpenNotebook.CarvingWidth

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

universe u v

abbrev XorLine (E : Type v) := (E → Prop) × Bool

def addXorLines {E : Type v} (left right : XorLine E) : XorLine E :=
  (symmetricDifference left.1 right.1, Bool.xor left.2 right.2)

/-- The Gaussian calculus on edge supports and Boolean charges. -/
inductive NarrowGaussianDerivable {V : Type u} {E : Type v}
    (narrow : (E → Prop) → Prop) (inputs : V → XorLine E) : XorLine E → Prop
  | zero (h : narrow (fun _ => False)) :
      NarrowGaussianDerivable narrow inputs ((fun _ => False), false)
  | input (v : V) (h : narrow (inputs v).1) :
      NarrowGaussianDerivable narrow inputs (inputs v)
  | add {p q : XorLine E} (left : NarrowGaussianDerivable narrow inputs p)
      (right : NarrowGaussianDerivable narrow inputs q) (h : narrow (addXorLines p q).1) :
      NarrowGaussianDerivable narrow inputs (addXorLines p q)

/-- A support-and-charge map preserving XOR translates the two calculi
in both directions and preserves the edge-width budget. -/
theorem narrowGaussianDerivable_iff_image {V : Type u} {E : Type v}
    {narrow : (E → Prop) → Prop} (line : (V → Prop) → XorLine E)
    (empty : line (fun _ => False) = ((fun _ => False), false))
    (preservesXor : ∀ A B, line (symmetricDifference A B) = addXorLines (line A) (line B))
    {result : XorLine E} :
    NarrowGaussianDerivable narrow (fun v => line (fun w => w = v)) result ↔
      ∃ A, NarrowXorDerivable (fun S => narrow (line S).1) A ∧ line A = result := by
  constructor
  · intro derivation
    induction derivation with
    | zero h =>
      refine ⟨fun _ => False, NarrowXorDerivable.zero ?_, empty⟩
      simpa only [empty] using h
    | input v h =>
      exact ⟨fun w => w = v, NarrowXorDerivable.singleton v h, rfl⟩
    | @add p q _ _ h ihLeft ihRight =>
      obtain ⟨A, hA, rfl⟩ := ihLeft
      obtain ⟨B, hB, rfl⟩ := ihRight
      refine ⟨symmetricDifference A B, NarrowXorDerivable.add hA hB ?_, preservesXor A B⟩
      simpa only [preservesXor] using h
  · rintro ⟨A, derivation, rfl⟩
    induction derivation with
    | zero h =>
      rw [empty]
      exact NarrowGaussianDerivable.zero (by simpa only [empty] using h)
    | singleton v h =>
      exact NarrowGaussianDerivable.input v h
    | @add A B _ _ h ihLeft ihRight =>
      rw [preservesXor]
      exact NarrowGaussianDerivable.add ihLeft ihRight (by simpa only [preservesXor] using h)

def edgeCut {V : Type u} {E : Type v} (ends : E → V × V) (A : V → Prop) : E → Prop :=
  symmetricDifference (fun e => A (ends e).1) (fun e => A (ends e).2)

/-- Connectivity in cut form. A set with no crossing edge is empty or full. -/
def CutConnected {V : Type u} {E : Type v} (ends : E → V × V) : Prop :=
  ∀ A : V → Prop, edgeCut ends A = (fun _ => False) →
    A = (fun _ => False) ∨ A = (fun _ => True)

theorem edgeCut_symmetricDifference {V : Type u} {E : Type v}
    (ends : E → V × V) (A B : V → Prop) :
    edgeCut ends (symmetricDifference A B) =
      symmetricDifference (edgeCut ends A) (edgeCut ends B) := by
  classical
  funext e
  apply propext
  by_cases aLeft : A (ends e).1 <;> by_cases aRight : A (ends e).2 <;>
    by_cases bLeft : B (ends e).1 <;> by_cases bRight : B (ends e).2 <;>
    simp [edgeCut, symmetricDifference, aLeft, aRight, bLeft, bRight]

def tseitinLine {V : Type u} {E : Type v}
    (ends : E → V × V) (charge : (V → Prop) → Bool) (A : V → Prop) : XorLine E :=
  (edgeCut ends A, charge A)

/-- With the published tree-or-tangle dichotomy supplied at this budget,
a connected odd-charge Tseitin contradiction has a narrow Gaussian
refutation exactly when it has a narrow read-once cut tree. -/
theorem tseitinRefutation_iff_partitionTree {V : Type u} {E : Type v}
    (ends : E → V × V) (charge : (V → Prop) → Bool)
    (connected : CutConnected ends) (emptyCharge : charge (fun _ => False) = false)
    (oddCharge : charge (fun _ => True) = true)
    (chargeXor : ∀ A B, charge (symmetricDifference A B) = Bool.xor (charge A) (charge B))
    (narrow : (E → Prop) → Prop)
    (duality : NarrowPartitionTree (fun A => narrow (edgeCut ends A)) (fun _ => True) ∨
      Nonempty (SmallCutOrientation (fun A => narrow (edgeCut ends A)))) :
    NarrowGaussianDerivable narrow (fun v => tseitinLine ends charge (fun w => w = v))
        ((fun _ => False), true) ↔
      NarrowPartitionTree (fun A => narrow (edgeCut ends A)) (fun _ => True) := by
  have emptyLine : tseitinLine ends charge (fun _ => False) = ((fun _ => False), false) := by
    apply Prod.ext
    · funext e
      apply propext
      simp [tseitinLine, edgeCut, symmetricDifference]
    · exact emptyCharge
  have fullLine : tseitinLine ends charge (fun _ => True) = ((fun _ => False), true) := by
    apply Prod.ext
    · funext e
      apply propext
      simp [tseitinLine, edgeCut, symmetricDifference]
    · exact oddCharge
  have lineXor : ∀ A B, tseitinLine ends charge (symmetricDifference A B) =
      addXorLines (tseitinLine ends charge A) (tseitinLine ends charge B) := by
    intro A B
    exact Prod.ext (edgeCut_symmetricDifference ends A B) (chargeXor A B)
  have translate := narrowGaussianDerivable_iff_image (narrow := narrow)
    (tseitinLine ends charge) emptyLine lineXor (result := ((fun _ => False), true))
  constructor
  · intro refutation
    obtain ⟨A, derivable, lineEq⟩ := translate.mp refutation
    have supportEq : edgeCut ends A = (fun _ => False) := congrArg Prod.fst lineEq
    have signEq : charge A = true := congrArg Prod.snd lineEq
    rcases connected A supportEq with hEmpty | hFull
    · rw [hEmpty, emptyCharge] at signEq
      contradiction
    · apply (narrowXorRefutation_iff_partitionTree duality).mp
      rw [hFull] at derivable
      exact derivable
  · intro tree
    exact translate.mpr ⟨fun _ => True, narrowPartitionTree_toXor tree, fullLine⟩

end OpenNotebook
