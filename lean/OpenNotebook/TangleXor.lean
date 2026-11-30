import Lean

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

universe u

def symmetricDifference {V : Type u} (A B : V → Prop) (v : V) : Prop :=
  (A v ∧ ¬ B v) ∨ (B v ∧ ¬ A v)

/-- A derivation in which each intermediate vertex set defines a narrow cut. -/
inductive NarrowXorDerivable {V : Type u} (narrow : (V → Prop) → Prop) : (V → Prop) → Prop
  | zero (h : narrow (fun _ => False)) : NarrowXorDerivable narrow (fun _ => False)
  | singleton (v : V) (h : narrow (fun w => w = v)) :
      NarrowXorDerivable narrow (fun w => w = v)
  | add {A B : V → Prop} (left : NarrowXorDerivable narrow A)
      (right : NarrowXorDerivable narrow B) (h : narrow (symmetricDifference A B)) :
      NarrowXorDerivable narrow (symmetricDifference A B)

/-- The tangle axioms keep every narrow XOR line on its chosen small side. -/
theorem noNarrowXorRefutationOfTangle {V : Type u} {narrow small : (V → Prop) → Prop}
    (orient : ∀ {A}, narrow A → small A ∨ small (fun v => ¬ A v))
    (noCover : ∀ {A B C}, small A → small B → small C → ¬ (∀ v, A v ∨ B v ∨ C v))
    (noCoSingleton : ∀ v, ¬ small (fun w => w ≠ v)) :
    ¬ NarrowXorDerivable narrow (fun _ => True) := by
  classical
  have invariant : ∀ {A}, NarrowXorDerivable narrow A → small A := by
    intro A derivation
    induction derivation with
    | zero h =>
      rcases orient h with hSmall | hLarge
      · exact hSmall
      · exact False.elim (noCover hLarge hLarge hLarge (fun _ => Or.inl (fun x => x)))
    | singleton v h =>
      rcases orient h with hSmall | hLarge
      · exact hSmall
      · exact False.elim (noCoSingleton v hLarge)
    | @add A B _ _ h ihA ihB =>
      rcases orient h with hSmall | hLarge
      · exact hSmall
      · refine False.elim (noCover ihA ihB hLarge ?_)
        intro v
        by_cases hA : A v
        · exact Or.inl hA
        by_cases hB : B v
        · exact Or.inr (Or.inl hB)
        refine Or.inr (Or.inr ?_)
        rintro (⟨hA', _⟩ | ⟨hB', _⟩)
        · exact hA hA'
        · exact hB hB'
  intro refutation
  have wholeSmall := invariant refutation
  exact noCover wholeSmall wholeSmall wholeSmall (fun _ => Or.inl True.intro)

end OpenNotebook
