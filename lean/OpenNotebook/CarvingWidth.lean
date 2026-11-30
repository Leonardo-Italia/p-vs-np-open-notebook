import OpenNotebook.TangleXor

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

universe u

/-- A rooted cut tree. Each join combines disjoint sets of leaves, and every
represented cut fits the budget supplied by `narrow`. -/
inductive NarrowPartitionTree {V : Type u} (narrow : (V → Prop) → Prop) : (V → Prop) → Prop
  | leaf (v : V) (h : narrow (fun w => w = v)) :
      NarrowPartitionTree narrow (fun w => w = v)
  | join {A B : V → Prop} (left : NarrowPartitionTree narrow A)
      (right : NarrowPartitionTree narrow B) (disjoint : ∀ v, A v → ¬ B v)
      (h : narrow (fun v => A v ∨ B v)) :
      NarrowPartitionTree narrow (fun v => A v ∨ B v)

/-- The fields used from a tangle orienting all cuts within the budget. -/
structure SmallCutOrientation {V : Type u} (narrow : (V → Prop) → Prop) where
  small : (V → Prop) → Prop
  orient : ∀ {A}, narrow A → small A ∨ small (fun v => ¬ A v)
  noCover : ∀ {A B C}, small A → small B → small C → ¬ (∀ v, A v ∨ B v ∨ C v)
  noCoSingleton : ∀ v, ¬ small (fun w => w ≠ v)

/-- Adding disjoint subtrees yields a read-once XOR derivation within the same budget. -/
theorem narrowPartitionTree_toXor {V : Type u} {narrow : (V → Prop) → Prop}
    {A : V → Prop} (tree : NarrowPartitionTree narrow A) :
    NarrowXorDerivable narrow A := by
  induction tree with
  | leaf v h => exact NarrowXorDerivable.singleton v h
  | @join A B _ _ disjoint h ihA ihB =>
    have cutEq : symmetricDifference A B = (fun v => A v ∨ B v) := by
      funext v
      apply propext
      constructor
      · rintro (⟨ha, _⟩ | ⟨hb, _⟩)
        · exact Or.inl ha
        · exact Or.inr hb
      · rintro (ha | hb)
        · exact Or.inl ⟨ha, disjoint v ha⟩
        · exact Or.inr ⟨hb, fun ha => disjoint v ha hb⟩
    rw [← cutEq] at h ⊢
    exact NarrowXorDerivable.add ihA ihB h

/-- At a fixed cut budget, the published tree-or-tangle dichotomy implies the
equivalence between a narrow XOR refutation and a narrow read-once tree. -/
theorem narrowXorRefutation_iff_partitionTree {V : Type u}
    {narrow : (V → Prop) → Prop}
    (duality : NarrowPartitionTree narrow (fun _ => True) ∨ Nonempty (SmallCutOrientation narrow)) :
    NarrowXorDerivable narrow (fun _ => True) ↔ NarrowPartitionTree narrow (fun _ => True) := by
  constructor
  · intro refutation
    rcases duality with tree | oriented
    · exact tree
    · rcases oriented with ⟨tangle⟩
      exact False.elim
        (noNarrowXorRefutationOfTangle tangle.orient tangle.noCover tangle.noCoSingleton refutation)
  · exact narrowPartitionTree_toXor

end OpenNotebook
