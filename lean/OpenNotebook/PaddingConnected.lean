import OpenNotebook.PaddingCount

set_option autoImplicit false
set_option warningAsError true

/-!
# Padding preserves connectedness (Note 02, witness capacity)

The variable–clause incidence graph of a formula `f` (a list of index triples, as in
`PaddingCount`) has a node for every variable occurring in `f` and a node for every clause
position, and joins a variable to each clause position whose clause contains it.

`padded_connected` proves the remark of Note 02: if this graph is connected and `v` occurs in `f`,
the graph of the padded formula `f ++ padClauses n v m` is connected. The proof uses only that
every padding clause shares a variable with an earlier clause: `(v, aⱼ, bⱼ)` contains `v`, and
`(aⱼ, cⱼ, dⱼ)` contains `aⱼ`.
-/

namespace OpenNotebook.PaddingConnected

open OpenNotebook

abbrev Clause := Nat × Nat × Nat

/-- The variable `x` occurs in the clause `c`. -/
def Mem (x : Nat) (c : Clause) : Prop := x = c.1 ∨ x = c.2.1 ∨ x = c.2.2

/-- Nodes of an incidence graph: variables `.inl x` and clause positions `.inr i`. -/
abbrev Node := Nat ⊕ Nat

/-- The nodes of the incidence graph of `f`: its occurring variables and its clause positions. -/
def IsNode (f : List Clause) : Node → Prop
  | .inl x => ∃ c, c ∈ f ∧ Mem x c
  | .inr i => i < f.length

/-- Incidence: the variable `x` occurs in the clause at position `i`. -/
def Inc (f : List Clause) (x i : Nat) : Prop := ∃ h : i < f.length, Mem x f[i]

/-- The edges of the incidence graph join a variable and a clause position containing it. -/
def Adj (f : List Clause) : Node → Node → Prop
  | .inl x, .inr i => Inc f x i
  | .inr i, .inl x => Inc f x i
  | _, _ => False

/-- Paths in the incidence graph. -/
inductive Reach (f : List Clause) : Node → Node → Prop
  | refl (p : Node) : Reach f p p
  | step {p q r : Node} : Reach f p q → Adj f q r → Reach f p r

/-- The incidence graph is connected: any two of its nodes are joined by a path. -/
def Connected (f : List Clause) : Prop :=
  ∀ p q, IsNode f p → IsNode f q → Reach f p q

theorem adj_symm (f : List Clause) (p q : Node) (h : Adj f p q) : Adj f q p := by
  cases p <;> cases q <;> simp_all [Adj]

theorem reach_trans (f : List Clause) (p q r : Node) (h₁ : Reach f p q) (h₂ : Reach f q r) :
    Reach f p r := by
  induction h₂ with
  | refl => exact h₁
  | step _ hadj ih => exact Reach.step ih hadj

theorem reach_of_adj (f : List Clause) (p q : Node) (h : Adj f p q) : Reach f p q :=
  Reach.step (Reach.refl p) h

theorem reach_symm (f : List Clause) (p q : Node) (h : Reach f p q) : Reach f q p := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hadj ih =>
    exact reach_trans f _ _ _ (reach_of_adj f _ _ (adj_symm f _ _ hadj)) ih

/-! ## Appending clauses -/

theorem inc_append (f g : List Clause) (x i : Nat) (h : Inc f x i) : Inc (f ++ g) x i := by
  obtain ⟨hi, hm⟩ := h
  refine ⟨by simp only [List.length_append]; omega, ?_⟩
  rw [List.getElem_append_left hi]
  exact hm

theorem adj_append (f g : List Clause) (p q : Node) (h : Adj f p q) : Adj (f ++ g) p q := by
  cases p <;> cases q <;> simp only [Adj] at h ⊢
  · exact inc_append f g _ _ h
  · exact inc_append f g _ _ h

theorem reach_append (f g : List Clause) (p q : Node) (h : Reach f p q) : Reach (f ++ g) p q := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hadj ih => exact Reach.step ih (adj_append f g _ _ hadj)

theorem isNode_append (f g : List Clause) (p : Node) (h : IsNode f p) : IsNode (f ++ g) p := by
  cases p with
  | inl x =>
    obtain ⟨c, hc, hm⟩ := h
    exact ⟨c, List.mem_append_left g hc, hm⟩
  | inr i =>
    simp only [IsNode, List.length_append] at h ⊢
    omega

/-- The new clause position is adjacent to each variable of the new clause. -/
theorem inc_snoc (f : List Clause) (c : Clause) (x : Nat) (h : Mem x c) :
    Inc (f ++ [c]) x f.length := by
  refine ⟨by simp, ?_⟩
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
  exact h

/-- **One clause.** Appending a clause that shares a variable with a connected formula keeps the
incidence graph connected. -/
theorem connected_snoc (f : List Clause) (c : Clause) (hf : Connected f) (x₀ : Nat)
    (hx₀ : Mem x₀ c) (hnode : IsNode f (.inl x₀)) : Connected (f ++ [c]) := by
  have hub : ∀ p, IsNode (f ++ [c]) p → Reach (f ++ [c]) p (.inl x₀) := by
    have hnew : Reach (f ++ [c]) (.inr f.length) (.inl x₀) :=
      reach_of_adj _ _ _ (inc_snoc f c x₀ hx₀)
    intro p hp
    cases p with
    | inl x =>
      obtain ⟨d, hd, hm⟩ := hp
      rcases List.mem_append.mp hd with hd | hd
      · exact reach_append f [c] _ _ (hf _ _ ⟨d, hd, hm⟩ hnode)
      · rw [List.mem_singleton.mp hd] at hm
        exact reach_trans _ _ _ _ (reach_of_adj _ (.inl x) (.inr f.length) (inc_snoc f c x hm)) hnew
    | inr i =>
      simp only [IsNode, List.length_append, List.length_singleton] at hp
      rcases Nat.lt_or_ge i f.length with hi | hi
      · exact reach_append f [c] _ _ (hf _ _ hi hnode)
      · rw [show i = f.length by omega]
        exact hnew
  intro p q hp hq
  exact reach_trans _ _ _ _ (hub p hp) (reach_symm _ _ _ (hub q hq))

theorem isNode_padClauses (f : List Clause) (n v j : Nat) (h : IsNode f (.inl v)) :
    IsNode (f ++ padClauses n v j) (.inl v) :=
  isNode_append f _ _ h

/-- **Padding preserves connectedness.** If the incidence graph of `f` is connected and `v` occurs
in `f`, the incidence graph of the padded formula is connected. -/
theorem padded_connected (f : List Clause) (n v m : Nat) (hf : Connected f)
    (hv : IsNode f (.inl v)) : Connected (f ++ padClauses n v m) := by
  induction m with
  | zero => simpa [padClauses] using hf
  | succ j ih =>
    have e : f ++ padClauses n v (j + 1) =
        ((f ++ padClauses n v j) ++ [(v, n + 4 * j, n + 4 * j + 1)]) ++
          [(n + 4 * j, n + 4 * j + 2, n + 4 * j + 3)] := by
      simp [padClauses]
    rw [e]
    have h₁ := connected_snoc _ (v, n + 4 * j, n + 4 * j + 1) ih v (Or.inl rfl) (isNode_padClauses f n v j hv)
    refine connected_snoc _ _ h₁ (n + 4 * j) (Or.inl rfl) ?_
    exact ⟨(v, n + 4 * j, n + 4 * j + 1), List.mem_append_right _ (List.mem_singleton_self _),
      Or.inr (Or.inl rfl)⟩

/-- A nonempty formula has an occurring variable, at which the padding can be attached. -/
theorem exists_occurring (f : List Clause) (h : f ≠ []) : ∃ v, IsNode f (.inl v) := by
  cases f with
  | nil => exact absurd rfl h
  | cons c f => exact ⟨c.1, c, List.mem_cons_self, Or.inl rfl⟩

/-- Satisfiability and connectedness together: padding a connected formula at an occurring variable
`v < n` keeps a connected incidence graph and preserves satisfiability. -/
theorem padded_connected_satisfiable (n v m : Nat) (f : List Clause) (hf : InRange n f)
    (hv : v < n) (hc : Connected f) (hocc : IsNode f (.inl v)) :
    Connected (f ++ padClauses n v m) ∧
      (0 < satCount (n + 4 * m) (f ++ padClauses n v m) ↔ 0 < satCount n f) :=
  ⟨padded_connected f n v m hc hocc, padded_satisfiable n v m f hf hv⟩

end OpenNotebook.PaddingConnected
