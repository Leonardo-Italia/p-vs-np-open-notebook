import OpenNotebook.CarryCounting
import OpenNotebook.PinBlocks

set_option autoImplicit false
set_option warningAsError true

/-!
# Odd fibers of a linear system over 𝔽₂ (Note 13, *an elementary linear obstruction*)

A system `Lx + My = b` over `𝔽₂` with pins `x` of length `k` and hidden variables `y` of length `m`
is a list of equations `(α, β, γ)`, read `α · x + β · y = γ`. The fiber of `x` is the number of
`y` solving the system.

* `fiber_eq_kernel`: every nonempty fiber has the size of the solution set of the homogeneous
  system `My = 0`, and `kernel_pow_two` shows that this size is a power of two;
* `feasible_affine`: the pins with a nonempty fiber are closed under `x₁ + x₂ + x₃`;
* `odd_affine`: so are the pins with an odd fiber: the odd-fiber support is empty or affine;
* `three_point`: hence no system, with any number of hidden variables, has odd fibers exactly at
  the pins `01, 10, 00`;
* `pinCount_B`, `no_linear_B`: these are the restrictions, once each, of the three witnesses of the
  cycle `B` to its selector bits at the columns `2, 4`, so no such system has the fiber parities of
  `B` at these two pins.
-/

namespace OpenNotebook.OddFibers

open OpenNotebook

/-- The dot product over `𝔽₂`. -/
def dot : List Bool → List Bool → Bool
  | a :: as, b :: bs => (a && b) ^^ dot as bs
  | _, _ => false

/-- Coordinatewise sum over `𝔽₂`. -/
def vadd (u v : List Bool) : List Bool := List.zipWith (fun a b => a ^^ b) u v

/-- An equation `α · x + β · y = γ`. -/
abbrev Equation := List Bool × List Bool × Bool

def Solves (x y : List Bool) (e : Equation) : Bool := (dot e.1 x ^^ dot e.2.1 y) == e.2.2

def SysSat (S : List Equation) (x y : List Bool) : Bool := S.all (Solves x y)

/-- The homogeneous system `My = 0`. -/
def Homog (S : List Equation) (z : List Bool) : Bool := S.all (fun e => dot e.2.1 z == false)

/-- The number of hidden assignments solving the system at the pins `x`. -/
def fiber (S : List Equation) (m : Nat) (x : List Bool) : Nat :=
  (allBoolLists m).countP (SysSat S x)

/-- The number of solutions of the homogeneous system. -/
def kernel (S : List Equation) (m : Nat) : Nat := (allBoolLists m).countP (Homog S)

/-! ## Linearity -/

theorem length_vadd (u v : List Bool) (h : u.length = v.length) : (vadd u v).length = u.length := by
  simp [vadd, List.length_zipWith, h]

theorem dot_vadd (α u v : List Bool) (h : u.length = v.length) :
    dot α (vadd u v) = (dot α u ^^ dot α v) := by
  induction α generalizing u v with
  | nil => cases u <;> cases v <;> rfl
  | cons a as ih =>
    cases u with
    | nil => cases v <;> simp_all [vadd, dot]
    | cons x xs =>
      cases v with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        have := ih xs ys h
        simp only [vadd, List.zipWith_cons_cons, dot] at this ⊢
        rw [this]
        cases a <;> cases x <;> cases y <;> simp

theorem vadd_cons (a b : Bool) (u v : List Bool) : vadd (a :: u) (b :: v) = (a ^^ b) :: vadd u v :=
  rfl

/-! ## Translation is a bijection of the cube -/

theorem countP_pairs {α : Type} (L : List (List α)) (a b : α) (p : List α → Bool) :
    (L.flatMap (fun l => [a :: l, b :: l])).countP p =
      L.countP (fun l => p (a :: l)) + L.countP (fun l => p (b :: l)) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [List.flatMap_cons, List.countP_append, ih, List.countP_cons, List.countP_nil]
    omega

/-- Adding a fixed vector permutes the cube. -/
theorem countP_translate (m : Nat) (c : List Bool) (hc : c.length = m) (p : List Bool → Bool) :
    (allBoolLists m).countP (fun y => p (vadd y c)) = (allBoolLists m).countP p := by
  induction m generalizing c p with
  | zero =>
    cases c with
    | nil => rfl
    | cons _ _ => simp at hc
  | succ m ih =>
    cases c with
    | nil => simp at hc
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hc
      simp only [allBoolLists, countP_pairs, vadd_cons]
      rw [ih cs hc (fun l => p ((false ^^ c) :: l)), ih cs hc (fun l => p ((true ^^ c) :: l))]
      cases c
      · rfl
      · simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]
        omega

theorem mem_all_length (m : Nat) (y : List Bool) (h : y ∈ allBoolLists m) : y.length = m :=
  (mem_allBoolLists m y).1 h

/-! ## Fibers -/

theorem solves_shift (S : List Equation) (x y₀ y : List Bool) (h₀ : SysSat S x y₀ = true)
    (hl : y.length = y₀.length) : SysSat S x y = Homog S (vadd y y₀) := by
  unfold SysSat Homog at *
  rw [List.all_eq_true] at h₀
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  constructor
  · intro h e he
    have h1 := h e he
    have h2 := h₀ e he
    simp only [Solves, beq_iff_eq] at h1 h2 ⊢
    rw [dot_vadd _ _ _ hl]
    revert h1 h2
    cases dot e.1 x <;> cases dot e.2.1 y <;> cases dot e.2.1 y₀ <;> cases e.2.2 <;> simp
  · intro h e he
    have h1 := h e he
    have h2 := h₀ e he
    simp only [Solves, beq_iff_eq] at h1 h2 ⊢
    rw [dot_vadd _ _ _ hl] at h1
    revert h1 h2
    cases dot e.1 x <;> cases dot e.2.1 y <;> cases dot e.2.1 y₀ <;> cases e.2.2 <;> simp

/-- **Nonempty fibers have the size of the kernel.** -/
theorem fiber_eq_kernel (S : List Equation) (m : Nat) (x : List Bool) (h : 0 < fiber S m x) :
    fiber S m x = kernel S m := by
  obtain ⟨y₀, hy₀, h₀⟩ := List.countP_pos_iff.1 h
  have hl₀ := mem_all_length m y₀ hy₀
  unfold fiber kernel
  rw [List.countP_congr (fun y hy => by
      rw [solves_shift S x y₀ y h₀ (by rw [mem_all_length m y hy, hl₀])])]
  exact countP_translate m y₀ hl₀ (Homog S)

theorem solves_sum (S : List Equation) (x₁ x₂ x₃ y₁ y₂ y₃ : List Bool)
    (hx₁ : x₁.length = x₂.length) (hx₂ : x₂.length = x₃.length)
    (hy₁ : y₁.length = y₂.length) (hy₂ : y₂.length = y₃.length)
    (h₁ : SysSat S x₁ y₁ = true) (h₂ : SysSat S x₂ y₂ = true) (h₃ : SysSat S x₃ y₃ = true) :
    SysSat S (vadd (vadd x₁ x₂) x₃) (vadd (vadd y₁ y₂) y₃) = true := by
  unfold SysSat at *
  rw [List.all_eq_true] at *
  intro e he
  have e₁ := h₁ e he
  have e₂ := h₂ e he
  have e₃ := h₃ e he
  simp only [Solves, beq_iff_eq] at e₁ e₂ e₃ ⊢
  rw [dot_vadd _ _ _ (by rw [length_vadd _ _ hx₁]; exact hx₁.trans hx₂), dot_vadd _ _ _ hx₁,
    dot_vadd _ _ _ (by rw [length_vadd _ _ hy₁]; exact hy₁.trans hy₂), dot_vadd _ _ _ hy₁]
  revert e₁ e₂ e₃
  cases dot e.1 x₁ <;> cases dot e.1 x₂ <;> cases dot e.1 x₃ <;> cases dot e.2.1 y₁ <;>
    cases dot e.2.1 y₂ <;> cases dot e.2.1 y₃ <;> cases e.2.2 <;> simp

/-- **Feasible pins form an affine set.** -/
theorem feasible_affine (S : List Equation) (m : Nat) (x₁ x₂ x₃ : List Bool)
    (hx₁ : x₁.length = x₂.length) (hx₂ : x₂.length = x₃.length)
    (h₁ : 0 < fiber S m x₁) (h₂ : 0 < fiber S m x₂) (h₃ : 0 < fiber S m x₃) :
    0 < fiber S m (vadd (vadd x₁ x₂) x₃) := by
  obtain ⟨y₁, hm₁, s₁⟩ := List.countP_pos_iff.1 h₁
  obtain ⟨y₂, hm₂, s₂⟩ := List.countP_pos_iff.1 h₂
  obtain ⟨y₃, hm₃, s₃⟩ := List.countP_pos_iff.1 h₃
  have l₁ := mem_all_length m _ hm₁
  have l₂ := mem_all_length m _ hm₂
  have l₃ := mem_all_length m _ hm₃
  refine List.countP_pos_iff.2 ⟨vadd (vadd y₁ y₂) y₃, ?_, solves_sum S x₁ x₂ x₃ y₁ y₂ y₃ hx₁ hx₂
    (l₁.trans l₂.symm) (l₂.trans l₃.symm) s₁ s₂ s₃⟩
  apply (mem_allBoolLists m _).2
  rw [length_vadd _ _ (by rw [length_vadd _ _ (l₁.trans l₂.symm)]; exact l₁.trans l₃.symm),
    length_vadd _ _ (l₁.trans l₂.symm), l₁]

/-- **The odd-fiber support is empty or affine.** -/
theorem odd_affine (S : List Equation) (m : Nat) (x₁ x₂ x₃ : List Bool)
    (hx₁ : x₁.length = x₂.length) (hx₂ : x₂.length = x₃.length)
    (h₁ : fiber S m x₁ % 2 = 1) (h₂ : fiber S m x₂ % 2 = 1) (h₃ : fiber S m x₃ % 2 = 1) :
    fiber S m (vadd (vadd x₁ x₂) x₃) % 2 = 1 := by
  have p₁ : 0 < fiber S m x₁ := by omega
  have p₂ : 0 < fiber S m x₂ := by omega
  have p₃ : 0 < fiber S m x₃ := by omega
  have p := feasible_affine S m x₁ x₂ x₃ hx₁ hx₂ p₁ p₂ p₃
  rw [fiber_eq_kernel S m _ p, ← fiber_eq_kernel S m _ p₁]
  exact h₁

/-! ## The kernel is a power of two -/

theorem length_all (m : Nat) : (allBoolLists m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [allBoolLists]
    rw [length_flatMap_two, ih, Nat.pow_succ]
    omega
where
  length_flatMap_two (L : List (List Bool)) :
      (L.flatMap (fun l => [false :: l, true :: l])).length = 2 * L.length := by
    induction L with
    | nil => rfl
    | cons l L ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; omega

theorem homog_vadd (S : List Equation) (u v : List Bool) (h : u.length = v.length)
    (hu : Homog S u = true) : Homog S (vadd v u) = Homog S v := by
  unfold Homog at *
  rw [List.all_eq_true] at hu
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  constructor
  · intro hv e he
    have h1 := hv e he
    have h2 := hu e he
    simp only [beq_iff_eq] at h1 h2 ⊢
    rw [dot_vadd _ _ _ h.symm, h2] at h1
    simpa using h1
  · intro hv e he
    have h1 := hv e he
    have h2 := hu e he
    simp only [beq_iff_eq] at h1 h2 ⊢
    rw [dot_vadd _ _ _ h.symm, h1, h2]
    rfl

/-- Adding one equation keeps the kernel or halves it. -/
theorem kernel_cons (S : List Equation) (e : Equation) (m : Nat) :
    kernel (e :: S) m = kernel S m ∨ 2 * kernel (e :: S) m = kernel S m := by
  unfold kernel
  have split : (allBoolLists m).countP (Homog S) =
      (allBoolLists m).countP (Homog (e :: S)) +
        (allBoolLists m).countP (fun z => Homog S z && dot e.2.1 z) := by
    have : ∀ L : List (List Bool), L.countP (Homog S) = L.countP (Homog (e :: S)) +
        L.countP (fun z => Homog S z && dot e.2.1 z) := by
      intro L
      induction L with
      | nil => rfl
      | cons z L ih =>
        have hc : Homog (e :: S) z = ((dot e.2.1 z == false) && Homog S z) := rfl
        simp only [List.countP_cons, ih, hc]
        cases Homog S z <;> cases dot e.2.1 z <;> simp <;> omega
    exact this _
  by_cases hz : ∃ z ∈ allBoolLists m, (Homog S z && dot e.2.1 z) = true
  · obtain ⟨z₀, hm, hz₀⟩ := hz
    simp only [Bool.and_eq_true] at hz₀
    have hl := mem_all_length m z₀ hm
    have hs : (allBoolLists m).countP (fun z => Homog S z && dot e.2.1 z) =
        (allBoolLists m).countP (Homog (e :: S)) := by
      rw [← countP_translate m z₀ hl]
      apply List.countP_congr
      intro y hy
      have hly := mem_all_length m y hy
      rw [homog_vadd S z₀ y (by rw [hl, hly]) hz₀.1, dot_vadd _ _ _ (by rw [hly, hl]), hz₀.2]
      simp only [Homog, List.all_cons, Bool.and_eq_true, beq_iff_eq]
      cases dot e.2.1 y <;> simp
    right
    omega
  · have hs : (allBoolLists m).countP (fun z => Homog S z && dot e.2.1 z) = 0 :=
      List.countP_eq_zero.2 (fun z hz' h => hz ⟨z, hz', h⟩)
    left
    omega

/-- **The kernel is a power of two.** -/
theorem kernel_pow_two (S : List Equation) (m : Nat) : ∃ d, d ≤ m ∧ kernel S m = 2 ^ d := by
  induction S with
  | nil =>
    refine ⟨m, Nat.le_refl m, ?_⟩
    unfold kernel Homog
    rw [← length_all m]
    simp
  | cons e S ih =>
    obtain ⟨d, hd, hk⟩ := ih
    rcases kernel_cons S e m with h | h
    · exact ⟨d, hd, h.trans hk⟩
    · rw [hk] at h
      cases d with
      | zero => simp at h; omega
      | succ d =>
        refine ⟨d, by omega, ?_⟩
        rw [Nat.pow_succ] at h
        omega

/-! ## The three-point support -/

/-- **No linear system has odd fibers exactly at `01, 10, 00`.** -/
theorem three_point (S : List Equation) (m : Nat) :
    ¬ (∀ x, x.length = 2 →
      (fiber S m x % 2 = 1 ↔ (x = [false, true] ∨ x = [true, false] ∨ x = [false, false]))) := by
  intro h
  have h₁ := (h [false, true] rfl).2 (Or.inl rfl)
  have h₂ := (h [true, false] rfl).2 (Or.inr (Or.inl rfl))
  have h₃ := (h [false, false] rfl).2 (Or.inr (Or.inr rfl))
  have := odd_affine S m [false, true] [true, false] [false, false] rfl rfl h₁ h₂ h₃
  have h₄ := (h (vadd (vadd [false, true] [true, false]) [false, false]) rfl).1 this
  simp [vadd] at h₄

/-! ## The cycle `B` -/

open OpenNotebook.PinBlocks in
/-- The number of witnesses of the cycle `B` closed alone whose selector bits at the columns `2, 4`
are `u, v`: those with the closing edge unselected, then those with it selected. -/
def pinCount (u v : Bool) : Nat :=
  (allBoolLists 11).countP (fun bits => decide (selWeight (edgeWeights pathB) bits = target 12 ∧
    [2, 4].map (outBit pathB bits) = [u, v])) +
  (allBoolLists 11).countP (fun bits =>
    decide (selWeight (edgeWeights pathB) bits + (2 ^ 11 + 2 ^ 0) = target 12 ∧
      [2, 4].map (outBit pathB bits) = [u, v]))

theorem pinCount_B : pinCount false true = 1 ∧ pinCount true false = 1 ∧
    pinCount false false = 1 ∧ pinCount true true = 0 := by
  decide +kernel

/-- **No linear description of `B`.** No system over `𝔽₂`, with any number of hidden variables,
has at every pin setting `(u, v)` a fiber of the parity of the witnesses of `B` restricting to it. -/
theorem no_linear_B (S : List Equation) (m : Nat) :
    ¬ (∀ u v : Bool, fiber S m [u, v] % 2 = pinCount u v % 2) := by
  intro h
  apply three_point S m
  intro x hx
  match x, hx with
  | [u, v], _ =>
    rw [h u v]
    obtain ⟨h1, h2, h3, h4⟩ := pinCount_B
    cases u <;> cases v <;> simp [h1, h2, h3, h4]

end OpenNotebook.OddFibers
