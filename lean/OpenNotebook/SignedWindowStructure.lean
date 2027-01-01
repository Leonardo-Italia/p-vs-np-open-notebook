import OpenNotebook.SignedWindows
import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# Connected systems recovered from weights (Note 21, Section 2)

The rows of Section 2 are those of `SignedWindows`: on a cycle of `r` rows, row `i` reads
`x_i, x_{i+1}, x_{i+2}` and its pivot `z_i`, with mask `m_i` and charge `b_i`. This module proves
the finite and combinatorial claims of the section.

* `row_linear_form` and `realization`: equation (1) is
  `s₀x_i + s₁x_{i+1} + s₂x_{i+2} + z_i = b_i - |m_i|₁ (mod 3)` with `s_j = (-1)^{m_{ij}}`, and
  holds exactly when some trit `a_i` solves the two compiled triples
  `s₀x_i + s₁x_{i+1} - a_i = 0` and `a_i + s₂x_{i+2} + z_i = b_i - |m_i|₁`.
  `field_solution`: every binary `x` extends to field values `a, z`.
* `occurrences`: with the second triple used twice, each `x` occurs four times, each `z` twice
  and each `a` three times.
* `coef` is the coefficient of `x_j` in row `k` of (1); `row_sum` checks it against the row.
  `coef_ne_zero_iff`: the column of `x_j` has nonzero entries exactly at the rows `j, j-1, j-2`.
  `circuit_dependent` and `circuit_minimal`: each `x_j` with the three basis columns `z_k` of those
  rows is a minimal dependence over `𝔽₃`. `not_parallel_x`, `not_parallel_z` and `column_nonzero`:
  no column of an `x` is zero or parallel to another column.
* `circuits_connected`: a two-coloring of the columns that is constant on every such circuit is
  constant, so every nontrivial partition splits a minimal dependence.
* `meet_twice`: two free bits `x_j, x_k` occur together in two pivot rows exactly when they are
  consecutive on the cycle, so the graph of Section 1 is the cycle.
* `frontier_width`: processing the free bits in cycle order, at most four processed bits are still
  needed by a row meeting the suffix, and four are needed after four insertions: `u = 4`.

Indices are below `r`; "`j` occurs in row `k`" is the linear condition `InRow r j k`, equivalent to
`j ∈ {k, k+1 mod r, k+2 mod r}` by `inRow_iff`.
-/

namespace OpenNotebook.SignedWindowStructure

open OpenNotebook OpenNotebook.SignedWindows

/-! ## The row equation and its physical realization -/

/-- `(-1)^m` for a mask bit `m`. -/
def sgn (mb : Bool) : Int := if mb then -1 else 1

/-- The number `|m|₁` of set bits of a three-bit mask. -/
def weight (m : Nat) : Nat := (maskBit m 0).toNat + (maskBit m 1).toNat + (maskBit m 2).toNat

/-- **Equation (1) in linear form.** -/
theorem row_linear_form (b m : Nat) (x₀ x₁ x₂ z : Bool) :
    rowEq ⟨b, m⟩ x₀ x₁ x₂ z = true ↔
      (sgn (maskBit m 2) * x₀.toNat + sgn (maskBit m 1) * x₁.toNat +
        sgn (maskBit m 0) * x₂.toNat + z.toNat - ((b : Int) - weight m)) % 3 = 0 := by
  unfold rowEq weight
  generalize maskBit m 0 = p₀
  generalize maskBit m 1 = p₁
  generalize maskBit m 2 = p₂
  cases p₀ <;> cases p₁ <;> cases p₂ <;> cases x₀ <;> cases x₁ <;> cases x₂ <;> cases z <;>
    simp [lit, sgn] <;> omega

/-- **Physical realization.** Equation (1) holds exactly when some trit `a` solves the two
compiled triples. -/
theorem realization (b m : Nat) (x₀ x₁ x₂ z : Bool) :
    rowEq ⟨b, m⟩ x₀ x₁ x₂ z = true ↔ ∃ a : Int, 0 ≤ a ∧ a < 3 ∧
      (sgn (maskBit m 2) * x₀.toNat + sgn (maskBit m 1) * x₁.toNat - a) % 3 = 0 ∧
      (a + sgn (maskBit m 0) * x₂.toNat + z.toNat - ((b : Int) - weight m)) % 3 = 0 := by
  rw [row_linear_form]
  generalize sgn (maskBit m 2) * (x₀.toNat : Int) = A
  generalize sgn (maskBit m 1) * (x₁.toNat : Int) = B
  generalize sgn (maskBit m 0) * (x₂.toNat : Int) = C
  constructor
  · intro h
    exact ⟨(A + B) % 3, by omega, by omega, by omega, by omega⟩
  · rintro ⟨a, _, _, h₁, h₂⟩
    omega

/-- **Field solutions.** Every binary `x` extends to field values: a trit `a` and a trit `z` solving
both compiled triples. -/
theorem field_solution (b m : Nat) (x₀ x₁ x₂ : Bool) : ∃ a z : Int, 0 ≤ a ∧ a < 3 ∧ 0 ≤ z ∧ z < 3 ∧
    (sgn (maskBit m 2) * x₀.toNat + sgn (maskBit m 1) * x₁.toNat - a) % 3 = 0 ∧
    (a + sgn (maskBit m 0) * x₂.toNat + z - ((b : Int) - weight m)) % 3 = 0 := by
  generalize sgn (maskBit m 2) * (x₀.toNat : Int) = A
  generalize sgn (maskBit m 1) * (x₁.toNat : Int) = B
  generalize sgn (maskBit m 0) * (x₂.toNat : Int) = C
  exact ⟨(A + B) % 3, ((b : Int) - weight m - (A + B) % 3 - C) % 3,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## Cyclic indices -/

/-- `j` occurs in row `k`: `j ∈ {k, k+1, k+2}` modulo `r`, for `j, k < r`. -/
def InRow (r j k : Nat) : Prop :=
  j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j + r = k + 1 ∨ j + r = k + 2

instance (r j k : Nat) : Decidable (InRow r j k) := by unfold InRow; infer_instance

theorem mod_char (r i c j : Nat) (hi : i < r) (hc : c < r) (hj : j < r) :
    (i + c) % r = j ↔ (i + c = j ∨ i + c = j + r) := by
  by_cases h : i + c < r
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem inRow_iff (r j k : Nat) (hr : 3 ≤ r) (hj : j < r) (hk : k < r) :
    InRow r j k ↔ j = k ∨ j = (k + 1) % r ∨ j = (k + 2) % r := by
  have h1 := mod_char r k 1 j hk (by omega) hj
  have h2 := mod_char r k 2 j hk (by omega) hj
  unfold InRow
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (h1.2 (Or.inl h.symm)).symm)
    · exact Or.inr (Or.inr (h2.2 (Or.inl h.symm)).symm)
    · exact Or.inr (Or.inl (h1.2 (Or.inr (by omega))).symm)
    · exact Or.inr (Or.inr (h2.2 (Or.inr (by omega))).symm)
  · intro h
    rcases h with h | h | h
    · exact Or.inl h
    · rcases h1.1 h.symm with e | e <;> omega
    · rcases h2.1 h.symm with e | e <;> omega

/-! ## Occurrences in the compiled triples -/

/-- The variables of the compiled system. -/
inductive Var
  | x (i : Nat)
  | z (i : Nat)
  | a (i : Nat)
  deriving DecidableEq

/-- The compiled triples of row `i`: the first triple once and the second twice. -/
def rowTriples (r i : Nat) : List (List Var) :=
  [[.x i, .x ((i + 1) % r), .a i], [.a i, .x ((i + 2) % r), .z i], [.a i, .x ((i + 2) % r), .z i]]

def triples (r : Nat) : List (List Var) := (List.range r).flatMap (rowTriples r)

theorem count_shift (r c j : Nat) (hc : c < r) (hj : j < r) :
    (List.range r).countP (fun i => decide ((i + c) % r = j)) = 1 := by
  have e : (List.range r).countP (fun i => decide ((i + c) % r = j)) =
      (List.range r).countP (fun i => decide (i + c = j ∨ i + c = j + r)) := by
    apply List.countP_congr
    intro i hi
    rw [List.mem_range] at hi
    simp only [decide_eq_true_eq]
    exact mod_char r i c j hi hc hj
  rw [e]
  apply Nat.le_antisymm
  · apply countP_le_one_of_unique _ _ List.nodup_range
    intro a b ha hb hpa hpb
    simp only [List.mem_range] at ha hb
    simp only [decide_eq_true_eq] at hpa hpb
    omega
  · apply List.countP_pos_iff.2
    by_cases h : c ≤ j
    · exact ⟨j - c, List.mem_range.2 (by omega), by simp only [decide_eq_true_eq]; omega⟩
    · exact ⟨j + r - c, List.mem_range.2 (by omega), by simp only [decide_eq_true_eq]; omega⟩

theorem count_eq (r j : Nat) (hj : j < r) :
    (List.range r).countP (fun i => decide (i = j)) = 1 := by
  rw [← count_shift r 0 j (by omega) hj]
  apply List.countP_congr
  intro i hi
  rw [List.mem_range] at hi
  simp [Nat.mod_eq_of_lt hi]

theorem sum_map_add_nat' (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem countP_eq_sum (l : List Nat) (p : Nat → Bool) :
    l.countP p = (l.map (fun i => (p i).toNat)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih] <;> omega

theorem sum_flatMap' (l : List Nat) (f : Nat → List Nat) :
    (l.flatMap f).sum = (l.map (fun i => (f i).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem mul_sum_map' (l : List Nat) (f : Nat → Nat) (c : Nat) :
    (l.map (fun i => c * f i)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- **Occurrences.** Each `x` occurs four times, each `z` twice and each `a` three times. -/
theorem occurrences (r j : Nat) (hr : 3 ≤ r) (hj : j < r) :
    (triples r).flatten.count (.x j) = 4 ∧ (triples r).flatten.count (.z j) = 2 ∧
      (triples r).flatten.count (.a j) = 3 := by
  have c0 := count_eq r j hj
  have c1 := count_shift r 1 j (by omega) hj
  have c2 := count_shift r 2 j (by omega) hj
  rw [countP_eq_sum] at c0 c1 c2
  unfold triples
  rw [List.count_flatten, List.count_flatten, List.count_flatten]
  simp only [List.map_flatMap]
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_flatMap']
    have e : ∀ i, ((rowTriples r i).map (List.count (Var.x j))).sum =
        (decide (i = j)).toNat + (decide ((i + 1) % r = j)).toNat +
          2 * (decide ((i + 2) % r = j)).toNat := by
      intro i
      simp only [rowTriples, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.count_cons, List.count_nil, beq_iff_eq, Var.x.injEq, reduceCtorEq, ite_false,
        Bool.toNat, Bool.cond_decide]
      repeat' split
      all_goals omega
    simp only [e]
    rw [sum_map_add_nat', sum_map_add_nat', c0, c1]
    rw [mul_sum_map', c2]
  · rw [sum_flatMap']
    have e : ∀ i, ((rowTriples r i).map (List.count (Var.z j))).sum = 2 * (decide (i = j)).toNat := by
      intro i
      simp only [rowTriples, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.count_cons, List.count_nil, beq_iff_eq, Var.z.injEq, reduceCtorEq, ite_false,
        Bool.toNat, Bool.cond_decide]
      repeat' split
      all_goals omega
    simp only [e]
    rw [mul_sum_map', c0]
  · rw [sum_flatMap']
    have e : ∀ i, ((rowTriples r i).map (List.count (Var.a j))).sum = 3 * (decide (i = j)).toNat := by
      intro i
      simp only [rowTriples, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.count_cons, List.count_nil, beq_iff_eq, Var.a.injEq, reduceCtorEq, ite_false,
        Bool.toNat, Bool.cond_decide]
      repeat' split
      all_goals omega
    simp only [e]
    rw [mul_sum_map', c0]

/-! ## The columns of (1) -/

/-- The coefficient of `x_j` in row `k` of (1): the sign of the mask bit at the position of `x_j`
in the window `x_k, x_{k+1}, x_{k+2}`, and zero outside the window. -/
def coef (r : Nat) (mask : Nat → Nat) (j k : Nat) : Int :=
  if j = k then sgn (maskBit (mask k) 2)
  else if j = (k + 1) % r then sgn (maskBit (mask k) 1)
  else if j = (k + 2) % r then sgn (maskBit (mask k) 0)
  else 0

theorem sgn_cases (mb : Bool) : sgn mb = 1 ∨ sgn mb = -1 := by
  cases mb <;> simp [sgn]

theorem coef_cases (r : Nat) (hr : 3 ≤ r) (mask : Nat → Nat) (j k : Nat) (hj : j < r)
    (hk : k < r) :
    (InRow r j k ∧ (coef r mask j k = 1 ∨ coef r mask j k = -1)) ∨
      (¬ InRow r j k ∧ coef r mask j k = 0) := by
  rw [inRow_iff r j k hr hj hk]
  unfold coef
  split
  · exact Or.inl ⟨by omega, sgn_cases _⟩
  · split
    · exact Or.inl ⟨by omega, sgn_cases _⟩
    · split
      · exact Or.inl ⟨by omega, sgn_cases _⟩
      · exact Or.inr ⟨by omega, rfl⟩

/-- **Supports.** The column of `x_j` is nonzero modulo three exactly at the rows `j, j-1, j-2`. -/
theorem coef_ne_zero_iff (r : Nat) (hr : 3 ≤ r) (mask : Nat → Nat) (j k : Nat) (hj : j < r)
    (hk : k < r) : coef r mask j k % 3 ≠ 0 ↔ InRow r j k := by
  rcases coef_cases r hr mask j k hj hk with ⟨h, e | e⟩ | ⟨h, e⟩ <;> rw [e] <;> simp [h]

theorem sum_ite_eq (f : Nat → Int) (p : Nat) :
    ∀ n, ((List.range n).map (fun j => if j = p then f j else 0)).sum = if p < n then f p else 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h : p < n
    · simp [h, show p < n + 1 by omega, show n ≠ p by omega]
    · by_cases h' : n = p
      · subst h'; simp
      · simp [h, h', show ¬ p < n + 1 by omega]

theorem sum_map_add_int' (l : List Nat) (f g : Nat → Int) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- **The columns are those of (1).** Summing the coefficients of row `k` against any values of
the `x` gives the left side of (1) without the affine terms. -/
theorem row_sum (r : Nat) (hr : 3 ≤ r) (mask : Nat → Nat) (x : Nat → Int) (k : Nat) (hk : k < r) :
    ((List.range r).map (fun j => coef r mask j k * x j)).sum =
      sgn (maskBit (mask k) 2) * x k + sgn (maskBit (mask k) 1) * x ((k + 1) % r) +
        sgn (maskBit (mask k) 0) * x ((k + 2) % r) := by
  have h1 := Nat.mod_lt (k + 1) (show 0 < r by omega)
  have h2 := Nat.mod_lt (k + 2) (show 0 < r by omega)
  have n01 : k ≠ (k + 1) % r := fun h => by
    have := (mod_char r k 1 k hk (by omega) hk).1 h.symm; omega
  have n02 : k ≠ (k + 2) % r := fun h => by
    have := (mod_char r k 2 k hk (by omega) hk).1 h.symm; omega
  have n12 : (k + 1) % r ≠ (k + 2) % r := fun h => by
    have := (mod_char r k 2 _ hk (by omega) h1).1 h.symm
    have := (mod_char r k 1 _ hk (by omega) h1).1 rfl
    omega
  have e : ∀ j, j ∈ List.range r → coef r mask j k * x j =
      ((if j = k then sgn (maskBit (mask k) 2) * x j else 0) +
        (if j = (k + 1) % r then sgn (maskBit (mask k) 1) * x j else 0)) +
        (if j = (k + 2) % r then sgn (maskBit (mask k) 0) * x j else 0) := by
    intro j _
    unfold coef
    by_cases a0 : j = k
    · subst a0
      simp [n01, n02]
    · by_cases a1 : j = (k + 1) % r
      · subst a1
        simp [Ne.symm n01, n12]
      · by_cases a2 : j = (k + 2) % r
        · subst a2
          simp [Ne.symm n02, Ne.symm n12]
        · simp [a0, a1, a2]
  rw [List.map_congr_left e, sum_map_add_int', sum_map_add_int',
    sum_ite_eq (fun j => sgn (maskBit (mask k) 2) * x j) k r,
    sum_ite_eq (fun j => sgn (maskBit (mask k) 1) * x j) ((k + 1) % r) r,
    sum_ite_eq (fun j => sgn (maskBit (mask k) 0) * x j) ((k + 2) % r) r]
  simp [hk, h1, h2]

/-- The combination `α·x_j + Σ β_k z_k` over the rows `k` of the window of `x_j`, at row `k`. -/
def circuitComb (r : Nat) (mask : Nat → Nat) (j : Nat) (α : Int) (β : Nat → Int) (k : Nat) : Int :=
  α * coef r mask j k + (if InRow r j k then β k else 0)

/-- **Dependence.** `x_j` minus its coefficients times the basis columns `z_k` vanishes. -/
theorem circuit_dependent (r : Nat) (hr : 3 ≤ r) (mask : Nat → Nat) (j : Nat) (hj : j < r) :
    ∀ k, k < r → circuitComb r mask j 1 (fun k => - coef r mask j k) k = 0 := by
  intro k hk
  unfold circuitComb
  rcases coef_cases r hr mask j k hj hk with ⟨h, _⟩ | ⟨h, e⟩
  · simp only [h, ↓reduceIte, Int.one_mul]
    omega
  · simp [h, e]

/-- **Minimality.** A combination of `x_j` and the three basis columns of its window that vanishes
modulo three at every row and has one coefficient divisible by three has all of them divisible by
three. -/
theorem circuit_minimal (r : Nat) (hr : 3 ≤ r) (mask : Nat → Nat) (j : Nat) (hj : j < r) (α : Int)
    (β : Nat → Int) (h : ∀ k, k < r → circuitComb r mask j α β k % 3 = 0)
    (hz : α % 3 = 0 ∨ ∃ t, t < r ∧ InRow r j t ∧ β t % 3 = 0) :
    α % 3 = 0 ∧ ∀ t, t < r → InRow r j t → β t % 3 = 0 := by
  have hα : α % 3 = 0 := by
    rcases hz with hz | ⟨t, ht, hin, hβ⟩
    · exact hz
    · have := h t ht
      unfold circuitComb at this
      rcases coef_cases r hr mask j t hj ht with ⟨_, e | e⟩ | ⟨hn, _⟩
      · simp only [e, hin, ↓reduceIte] at this; omega
      · simp only [e, hin, ↓reduceIte] at this; omega
      · exact absurd hin hn
  refine ⟨hα, fun t ht hin => ?_⟩
  have := h t ht
  unfold circuitComb at this
  rcases coef_cases r hr mask j t hj ht with ⟨_, e | e⟩ | ⟨hn, _⟩
  · simp only [e, hin, ↓reduceIte] at this; omega
  · simp only [e, hin, ↓reduceIte] at this; omega
  · exact absurd hin hn

/-- Two columns are parallel over `𝔽₃` when one is a nonzero multiple of the other. -/
def Parallel (r : Nat) (u v : Nat → Int) : Prop :=
  ∃ c : Int, c % 3 ≠ 0 ∧ ∀ k, k < r → (u k - c * v k) % 3 = 0

/-- The basis column of `z_t`. -/
def zcol (t k : Nat) : Int := if t = k then 1 else 0

theorem not_parallel_of_support (r : Nat) (u v : Nat → Int) (k : Nat) (hk : k < r)
    (hv : v k = 1 ∨ v k = -1 ∨ v k = 0) (hu : u k = 1 ∨ u k = -1 ∨ u k = 0)
    (hdiff : (u k % 3 = 0) ≠ (v k % 3 = 0)) : ¬ Parallel r u v := by
  rintro ⟨c, hc, h⟩
  have := h k hk
  rcases hu with e | e | e <;> rcases hv with f | f | f <;> rw [e, f] at this hdiff <;>
    simp at hdiff <;> omega

/-- For `x_i` with `i ≠ j` some row of the window of `x_i` is outside the window of `x_j`. -/
theorem windows_differ (r i j : Nat) (hr : 5 ≤ r) (hi : i < r) (hj : j < r) (hij : i ≠ j) :
    ∃ k, k < r ∧ InRow r i k ∧ ¬ InRow r j k := by
  by_cases h : InRow r j i
  · by_cases h2 : 2 ≤ i
    · refine ⟨i - 2, by omega, by unfold InRow; omega, ?_⟩
      unfold InRow at h ⊢; omega
    · refine ⟨i + r - 2, by omega, by unfold InRow; omega, ?_⟩
      unfold InRow at h ⊢; omega
  · exact ⟨i, hi, by unfold InRow; omega, h⟩

theorem coef_values (r : Nat) (hr : 3 ≤ r) (mask : Nat → Nat) (j k : Nat) (hj : j < r)
    (hk : k < r) : coef r mask j k = 1 ∨ coef r mask j k = -1 ∨ coef r mask j k = 0 := by
  rcases coef_cases r hr mask j k hj hk with ⟨_, e | e⟩ | ⟨_, e⟩ <;> simp [e]

theorem coef_mod_zero_iff (r : Nat) (hr : 3 ≤ r) (mask : Nat → Nat) (j k : Nat) (hj : j < r)
    (hk : k < r) : coef r mask j k % 3 = 0 ↔ ¬ InRow r j k := by
  rw [← coef_ne_zero_iff r hr mask j k hj hk]; omega

/-- **No two columns of the `x` are parallel.** -/
theorem not_parallel_x (r : Nat) (hr : 5 ≤ r) (mask : Nat → Nat) (i j : Nat) (hi : i < r)
    (hj : j < r) (hij : i ≠ j) : ¬ Parallel r (coef r mask i) (coef r mask j) := by
  obtain ⟨k, hk, hin, hout⟩ := windows_differ r i j hr hi hj hij
  apply not_parallel_of_support r _ _ k hk (coef_values r (by omega) mask j k hj hk)
    (coef_values r (by omega) mask i k hi hk)
  rw [coef_mod_zero_iff r (by omega) mask i k hi hk, coef_mod_zero_iff r (by omega) mask j k hj hk]
  simp [hin, hout]

/-- **No column of an `x` is parallel to a basis column.** -/
theorem not_parallel_z (r : Nat) (hr : 3 ≤ r) (mask : Nat → Nat) (j t : Nat) (hj : j < r)
    (ht : t < r) : ¬ Parallel r (coef r mask j) (zcol t) := by
  -- the window of `x_j` has three rows, so one of them differs from `t`
  have key : ∃ k, k < r ∧ InRow r j k ∧ k ≠ t := by
    by_cases h : j = t
    · by_cases h1 : 1 ≤ j
      · exact ⟨j - 1, by omega, by unfold InRow; omega, by omega⟩
      · exact ⟨r - 1, by omega, by unfold InRow; omega, by omega⟩
    · exact ⟨j, hj, by unfold InRow; omega, h⟩
  obtain ⟨k, hk, hin, hkt⟩ := key
  have hz : zcol t k = 0 := by simp [zcol, Ne.symm hkt]
  apply not_parallel_of_support r _ _ k hk (by simp [hz]) (coef_values r hr mask j k hj hk)
  rw [coef_mod_zero_iff r hr mask j k hj hk, hz]
  simp [hin]

/-- **No column of an `x` is zero.** -/
theorem column_nonzero (r : Nat) (hr : 3 ≤ r) (mask : Nat → Nat) (j : Nat) (hj : j < r) :
    coef r mask j j % 3 ≠ 0 :=
  (coef_ne_zero_iff r hr mask j j hj hj).2 (by unfold InRow; omega)

/-! ## Connectedness -/

/-- **Connectedness.** A two-coloring of the columns `x_j, z_k` that is constant on every circuit
`{x_j} ∪ {z_k : k in the window of x_j}` is constant. Hence every nontrivial partition of the
columns splits a minimal dependence. -/
theorem circuits_connected (r : Nat) (hr : 3 ≤ r) (cx cz : Nat → Bool)
    (h : ∀ j k, j < r → k < r → InRow r j k → cx j = cz k) :
    ∀ j, j < r → cx j = cx 0 ∧ cz j = cx 0 := by
  have step : ∀ k, k + 1 < r → cx (k + 1) = cx k := by
    intro k hk
    rw [h (k + 1) k hk (by omega) (by unfold InRow; omega), h k k (by omega) (by omega)
      (by unfold InRow; omega)]
  have all : ∀ j, j < r → cx j = cx 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih => intro hj; rw [step j hj, ih (by omega)]
  intro j hj
  exact ⟨all j hj, by rw [← h j j hj hj (by unfold InRow; omega), all j hj]⟩

/-! ## The graph on the free bits -/

/-- **The graph of Section 1 is the cycle.** With every `z_k` a pivot, the pivot row of `z_k` holds
the free bits of the window of row `k`. Two free bits occur together in two distinct pivot rows
exactly when they are consecutive on the cycle. -/
theorem meet_twice (r j k : Nat) (hr : 5 ≤ r) (hj : j < r) (hk : k < r) (hjk : j ≠ k) :
    (∃ i i', i < r ∧ i' < r ∧ i ≠ i' ∧ InRow r j i ∧ InRow r k i ∧ InRow r j i' ∧ InRow r k i') ↔
      (k = j + 1 ∨ j = k + 1 ∨ (j + 1 = r ∧ k = 0) ∨ (k + 1 = r ∧ j = 0)) := by
  constructor
  · rintro ⟨i, i', hi, hi', hii, h1, h2, h3, h4⟩
    unfold InRow at h1 h2 h3 h4
    omega
  · intro h
    rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- rows `j` and `j - 1`
      by_cases hj1 : 1 ≤ j
      · exact ⟨j, j - 1, by omega, by omega, by omega, by unfold InRow; omega,
          by unfold InRow; omega, by unfold InRow; omega, by unfold InRow; omega⟩
      · exact ⟨j, r - 1, by omega, by omega, by omega, by unfold InRow; omega,
          by unfold InRow; omega, by unfold InRow; omega, by unfold InRow; omega⟩
    · by_cases hk1 : 1 ≤ k
      · exact ⟨k, k - 1, by omega, by omega, by omega, by unfold InRow; omega,
          by unfold InRow; omega, by unfold InRow; omega, by unfold InRow; omega⟩
      · exact ⟨k, r - 1, by omega, by omega, by omega, by unfold InRow; omega,
          by unfold InRow; omega, by unfold InRow; omega, by unfold InRow; omega⟩
    · exact ⟨r - 1, r - 2, by omega, by omega, by omega, by unfold InRow; omega,
        by unfold InRow; omega, by unfold InRow; omega, by unfold InRow; omega⟩
    · exact ⟨r - 1, r - 2, by omega, by omega, by omega, by unfold InRow; omega,
        by unfold InRow; omega, by unfold InRow; omega, by unfold InRow; omega⟩

/-! ## The frontier width -/

/-- After processing the free bits `x_0, …, x_{k-1}` in cycle order, the processed bit `x_j` is
still needed when it occurs in a row together with an unprocessed bit. -/
def liveB (r k j : Nat) : Bool :=
  decide (j < k) && (List.range r).any (fun i =>
    decide (InRow r j i) && (List.range r).any (fun j' => decide (k ≤ j') && decide (InRow r j' i)))

theorem liveB_iff (r k j : Nat) :
    liveB r k j = true ↔ j < k ∧ ∃ i j', i < r ∧ j' < r ∧ k ≤ j' ∧ InRow r j i ∧ InRow r j' i := by
  simp only [liveB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨h, i, hi, hin, j', hj', hk, hin'⟩
    exact ⟨h, i, j', hi, hj', hk, hin, hin'⟩
  · rintro ⟨h, i, j', hi, hj', hk, hin, hin'⟩
    exact ⟨h, i, hi, hin, j', hj', hk, hin'⟩

/-- The needed processed bits are among the first two and the last two processed bits. -/
theorem live_sub (r k j : Nat) (h : liveB r k j = true) :
    j = 0 ∨ j = 1 ∨ j + 2 = k ∨ j + 1 = k := by
  obtain ⟨hj, i, j', hi, hj', hkj, h1, h2⟩ := (liveB_iff r k j).1 h
  unfold InRow at h1 h2
  omega

theorem countP_lt_four (n : Nat) : (List.range (4 + n)).countP (fun j => decide (j < 4)) = 4 := by
  rw [List.range_add, List.countP_append]
  have h1 : (List.range 4).countP (fun j => decide (j < 4)) = 4 := by decide
  have h2 : ((List.range n).map (4 + ·)).countP (fun j => decide (j < 4)) = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨b, _, rfl⟩ := ha
    simp
  rw [h1, h2]

/-- **The frontier width is four.** In cycle order at most four processed free bits are ever still
needed, and after four insertions all four are needed. -/
theorem frontier_width (r : Nat) (hr : 5 ≤ r) :
    (∀ k, k ≤ r → ((List.range r).filter (liveB r k)).length ≤ 4) ∧
      ((List.range r).filter (liveB r 4)).length = 4 := by
  constructor
  · intro k hk
    have hsub : (List.range r).filter (liveB r k) ⊆ [0, 1, k - 2, k - 1] := by
      intro j hj
      rw [List.mem_filter] at hj
      rcases live_sub r k j hj.2 with h | h | h | h <;> simp <;> omega
    exact List.Nodup.length_le_of_subset (List.nodup_range.filter _) hsub
  · rw [← List.countP_eq_length_filter]
    have e : (List.range r).countP (liveB r 4) = (List.range r).countP (fun j => decide (j < 4)) := by
      apply List.countP_congr
      intro j hj
      rw [List.mem_range] at hj
      rw [liveB_iff, decide_eq_true_eq]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        -- `x_0, x_1` meet `x_{r-1}` in row `r - 1`; `x_2, x_3` meet `x_4` in row `2`
        by_cases h2 : j < 2
        · exact ⟨r - 1, r - 1, by omega, by omega, by omega, by unfold InRow; omega,
            by unfold InRow; omega⟩
        · exact ⟨2, 4, by omega, by omega, by omega, by unfold InRow; omega, by unfold InRow; omega⟩
    rw [e, show r = 4 + (r - 4) by omega, countP_lt_four]

end OpenNotebook.SignedWindowStructure
