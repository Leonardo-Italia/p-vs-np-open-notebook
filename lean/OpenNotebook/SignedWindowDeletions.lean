import OpenNotebook.SignedWindowCounts

set_option autoImplicit false
set_option warningAsError true

/-!
# Deleting one constraint of the negative control (Note 21, Section 3)

A cyclic word `x` with `n` bits satisfies window `j` of a list of rows when the row `j` allows the
bits `x_j, x_{j+1}, x_{j+2}`, indices modulo `n` (`window`). A true diagonal entry of a Boolean
product gives a cyclic word starting at that state and satisfying every window
(`solution_of_diag`), through the path sum of `SignedWindowCounts`.

* `negative_words`: no cyclic word satisfies every window of `A^q B`.
* `deletion_feasible`: for every `q` and every row `i` of `A^q B`, some cyclic word satisfies
  every window except window `i`. The products reduce to `q ≤ 1`, since `A^j` is `I` or `A` and
  `A^m B = B`.
* `deletion_table`: for `q = 1, 2, 3` the starting states listed in the note,
  `0000200, 0000000200, 0000000000200`, are witnesses for the 30 deletions.
* `return_paths`: every transition allowed by the first row of the positive control is reversed
  by `DC`, so every allowed first transition has a return path.
-/

namespace OpenNotebook

namespace SignedWindows

variable {R : Type}

/-! ## Boolean products -/

theorem mat_eq (M N : Mat) (h : ∀ s t, M s t = true ↔ N s t = true) : M = N := by
  funext s t
  exact Bool.eq_iff_iff.mpr (h s t)

theorem mul_assoc_mat (M N P : Mat) : mul (mul M N) P = mul M (mul N P) := by
  apply mat_eq
  intro s t
  simp only [mul_iff]
  constructor
  · rintro ⟨u, ⟨v, h1, h2⟩, h3⟩
    exact ⟨v, h1, u, h2, h3⟩
  · rintro ⟨v, h1, u, h2, h3⟩
    exact ⟨u, ⟨v, h1, h2⟩, h3⟩

theorem one_mul_mat (M : Mat) : mul one M = M := by
  apply mat_eq
  intro s t
  rw [mul_iff]
  constructor
  · rintro ⟨u, h1, h2⟩
    simp only [one, decide_eq_true_eq] at h1
    rw [h1]
    exact h2
  · intro h
    exact ⟨s, by simp [one], h⟩

theorem mul_one_mat (M : Mat) : mul M one = M := by
  apply mat_eq
  intro s t
  rw [mul_iff]
  constructor
  · rintro ⟨u, h1, h2⟩
    simp only [one, decide_eq_true_eq] at h2
    rw [← h2]
    exact h1
  · intro h
    exact ⟨t, h, by simp [one]⟩

theorem bprod_append (ok : R → Bool → Bool → Bool → Bool) (l₁ l₂ : List R) :
    bprod ok (l₁ ++ l₂) = mul (bprod ok l₁) (bprod ok l₂) := by
  induction l₁ with
  | nil => exact (one_mul_mat _).symm
  | cons ρ l ih => simp only [List.cons_append, bprod, ih, mul_assoc_mat]

theorem prod_append (l₁ l₂ : List Row) : prod (l₁ ++ l₂) = mul (prod l₁) (prod l₂) := by
  rw [prod_eq_bprod, prod_eq_bprod, prod_eq_bprod, bprod_append]

/-! ## Cyclic words -/

/-- Window `j` of the cyclic word `x`: row `j` at the bits `j, j+1, j+2`, indices modulo the
number of rows. -/
def window [Inhabited R] (ok : R → Bool → Bool → Bool → Bool) (rows : List R) (x : List Bool)
    (j : Nat) : Bool :=
  ok (rows.getD j default) (x.getD (j % rows.length) false)
    (x.getD ((j + 1) % rows.length) false) (x.getD ((j + 2) % rows.length) false)

/-- The indicator weight of a local predicate. -/
def indW (ok : R → Bool → Bool → Bool → Bool) : Weight R :=
  fun ρ a b c => if ok ρ a b c = true then 1 else 0

theorem indW_pos (ok : R → Bool → Bool → Bool → Bool) (ρ : R) (a b c : Bool) :
    0 < indW ok ρ a b c ↔ ok ρ a b c = true := by
  unfold indW
  by_cases h : ok ρ a b c = true <;> simp [h]

theorem prod_pos_mem (l : List Nat) (h : 0 < l.prod) : ∀ x ∈ l, 0 < x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y l ih =>
    intro x hx
    rw [List.prod_cons] at h
    have h1 : y ≠ 0 ∧ l.prod ≠ 0 := Nat.mul_ne_zero_iff.mp (Nat.pos_iff_ne_zero.mp h)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.pos_of_ne_zero h1.1
    · exact ih (Nat.pos_of_ne_zero h1.2) x hx

theorem prod_pos_of (l : List Nat) (h : ∀ x ∈ l, 0 < x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h y (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem y hx))

/-- **From a true diagonal entry to a cyclic word**: a true diagonal entry at `ab` gives a cyclic
word starting with `a b` that satisfies every window. -/
theorem solution_of_diag [Inhabited R] (ok : R → Bool → Bool → Bool → Bool) (rows : List R)
    (k : Nat) (hk : rows.length = k + 2) (a b : Bool) (h : bprod ok rows (a, b) (a, b) = true) :
    ∃ y ∈ allBoolLists k, ∀ j < rows.length, window ok rows (a :: b :: y) j = true := by
  have hpos := (wprod_pos ok (indW ok) (indW_pos ok) rows (a, b) (a, b)).mpr h
  rw [diag_cyclic (indW ok) rows k hk a b, sum_pos_iff] at hpos
  obtain ⟨y, hy, hc⟩ := hpos
  refine ⟨y, hy, fun j hj => ?_⟩
  unfold cycWeight at hc
  have := prod_pos_mem _ hc _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  exact (indW_pos ok _ _ _ _).mp this

/-- A cyclic word satisfying every window gives a positive weighted trace. -/
theorem trace_pos_of_solution [Inhabited R] (ok : R → Bool → Bool → Bool → Bool) (rows : List R)
    (h : 2 ≤ rows.length) (x : List Bool) (hx : x ∈ allBoolLists rows.length)
    (hw : ∀ j < rows.length, window ok rows x j = true) : 0 < trace (wprod (indW ok) rows) := by
  rw [trace_cyclic _ _ h, sum_pos_iff]
  refine ⟨x, hx, prod_pos_of _ ?_⟩
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  exact (indW_pos ok _ _ _ _).mpr (hw j (List.mem_range.mp hj))

theorem length_negative (q : Nat) : (reps q ++ blockB).length = 3 * q + 4 := by
  simp only [List.length_append, length_reps, blockB, List.length_cons, List.length_nil]

/-- **No cyclic word satisfies every window of the negative control** `A^q B`. -/
theorem negative_words (q : Nat) :
    ¬ ∃ x ∈ allBoolLists (3 * q + 4), ∀ j < 3 * q + 4,
      window allowed (reps q ++ blockB) x j = true := by
  rintro ⟨x, hx, hw⟩
  have hlen := length_negative q
  have := trace_pos_of_solution allowed (reps q ++ blockB) (by omega) x
    (by rw [hlen]; exact hx) (by rw [hlen]; exact hw)
  rw [negative_trace (indW allowed) (indW_pos allowed) q] at this
  exact absurd this (Nat.lt_irrefl 0)

/-! ## Deleting one constraint -/

/-- A row that may be deleted: a deleted row, `none`, allows every transition `ab → bc`. -/
def okOpt : Option Row → Bool → Bool → Bool → Bool
  | none, _, _, _ => true
  | some ρ, a, b, c => allowed ρ a b c

/-- Delete the constraint of row `i`. -/
def delete (rows : List Row) (i : Nat) : List (Option Row) := (rows.map some).set i none

theorem bprod_some (rows : List Row) : bprod okOpt (rows.map some) = prod rows := by
  induction rows with
  | nil => rfl
  | cons ρ rest ih => exact congrArg (mul (rowMat ρ)) ih

theorem length_delete (rows : List Row) (i : Nat) : (delete rows i).length = rows.length := by
  simp [delete]

/-- The windows other than `i` are those of the original rows. -/
theorem window_delete (rows : List Row) (i j : Nat) (x : List Bool) (hj : j < rows.length)
    (hji : j ≠ i) : window okOpt (delete rows i) x j = window allowed rows x j := by
  have hg : (delete rows i).getD j default = some (rows.getD j default) := by
    simp only [delete, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji),
      List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  unfold window
  rw [hg, length_delete]
  rfl

theorem reps_add (a b : Nat) : reps (a + b) = reps a ++ reps b := by
  induction a with
  | zero => simp [reps]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show blockA ++ reps (a + b) = (blockA ++ reps a) ++ reps b
    rw [ih, List.append_assoc]

theorem prod_reps (j : Nat) : prod (reps j) = one ∨ prod (reps j) = prod blockA := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    right
    show prod (blockA ++ reps j) = prod blockA
    rw [prod_append]
    rcases ih with h | h
    · rw [h, mul_one_mat]
    · rw [h, ← prod_append, prod_AA]

/-- The finite tables: a deletion inside a block `A`, preceded by `I` or `A`. -/
theorem deleted_A_one : ∀ r, r < 3 → ∃ a b : Bool,
    mul one (mul (bprod okOpt ((blockA.map some).set r none)) (prod blockB)) (a, b) (a, b) =
      true := by
  decide

theorem deleted_A_A : ∀ r, r < 3 → ∃ a b : Bool,
    mul (prod blockA) (mul (bprod okOpt ((blockA.map some).set r none)) (prod blockB)) (a, b)
      (a, b) = true := by
  decide

/-- The finite tables: a deletion inside the block `B`, preceded by `I` or `A`. -/
theorem deleted_B_one : ∀ r, r < 4 → ∃ a b : Bool,
    mul one (bprod okOpt ((blockB.map some).set r none)) (a, b) (a, b) = true := by
  decide

theorem deleted_B_A : ∀ r, r < 4 → ∃ a b : Bool,
    mul (prod blockA) (bprod okOpt ((blockB.map some).set r none)) (a, b) (a, b) = true := by
  decide

/-- After deleting any one constraint of `A^q B`, the product has a true diagonal entry. -/
theorem deletion_diag (q i : Nat) (hi : i < 3 * q + 4) :
    ∃ a b : Bool, bprod okOpt (delete (reps q ++ blockB) i) (a, b) (a, b) = true := by
  by_cases hiq : i < 3 * q
  · obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 3 ∧ i = 3 * j + r :=
      ⟨i / 3, i % 3, Nat.mod_lt _ (by omega), (Nat.div_add_mod i 3).symm⟩
    obtain ⟨m, rfl⟩ : ∃ m, q = j + (1 + m) := ⟨q - j - 1, by omega⟩
    have h1 : reps 1 = blockA := List.append_nil _
    have hsplit : delete (reps (j + (1 + m)) ++ blockB) (3 * j + r) =
        (reps j).map some ++ ((blockA.map some).set r none ++
          ((reps m).map some ++ blockB.map some)) := by
      simp only [delete, reps_add, h1, List.map_append, List.append_assoc]
      rw [List.set_append_right _ _ (by simp only [List.length_map, length_reps]; omega)]
      simp only [List.length_map, length_reps, Nat.add_sub_cancel_left]
      rw [List.set_append_left _ _
        (by simp only [blockA, List.length_map, List.length_cons, List.length_nil]; omega)]
    rw [hsplit, bprod_append, bprod_append, bprod_append, bprod_some, bprod_some, bprod_some,
      ← prod_append, prod_negative]
    rcases prod_reps j with h | h
    · rw [h]; exact deleted_A_one r hr
    · rw [h]; exact deleted_A_A r hr
  · obtain ⟨r, hr, rfl⟩ : ∃ r, r < 4 ∧ i = 3 * q + r := ⟨i - 3 * q, by omega, by omega⟩
    have hsplit : delete (reps q ++ blockB) (3 * q + r) =
        (reps q).map some ++ (blockB.map some).set r none := by
      simp only [delete, List.map_append]
      rw [List.set_append_right _ _ (by simp only [List.length_map, length_reps]; omega)]
      simp only [List.length_map, length_reps, Nat.add_sub_cancel_left]
    rw [hsplit, bprod_append, bprod_some]
    rcases prod_reps q with h | h
    · rw [h]; exact deleted_B_one r hr
    · rw [h]; exact deleted_B_A r hr

/-- **Deleting any one constraint of the negative control makes it feasible**: for every `q` and
every row `i` of `A^q B`, some cyclic word satisfies every window except window `i`. -/
theorem deletion_feasible (q i : Nat) (hi : i < 3 * q + 4) :
    ∃ x ∈ allBoolLists (3 * q + 4), ∀ j < 3 * q + 4, j ≠ i →
      window allowed (reps q ++ blockB) x j = true := by
  have hlen := length_negative q
  obtain ⟨a, b, h⟩ := deletion_diag q i hi
  obtain ⟨y, hy, hw⟩ := solution_of_diag okOpt _ (3 * q + 2)
    (by rw [length_delete, hlen]) a b h
  refine ⟨a :: b :: y, ?_, fun j hj hji => ?_⟩
  · rw [mem_allBoolLists] at hy ⊢
    simp only [List.length_cons, hy]
  · have := hw j (by rw [length_delete, hlen]; exact hj)
    rwa [window_delete _ i j _ (by omega) hji] at this

/-! ## The witness table of the note -/

/-- The states `00, 01, 10, 11` by index. -/
def stateOf : Nat → State
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, false)
  | _ => (true, true)

/-- The starting state indices listed in the note, one per deleted row. -/
def witnesses : Nat → List Nat
  | 1 => [0, 0, 0, 0, 2, 0, 0]
  | 2 => [0, 0, 0, 0, 0, 0, 0, 2, 0, 0]
  | 3 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]
  | _ => []

theorem witness_diag (q : Nat) (hq : 1 ≤ q ∧ q ≤ 3) : ∀ i, i < 3 * q + 4 →
    bprod okOpt (delete (reps q ++ blockB) i) (stateOf ((witnesses q).getD i 0))
      (stateOf ((witnesses q).getD i 0)) = true := by
  obtain ⟨h1, h3⟩ := hq
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl <;> decide

/-- **The 30 deletion checks of the note**: for `q = 1, 2, 3` and every deleted row `i`, some
cyclic word starting at the listed state satisfies every other window. -/
theorem deletion_table (q : Nat) (hq : 1 ≤ q ∧ q ≤ 3) (i : Nat) (hi : i < 3 * q + 4) :
    ∃ y ∈ allBoolLists (3 * q + 2), ∀ j < 3 * q + 4, j ≠ i →
      window allowed (reps q ++ blockB)
        ((stateOf ((witnesses q).getD i 0)).1 :: (stateOf ((witnesses q).getD i 0)).2 :: y) j =
          true := by
  have hlen := length_negative q
  have hd := witness_diag q hq i hi
  generalize stateOf ((witnesses q).getD i 0) = s at hd ⊢
  obtain ⟨a, b⟩ := s
  obtain ⟨y, hy, hw⟩ := solution_of_diag okOpt _ (3 * q + 2)
    (by rw [length_delete, hlen]) a b hd
  refine ⟨y, hy, fun j hj hji => ?_⟩
  have := hw j (by rw [length_delete, hlen]; exact hj)
  rwa [window_delete _ i j _ (by omega) hji] at this

/-! ## Return paths of the positive control -/

/-- **Every allowed first transition has a return path**: the first matrix
`(1000, 0001, 0100, 0011)` is contained in the transpose of `DC`. -/
theorem return_paths :
    (∀ a b c d : Bool, rowMat (row 0 0) (a, b) (c, d) = true →
      prod (blockD ++ blockC) (c, d) (a, b) = true) ∧
    (∀ a b c d : Bool, rowMat (row 0 0) (a, b) (c, d) =
      decide ((a, b, c, d) ∈ [(false, false, false, false), (false, true, true, true),
        (true, false, false, true), (true, true, true, false), (true, true, true, true)])) := by
  decide

end SignedWindows

end OpenNotebook
