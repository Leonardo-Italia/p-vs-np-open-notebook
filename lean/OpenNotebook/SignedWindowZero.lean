import OpenNotebook.SignedWindowDeletions

set_option autoImplicit false
set_option warningAsError true

/-!
# The regime with rows `00` (Note 21, Section 3)

With `r` rows `00`, a window allows its three bits unless exactly one of them is one. Words are
cyclic bit lists of length `r`, with the windows of `SignedWindowDeletions`.

* `zero_projection`: for `r ≥ 3`, at every window `i` the words `(x_i, x_{i+1}, x_{i+2}, z_i)`
  of the solutions are exactly `R = {0000, 0111, 1011, 1101, 1110}`, where `z_i` is the binary
  pivot of (1). The words of the note realize them: all zeros, all ones, and all ones except one
  zero (`sol_zeros`, `sol_ones`, `sol_oneZero`).
* `zero_count`: for `r ≥ 2` there are at least `2^⌊r/3⌋` solutions. The proof counts closed
  walks: from the state `11` there are exactly two closed walks of length three.
* `not_product`: for `r ≥ 3` and every partition of the positions into two nonempty parts, the
  solution set is not closed under combining one solution on the first part with another on the
  second, so it is not the Cartesian product of its two projections.
-/

namespace OpenNotebook

namespace SignedWindows

/-- The system with `r` rows `00`. -/
def zeroRows (r : Nat) : List Row := List.replicate r (row 0 0)

/-- A row `00` allows a triple unless exactly one of its bits is one. -/
theorem allowed_zero (a b c : Bool) :
    allowed (row 0 0) a b c = (a.toNat + b.toNat + c.toNat != 1) := by
  cases a <;> cases b <;> cases c <;> decide

/-- A cyclic solution: a word with one bit per row satisfying every window. -/
def Sol (rows : List Row) (x : List Bool) : Prop :=
  x.length = rows.length ∧ ∀ j < rows.length, window allowed rows x j = true

/-- The binary pivot of (1): one exactly when (1) holds with `z = 1`. -/
def pivot (ρ : Row) (a b c : Bool) : Bool := rowEq ρ a b c true

theorem length_zeroRows (r : Nat) : (zeroRows r).length = r := by simp [zeroRows]

theorem window_zero (r : Nat) (x : List Bool) (j : Nat) (hj : j < r) :
    window allowed (zeroRows r) x j =
      allowed (row 0 0) (x.getD (j % r) false) (x.getD ((j + 1) % r) false)
        (x.getD ((j + 2) % r) false) := by
  have hg : (zeroRows r).getD j default = row 0 0 := by
    simp [zeroRows, List.getD_eq_getElem?_getD, hj]
  unfold window
  rw [hg, length_zeroRows]

/-- A word given by its bits. -/
def word (r : Nat) (f : Nat → Bool) : List Bool := (List.range r).map f

theorem length_word (r : Nat) (f : Nat → Bool) : (word r f).length = r := by simp [word]

theorem getD_word (r : Nat) (f : Nat → Bool) (p : Nat) (hp : p < r) :
    (word r f).getD p false = f p := by
  simp [word, List.getD_eq_getElem?_getD, List.getElem?_range hp]

/-- The three positions of a window are distinct when `r ≥ 3`. -/
theorem window_positions (r j : Nat) (hr : 3 ≤ r) (hj : j < r) :
    j % r = j ∧ (j + 1) % r < r ∧ (j + 2) % r < r ∧ j ≠ (j + 1) % r ∧ j ≠ (j + 2) % r ∧
      (j + 1) % r ≠ (j + 2) % r := by
  have h1 : (j + 1) % r = j + 1 ∨ (j + 1) % r = 0 ∧ j + 1 = r := by
    by_cases hc : j + 1 < r
    · exact Or.inl (Nat.mod_eq_of_lt hc)
    · have he : j + 1 = r := by omega
      refine Or.inr ⟨?_, he⟩
      rw [he, Nat.mod_self]
  have h2 : (j + 2) % r = j + 2 ∨ (j + 2) % r = j + 2 - r ∧ r ≤ j + 2 := by
    by_cases hc : j + 2 < r
    · exact Or.inl (Nat.mod_eq_of_lt hc)
    · refine Or.inr ⟨?_, by omega⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨Nat.mod_eq_of_lt hj, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_, ?_, ?_⟩ <;>
    omega

/-! ## The words of the note and the projection `R` -/

theorem sol_const (r : Nat) (hr : 3 ≤ r) (b : Bool) : Sol (zeroRows r) (word r fun _ => b) := by
  refine ⟨by rw [length_word, length_zeroRows], fun j hj => ?_⟩
  rw [length_zeroRows] at hj
  rw [window_zero r _ j hj, getD_word _ _ _ (Nat.mod_lt _ (by omega)),
    getD_word _ _ _ (Nat.mod_lt _ (by omega)), getD_word _ _ _ (Nat.mod_lt _ (by omega))]
  cases b <;> decide

/-- All zeros is a solution. -/
theorem sol_zeros (r : Nat) (hr : 3 ≤ r) : Sol (zeroRows r) (word r fun _ => false) :=
  sol_const r hr false

/-- All ones is a solution. -/
theorem sol_ones (r : Nat) (hr : 3 ≤ r) : Sol (zeroRows r) (word r fun _ => true) :=
  sol_const r hr true

/-- All ones except one zero is a solution. -/
theorem sol_oneZero (r : Nat) (hr : 3 ≤ r) (p : Nat) :
    Sol (zeroRows r) (word r fun j => decide (j ≠ p)) := by
  refine ⟨by rw [length_word, length_zeroRows], fun j hj => ?_⟩
  rw [length_zeroRows] at hj
  obtain ⟨e0, l1, l2, d01, d02, d12⟩ := window_positions r j hr hj
  rw [window_zero r _ j hj, getD_word _ _ _ (Nat.mod_lt _ (by omega)), getD_word _ _ _ l1,
    getD_word _ _ _ l2, allowed_zero, e0]
  generalize (j + 1) % r = j₁ at *
  generalize (j + 2) % r = j₂ at *
  by_cases a : j = p <;> by_cases b : j₁ = p <;> by_cases c : j₂ = p <;>
    simp [a, b, c] <;> omega

/-- The allowed windows of a row `00` and their pivots form `R`. -/
theorem zero_table : ∀ a b c : Bool,
    allowed (row 0 0) a b c = true → [a, b, c, pivot (row 0 0) a b c] ∈ projR := by
  decide

/-- **The projection at every window**: for `r ≥ 3` and every window `i`, the words
`(x_i, x_{i+1}, x_{i+2}, z_i)` of the solutions are exactly the five words of `R`. -/
theorem zero_projection (r : Nat) (hr : 3 ≤ r) (i : Nat) (hi : i < r) (a b c d : Bool) :
    (∃ x, Sol (zeroRows r) x ∧
      [x.getD i false, x.getD ((i + 1) % r) false, x.getD ((i + 2) % r) false,
        pivot (row 0 0) (x.getD i false) (x.getD ((i + 1) % r) false)
          (x.getD ((i + 2) % r) false)] = [a, b, c, d]) ↔
      [a, b, c, d] ∈ projR := by
  obtain ⟨e0, l1, l2, d01, d02, d12⟩ := window_positions r i hr hi
  constructor
  · rintro ⟨x, ⟨_, hw⟩, hx⟩
    have h := hw i (by rw [length_zeroRows]; exact hi)
    rw [window_zero r x i hi, e0] at h
    rw [← hx]
    exact zero_table _ _ _ h
  · intro hR
    have hz := getD_word r (fun _ => false)
    have ho := getD_word r (fun _ => true)
    have hq := fun p => getD_word r (fun j => decide (j ≠ p))
    simp only [projR, List.mem_cons, List.mem_nil_iff, or_false] at hR
    rcases hR with h | h | h | h | h <;> simp only [List.cons.injEq, and_true] at h <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    · exact ⟨_, sol_zeros r hr, by rw [hz _ hi, hz _ l1, hz _ l2]; decide⟩
    · refine ⟨_, sol_oneZero r hr i, ?_⟩
      rw [hq i _ hi, hq i _ l1, hq i _ l2]
      simp [Ne.symm d01, Ne.symm d02, pivot]
      decide
    · refine ⟨_, sol_oneZero r hr ((i + 1) % r), ?_⟩
      rw [hq _ _ hi, hq _ _ l1, hq _ _ l2]
      simp [d01, Ne.symm d12, pivot]
      decide
    · refine ⟨_, sol_oneZero r hr ((i + 2) % r), ?_⟩
      rw [hq _ _ hi, hq _ _ l1, hq _ _ l2]
      simp [d02, d12, pivot]
      decide
    · exact ⟨_, sol_ones r hr, by rw [ho _ hi, ho _ l1, ho _ l2]; decide⟩

/-! ## At least `2^⌊r/3⌋` solutions -/

/-- The number of cyclic solutions. -/
def solCount (rows : List Row) : Nat :=
  (allBoolLists rows.length).countP fun x => (List.range rows.length).all (window allowed rows x)

theorem prod_indicator (L : List Nat) (P : Nat → Bool) :
    (L.map fun i => if P i = true then 1 else 0).prod = if L.all P then 1 else 0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.all_cons]
    by_cases h : P i = true <;> simp [h]

theorem sum_indicator {α : Type} (L : List α) (P : α → Bool) :
    (L.map fun x => if P x = true then 1 else 0).sum = L.countP P := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    omega

/-- The number of cyclic solutions is the trace of the product of the 0/1 matrices. -/
theorem solCount_trace (rows : List Row) (h : 2 ≤ rows.length) :
    solCount rows = trace (wprod (indW allowed) rows) := by
  rw [trace_cyclic _ _ h]
  have hc : ∀ x, cycWeight (indW allowed) rows x =
      if (List.range rows.length).all (window allowed rows x) then 1 else 0 := by
    intro x
    rw [← prod_indicator]
    rfl
  rw [show cycWeight (indW allowed) rows = fun x =>
      if (List.range rows.length).all (window allowed rows x) then 1 else 0 from funext hc,
    sum_indicator]
  rfl

theorem replicate_add' (m n : Nat) (ρ : Row) :
    List.replicate (m + n) ρ = List.replicate m ρ ++ List.replicate n ρ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, List.replicate_succ, List.replicate_succ, ih]
    rfl

theorem diag_mul_ge (M N : NMat) (s : State) : M s s * N s s ≤ nmul M N s s := by
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> simp only [nmul, states, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] <;> omega

theorem trace_ge (M : NMat) (s : State) : M s s ≤ trace M := by
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> simp only [trace, states, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] <;> omega

/-- The two closed walks of length three at `11`: `111` and `101`. -/
theorem walks_three :
    wprod (indW allowed) (zeroRows 3) (true, true) (true, true) = 2 ∧
      wprod (indW allowed) (zeroRows 1) (true, true) (true, true) = 1 := by
  decide

theorem walks_loop (s : Nat) :
    1 ≤ wprod (indW allowed) (zeroRows s) (true, true) (true, true) := by
  induction s with
  | zero => decide
  | succ s ih =>
    have hs : zeroRows (s + 1) = zeroRows 1 ++ zeroRows s := by
      unfold zeroRows
      rw [show s + 1 = 1 + s by omega, replicate_add']
    rw [hs, wprod_append]
    have := diag_mul_ge (wprod (indW allowed) (zeroRows 1)) (wprod (indW allowed) (zeroRows s))
      (true, true)
    rw [walks_three.2] at this
    omega

theorem walks_pow (k : Nat) :
    2 ^ k ≤ wprod (indW allowed) (zeroRows (3 * k)) (true, true) (true, true) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs : zeroRows (3 * (k + 1)) = zeroRows 3 ++ zeroRows (3 * k) := by
      unfold zeroRows
      rw [show 3 * (k + 1) = 3 + 3 * k by omega, replicate_add']
    rw [hs, wprod_append]
    have := diag_mul_ge (wprod (indW allowed) (zeroRows 3))
      (wprod (indW allowed) (zeroRows (3 * k))) (true, true)
    rw [walks_three.1] at this
    rw [Nat.pow_succ]
    omega

/-- **At least `2^⌊r/3⌋` solutions** with `r ≥ 2` rows `00`. -/
theorem zero_count (r : Nat) (hr : 2 ≤ r) : 2 ^ (r / 3) ≤ solCount (zeroRows r) := by
  rw [solCount_trace _ (by rw [length_zeroRows]; exact hr)]
  have hsplit : zeroRows r = zeroRows (3 * (r / 3)) ++ zeroRows (r % 3) := by
    unfold zeroRows
    rw [← replicate_add', Nat.div_add_mod]
  have h1 := walks_pow (r / 3)
  have h2 := walks_loop (r % 3)
  have h3 := diag_mul_ge (wprod (indW allowed) (zeroRows (3 * (r / 3))))
    (wprod (indW allowed) (zeroRows (r % 3))) (true, true)
  have h4 := trace_ge (wprod (indW allowed) (zeroRows r)) (true, true)
  rw [hsplit, wprod_append] at h4
  have h5 : 2 ^ (r / 3) * 1 ≤
      wprod (indW allowed) (zeroRows (3 * (r / 3))) (true, true) (true, true) *
        wprod (indW allowed) (zeroRows (r % 3)) (true, true) (true, true) :=
    Nat.mul_le_mul h1 h2
  rw [hsplit, wprod_append]
  omega

/-! ## No Cartesian splitting -/

/-- The word that agrees with `x` where `p` holds and with `y` elsewhere. -/
def mix (r : Nat) (p : Nat → Bool) (x y : List Bool) : List Bool :=
  word r fun j => if p j then x.getD j false else y.getD j false

theorem change_point (r : Nat) (p : Nat → Bool) (h1 : ∃ i < r, p i = true)
    (h2 : ∃ j < r, p j = false) : ∃ k < r, p k ≠ p ((k + 1) % r) := by
  apply Classical.byContradiction
  intro hne
  have hall : ∀ k < r, p k = p 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : p k = p ((k + 1) % r) :=
        Classical.byContradiction fun h => hne ⟨k, by omega, h⟩
      rw [Nat.mod_eq_of_lt hk] at hk'
      rw [← hk', ih (by omega)]
  obtain ⟨i, hi, hpi⟩ := h1
  obtain ⟨j, hj, hpj⟩ := h2
  rw [hall i hi] at hpi
  rw [hall j hj, hpi] at hpj
  exact absurd hpj (by decide)

/-- **The solution set is not a Cartesian product**: for `r ≥ 3` and every partition of the
positions into two nonempty parts, combining two solutions across the partition can leave the
solution set. -/
theorem not_product (r : Nat) (hr : 3 ≤ r) (p : Nat → Bool) (h1 : ∃ i < r, p i = true)
    (h2 : ∃ j < r, p j = false) :
    ¬ ∀ x y, Sol (zeroRows r) x → Sol (zeroRows r) y → Sol (zeroRows r) (mix r p x y) := by
  intro H
  obtain ⟨k, hk, hne⟩ := change_point r p h1 h2
  obtain ⟨e0, l1, l2, _, _, _⟩ := window_positions r k hr hk
  have hbit : ∀ (b₁ b₂ : Bool) (q : Nat), q < r →
      (mix r p (word r fun _ => b₁) (word r fun _ => b₂)).getD q false =
        if p q then b₁ else b₂ := by
    intro b₁ b₂ q hq
    unfold mix
    rw [getD_word _ _ _ hq, getD_word _ _ _ hq, getD_word _ _ _ hq]
  have w1 := (H _ _ (sol_zeros r hr) (sol_ones r hr)).2 k (by rw [length_zeroRows]; exact hk)
  have w2 := (H _ _ (sol_ones r hr) (sol_zeros r hr)).2 k (by rw [length_zeroRows]; exact hk)
  rw [window_zero r _ k hk, e0, hbit _ _ _ hk, hbit _ _ _ l1, hbit _ _ _ l2] at w1 w2
  have key : ∀ b₀ b₁ b₂ : Bool, b₀ ≠ b₁ →
      allowed (row 0 0) (if b₀ then false else true) (if b₁ then false else true)
          (if b₂ then false else true) = true →
        allowed (row 0 0) (if b₀ then true else false) (if b₁ then true else false)
          (if b₂ then true else false) = true → False := by
    decide
  exact key _ _ _ hne w1 w2

end SignedWindows

end OpenNotebook
