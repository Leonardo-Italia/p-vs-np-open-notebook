import OpenNotebook.CubicSource
import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# Every variable of the cubic source occurs three times (Note 13, *Degrees and size*)

`degree G v` counts the slots of the triples of `G` that hold `v`. `cubic_degree` proves that every
variable below `12C` has degree three in the cubic formula; with `length_cubic` and
`cubic_distinct`, the incidence graph is simple, bipartite and cubic on `12C` vertices per side.
-/

namespace OpenNotebook.CubicSource

open OpenNotebook

/-- The number of slots holding `v`. -/
def degree (G : List Triple) (v : Nat) : Nat :=
  G.countP (fun c => c.1 == v) + G.countP (fun c => c.2.1 == v) + G.countP (fun c => c.2.2 == v)

theorem countP_flatMap_cons {α β : Type} (l : List α) (a : α → β) (r : α → List β)
    (q : β → Bool) :
    (l.flatMap (fun x => a x :: r x)).countP q = l.countP (fun x => q (a x)) + (l.flatMap r).countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.countP_cons, List.countP_append, ih] at *
    omega

theorem countP_flatMap_nil {α β : Type} (l : List α) (q : β → Bool) :
    (l.flatMap (fun _ => ([] : List β))).countP q = 0 := by
  simp

theorem cnt_zero (n v : Nat) (g : Nat → Nat) (h : ∀ x, x < n → g x ≠ v) :
    (List.range n).countP (fun x => g x == v) = 0 := by
  rw [List.countP_eq_zero]
  intro x hx
  simp only [beq_iff_eq]
  exact h x (List.mem_range.mp hx)

theorem cnt_one (n v : Nat) (g : Nat → Nat) (x₀ : Nat) (hx : x₀ < n) (he : g x₀ = v)
    (hinj : ∀ x, x < n → g x = v → x = x₀) :
    (List.range n).countP (fun x => g x == v) = 1 :=
  countP_eq_one_of_unique _ _ List.nodup_range (fun a b ha hb pa pb => by
      simp only [beq_iff_eq] at pa pb
      rw [hinj a (List.mem_range.mp ha) pa, hinj b (List.mem_range.mp hb) pb]) x₀
    (List.mem_range.mpr hx) (by simp [he])

/-- The degree as a sum over the columns of the construction. -/
theorem degree_cubic (F : List Triple) (v : Nat) :
    degree (cubic F) v =
      (List.range F.length).countP (fun j => 3 * j == v) +
      (List.range F.length).countP (fun j => 3 * j + 1 == v) +
      (List.range F.length).countP (fun j => 3 * j + 2 == v) +
      (List.range (3 * F.length)).countP (fun p => p == v) +
      2 * (List.range (3 * F.length)).countP (fun p => A F p == v) +
      2 * (List.range (3 * F.length)).countP (fun p => B F p == v) +
      (List.range (3 * F.length)).countP
        (fun p => (if p = 2 then tv F F.length else succ F p) == v) +
      (List.range F.length).countP (fun i => tv F i == v) +
      2 * (List.range F.length).countP (fun i => tv F (i + 1) == v) +
      3 * (List.range F.length).countP (fun i => Z F i == v) +
      3 * (List.range F.length).countP (fun i => W F i == v) +
      (List.range F.length).countP (fun i => A F (3 * i) == v) +
      (List.range F.length).countP (fun i => A F (3 * i + 1) == v) +
      (List.range F.length).countP (fun i => A F (3 * i + 2) == v) +
      (List.range F.length).countP (fun i => B F (3 * i) == v) +
      (List.range F.length).countP (fun i => B F (3 * i + 1) == v) +
      (List.range F.length).countP (fun i => B F (3 * i + 2) == v) := by
  unfold degree cubic retained equalities chain
  simp only [List.countP_append, List.countP_map, countP_flatMap_cons, countP_flatMap_nil,
    Function.comp_def]
  omega

/-! ## The successor is a permutation of the positions -/

section Succ

variable (F : List Triple)

theorem mod_succ_eq (i n : Nat) (hi : i < n) : (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  by_cases h : i + 1 < n
  · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt h
  · simp only [h, ↓reduceIte]; rw [show i + 1 = n by omega, Nat.mod_self]

theorem getD_inj (l : List Nat) (hnd : l.Nodup) (i j d e : Nat) (hi : i < l.length)
    (hj : j < l.length) (h : l.getD i d = l.getD j e) : i = j := by
  rw [getD_pos _ _ _ hi, getD_pos _ _ _ hj] at h
  exact (hnd.getElem_inj).1 h

theorem succ_inj (q₁ q₂ : Nat) (h₁ : q₁ < 3 * F.length) (h₂ : q₂ < 3 * F.length)
    (h : succ F q₁ = succ F q₂) : q₁ = q₂ := by
  have hv : var F q₁ = var F q₂ := by rw [← var_succ F q₁ h₁, h, var_succ F q₂ h₂]
  let P := positions F (var F q₁)
  have m₁ : q₁ ∈ P := (mem_positions F _ _).2 ⟨h₁, rfl⟩
  have m₂ : q₂ ∈ P := (mem_positions F _ _).2 ⟨h₂, hv.symm⟩
  have hnd : P.Nodup := nodup_positions F _
  have hpos : 0 < P.length := List.length_pos_of_mem m₁
  have l₁ := List.idxOf_lt_length_of_mem m₁
  have l₂ := List.idxOf_lt_length_of_mem m₂
  have e₁ : succ F q₁ = P.getD ((P.idxOf q₁ + 1) % P.length) q₁ := rfl
  have e₂ : succ F q₂ = P.getD ((P.idxOf q₂ + 1) % P.length) q₂ := by
    unfold succ
    rw [← hv]
  rw [e₁, e₂] at h
  have hi := getD_inj P hnd _ _ _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) h
  rw [mod_succ_eq _ _ l₁, mod_succ_eq _ _ l₂] at hi
  have : P.idxOf q₁ = P.idxOf q₂ := by
    split at hi <;> split at hi <;> omega
  rw [← List.getElem_idxOf l₁, ← List.getElem_idxOf l₂]
  simp only [this]

theorem succ_surj (p : Nat) (hp : p < 3 * F.length) : ∃ q, q < 3 * F.length ∧ succ F q = p := by
  let P := positions F (var F p)
  have hnd : P.Nodup := nodup_positions F _
  have hmem : p ∈ P := (mem_positions F _ _).2 ⟨hp, rfl⟩
  have hlt : P.idxOf p < P.length := List.idxOf_lt_length_of_mem hmem
  have hget : P[P.idxOf p] = p := List.getElem_idxOf hlt
  let k := if P.idxOf p = 0 then P.length - 1 else P.idxOf p - 1
  have hk : k < P.length := by simp only [k]; split <;> omega
  have hkm : P[k] ∈ P := List.getElem_mem _
  obtain ⟨hq, hvq⟩ := (mem_positions F _ _).1 hkm
  refine ⟨P[k], hq, ?_⟩
  have e : succ F P[k] = P.getD ((P.idxOf P[k] + 1) % P.length) P[k] := by
    unfold succ
    rw [hvq]
  have hidx : P.idxOf P[k] = k := hnd.idxOf_getElem k hk
  have hm : (k + 1) % P.length = P.idxOf p := by
    rw [mod_succ_eq _ _ hk]
    simp only [k]
    split <;> split <;> omega
  rw [e, hidx, hm, getD_pos _ _ _ hlt]
  exact hget

theorem succ_two (hF : Source F) : succ F 2 = 2 := by
  have hC : 0 < F.length := List.length_pos_iff.mpr hF.ne
  exact hF.single _ (succ_lt F 2 (by omega)) (var_succ F 2 (by omega))

/-- The second equality triples hold each copy once, except `x_τ`, whose place goes to `t_C`. -/
theorem second_copy (hF : Source F) (p : Nat) (hp : p < 3 * F.length) :
    (List.range (3 * F.length)).countP
      (fun q => (if q = 2 then tv F F.length else succ F q) == p) = if p = 2 then 0 else 1 := by
  have hC : 0 < F.length := List.length_pos_iff.mpr hF.ne
  have htop : tv F F.length = 12 * F.length - 1 := by
    unfold tv; simp only [show F.length ≠ 0 by omega, ↓reduceIte]; omega
  by_cases h2 : p = 2
  · simp only [h2, ↓reduceIte]
    apply cnt_zero
    intro x hx
    by_cases hx2 : x = 2
    · simp only [hx2, ↓reduceIte, htop]; omega
    · simp only [hx2, ↓reduceIte]
      intro h
      exact hx2 (succ_inj F x 2 hx (by omega) (h.trans (succ_two F hF).symm))
  · simp only [h2, ↓reduceIte]
    obtain ⟨q, hq, hsq⟩ := succ_surj F p hp
    have hq2 : q ≠ 2 := by
      intro h; subst h; exact h2 (hsq.symm.trans (succ_two F hF))
    apply cnt_one _ _ _ q hq (by simp only [hq2, ↓reduceIte, hsq])
    intro x hx h
    by_cases hx2 : x = 2
    · simp only [hx2, ↓reduceIte, htop] at h; omega
    · simp only [hx2, ↓reduceIte] at h
      exact succ_inj F x q hx hq (h.trans hsq.symm)

/-- The same column holds `t_C` once, at `τ`, and no other variable above the copies. -/
theorem second_high (hF : Source F) (v : Nat) (hv : 3 * F.length ≤ v) :
    (List.range (3 * F.length)).countP
      (fun q => (if q = 2 then tv F F.length else succ F q) == v) =
        if v = tv F F.length then 1 else 0 := by
  have hC : 0 < F.length := List.length_pos_iff.mpr hF.ne
  by_cases ht : v = tv F F.length
  · simp only [ht, ↓reduceIte]
    apply cnt_one _ _ _ 2 (by omega) (by simp)
    intro x hx h
    by_cases hx2 : x = 2
    · exact hx2
    · simp only [hx2, ↓reduceIte] at h
      have := succ_lt F x hx
      unfold tv at h
      simp only [show F.length ≠ 0 by omega, ↓reduceIte] at h
      omega
  · simp only [ht, ↓reduceIte]
    apply cnt_zero
    intro x hx
    by_cases hx2 : x = 2
    · simp only [hx2, ↓reduceIte]; exact fun h => ht h.symm
    · simp only [hx2, ↓reduceIte]
      have := succ_lt F x hx
      omega

end Succ

/-! ## Degree three -/

section Degree

variable (F : List Triple)

theorem tv_cases (k : Nat) : tv F k = 2 ∨ (k ≠ 0 ∧ tv F k = 9 * F.length + 3 * k - 1) := by
  unfold tv; split
  · exact Or.inl rfl
  · right; exact ⟨by assumption, rfl⟩

/-- The count of an affine column in closed form. -/
theorem cnt_aff (a : Nat) (ha : 0 < a) (n b v : Nat) :
    (List.range n).countP (fun x => a * x + b == v) =
      if b ≤ v ∧ v < a * n + b ∧ (v - b) % a = 0 then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨h1, h2, h3⟩ := h
    have hd : a * ((v - b) / a) = v - b := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)
    apply cnt_one n v (fun x => a * x + b) ((v - b) / a)
    · exact (Nat.div_lt_iff_lt_mul ha).2 (by rw [Nat.mul_comm]; omega)
    · show a * ((v - b) / a) + b = v
      omega
    · intro x _ h
      show x = (v - b) / a
      have h' : a * x + b = v := h
      have : v - b = a * x := by omega
      rw [this, Nat.mul_div_cancel_left _ ha]
  · rename_i h
    apply cnt_zero
    intro x hx e
    apply h
    have hlt : a * x < a * n := Nat.mul_lt_mul_of_pos_left hx ha
    refine ⟨by omega, by omega, ?_⟩
    rw [show v - b = a * x by omega, Nat.mul_mod_right]

theorem tv_succ (i : Nat) : tv F (i + 1) = 3 * i + (9 * F.length + 2) := by
  unfold tv
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  omega

/-- The column of the chain triples `E(t_{j-1}, z_j, w_j)`. -/
theorem tv_term (hC : 0 < F.length) (v : Nat) :
    (List.range F.length).countP (fun i => tv F i == v) =
      (if v = 2 then 1 else 0) +
        (List.range (F.length - 1)).countP (fun i => 3 * i + (9 * F.length + 2) == v) := by
  obtain ⟨m, hm⟩ : ∃ m, F.length = m + 1 := ⟨F.length - 1, by omega⟩
  rw [hm, List.range_succ_eq_map, List.countP_cons, List.countP_map]
  simp only [show m + 1 - 1 = m by omega, Function.comp_def]
  have e : (fun i => tv F (Nat.succ i) == v) = (fun i => 3 * i + (9 * F.length + 2) == v) := by
    funext i
    rw [Nat.succ_eq_add_one, tv_succ]
  rw [e, hm]
  have : tv F 0 = 2 := rfl
  simp only [this, beq_iff_eq, @eq_comm _ 2 v]
  omega

/-- The degree with every column in affine form. -/
theorem degree_affine (v : Nat) :
    degree (cubic F) v =
      (List.range F.length).countP (fun j => 3 * j + 0 == v) +
      (List.range F.length).countP (fun j => 3 * j + 1 == v) +
      (List.range F.length).countP (fun j => 3 * j + 2 == v) +
      (List.range (3 * F.length)).countP (fun p => 1 * p + 0 == v) +
      2 * (List.range (3 * F.length)).countP (fun p => 2 * p + 3 * F.length == v) +
      2 * (List.range (3 * F.length)).countP (fun p => 2 * p + (3 * F.length + 1) == v) +
      (List.range (3 * F.length)).countP
        (fun p => (if p = 2 then tv F F.length else succ F p) == v) +
      (List.range F.length).countP (fun i => tv F i == v) +
      2 * (List.range F.length).countP (fun i => 3 * i + (9 * F.length + 2) == v) +
      3 * (List.range F.length).countP (fun i => 3 * i + 9 * F.length == v) +
      3 * (List.range F.length).countP (fun i => 3 * i + (9 * F.length + 1) == v) +
      (List.range F.length).countP (fun i => 6 * i + 3 * F.length == v) +
      (List.range F.length).countP (fun i => 6 * i + (3 * F.length + 2) == v) +
      (List.range F.length).countP (fun i => 6 * i + (3 * F.length + 4) == v) +
      (List.range F.length).countP (fun i => 6 * i + (3 * F.length + 1) == v) +
      (List.range F.length).countP (fun i => 6 * i + (3 * F.length + 3) == v) +
      (List.range F.length).countP (fun i => 6 * i + (3 * F.length + 5) == v) := by
  rw [degree_cubic]
  have e1 : (fun j => 3 * j == v) = (fun j => 3 * j + 0 == v) := rfl
  have e2 : (fun p : Nat => p == v) = (fun p => 1 * p + 0 == v) := by funext p; simp only [Nat.one_mul, Nat.add_zero]
  have e3 : (fun p => A F p == v) = (fun p => 2 * p + 3 * F.length == v) := by
    funext p; unfold A; rw [Nat.add_comm]
  have e4 : (fun p => B F p == v) = (fun p => 2 * p + (3 * F.length + 1) == v) := by
    funext p; unfold B; rw [show 3 * F.length + 2 * p + 1 = 2 * p + (3 * F.length + 1) by omega]
  have e5 : (fun i => tv F (i + 1) == v) = (fun i => 3 * i + (9 * F.length + 2) == v) := by
    funext i; rw [tv_succ]
  have e6 : (fun i => Z F i == v) = (fun i => 3 * i + 9 * F.length == v) := by
    funext i; unfold Z; rw [Nat.add_comm]
  have e7 : (fun i => W F i == v) = (fun i => 3 * i + (9 * F.length + 1) == v) := by
    funext i; unfold W; rw [show 9 * F.length + 3 * i + 1 = 3 * i + (9 * F.length + 1) by omega]
  have e8 : (fun i => A F (3 * i) == v) = (fun i => 6 * i + 3 * F.length == v) := by
    funext i; unfold A; rw [show 3 * F.length + 2 * (3 * i) = 6 * i + 3 * F.length by omega]
  have e9 : (fun i => A F (3 * i + 1) == v) = (fun i => 6 * i + (3 * F.length + 2) == v) := by
    funext i; unfold A
    rw [show 3 * F.length + 2 * (3 * i + 1) = 6 * i + (3 * F.length + 2) by omega]
  have e10 : (fun i => A F (3 * i + 2) == v) = (fun i => 6 * i + (3 * F.length + 4) == v) := by
    funext i; unfold A
    rw [show 3 * F.length + 2 * (3 * i + 2) = 6 * i + (3 * F.length + 4) by omega]
  have e11 : (fun i => B F (3 * i) == v) = (fun i => 6 * i + (3 * F.length + 1) == v) := by
    funext i; unfold B
    rw [show 3 * F.length + 2 * (3 * i) + 1 = 6 * i + (3 * F.length + 1) by omega]
  have e12 : (fun i => B F (3 * i + 1) == v) = (fun i => 6 * i + (3 * F.length + 3) == v) := by
    funext i; unfold B
    rw [show 3 * F.length + 2 * (3 * i + 1) + 1 = 6 * i + (3 * F.length + 3) by omega]
  have e13 : (fun i => B F (3 * i + 2) == v) = (fun i => 6 * i + (3 * F.length + 5) == v) := by
    funext i; unfold B
    rw [show 3 * F.length + 2 * (3 * i + 2) + 1 = 6 * i + (3 * F.length + 5) by omega]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

set_option maxHeartbeats 4000000 in
/-- **Degree three.** Every variable of the cubic formula occurs in exactly three slots. -/
theorem cubic_degree (hF : Source F) (v : Nat) (hv : v < 12 * F.length) :
    degree (cubic F) v = 3 := by
  have hC : 0 < F.length := List.length_pos_iff.mpr hF.ne
  have htop : tv F F.length = 12 * F.length - 1 := by
    unfold tv; simp only [show F.length ≠ 0 by omega, ↓reduceIte]; omega
  have c1 := cnt_aff 1 (by decide)
  have c2 := cnt_aff 2 (by decide)
  have c3 := cnt_aff 3 (by decide)
  have c6 := cnt_aff 6 (by decide)
  by_cases hx : v < 3 * F.length
  · rw [degree_affine, tv_term F hC, second_copy F hF v hx]
    simp only [c1, c2, c3, c6]
    repeat' (split <;> try (exfalso; omega))
    all_goals omega
  · have h3 : 3 * F.length ≤ v := by omega
    rw [degree_affine, tv_term F hC, second_high F hF v h3, htop]
    simp only [c1, c2, c3, c6]
    repeat' (split <;> try (exfalso; omega))
    all_goals omega

end Degree

end OpenNotebook.CubicSource
