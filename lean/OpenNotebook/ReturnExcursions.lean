import OpenNotebook.TwoRunHoles
import OpenNotebook.ConsecutiveAnchors

set_option autoImplicit false
set_option warningAsError true

/-!
# Identical return excursions with different binary counts (Note 06)

The family of the section *Identical return excursions with different binary counts* of Note 06,
for every `m ≥ 1` and every choice of block types on both sides, in the carry model of
`TwoRunCertificates`.

Both runs have length `5m`; slot `i` of the zero run is column `i - 1` and slot `i` of the one run
is column `5m + i - 1`. The first `4m` slots of each run are split into quadruples, each traversed
`(4,1,2,3)` (type I, `false`) or `(2,1,4,3)` (type II, `true`) in local labels. The cycle visits
the zero-run quadruples, then `(A_i, B_i)` for `4m < i ≤ 5m`, then the one-run quadruples.

* `excOrder_perm`: one cycle through the `10m` columns.
* `exc_count`: for switches `j, k ≤ 4m`, the cell has one selection exactly when each switch is at
  local slot 1, or at local slot 3 of a type II quadruple, and none otherwise.
* `exc_total`: over `j, k ≤ 4m` the count is `(m + u)(m + v)`, with `u, v` the numbers of type II
  quadruples on the two sides.
* `exc_pattern`: local slot 1 on the opposite side witnesses every chosen type.
* `exc_signatures`: the signed degree sums of the two runs do not depend on the types; their values
  are `1 - m, -2 - m` and `m - 1, m + 2` on odd and even slots through `4m`, and `r - m - 2` and
  `m + r - 2` on the tail slots `4m + r`.
* `exc_split`: the signed degree sum of a cell is the sum of the two run signatures.
* `exc_filters`: `h = 8m`, the width is `2m + 1`, and all odd pairs through `4m` pass the band and
  closure.
* `inClass_iff`, `class_gap`: the complementary class of the odd slots gains only the tail row
  `4m + 3` and the tail column `4m + 1`; every cell has at most one selection, so the all-type-II
  and all-type-I instances differ by at least `3m² - 4m - 1` solutions in the whole class.
-/

namespace OpenNotebook
namespace ReturnExcursions

open DegreeBalance CarryProfiles TwoRunCertificates TwoRunFamilies TwoRunHoles

/-! ## The traversal -/

/-- Four consecutive columns from `c`, local label `s` at column `c + s - 1`: traversal
`(4,1,2,3)` for type I (`false`) and `(2,1,4,3)` for type II (`true`). -/
def quad (t : Bool) (c : Nat) : List Nat :=
  bif t then [c + 1, c, c + 3, c + 2] else [c + 3, c, c + 1, c + 2]

theorem mem_quad (t : Bool) (c v : Nat) : v ∈ quad t c ↔ c ≤ v ∧ v < c + 4 := by
  unfold quad
  cases t <;> simp only [Bool.cond_true, Bool.cond_false, List.mem_cons, List.not_mem_nil,
    or_false] <;> omega

/-- The zero-run quadruples, the alternating middle `(A_i, B_i)` for `4m < i ≤ 5m`, and the
one-run quadruples. -/
def excOrder (m : Nat) (TA TB : Nat → Bool) : List Nat :=
  (List.range m).flatMap (fun i => quad (TA i) (4 * i)) ++
    ((List.range m).flatMap (fun r => [4 * m + r, 9 * m + r]) ++
      (List.range m).flatMap (fun i => quad (TB i) (5 * m + 4 * i)))

theorem mem_excOrder (m : Nat) (TA TB : Nat → Bool) (v : Nat) :
    v ∈ excOrder m TA TB ↔ v < 10 * m := by
  unfold excOrder
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, mem_quad, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (⟨i, hi, hv⟩ | ⟨r, hr, hv⟩ | ⟨i, hi, hv⟩) <;> omega
  · intro hv
    by_cases h1 : v < 4 * m
    · exact Or.inl ⟨v / 4, by omega, by omega, by omega⟩
    · by_cases h2 : v < 5 * m
      · exact Or.inr (Or.inl ⟨v - 4 * m, by omega, by omega⟩)
      · by_cases h3 : v < 9 * m
        · exact Or.inr (Or.inr ⟨(v - 5 * m) / 4, by omega, by omega, by omega⟩)
        · exact Or.inr (Or.inl ⟨v - 9 * m, by omega, by omega⟩)

theorem quad_nodup (t : Bool) (c : Nat) : (quad t c).Nodup := by
  unfold quad
  cases t <;> simp [List.nodup_cons] <;> omega

theorem excOrder_nodup (m : Nat) (TA TB : Nat → Bool) : (excOrder m TA TB).Nodup := by
  unfold excOrder
  have h1 : ((List.range m).flatMap (fun i => quad (TA i) (4 * i))).Nodup := by
    apply nodup_flatMap_of _ _ List.nodup_range
    · intro i _
      exact quad_nodup _ _
    · intro a b x _ _ hxa hxb
      rw [mem_quad] at hxa hxb
      omega
  have h2 : ((List.range m).flatMap (fun r => [4 * m + r, 9 * m + r])).Nodup := by
    apply nodup_flatMap_of _ _ List.nodup_range
    · intro i hi
      have := List.mem_range.mp hi
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_false_eq_true]
      omega
    · intro a b x ha hb hxa hxb
      have := List.mem_range.mp ha
      have := List.mem_range.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
      omega
  have h3 : ((List.range m).flatMap (fun i => quad (TB i) (5 * m + 4 * i))).Nodup := by
    apply nodup_flatMap_of _ _ List.nodup_range
    · intro i _
      exact quad_nodup _ _
    · intro a b x _ _ hxa hxb
      rw [mem_quad] at hxa hxb
      omega
  rw [List.nodup_append, List.nodup_append]
  refine ⟨h1, ⟨h2, h3, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i', hi', hb⟩ := List.mem_flatMap.mp hb
    have := List.mem_range.mp hi
    have := List.mem_range.mp hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rw [mem_quad] at hb
    omega
  · intro a ha b hb
    obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
    have := List.mem_range.mp hi
    rw [mem_quad] at ha
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i', hi', hb⟩ := List.mem_flatMap.mp hb
      have := List.mem_range.mp hi'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    · obtain ⟨i', hi', hb⟩ := List.mem_flatMap.mp hb
      have := List.mem_range.mp hi'
      rw [mem_quad] at hb
      omega

/-- The traversal is a single cycle through all `10m` columns. -/
theorem excOrder_perm (m : Nat) (TA TB : Nat → Bool) :
    (excOrder m TA TB).Perm (List.range (5 * m + 5 * m)) := by
  rw [List.perm_ext_iff_of_nodup (excOrder_nodup m TA TB) List.nodup_range]
  intro v
  rw [mem_excOrder, List.mem_range]
  omega

theorem length_excOrder (m : Nat) (TA TB : Nat → Bool) : (excOrder m TA TB).length = 10 * m := by
  rw [(excOrder_perm m TA TB).length_eq, List.length_range]
  omega

/-! ## Degree words -/

/-- The degree word of the switch cell `(j, k)`. -/
def excWord (m : Nat) (TA TB : Nat → Bool) (j k : Nat) : List Nat :=
  (excOrder m TA TB).map (switchDeg (5 * m) j k)

/-- Local degrees on the zero run with the switch at local slot `l`. -/
def zeroLoc (l s : Nat) : Nat := if s < l then 0 else if s = l then 2 else 1

/-- The degrees of the active zero-run quadruple in traversal order. -/
def activeA (t : Bool) (l : Nat) : List Nat :=
  bif t then [zeroLoc l 2, zeroLoc l 1, zeroLoc l 4, zeroLoc l 3]
  else [zeroLoc l 4, zeroLoc l 1, zeroLoc l 2, zeroLoc l 3]

theorem quadA_deg (m : Nat) (TA : Nat → Bool) (a l k i : Nat) (hi : i < m) (hl : 1 ≤ l ∧ l ≤ 4) :
    (quad (TA i) (4 * i)).map (switchDeg (5 * m) (4 * a + l) k) =
      if i + 1 < a + 1 then [0, 0, 0, 0] else if i + 1 = a + 1 then activeA (TA a) l
      else [1, 1, 1, 1] := by
  have hb : (quad (TA i) (4 * i)).map (switchDeg (5 * m) (4 * a + l) k) =
      (quad (TA i) (4 * i)).map (zeroDeg (4 * a + l)) := by
    apply List.map_congr_left
    intro v hv
    rw [mem_quad] at hv
    unfold switchDeg
    exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))
  rw [hb]
  by_cases h1 : i < a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : i + 1 < a + 1))]
    unfold quad
    cases TA i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil] <;>
      unfold zeroDeg <;> repeat' split
    all_goals first | rfl | (exfalso; omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ i + 1 < a + 1))]
    by_cases h2 : i = a
    · subst h2
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      unfold quad
      rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl <;>
        cases TA i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil] <;>
        unfold zeroDeg <;> repeat' split
      all_goals first | rfl | (exfalso; omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ i + 1 = a + 1))]
      unfold quad
      cases TA i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil] <;>
        unfold zeroDeg <;> repeat' split
      all_goals first | rfl | (exfalso; omega)

theorem quadB_deg (m : Nat) (TB : Nat → Bool) (j b l i : Nat) (hl : 1 ≤ l ∧ l ≤ 4) :
    (quad (TB i) (5 * m + 4 * i)).map (switchDeg (5 * m) j (4 * b + l)) =
      if i + 1 < b + 1 then [2, 2, 2, 2] else if i + 1 = b + 1 then activeWord (TB b) l
      else [1, 1, 1, 1] := by
  have hb : (quad (TB i) (5 * m + 4 * i)).map (switchDeg (5 * m) j (4 * b + l)) =
      (quad (TB i) (5 * m + 4 * i)).map (oneDeg (5 * m) (4 * b + l)) := by
    apply List.map_congr_left
    intro v hv
    rw [mem_quad] at hv
    unfold switchDeg
    exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
  rw [hb]
  by_cases h1 : i < b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : i + 1 < b + 1))]
    unfold quad
    cases TB i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil] <;>
      unfold oneDeg <;> repeat' split
    all_goals first | rfl | (exfalso; omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ i + 1 < b + 1))]
    by_cases h2 : i = b
    · subst h2
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      unfold quad
      rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl <;>
        cases TB i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil] <;>
        unfold oneDeg <;> repeat' split
      all_goals first | rfl | (exfalso; omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ i + 1 = b + 1))]
      unfold quad
      cases TB i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil] <;>
        unfold oneDeg <;> repeat' split
      all_goals first | rfl | (exfalso; omega)

/-- The degree word at `j = 4a + l` and `k = 4b + l'`: the zero-run quadruples pin zero before the
active one and flip after it, the middle flips `2m` times, and the one-run quadruples pin one
before the active one and flip after it. -/
theorem excWord_eq (m : Nat) (TA TB : Nat → Bool) (a l b l' : Nat) (ha : a < m) (hb : b < m)
    (hl : 1 ≤ l ∧ l ≤ 4) (hl' : 1 ≤ l' ∧ l' ≤ 4) :
    excWord m TA TB (4 * a + l) (4 * b + l') =
      pairs m (a + 1) [0, 0, 0, 0] (activeA (TA a) l) [1, 1, 1, 1] ++
        (List.replicate (2 * m) 1 ++ pairs m (b + 1) [2, 2, 2, 2] (activeWord (TB b) l') [1, 1, 1, 1]) := by
  unfold excWord excOrder pairs
  rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.map_flatMap]
  have e2 : ∀ r ∈ List.range m,
      [4 * m + r, 9 * m + r].map (switchDeg (5 * m) (4 * a + l) (4 * b + l')) = [1, 1] := by
    intro r hr
    have := List.mem_range.mp hr
    simp only [List.map_cons, List.map_nil]
    unfold switchDeg zeroDeg oneDeg
    repeat' split
    all_goals first | rfl | (exfalso; omega)
  congr 1
  · exact IdentityMatrix.flatMap_congr' _ _ _
      (fun i hi => quadA_deg m TA a l _ i (List.mem_range.mp hi) hl)
  · congr 1
    · rw [IdentityMatrix.flatMap_congr' _ _ _ e2, flatMap_range_const,
        show [1, 1] = List.replicate 2 1 from rfl, List.flatten_replicate_replicate, Nat.mul_comm]
    · exact IdentityMatrix.flatMap_congr' _ _ _ (fun i _ => quadB_deg m TB _ b l' i hl')

theorem length_excWord (m : Nat) (TA TB : Nat → Bool) (j k : Nat) :
    (excWord m TA TB j k).length = 10 * m := by
  rw [excWord, List.length_map, length_excOrder]

/-! ## Path selections -/

theorem ps_zeros : ∀ x y, PathSelection [0, 0, 0, 0] x (some y) ↔ x = 0 ∧ y = 0 :=
  ps_table _ _ (fun _ _ h => by omega) (by decide)

theorem tableA (t : Bool) (l : Nat) (hl : 1 ≤ l ∧ l ≤ 4) : ∀ x, x < 2 → ∀ y, y < 2 →
    (PathSelection (activeA t l) x (some y) ↔ (x = 0 ∧ y = 1 ∧ (l = 1 ∨ (l = 3 ∧ t = true)))) := by
  rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl <;> cases t <;> decide

theorem tableB (t : Bool) (l : Nat) (hl : 1 ≤ l ∧ l ≤ 4) : ∀ x, x < 2 → ∀ y, y < 2 →
    (PathSelection (activeWord t l) x (some y) ↔ (x = 1 ∧ y = 0 ∧ (l = 1 ∨ (l = 3 ∧ t = true)))) := by
  rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl <;> cases t <;> decide

/-- The active zero-run quadruple takes zero to one at local slot 1, and at local slot 3 of type
II; otherwise it has no selection. -/
theorem ps_A (t : Bool) (l : Nat) (hl : 1 ≤ l ∧ l ≤ 4) : ∀ x y,
    PathSelection (activeA t l) x (some y) ↔ (x = 0 ∧ y = 1 ∧ (l = 1 ∨ (l = 3 ∧ t = true))) :=
  ps_table _ _ (fun _ _ h => by obtain ⟨h1, h2, -⟩ := h; omega)
    (tableA t l hl)

/-- The complementary one-run quadruple takes one back to zero under the same criterion. -/
theorem ps_B (t : Bool) (l : Nat) (hl : 1 ≤ l ∧ l ≤ 4) : ∀ x y,
    PathSelection (activeWord t l) x (some y) ↔ (x = 1 ∧ y = 0 ∧ (l = 1 ∨ (l = 3 ∧ t = true))) :=
  ps_table _ _ (fun _ _ h => by obtain ⟨h1, h2, -⟩ := h; omega)
    (tableB t l hl)

theorem exc_ps (m : Nat) (TA TB : Nat → Bool) (a l b l' : Nat) (ha : a < m) (hb : b < m)
    (hl : 1 ≤ l ∧ l ≤ 4) (hl' : 1 ≤ l' ∧ l' ≤ 4) (x : Nat) :
    PathSelection (excWord m TA TB (4 * a + l) (4 * b + l')) x (some x) ↔
      x = 0 ∧ (l = 1 ∨ (l = 3 ∧ TA a = true)) ∧ (l' = 1 ∨ (l' = 3 ∧ TB b = true)) := by
  rw [excWord_eq m TA TB a l b l' ha hb hl hl', pathSelection_append,
    pairs_eq m (a + 1) ⟨by omega, by omega⟩, pairs_eq m (b + 1) ⟨by omega, by omega⟩]
  have hZ := ps_rep_pin [0, 0, 0, 0] 0 (by omega) ps_zeros
  have hT := ps_rep_pin [2, 2, 2, 2] 1 (by omega) ps_twos
  have hA := ps_A (TA a) l hl
  have hB := ps_B (TB b) l' hl'
  constructor
  · rintro ⟨w1, h1, h2⟩
    rw [pathSelection_append] at h1
    obtain ⟨z, h3, h4⟩ := h1
    rw [pathSelection_append] at h4
    obtain ⟨w, h5, h6⟩ := h4
    have e3 := (hZ (a + 1 - 1) x z).mp h3
    obtain ⟨hz, hw, hcA⟩ := (hA z w).mp h5
    rw [pathSelection_append] at h2
    obtain ⟨w2, _, h8⟩ := h2
    rw [pathSelection_append] at h8
    obtain ⟨z', _, h10⟩ := h8
    rw [pathSelection_append] at h10
    obtain ⟨w', h11, _⟩ := h10
    obtain ⟨_, _, hcB⟩ := (hB z' w').mp h11
    refine ⟨?_, hcA, hcB⟩
    split at e3 <;> omega
  · rintro ⟨rfl, hcA, hcB⟩
    refine ⟨1, ?_, ?_⟩
    · rw [pathSelection_append]
      refine ⟨0, (hZ _ 0 0).mpr ⟨by omega, by split <;> omega⟩, ?_⟩
      rw [pathSelection_append]
      exact ⟨1, (hA 0 1).mpr ⟨rfl, rfl, hcA⟩, (ps_ones _ 1 1).mpr ⟨by omega, rfl⟩⟩
    · rw [pathSelection_append]
      refine ⟨1, (ps_flips _ 1 1).mpr ⟨by omega, by omega⟩, ?_⟩
      rw [pathSelection_append]
      refine ⟨1, (hT _ 1 1).mpr ⟨by omega, by split <;> omega⟩, ?_⟩
      rw [pathSelection_append]
      exact ⟨0, (hB 1 0).mpr ⟨rfl, rfl, hcB⟩, (ps_ones _ 0 0).mpr ⟨by omega, rfl⟩⟩

/-- Feasibility of a switch at slot `j ≤ 4m` of a side with types `T`: local slot 1, or local
slot 3 of a type II quadruple. -/
def ok (T : Nat → Bool) (j : Nat) : Nat :=
  if j % 4 = 1 ∨ (j % 4 = 3 ∧ T ((j - 1) / 4) = true) then 1 else 0

/-- **The count of a cell.** For `1 ≤ j, k ≤ 4m` the cell `(j, k)` has one selection when both
switches are feasible on their sides and none otherwise; the seed on the closing edge is zero. -/
theorem exc_count (m : Nat) (TA TB : Nat → Bool) (j k : Nat) (hj : 1 ≤ j ∧ j ≤ 4 * m)
    (hk : 1 ≤ k ∧ k ≤ 4 * m) : cycleCount (excWord m TA TB j k) = ok TA j * ok TB k := by
  obtain ⟨a, l, rfl, ha, hl⟩ : ∃ a l, j = 4 * a + l ∧ a < m ∧ 1 ≤ l ∧ l ≤ 4 :=
    ⟨(j - 1) / 4, (j - 1) % 4 + 1, by omega, by omega, by omega, by omega⟩
  obtain ⟨b, l', rfl, hb, hl'⟩ : ∃ b l', k = 4 * b + l' ∧ b < m ∧ 1 ≤ l' ∧ l' ≤ 4 :=
    ⟨(k - 1) / 4, (k - 1) % 4 + 1, by omega, by omega, by omega, by omega⟩
  have key := exc_ps m TA TB a l b l' ha hb ⟨hl.1, hl.2⟩ ⟨hl'.1, hl'.2⟩
  have hok : ∀ (T : Nat → Bool) (c n : Nat), 1 ≤ n → n ≤ 4 →
      ok T (4 * c + n) = if n = 1 ∨ (n = 3 ∧ T c = true) then 1 else 0 := by
    intro T c n h1 h2
    unfold ok
    rw [show (4 * c + n - 1) / 4 = c by omega]
    have hc : ((4 * c + n) % 4 = 1 ∨ ((4 * c + n) % 4 = 3 ∧ T c = true)) ↔
        (n = 1 ∨ (n = 3 ∧ T c = true)) := by
      cases T c <;> simp only [Bool.false_eq_true, and_false, or_false, and_true] <;> omega
    simp only [hc]
  rw [hok TA a l hl.1 hl.2, hok TB b l' hl'.1 hl'.2, cycleCount_eq]
  have h1 : ¬ PathSelection (excWord m TA TB (4 * a + l) (4 * b + l')) 1 (some 1) :=
    fun h => by have := ((key 1).mp h).1; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), Nat.add_zero]
  by_cases hA : l = 1 ∨ (l = 3 ∧ TA a = true)
  · by_cases hB : l' = 1 ∨ (l' = 3 ∧ TB b = true)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((key 0).mpr ⟨rfl, hA, hB⟩)),
        ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hB)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hB ((key 0).mp h).2.2)),
        ite_eq_right_of_eq_false _ _ (eq_false hB), Nat.mul_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hA ((key 0).mp h).2.1)),
      ite_eq_right_of_eq_false _ _ (eq_false hA), Nat.zero_mul]

theorem sum_ok (T : Nat → Bool) : ∀ n : Nat,
    ((List.range' 1 (4 * n)).map (ok T)).sum = n + (List.range n).countP T
  | 0 => rfl
  | n + 1 => by
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, ← List.range'_append_1, List.map_append,
      List.sum_append, sum_ok T n, List.range_succ, List.countP_append]
    have e : (List.range' (1 + 4 * n) 4).map (ok T) = [1, 0, if T n = true then 1 else 0, 0] := by
      simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, ok]
      rw [show (1 + 4 * n + 1 + 1 - 1) / 4 = n by omega]
      have a1 : (1 + 4 * n) % 4 = 1 := by omega
      have a2 : (1 + 4 * n + 1) % 4 = 2 := by omega
      have a3 : (1 + 4 * n + 1 + 1) % 4 = 3 := by omega
      have a4 : (1 + 4 * n + 1 + 1 + 1) % 4 = 0 := by omega
      simp only [a1, a2, a3, a4, ↓reduceIte, Nat.reduceEqDiff, false_and, or_false, false_or,
        true_and]
    rw [e, List.countP_cons, List.countP_nil]
    simp only [List.sum_cons, List.sum_nil]
    cases T n <;> simp <;> omega

theorem sum_mul_left (c : Nat) (g : Nat → Nat) : ∀ L : List Nat,
    (L.map (fun k => c * g k)).sum = c * (L.map g).sum
  | [] => by simp
  | k :: L => by
    simp only [List.map_cons, List.sum_cons, sum_mul_left c g L, Nat.mul_add]

theorem sum_mul_sum (f g : Nat → Nat) (L' : List Nat) : ∀ L : List Nat,
    (L.map (fun j => (L'.map (fun k => f j * g k)).sum)).sum = (L.map f).sum * (L'.map g).sum
  | [] => by simp
  | j :: L => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_mul_sum f g L' L, sum_mul_left, Nat.add_mul]

/-- **The subgrid count.** Over `1 ≤ j, k ≤ 4m` the family has `(m + u)(m + v)` solutions, with
`u, v` the numbers of type II quadruples on the two sides; even slots contribute none. -/
theorem exc_total (m : Nat) (TA TB : Nat → Bool) :
    ((List.range' 1 (4 * m)).map (fun j =>
        ((List.range' 1 (4 * m)).map (fun k => cycleCount (excWord m TA TB j k))).sum)).sum =
      (m + (List.range m).countP TA) * (m + (List.range m).countP TB) := by
  have e : ∀ j ∈ List.range' 1 (4 * m),
      ((List.range' 1 (4 * m)).map (fun k => cycleCount (excWord m TA TB j k))).sum =
        ((List.range' 1 (4 * m)).map (fun k => ok TA j * ok TB k)).sum := by
    intro j hj
    have := List.mem_range'_1.mp hj
    congr 1
    apply List.map_congr_left
    intro k hk
    have := List.mem_range'_1.mp hk
    exact exc_count m TA TB j k (by omega) (by omega)
  rw [List.map_congr_left e, sum_mul_sum, sum_ok, sum_ok]

/-- **Independent feasibility patterns.** Local slot 1 on the opposite side witnesses each chosen
slot-3 bit, so the `2^{2m}` choices of types give distinct feasibility patterns. -/
theorem exc_pattern (m : Nat) (TA TB : Nat → Bool) (a : Nat) (ha : a < m) :
    (0 < cycleCount (excWord m TA TB (4 * a + 3) 1) ↔ TA a = true) ∧
      (0 < cycleCount (excWord m TA TB 1 (4 * a + 3)) ↔ TB a = true) := by
  have hok1 : ∀ T : Nat → Bool, ok T 1 = 1 := by intro T; unfold ok; simp
  have hok3 : ∀ T : Nat → Bool, ok T (4 * a + 3) = if T a = true then 1 else 0 := by
    intro T
    unfold ok
    rw [show (4 * a + 3 - 1) / 4 = a by omega]
    have h3 : (4 * a + 3) % 4 = 3 := by omega
    simp [h3]
  rw [exc_count m TA TB _ _ (by omega) (by omega), exc_count m TA TB _ _ (by omega) (by omega),
    hok1, hok1, hok3, hok3]
  cases TA a <;> cases TB a <;> simp

/-! ## Signatures -/

theorem altSum_map_add (f g : Nat → Nat) : ∀ L : List Nat,
    altSum (L.map (fun v => f v + g v)) = altSum (L.map f) + altSum (L.map g)
  | [] => rfl
  | v :: L => by
    simp only [List.map_cons, altSum, altSum_map_add f g L]
    omega

theorem altSum_flatMap (g : Nat → List Nat) (hg : ∀ i, (g i).length % 2 = 0) : ∀ L : List Nat,
    altSum (L.flatMap g) = (L.map (fun i => altSum (g i))).sum
  | [] => rfl
  | i :: L => by
    rw [List.flatMap_cons, altSum_append, altSum_flatMap g hg L,
      ite_eq_left_of_eq_true _ _ (eq_true (hg i))]
    simp

/-- Exchanging the slots 2 and 4 of a quadruple does not change its signed sum: they have the same
traversal sign. -/
theorem altSum_quad (t : Bool) (c : Nat) (g : Nat → Nat) :
    altSum ((quad t c).map g) = (g c : Int) + g (c + 2) - g (c + 1) - g (c + 3) := by
  unfold quad
  cases t <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil, altSum] <;>
    omega

theorem length_flatMap_const (g : Nat → List Nat) (c : Nat) (h : ∀ i, (g i).length = c) :
    ∀ n, ((List.range n).flatMap g).length = n * c
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_const g c h n,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, h n, Nat.add_mul, Nat.one_mul]

/-- The signed degree sum along the traversal, with sign `-1` at the first position, of any degree
assignment `g`, summed block by block. It does not involve the block types. -/
def sig (m : Nat) (g : Nat → Nat) : Int :=
  ((List.range m).map (fun i => (g (4 * i) : Int) + g (4 * i + 2) - g (4 * i + 1) - g (4 * i + 3))).sum +
    ((List.range m).map (fun r => (g (9 * m + r) : Int) - g (4 * m + r))).sum +
    ((List.range m).map (fun i => (g (5 * m + 4 * i) : Int) + g (5 * m + 4 * i + 2) -
      g (5 * m + 4 * i + 1) - g (5 * m + 4 * i + 3))).sum

theorem altSum_excOrder (m : Nat) (TA TB : Nat → Bool) (g : Nat → Nat) :
    altSum ((excOrder m TA TB).map g) = sig m g := by
  have l4 : ∀ (T : Nat → Bool) (c : Nat → Nat) (i : Nat), ((quad (T i) (c i)).map g).length = 4 := by
    intro T c i
    rw [List.length_map]
    unfold quad
    cases T i <;> rfl
  have hX : altSum (((List.range m).flatMap (fun i => quad (TA i) (4 * i))).map g) =
      ((List.range m).map (fun i => (g (4 * i) : Int) + g (4 * i + 2) - g (4 * i + 1) -
        g (4 * i + 3))).sum := by
    rw [List.map_flatMap, altSum_flatMap _ (fun i => by rw [l4 TA (fun i => 4 * i) i])]
    congr 1
    exact List.map_congr_left (fun i _ => altSum_quad _ _ _)
  have hY : altSum (((List.range m).flatMap (fun r => [4 * m + r, 9 * m + r])).map g) =
      ((List.range m).map (fun r => (g (9 * m + r) : Int) - g (4 * m + r))).sum := by
    rw [List.map_flatMap, altSum_flatMap _ (fun i => by simp)]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [List.map_cons, List.map_nil, altSum]
    omega
  have hZ : altSum (((List.range m).flatMap (fun i => quad (TB i) (5 * m + 4 * i))).map g) =
      ((List.range m).map (fun i => (g (5 * m + 4 * i) : Int) + g (5 * m + 4 * i + 2) -
        g (5 * m + 4 * i + 1) - g (5 * m + 4 * i + 3))).sum := by
    rw [List.map_flatMap, altSum_flatMap _ (fun i => by rw [l4 TB (fun i => 5 * m + 4 * i) i])]
    congr 1
    exact List.map_congr_left (fun i _ => by rw [altSum_quad])
  have lX : (((List.range m).flatMap (fun i => quad (TA i) (4 * i))).map g).length % 2 = 0 := by
    rw [List.length_map, length_flatMap_const _ 4 (fun i => by
      have := l4 TA (fun i => 4 * i) i
      rwa [List.length_map] at this)]
    omega
  have lY : (((List.range m).flatMap (fun r => [4 * m + r, 9 * m + r])).map g).length % 2 = 0 := by
    rw [List.length_map, length_flatMap_const _ 2 (fun i => rfl)]
    omega
  unfold excOrder sig
  rw [List.map_append, List.map_append, altSum_append, altSum_append,
    ite_eq_left_of_eq_true _ _ (eq_true lX), ite_eq_left_of_eq_true _ _ (eq_true lY), hX, hY, hZ,
    Int.add_assoc]

/-- The signature of the zero run at switch `j`. -/
def sigA (m j : Nat) : Int := sig m (fun v => if v < 5 * m then zeroDeg j v else 0)

/-- The signature of the one run at switch `k`. -/
def sigB (m k : Nat) : Int := sig m (fun v => if v < 5 * m then 0 else oneDeg (5 * m) k v)

/-- The signed degree sum of a cell splits into the two run signatures. -/
theorem exc_split (m : Nat) (TA TB : Nat → Bool) (j k : Nat) :
    altSum (excWord m TA TB j k) = sigA m j + sigB m k := by
  unfold excWord sigA sigB
  rw [← altSum_excOrder m TA TB, ← altSum_excOrder m TA TB, ← altSum_map_add]
  congr 1
  apply List.map_congr_left
  intro v _
  unfold switchDeg
  split <;> simp

theorem sum_rep (c : Int) : ∀ n : Nat, (List.replicate n c).sum = n * c
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.sum_cons, sum_rep c n, Int.natCast_add, Int.add_mul,
      Int.natCast_one, Int.one_mul, Int.add_comm]

theorem sum_range_piece (n a : Nat) (ha : a < n) (c₁ c₂ c₃ : Int) (h : Nat → Int)
    (hf : ∀ i, i < n → h i = if i < a then c₁ else if i = a then c₂ else c₃) :
    ((List.range n).map h).sum = a * c₁ + c₂ + ((n - a - 1 : Nat) : Int) * c₃ := by
  rw [map_range_piece n a (n - a - 1) (by omega) c₁ c₂ c₃ h hf, List.sum_append, List.sum_cons,
    sum_rep, sum_rep, Int.add_assoc]

theorem sum_range_const (n : Nat) (c : Int) (h : Nat → Int) (hf : ∀ i, i < n → h i = c) :
    ((List.range n).map h).sum = n * c := by
  rw [List.map_congr_left (fun i hi => hf i (List.mem_range.mp hi)), List.map_const',
    List.length_range, sum_rep]

/-- The zero-run signatures through `4m`: `1 - m` on odd slots and `-2 - m` on even slots. -/
theorem sigA_low (m j : Nat) (hj : 1 ≤ j ∧ j ≤ 4 * m) :
    sigA m j = if j % 2 = 1 then 1 - (m : Int) else -2 - (m : Int) := by
  obtain ⟨a, l, rfl, ha, hl⟩ : ∃ a l, j = 4 * a + l ∧ a < m ∧ 1 ≤ l ∧ l ≤ 4 :=
    ⟨(j - 1) / 4, (j - 1) % 4 + 1, by omega, by omega, by omega, by omega⟩
  unfold sigA sig
  rw [sum_range_piece m a ha 0 (if l % 2 = 1 then 1 else -2) 0 _ (fun i hi => by
      simp only [show 4 * i < 5 * m by omega, show 4 * i + 1 < 5 * m by omega,
        show 4 * i + 2 < 5 * m by omega, show 4 * i + 3 < 5 * m by omega, ↓reduceIte]
      unfold zeroDeg
      repeat' split
      all_goals omega),
    sum_range_const m (-1) _ (fun r hr => by
      simp only [show ¬ 9 * m + r < 5 * m by omega, show 4 * m + r < 5 * m by omega, ↓reduceIte]
      unfold zeroDeg
      repeat' split
      all_goals omega),
    sum_range_const m 0 _ (fun i _ => by
      simp only [show ¬ 5 * m + 4 * i < 5 * m by omega, show ¬ 5 * m + 4 * i + 1 < 5 * m by omega,
        show ¬ 5 * m + 4 * i + 2 < 5 * m by omega, show ¬ 5 * m + 4 * i + 3 < 5 * m by omega,
        ↓reduceIte]
      omega)]
  repeat' split
  all_goals omega

/-- The one-run signatures through `4m`: `m - 1` on odd slots and `m + 2` on even slots. -/
theorem sigB_low (m k : Nat) (hk : 1 ≤ k ∧ k ≤ 4 * m) :
    sigB m k = if k % 2 = 1 then (m : Int) - 1 else (m : Int) + 2 := by
  obtain ⟨b, l, rfl, hb, hl⟩ : ∃ b l, k = 4 * b + l ∧ b < m ∧ 1 ≤ l ∧ l ≤ 4 :=
    ⟨(k - 1) / 4, (k - 1) % 4 + 1, by omega, by omega, by omega, by omega⟩
  unfold sigB sig
  rw [sum_range_const m 0 _ (fun i hi => by
      simp only [show 4 * i < 5 * m by omega, show 4 * i + 1 < 5 * m by omega,
        show 4 * i + 2 < 5 * m by omega, show 4 * i + 3 < 5 * m by omega, ↓reduceIte]
      omega),
    sum_range_const m 1 _ (fun r hr => by
      simp only [show ¬ 9 * m + r < 5 * m by omega, show 4 * m + r < 5 * m by omega, ↓reduceIte]
      unfold oneDeg
      repeat' split
      all_goals omega),
    sum_range_piece m b hb 0 (if l % 2 = 1 then -1 else 2) 0 _ (fun i hi => by
      simp only [show ¬ 5 * m + 4 * i < 5 * m by omega, show ¬ 5 * m + 4 * i + 1 < 5 * m by omega,
        show ¬ 5 * m + 4 * i + 2 < 5 * m by omega, show ¬ 5 * m + 4 * i + 3 < 5 * m by omega,
        ↓reduceIte]
      unfold oneDeg
      repeat' split
      all_goals omega)]
  repeat' split
  all_goals omega

/-- The zero-run signature at the tail slot `4m + r` is `r - m - 2`. -/
theorem sigA_tail (m r : Nat) (hr : 1 ≤ r ∧ r ≤ m) : sigA m (4 * m + r) = (r : Int) - m - 2 := by
  unfold sigA sig
  rw [sum_range_const m 0 _ (fun i hi => by
      simp only [show 4 * i < 5 * m by omega, show 4 * i + 1 < 5 * m by omega,
        show 4 * i + 2 < 5 * m by omega, show 4 * i + 3 < 5 * m by omega, ↓reduceIte]
      unfold zeroDeg
      repeat' split
      all_goals omega),
    sum_range_piece m (r - 1) (by omega) 0 (-2) (-1) _ (fun i hi => by
      simp only [show ¬ 9 * m + i < 5 * m by omega, show 4 * m + i < 5 * m by omega, ↓reduceIte]
      unfold zeroDeg
      repeat' split
      all_goals omega),
    sum_range_const m 0 _ (fun i _ => by
      simp only [show ¬ 5 * m + 4 * i < 5 * m by omega, show ¬ 5 * m + 4 * i + 1 < 5 * m by omega,
        show ¬ 5 * m + 4 * i + 2 < 5 * m by omega, show ¬ 5 * m + 4 * i + 3 < 5 * m by omega,
        ↓reduceIte]
      omega)]
  omega

/-- The one-run signature at the tail slot `4m + r` is `m + r - 2`. -/
theorem sigB_tail (m r : Nat) (hr : 1 ≤ r ∧ r ≤ m) : sigB m (4 * m + r) = (m : Int) + r - 2 := by
  unfold sigB sig
  rw [sum_range_const m 0 _ (fun i hi => by
      simp only [show 4 * i < 5 * m by omega, show 4 * i + 1 < 5 * m by omega,
        show 4 * i + 2 < 5 * m by omega, show 4 * i + 3 < 5 * m by omega, ↓reduceIte]
      omega),
    sum_range_piece m (r - 1) (by omega) 2 0 1 _ (fun i hi => by
      simp only [show ¬ 9 * m + i < 5 * m by omega, show 4 * m + i < 5 * m by omega, ↓reduceIte]
      unfold oneDeg
      repeat' split
      all_goals omega),
    sum_range_const m 0 _ (fun i _ => by
      simp only [show ¬ 5 * m + 4 * i < 5 * m by omega, show ¬ 5 * m + 4 * i + 1 < 5 * m by omega,
        show ¬ 5 * m + 4 * i + 2 < 5 * m by omega, show ¬ 5 * m + 4 * i + 3 < 5 * m by omega,
        ↓reduceIte]
      unfold oneDeg
      repeat' split
      all_goals omega)]
  omega

/-- **Identical signature sequences.** For all block types the signed degree sums of the two runs
are `sigA m j` and `sigB m k`, whose values are explicit on every slot. -/
theorem exc_signatures (m : Nat) (TA TB : Nat → Bool) :
    (∀ j, altSum ((excOrder m TA TB).map (fun v => if v < 5 * m then zeroDeg j v else 0)) =
      sigA m j) ∧
    (∀ k, altSum ((excOrder m TA TB).map (fun v => if v < 5 * m then 0 else oneDeg (5 * m) k v)) =
      sigB m k) ∧
    (∀ j, 1 ≤ j ∧ j ≤ 4 * m → sigA m j = if j % 2 = 1 then 1 - (m : Int) else -2 - (m : Int)) ∧
    (∀ k, 1 ≤ k ∧ k ≤ 4 * m → sigB m k = if k % 2 = 1 then (m : Int) - 1 else (m : Int) + 2) ∧
    (∀ r, 1 ≤ r ∧ r ≤ m → sigA m (4 * m + r) = (r : Int) - m - 2 ∧
      sigB m (4 * m + r) = (m : Int) + r - 2) :=
  ⟨fun _ => altSum_excOrder m TA TB _, fun _ => altSum_excOrder m TA TB _, sigA_low m, sigB_low m,
    fun r hr => ⟨sigA_tail m r hr, sigB_tail m r hr⟩⟩

/-! ## The filters -/

theorem exc_indicator (m : Nat) (TA TB : Nat → Bool) (hm : 1 ≤ m) :
    (excOrder m TA TB ++ (excOrder m TA TB).take 1).map (fun v => decide (v < 5 * m)) =
      List.replicate (4 * m) true ++
        ((List.replicate m [true, false]).flatten ++ (List.replicate (4 * m) false ++ [true])) := by
  have hmap : (excOrder m TA TB).map (fun v => decide (v < 5 * m)) =
      List.replicate (4 * m) true ++
        ((List.replicate m [true, false]).flatten ++ List.replicate (4 * m) false) := by
    unfold excOrder
    rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.map_flatMap]
    have e1 : ∀ i ∈ List.range m, (quad (TA i) (4 * i)).map (fun v => decide (v < 5 * m)) =
        List.replicate 4 true := by
      intro i hi
      have := List.mem_range.mp hi
      unfold quad
      cases TA i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil,
        List.replicate_succ, List.replicate_zero, List.cons.injEq, decide_eq_true_eq, and_true] <;>
        omega
    have e2 : ∀ r ∈ List.range m, [4 * m + r, 9 * m + r].map (fun v => decide (v < 5 * m)) =
        [true, false] := by
      intro r hr
      have := List.mem_range.mp hr
      simp only [List.map_cons, List.map_nil, List.cons.injEq, decide_eq_true_eq,
        decide_eq_false_iff_not, and_true]
      omega
    have e3 : ∀ i ∈ List.range m, (quad (TB i) (5 * m + 4 * i)).map (fun v => decide (v < 5 * m)) =
        List.replicate 4 false := by
      intro i _
      unfold quad
      cases TB i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil,
        List.replicate_succ, List.replicate_zero, List.cons.injEq, decide_eq_false_iff_not,
        and_true] <;> omega
    have c : ∀ (c : List Bool), (List.range m).flatMap (fun _ => c) = (List.replicate m c).flatten := by
      intro c
      rw [List.flatMap_def, List.map_const', List.length_range]
    rw [IdentityMatrix.flatMap_congr' _ _ _ e1, IdentityMatrix.flatMap_congr' _ _ _ e2,
      IdentityMatrix.flatMap_congr' _ _ _ e3, c, c, c, List.flatten_replicate_replicate,
      List.flatten_replicate_replicate, Nat.mul_comm m 4]
  obtain ⟨n, hn⟩ : ∃ n, 4 * m = n + 1 := ⟨4 * m - 1, by omega⟩
  rw [List.map_append, List.map_take, hmap, hn, List.replicate_succ]
  simp only [List.cons_append, List.take_succ_cons, List.take_zero, List.append_assoc]

/-- **The filters of the family.** There are `2m` crossing selection edges, so `h = 8m` and the
width is `2m + 1`; every pair of odd slots through `4m` passes the band, parity and closure. -/
theorem exc_filters (m : Nat) (TA TB : Nat → Bool) (hm : 1 ≤ m) :
    internal (5 * m) (excOrder m TA TB) = 8 * m ∧
      10 * m - internal (5 * m) (excOrder m TA TB) + 1 = 2 * m + 1 ∧
      ∀ j k, 1 ≤ j ∧ j ≤ 4 * m → 1 ≤ k ∧ k ≤ 4 * m → j % 2 = 1 → k % 2 = 1 →
        Band (8 * m) j k ∧ Closes (excWord m TA TB j k) := by
  have hint : internal (5 * m) (excOrder m TA TB) = 8 * m := by
    rw [internal_eq, length_pathEdges, exc_indicator m TA TB hm]
    have hlen : (excOrder m TA TB ++ (excOrder m TA TB).take 1).length = 10 * m + 1 := by
      rw [List.length_append, length_excOrder, List.length_take, length_excOrder]
      omega
    rw [hlen]
    obtain ⟨n, hn⟩ : ∃ n, 4 * m = n + 1 := ⟨4 * m - 1, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hrest : List.replicate (4 * m) false ++ [true] = false :: (List.replicate n false ++ [true]) := by
      rw [hn, List.replicate_succ]
      rfl
    obtain ⟨L, hL⟩ : ∃ L, (List.replicate m [true, false]).flatten ++
        (List.replicate (4 * m) false ++ [true]) = true :: L := by
      rw [hr, List.replicate_succ, List.flatten_cons]
      exact ⟨_, rfl⟩
    have h1 := GroupedInstance.changes_replicate_append n true true L
    rw [← hn, ← hL] at h1
    rw [h1, hrest, hr, changes_alt _ r,
      show false :: (List.replicate n false ++ [true]) = List.replicate (n + 1) false ++ [true] by
        rw [List.replicate_succ]; rfl,
      GroupedInstance.changes_replicate_append n false true []]
    have hc1 : RunTrees.changes [true] = 0 := rfl
    have hc2 : (if (true != true) = true then 1 else 0) = 0 := rfl
    have hc3 : (if (false != true) = true then 1 else 0) = 1 := rfl
    omega
  refine ⟨hint, by omega, fun j k hj hk hjo hko => ⟨by unfold Band; omega, ?_⟩⟩
  unfold Closes
  rw [length_excWord, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), exc_split,
    sigA_low m j hj, sigB_low m k hk, ite_eq_left_of_eq_true _ _ (eq_true hjo),
    ite_eq_left_of_eq_true _ _ (eq_true hko)]
  omega

/-! ## The whole complementary class -/

/-- Every cell has at most one selection: the zero-run switch is an anchor of degree two. -/
theorem count_le_one (m : Nat) (TA TB : Nat → Bool) (j k : Nat) (hj : 1 ≤ j ∧ j ≤ 5 * m) :
    cycleCount (excWord m TA TB j k) ≤ 1 := by
  have hne : excWord m TA TB j k ≠ [] := by
    intro e
    have := length_excWord m TA TB j k
    rw [e] at this
    simp at this
    omega
  refine (ConsecutiveAnchors.anchor_subsets _ hne ?_ ?_).2
  · intro d hd
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hd
    unfold switchDeg zeroDeg oneDeg
    repeat' split
    all_goals omega
  · refine ⟨2, List.mem_map.mpr ⟨j - 1, (mem_excOrder m TA TB _).mpr (by omega), ?_⟩, by omega⟩
    unfold switchDeg zeroDeg
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : j - 1 < 5 * m)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ j - 1 + 1 < j)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega : j - 1 + 1 = j))]

/-- Membership in the complementary class of the odd slots: zero-run signature `1 - m` and
one-run signature `m - 1`. -/
def inClass (m j k : Nat) : Prop := sigA m j = 1 - (m : Int) ∧ sigB m k = (m : Int) - 1

instance (m j k : Nat) : Decidable (inClass m j k) := by unfold inClass; infer_instance

/-- The class contains the odd slots through `4m`, the tail row `4m + 3` and the tail column
`4m + 1`, and nothing else. -/
theorem inClass_iff (m j k : Nat) (hj : 1 ≤ j ∧ j ≤ 5 * m) (hk : 1 ≤ k ∧ k ≤ 5 * m) :
    inClass m j k ↔ ((j ≤ 4 * m ∧ j % 2 = 1) ∨ j = 4 * m + 3) ∧
      ((k ≤ 4 * m ∧ k % 2 = 1) ∨ k = 4 * m + 1) := by
  have hA : sigA m j = 1 - (m : Int) ↔ ((j ≤ 4 * m ∧ j % 2 = 1) ∨ j = 4 * m + 3) := by
    by_cases h : j ≤ 4 * m
    · rw [sigA_low m j ⟨hj.1, h⟩]
      split <;> omega
    · obtain ⟨r, rfl, hr⟩ : ∃ r, j = 4 * m + r ∧ 1 ≤ r ∧ r ≤ m := ⟨j - 4 * m, by omega, by omega, by omega⟩
      rw [sigA_tail m r hr]
      omega
  have hB : sigB m k = (m : Int) - 1 ↔ ((k ≤ 4 * m ∧ k % 2 = 1) ∨ k = 4 * m + 1) := by
    by_cases h : k ≤ 4 * m
    · rw [sigB_low m k ⟨hk.1, h⟩]
      split <;> omega
    · obtain ⟨r, rfl, hr⟩ : ∃ r, k = 4 * m + r ∧ 1 ≤ r ∧ r ≤ m := ⟨k - 4 * m, by omega, by omega, by omega⟩
      rw [sigB_tail m r hr]
      omega
  unfold inClass
  rw [hA, hB]

/-- The contribution of a cell to the complementary class. -/
def cellF (m : Nat) (TA TB : Nat → Bool) (j k : Nat) : Nat :=
  if inClass m j k then cycleCount (excWord m TA TB j k) else 0

/-- The number of solutions in the complementary class, over all switch slots `1, …, 5m`. -/
def classCount (m : Nat) (TA TB : Nat → Bool) : Nat :=
  ((List.range' 1 (5 * m)).map (fun j => ((List.range' 1 (5 * m)).map (cellF m TA TB j)).sum)).sum

theorem sum_map_le (f g : Nat → Nat) : ∀ L : List Nat, (∀ x ∈ L, f x ≤ g x) →
    (L.map f).sum ≤ (L.map g).sum
  | [], _ => by simp
  | x :: L, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_le f g L (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x List.mem_cons_self
    omega

theorem sum_add_map (f g : Nat → Nat) : ∀ L : List Nat,
    (L.map (fun j => f j + g j)).sum = (L.map f).sum + (L.map g).sum
  | [] => rfl
  | x :: L => by
    simp only [List.map_cons, List.sum_cons, sum_add_map f g L]
    omega

theorem sum_mul_right (c : Nat) (g : Nat → Nat) (L : List Nat) :
    (L.map (fun k => g k * c)).sum = (L.map g).sum * c := by
  rw [Nat.mul_comm, ← sum_mul_left]
  congr 1
  exact List.map_congr_left (fun k _ => Nat.mul_comm _ _)

theorem sum_split_rows (G : Nat → Nat → Nat) (A B : List Nat) :
    ((A ++ B).map (fun j => ((A ++ B).map (G j)).sum)).sum =
      (A.map (fun j => (A.map (G j)).sum)).sum + (A.map (fun j => (B.map (G j)).sum)).sum +
        (B.map (fun j => ((A ++ B).map (G j)).sum)).sum := by
  rw [List.map_append, List.sum_append]
  simp only [List.map_append, List.sum_append]
  rw [sum_add_map]

theorem sum_indicator (P : Nat → Prop) [DecidablePred P] : ∀ L : List Nat,
    (L.map (fun x => if P x then 1 else 0)).sum = L.countP (fun x => decide (P x))
  | [] => rfl
  | x :: L => by
    rw [List.map_cons, List.sum_cons, sum_indicator P L, List.countP_cons]
    by_cases h : P x <;> simp [h] <;> omega

theorem count_odd (m : Nat) :
    ((List.range' 1 (4 * m)).map (fun x => if x % 2 = 1 then 1 else 0)).sum = 2 * m := by
  rw [sum_indicator, show 4 * m = 2 * (2 * m) by omega]
  exact countP_parity 1 (2 * m)

theorem count_single (m c : Nat) :
    ((List.range' (4 * m + 1) m).map (fun x => if x = 4 * m + c then 1 else 0)).sum ≤ 1 := by
  rw [sum_indicator]
  have h := List.nodup_iff_count.mp (List.nodup_range' (s := 4 * m + 1) (n := m)) (4 * m + c)
  rw [List.count_eq_countP] at h
  have e : (List.range' (4 * m + 1) m).countP (fun x => decide (x = 4 * m + c)) =
      (List.range' (4 * m + 1) m).countP (fun x => x == 4 * m + c) := by
    apply List.countP_congr
    intro x _
    simp
  omega

theorem split_range (m : Nat) :
    List.range' 1 (5 * m) = List.range' 1 (4 * m) ++ List.range' (4 * m + 1) m := by
  rw [show 5 * m = 4 * m + m by omega, ← List.range'_append_1, Nat.add_comm 1 (4 * m)]

theorem ok_true (j : Nat) : ok (fun _ => true) j = if j % 2 = 1 then 1 else 0 := by
  unfold ok
  by_cases h : j % 2 = 1
  · have hc : j % 4 = 1 ∨ (j % 4 = 3 ∧ (fun _ => true) ((j - 1) / 4) = true) := by
      rcases (by omega : j % 4 = 1 ∨ j % 4 = 3) with h1 | h3
      · exact Or.inl h1
      · exact Or.inr ⟨h3, rfl⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · have hc : ¬ (j % 4 = 1 ∨ (j % 4 = 3 ∧ (fun _ => true) ((j - 1) / 4) = true)) := by
      rintro (h1 | ⟨h3, _⟩) <;> omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **The difference persists in the whole class.** Even with the tail row and column, which add
at most `4m + 1` cells, the all-type-II instance has at least `3m² - 4m - 1` more solutions in the
complementary class than the all-type-I instance, although the two have identical signature
sequences. -/
theorem class_gap (m : Nat) :
    3 * (m * m) + classCount m (fun _ => false) (fun _ => false) ≤
      classCount m (fun _ => true) (fun _ => true) + (4 * m + 1) := by
  have hcc : ∀ TA TB, classCount m TA TB =
      ((List.range' 1 (4 * m)).map (fun j => ((List.range' 1 (4 * m)).map (cellF m TA TB j)).sum)).sum +
      ((List.range' 1 (4 * m)).map (fun j =>
        ((List.range' (4 * m + 1) m).map (cellF m TA TB j)).sum)).sum +
      ((List.range' (4 * m + 1) m).map (fun j =>
        ((List.range' 1 (5 * m)).map (cellF m TA TB j)).sum)).sum := by
    intro TA TB
    unfold classCount
    rw [split_range m]
    exact sum_split_rows _ _ _
  -- the all-type-II count on the odd subgrid
  have hII : ∀ j k, 1 ≤ j ∧ j ≤ 4 * m → 1 ≤ k ∧ k ≤ 4 * m →
      cellF m (fun _ => true) (fun _ => true) j k =
        cycleCount (excWord m (fun _ => true) (fun _ => true) j k) := by
    intro j k hj hk
    unfold cellF
    rw [exc_count m _ _ j k hj hk, ok_true, ok_true]
    have hc := inClass_iff m j k ⟨hj.1, by omega⟩ ⟨hk.1, by omega⟩
    by_cases h : inClass m j k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      have := (not_congr hc).mp h
      split <;> split <;> omega
  have lowII : 4 * (m * m) ≤ classCount m (fun _ => true) (fun _ => true) := by
    rw [hcc]
    have t := exc_total m (fun _ => true) (fun _ => true)
    simp only [List.countP_true, List.length_range] at t
    have e : ((List.range' 1 (4 * m)).map (fun j =>
        ((List.range' 1 (4 * m)).map (cellF m (fun _ => true) (fun _ => true) j)).sum)).sum =
        (m + m) * (m + m) := by
      rw [← t]
      congr 1
      apply List.map_congr_left
      intro j hj
      congr 1
      apply List.map_congr_left
      intro k hk
      exact hII j k (by have := List.mem_range'_1.mp hj; omega)
        (by have := List.mem_range'_1.mp hk; omega)
    have e4 : (m + m) * (m + m) = 4 * (m * m) := by
      rw [Nat.add_mul, Nat.mul_add]
      generalize m * m = M
      omega
    rw [e, e4]
    exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  have upI : classCount m (fun _ => false) (fun _ => false) ≤ m * m + (4 * m + 1) := by
    rw [hcc]
    have b1 : ((List.range' 1 (4 * m)).map (fun j =>
        ((List.range' 1 (4 * m)).map (cellF m (fun _ => false) (fun _ => false) j)).sum)).sum ≤
        m * m := by
      have t := exc_total m (fun _ => false) (fun _ => false)
      rw [show (List.range m).countP (fun _ => false) = 0 from List.countP_eq_zero.mpr (by simp),
        Nat.add_zero] at t
      rw [← t]
      apply sum_map_le
      intro j hj
      apply sum_map_le
      intro k _
      unfold cellF
      split <;> omega
    have b2 : ((List.range' 1 (4 * m)).map (fun j =>
        ((List.range' (4 * m + 1) m).map (cellF m (fun _ => false) (fun _ => false) j)).sum)).sum ≤
        2 * m := by
      have step : ∀ j ∈ List.range' 1 (4 * m),
          ((List.range' (4 * m + 1) m).map (cellF m (fun _ => false) (fun _ => false) j)).sum ≤
            (if j % 2 = 1 then 1 else 0) := by
        intro j hj
        have hj' := List.mem_range'_1.mp hj
        have h1 : ((List.range' (4 * m + 1) m).map (cellF m (fun _ => false) (fun _ => false) j)).sum ≤
            ((List.range' (4 * m + 1) m).map (fun k =>
              (if j % 2 = 1 then 1 else 0) * (if k = 4 * m + 1 then 1 else 0))).sum := by
          apply sum_map_le
          intro k hk
          have hk' := List.mem_range'_1.mp hk
          unfold cellF
          have hc := inClass_iff m j k ⟨hj'.1, by omega⟩ ⟨by omega, by omega⟩
          have := count_le_one m (fun _ => false) (fun _ => false) j k ⟨hj'.1, by omega⟩
          by_cases h : inClass m j k
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
            have := hc.mp h
            repeat' split
            all_goals omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
            exact Nat.zero_le _
        rw [sum_mul_left] at h1
        have := count_single m 1
        by_cases hj2 : j % 2 = 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hj2)] at h1 ⊢
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hj2)] at h1 ⊢
          omega
      have := sum_map_le _ _ _ step
      rw [count_odd] at this
      exact this
    have b3 : ((List.range' (4 * m + 1) m).map (fun j =>
        ((List.range' 1 (5 * m)).map (cellF m (fun _ => false) (fun _ => false) j)).sum)).sum ≤
        2 * m + 1 := by
      have col : ((List.range' 1 (5 * m)).map (fun k =>
          if (k ≤ 4 * m ∧ k % 2 = 1) ∨ k = 4 * m + 1 then 1 else 0)).sum ≤ 2 * m + 1 := by
        rw [split_range, List.map_append, List.sum_append]
        have e1 : ((List.range' 1 (4 * m)).map (fun k =>
            if (k ≤ 4 * m ∧ k % 2 = 1) ∨ k = 4 * m + 1 then 1 else 0)).sum = 2 * m := by
          rw [← count_odd m]
          congr 1
          apply List.map_congr_left
          intro k hk
          have := List.mem_range'_1.mp hk
          by_cases h : k % 2 = 1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl ⟨by omega, h⟩)),
              ite_eq_left_of_eq_true _ _ (eq_true h)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              ite_eq_right_of_eq_false _ _ (eq_false h)]
        have e2 : ((List.range' (4 * m + 1) m).map (fun k =>
            if (k ≤ 4 * m ∧ k % 2 = 1) ∨ k = 4 * m + 1 then 1 else 0)).sum =
            ((List.range' (4 * m + 1) m).map (fun k => if k = 4 * m + 1 then 1 else 0)).sum := by
          congr 1
          apply List.map_congr_left
          intro k hk
          have := List.mem_range'_1.mp hk
          by_cases h : k = 4 * m + 1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr h)),
              ite_eq_left_of_eq_true _ _ (eq_true h)]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
              ite_eq_right_of_eq_false _ _ (eq_false h)]
        have := count_single m 1
        omega
      have step : ∀ j ∈ List.range' (4 * m + 1) m,
          ((List.range' 1 (5 * m)).map (cellF m (fun _ => false) (fun _ => false) j)).sum ≤
            (if j = 4 * m + 3 then 1 else 0) * (2 * m + 1) := by
        intro j hj
        have hj' := List.mem_range'_1.mp hj
        have h1 : ((List.range' 1 (5 * m)).map (cellF m (fun _ => false) (fun _ => false) j)).sum ≤
            ((List.range' 1 (5 * m)).map (fun k => (if j = 4 * m + 3 then 1 else 0) *
              (if (k ≤ 4 * m ∧ k % 2 = 1) ∨ k = 4 * m + 1 then 1 else 0))).sum := by
          apply sum_map_le
          intro k hk
          have hk' := List.mem_range'_1.mp hk
          unfold cellF
          have hc := inClass_iff m j k ⟨by omega, by omega⟩ ⟨hk'.1, by omega⟩
          have := count_le_one m (fun _ => false) (fun _ => false) j k ⟨by omega, by omega⟩
          by_cases h : inClass m j k
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
            have := hc.mp h
            repeat' split
            all_goals omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
            exact Nat.zero_le _
        rw [sum_mul_left] at h1
        exact Nat.le_trans h1 (Nat.mul_le_mul_left _ col)
      have h := sum_map_le _ _ _ step
      rw [sum_mul_right] at h
      have h3 := count_single m 3
      have : ((List.range' (4 * m + 1) m).map (fun j => if j = 4 * m + 3 then 1 else 0)).sum *
          (2 * m + 1) ≤ 1 * (2 * m + 1) := Nat.mul_le_mul_right _ h3
      omega
    generalize m * m = M at b1 ⊢
    omega
  generalize m * m = M at lowII upI ⊢
  omega

end ReturnExcursions
end OpenNotebook
