import OpenNotebook.TwoRunFamilies

set_option autoImplicit false
set_option warningAsError true

/-!
# A fixed switch row with independently placed holes (Note 06)

The section *A fixed switch row with independently placed holes* of Note 06, for every `m ≥ 1`
and every choice of block types, in the carry model of `TwoRunCertificates`.

The zero run has length six and the one run length `2 + 4m`; slot `i` of the zero run is column
`i - 1` and slot `i` of the one run is column `5 + i`. The cycle starts with
`(A₁, A₄, B₁, B₂, A₅, A₂, A₆, A₃)` and continues with `m` blocks of four consecutive one-run slots,
traversed `(4,1,2,3)` (type `false`) or `(2,1,4,3)` (type `true`) in local labels. The zero-run
switch is fixed at `j = 3`.

* `rowOrder_perm`: the traversal is one cycle through the `8 + 4m` columns.
* `row_count`: for `3 ≤ k ≤ 2 + 4m`, the cell `(3, k)` has one selection when `k` is local slot 1
  of a block, or local slot 3 of a block of type `true`, and none otherwise.
* `row_total`: the exact count over `k ≥ 3` is `m` plus the number of blocks of type `true`.
* `row_subset`: the optional slots realize the prescribed types independently.
* `row_filters`: `h = 4m + 4`; at `j = 3` the band keeps exactly the odd `k`, and every odd `k`
  passes closure, also the rejected ones.
* `row_intervals`: with only the first type, the feasible odd, closure-compatible cells form `m`
  separate intervals.
* `row_solutions`: the same counts for actual edge subsets, which solve the weighted equation.
-/

namespace OpenNotebook
namespace TwoRunHoles

open DegreeBalance CarryProfiles TwoRunCertificates TwoRunFamilies

/-! ## The traversal -/

/-- The prefix `(A₁, A₄, B₁, B₂, A₅, A₂, A₆, A₃)` in columns. -/
def rowPrefix : List Nat := [0, 3, 6, 7, 4, 1, 5, 2]

/-- Block `i` on the one-run slots `B_{4i+3}, …, B_{4i+6}`, with local label `s` at column
`4i + 7 + s`: traversal `(4,1,2,3)` for type `false` and `(2,1,4,3)` for type `true`. -/
def block (T : Nat → Bool) (i : Nat) : List Nat :=
  bif T i then [4 * i + 9, 4 * i + 8, 4 * i + 11, 4 * i + 10]
  else [4 * i + 11, 4 * i + 8, 4 * i + 9, 4 * i + 10]

/-- The whole traversal for `m` blocks of types `T 0, …, T (m-1)`. -/
def rowOrder (m : Nat) (T : Nat → Bool) : List Nat :=
  rowPrefix ++ (List.range m).flatMap (block T)

theorem mem_block (T : Nat → Bool) (i v : Nat) :
    v ∈ block T i ↔ 4 * i + 8 ≤ v ∧ v < 4 * i + 12 := by
  unfold block
  cases T i <;> simp only [Bool.cond_true, Bool.cond_false, List.mem_cons, List.not_mem_nil,
    or_false] <;> omega

theorem mem_rowOrder (m : Nat) (T : Nat → Bool) (v : Nat) : v ∈ rowOrder m T ↔ v < 8 + 4 * m := by
  unfold rowOrder rowPrefix
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, mem_block, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨i, hi, hv⟩) <;> omega
  · intro hv
    by_cases h : v < 8
    · left
      omega
    · exact Or.inr ⟨(v - 8) / 4, by omega, by omega, by omega⟩

theorem rowOrder_nodup (m : Nat) (T : Nat → Bool) : (rowOrder m T).Nodup := by
  unfold rowOrder
  rw [List.nodup_append]
  refine ⟨by decide, ?_, ?_⟩
  · apply nodup_flatMap_of _ _ List.nodup_range
    · intro i _
      unfold block
      cases T i <;> simp [List.nodup_cons] <;> omega
    · intro a b x _ _ hxa hxb
      rw [mem_block] at hxa hxb
      omega
  · intro a ha b hb
    obtain ⟨i, _, hb⟩ := List.mem_flatMap.mp hb
    rw [mem_block] at hb
    simp only [rowPrefix, List.mem_cons, List.not_mem_nil, or_false] at ha
    omega

/-- The traversal is a single cycle through all `8 + 4m` columns. -/
theorem rowOrder_perm (m : Nat) (T : Nat → Bool) :
    (rowOrder m T).Perm (List.range (6 + (2 + 4 * m))) := by
  rw [List.perm_ext_iff_of_nodup (rowOrder_nodup m T) List.nodup_range]
  intro v
  rw [mem_rowOrder, List.mem_range]
  omega

theorem length_rowOrder (m : Nat) (T : Nat → Bool) : (rowOrder m T).length = 8 + 4 * m := by
  rw [(rowOrder_perm m T).length_eq, List.length_range]
  omega

/-! ## Degree words -/

/-- The degree word of the switch cell `(3, k)`. -/
def rowWord (m : Nat) (T : Nat → Bool) (k : Nat) : List Nat := (rowOrder m T).map (switchDeg 6 3 k)

/-- Local degrees in the block holding the one-run switch at local slot `l`: two before it, zero
at it and one after it. -/
def locDeg (l s : Nat) : Nat := if s < l then 2 else if s = l then 0 else 1

/-- The degrees of the active block in traversal order. -/
def activeWord (t : Bool) (l : Nat) : List Nat :=
  bif t then [locDeg l 2, locDeg l 1, locDeg l 4, locDeg l 3]
  else [locDeg l 4, locDeg l 1, locDeg l 2, locDeg l 3]

theorem block_deg (T : Nat → Bool) (a l i : Nat) (hl : 1 ≤ l ∧ l ≤ 4) :
    (block T i).map (switchDeg 6 3 (2 + 4 * a + l)) =
      if i + 1 < a + 1 then [2, 2, 2, 2] else if i + 1 = a + 1 then activeWord (T a) l
      else [1, 1, 1, 1] := by
  have hb : (block T i).map (switchDeg 6 3 (2 + 4 * a + l)) =
      (block T i).map (oneDeg 6 (2 + 4 * a + l)) := by
    apply List.map_congr_left
    intro v hv
    rw [mem_block] at hv
    unfold switchDeg
    exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
  rw [hb]
  by_cases h1 : i < a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : i + 1 < a + 1))]
    unfold block
    cases T i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil] <;>
      unfold oneDeg <;> repeat' split
    all_goals first | rfl | (exfalso; omega)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ i + 1 < a + 1))]
    by_cases h2 : i = a
    · subst h2
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
      unfold block
      rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4) with rfl | rfl | rfl | rfl <;>
        cases T i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil] <;>
        unfold oneDeg <;> repeat' split
      all_goals first | rfl | (exfalso; omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ i + 1 = a + 1))]
      unfold block
      cases T i <;> simp only [Bool.cond_true, Bool.cond_false, List.map_cons, List.map_nil] <;>
        unfold oneDeg <;> repeat' split
      all_goals first | rfl | (exfalso; omega)

/-- The degree word at `k = 2 + 4a + l`, the local slot `l` of block `a`: the prefix degrees
`(0,1,2,2,1,0,1,2)`, four degrees two in each earlier block, the active block, and four flips in
each later block. -/
theorem rowWord_eq (m : Nat) (T : Nat → Bool) (a l : Nat) (hl : 1 ≤ l ∧ l ≤ 4) :
    rowWord m T (2 + 4 * a + l) =
      [0, 1, 2, 2, 1, 0, 1, 2] ++ pairs m (a + 1) [2, 2, 2, 2] (activeWord (T a) l) [1, 1, 1, 1] := by
  unfold rowWord rowOrder pairs
  rw [List.map_append, List.map_flatMap]
  congr 1
  · have e : ∀ v ∈ rowPrefix, switchDeg 6 3 (2 + 4 * a + l) v = switchDeg 6 3 3 v := by
      intro v hv
      simp only [rowPrefix, List.mem_cons, List.not_mem_nil, or_false] at hv
      unfold switchDeg zeroDeg oneDeg
      repeat' split
      all_goals omega
    rw [List.map_congr_left e]
    rfl
  · exact IdentityMatrix.flatMap_congr' _ _ _ (fun i _ => block_deg T a l i hl)

theorem length_rowWord (m : Nat) (T : Nat → Bool) (k : Nat) : (rowWord m T k).length = 8 + 4 * m := by
  rw [rowWord, List.length_map, length_rowOrder]

/-! ## Path selections -/

theorem ps_exit_le : ∀ (D : List Nat) (x y : Nat), PathSelection D x (some y) → y ≤ 1
  | [], x, y, h => by
    have := h.2 y rfl
    have := h.1
    omega
  | _ :: rest, _, y, h => by
    obtain ⟨_, z, _, _, hz⟩ := h
    exact ps_exit_le rest z y hz

/-- A path table checked on binary bits holds for all entering and exit values. -/
theorem ps_table (D : List Nat) (R : Nat → Nat → Prop) (hR : ∀ x y, R x y → x ≤ 1 ∧ y ≤ 1)
    (h : ∀ x, x < 2 → ∀ y, y < 2 → (PathSelection D x (some y) ↔ R x y)) :
    ∀ x y, PathSelection D x (some y) ↔ R x y := by
  intro x y
  by_cases hx : x < 2
  · by_cases hy : y < 2
    · exact h x hx y hy
    · exact ⟨fun p => absurd (ps_exit_le D x y p) (by omega),
        fun r => absurd (hR x y r).2 (by omega)⟩
  · exact ⟨fun p => absurd p.entering_le (by omega), fun r => absurd (hR x y r).1 (by omega)⟩

/-- The prefix forces zero on the closing edge and leaves one at entry to the blocks. -/
theorem ps_prefix : ∀ x y, PathSelection [0, 1, 2, 2, 1, 0, 1, 2] x (some y) ↔ x = 0 ∧ y = 1 :=
  ps_table _ _ (fun _ _ h => by omega) (by decide)

theorem ps_twos : ∀ x y, PathSelection [2, 2, 2, 2] x (some y) ↔ x = 1 ∧ y = 1 :=
  ps_table _ _ (fun _ _ h => by omega) (by decide)

theorem ps_ones (r x y : Nat) :
    PathSelection (List.replicate r [1, 1, 1, 1]).flatten x (some y) ↔ x ≤ 1 ∧ y = x := by
  rw [show [1, 1, 1, 1] = List.replicate 4 1 from rfl, List.flatten_replicate_replicate, ps_flips]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- The active block takes one to zero exactly at local slot 1, and at local slot 3 in the second
traversal. -/
theorem active_table : ∀ t : Bool, ∀ l, l < 5 → 1 ≤ l →
    (PathSelection (activeWord t l) 1 (some 0) ↔ l = 1 ∨ (l = 3 ∧ t = true)) := by
  decide

/-- The seed on the closing edge must be zero, and the active block must take one to zero. -/
theorem row_ps (m : Nat) (T : Nat → Bool) (a l : Nat) (ha : a < m) (hl : 1 ≤ l ∧ l ≤ 4) (x : Nat) :
    PathSelection (rowWord m T (2 + 4 * a + l)) x (some x) ↔
      x = 0 ∧ PathSelection (activeWord (T a) l) 1 (some 0) := by
  rw [rowWord_eq m T a l hl, pathSelection_append, pairs_eq m (a + 1) ⟨by omega, by omega⟩]
  have hB := ps_rep_pin [2, 2, 2, 2] 1 (by omega) ps_twos
  constructor
  · rintro ⟨z, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := (ps_prefix x z).mp h1
    rw [pathSelection_append] at h2
    obtain ⟨w, h3, h4⟩ := h2
    have hw := (hB (a + 1 - 1) 1 w).mp h3
    have hw1 : w = 1 := by split at hw <;> omega
    subst hw1
    rw [pathSelection_append] at h4
    obtain ⟨u, h5, h6⟩ := h4
    have := (ps_ones _ u 0).mp h6
    obtain ⟨_, rfl⟩ := this
    exact ⟨rfl, h5⟩
  · rintro ⟨rfl, hA⟩
    refine ⟨1, (ps_prefix 0 1).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [pathSelection_append]
    refine ⟨1, (hB (a + 1 - 1) 1 1).mpr ⟨by omega, by split <;> omega⟩, ?_⟩
    rw [pathSelection_append]
    exact ⟨0, hA, (ps_ones _ 0 0).mpr ⟨by omega, rfl⟩⟩

/-- **The count of the cell `(3, 2 + 4a + l)`.** One selection at local slot 1 of every block and
at local slot 3 of the blocks of the second type, none otherwise. -/
theorem row_count (m : Nat) (T : Nat → Bool) (a l : Nat) (ha : a < m) (hl : 1 ≤ l ∧ l ≤ 4) :
    cycleCount (rowWord m T (2 + 4 * a + l)) = if l = 1 ∨ (l = 3 ∧ T a = true) then 1 else 0 := by
  have h1 : ¬ PathSelection (rowWord m T (2 + 4 * a + l)) 1 (some 1) :=
    fun h => by have := (row_ps m T a l ha hl 1).mp h; omega
  have h0 : PathSelection (rowWord m T (2 + 4 * a + l)) 0 (some 0) ↔
      (l = 1 ∨ (l = 3 ∧ T a = true)) := by
    rw [row_ps m T a l ha hl 0, active_table (T a) l (by omega) hl.1]
    simp
  rw [cycleCount_eq, ite_eq_right_of_eq_false _ _ (eq_false h1), Nat.add_zero]
  by_cases hc : l = 1 ∨ (l = 3 ∧ T a = true)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (h0.mpr hc)), ite_eq_left_of_eq_true _ _ (eq_true hc)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (h0.mp h))),
      ite_eq_right_of_eq_false _ _ (eq_false hc)]

/-- The same count indexed by the one-run switch `k`: local slot 1 is `k ≡ 3 (mod 4)` and local
slot 3 is `k ≡ 1 (mod 4)`, in block `(k - 3) / 4`. -/
theorem row_count_k (m : Nat) (T : Nat → Bool) (k : Nat) (hk : 3 ≤ k ∧ k ≤ 2 + 4 * m) :
    cycleCount (rowWord m T k) =
      if k % 4 = 3 ∨ (k % 4 = 1 ∧ T ((k - 3) / 4) = true) then 1 else 0 := by
  obtain ⟨a, l, rfl, ha, hl⟩ : ∃ a l, k = 2 + 4 * a + l ∧ a < m ∧ 1 ≤ l ∧ l ≤ 4 :=
    ⟨(k - 3) / 4, (k - 3) % 4 + 1, by omega, by omega, by omega, by omega⟩
  rw [row_count m T a l ha hl, show (2 + 4 * a + l - 3) / 4 = a by omega]
  have hc : (l = 1 ∨ (l = 3 ∧ T a = true)) ↔
      ((2 + 4 * a + l) % 4 = 3 ∨ ((2 + 4 * a + l) % 4 = 1 ∧ T a = true)) := by
    cases T a <;> simp only [Bool.false_eq_true, and_false, or_false, and_true] <;> omega
  simp only [hc]

/-- **The optional slots realize any prescribed types.** Local slot 1 of block `a` is always
feasible, and local slot 3 exactly when the block has the second type. -/
theorem row_subset (m : Nat) (T : Nat → Bool) (a : Nat) (ha : a < m) :
    cycleCount (rowWord m T (4 * a + 3)) = 1 ∧
      (0 < cycleCount (rowWord m T (4 * a + 5)) ↔ T a = true) := by
  have e1 := row_count m T a 1 ha (by omega)
  have e3 := row_count m T a 3 ha (by omega)
  rw [show 2 + 4 * a + 1 = 4 * a + 3 by omega] at e1
  rw [show 2 + 4 * a + 3 = 4 * a + 5 by omega] at e3
  refine ⟨by rw [e1]; simp, ?_⟩
  rw [e3]
  cases T a <;> simp

theorem sum_row (T : Nat → Bool) : ∀ n : Nat,
    ((List.range' 3 (4 * n)).map
        (fun k => if k % 4 = 3 ∨ (k % 4 = 1 ∧ T ((k - 3) / 4) = true) then 1 else 0)).sum =
      n + (List.range n).countP T
  | 0 => rfl
  | n + 1 => by
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, ← List.range'_append_1, List.map_append,
      List.sum_append, sum_row T n, List.range_succ, List.countP_append]
    have e : (List.range' (3 + 4 * n) 4).map
        (fun k => if k % 4 = 3 ∨ (k % 4 = 1 ∧ T ((k - 3) / 4) = true) then 1 else 0) =
        [1, 0, if T n = true then 1 else 0, 0] := by
      simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil]
      rw [show (3 + 4 * n + 1 + 1 - 3) / 4 = n by omega]
      have a1 : (3 + 4 * n) % 4 = 3 := by omega
      have a2 : (3 + 4 * n + 1) % 4 = 0 := by omega
      have a3 : (3 + 4 * n + 1 + 1) % 4 = 1 := by omega
      have a4 : (3 + 4 * n + 1 + 1 + 1) % 4 = 2 := by omega
      simp only [a1, a2, a3, a4, ↓reduceIte, Nat.reduceEqDiff, false_and, or_false, false_or,
        true_and]
    rw [e, List.countP_cons, List.countP_nil]
    simp only [List.sum_cons, List.sum_nil]
    cases T n <;> simp <;> omega

/-- **The exact count of the row.** Over `3 ≤ k ≤ 2 + 4m` the cells have `m` selections plus one
for each block of the second type. -/
theorem row_total (m : Nat) (T : Nat → Bool) :
    ((List.range' 3 (4 * m)).map (fun k => cycleCount (rowWord m T k))).sum =
      m + (List.range m).countP T := by
  rw [List.map_congr_left (fun k hk => row_count_k m T k (by
    have := List.mem_range'_1.mp hk
    omega)), sum_row]

/-! ## The filters -/

theorem altSum_flatten_replicate (B : List Nat) (hB : B.length % 2 = 0) (hz : altSum B = 0) :
    ∀ n : Nat, altSum (List.replicate n B).flatten = 0
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, altSum_append, hz,
      altSum_flatten_replicate B hB hz n]
    simp

theorem length_flatten_replicate (B : List Nat) : ∀ n : Nat,
    (List.replicate n B).flatten.length = n * B.length
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.length_append, length_flatten_replicate B n,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The run indicator along the closed traversal. -/
theorem row_indicator (m : Nat) (T : Nat → Bool) :
    (rowOrder m T ++ (rowOrder m T).take 1).map (fun v => decide (v < 6)) =
      [true, true, false, false, true, true, true, true] ++
        (List.replicate (4 * m) false ++ [true]) := by
  have htake : (rowOrder m T).take 1 = [0] := rfl
  rw [htake]
  unfold rowOrder
  rw [List.map_append, List.map_append, List.map_flatMap, List.append_assoc]
  have e : ∀ i ∈ List.range m, (block T i).map (fun v => decide (v < 6)) = List.replicate 4 false := by
    intro i _
    apply List.ext_getElem
    · unfold block
      cases T i <;> rfl
    · intro n h1 _
      rw [List.getElem_map, List.getElem_replicate]
      have := List.getElem_mem h1
      rw [List.length_map] at h1
      have hm := (mem_block T i _).mp (List.getElem_mem (l := block T i) (by simpa using h1))
      simp only [decide_eq_false_iff_not]
      omega
  rw [IdentityMatrix.flatMap_congr' _ _ _ e, List.flatMap_def, List.map_const', List.length_range,
    List.flatten_replicate_replicate, Nat.mul_comm m 4]
  rfl

/-- **The filters of the row.** There are four crossing selection edges, so `h = 4m + 4`; at
`j = 3` the band keeps exactly the odd `k`, and every odd `k` passes closure, including the
rejected local slots 3 of the first type. -/
theorem row_filters (m : Nat) (T : Nat → Bool) (hm : 1 ≤ m) :
    internal 6 (rowOrder m T) = 4 * m + 4 ∧
    ∀ k, 3 ≤ k ∧ k ≤ 2 + 4 * m →
      (Band (4 * m + 4) 3 k ↔ k % 2 = 1) ∧ (k % 2 = 1 → Closes (rowWord m T k)) := by
  refine ⟨?_, fun k hk => ⟨by unfold Band; omega, fun hodd => ?_⟩⟩
  · rw [internal_eq, length_pathEdges, row_indicator m T, List.length_append, length_rowOrder,
      show (rowOrder m T).take 1 = [0] from rfl]
    obtain ⟨n, hn⟩ : ∃ n, 4 * m = n + 1 := ⟨4 * m - 1, by omega⟩
    have hL : List.replicate (4 * m) false ++ [true] = false :: (List.replicate n false ++ [true]) := by
      rw [hn, List.replicate_succ]
      rfl
    have h1 := GroupedInstance.changes_replicate_append n false true []
    have hc : RunTrees.changes ([true, true, false, false, true, true, true, true] ++
        (List.replicate (4 * m) false ++ [true])) = 4 := by
      rw [hL]
      simp only [List.cons_append, List.nil_append, RunTrees.changes_cons_cons]
      rw [show false :: (List.replicate n false ++ [true]) = List.replicate (n + 1) false ++ [true]
        from rfl, h1]
      rfl
    rw [hc]
    simp only [List.length_cons, List.length_nil]
    omega
  · obtain ⟨a, l, rfl, ha, hl⟩ : ∃ a l, k = 2 + 4 * a + l ∧ a < m ∧ 1 ≤ l ∧ l ≤ 4 :=
      ⟨(k - 3) / 4, (k - 3) % 4 + 1, by omega, by omega, by omega, by omega⟩
    have hl' : l = 1 ∨ l = 3 := by omega
    unfold Closes
    rw [length_rowWord, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), rowWord_eq m T a l hl,
      pairs_eq m (a + 1) ⟨by omega, by omega⟩, altSum_append, altSum_append, altSum_append,
      altSum_flatten_replicate [2, 2, 2, 2] rfl rfl, altSum_flatten_replicate [1, 1, 1, 1] rfl rfl]
    have hA : altSum (activeWord (T a) l) = -1 := by
      rcases hl' with rfl | rfl <;> cases T a <;> decide
    have hlenA : (activeWord (T a) l).length = 4 := by cases T a <;> rfl
    rw [hA, hlenA, length_flatten_replicate]
    simp only [List.length_cons, List.length_nil]
    have : (a + 1 - 1) * 4 % 2 = 0 := by omega
    simp only [this, ↓reduceIte]
    decide

/-- **At least `m` intervals.** With only blocks of the first type, the feasible cells
`k = 4a + 3` are separated by the infeasible odd cells `k = 4a + 5`, which pass the band and
closure: the feasible odd, closure-compatible slots form `m` separate intervals. -/
theorem row_intervals (m : Nat) (hm : 1 ≤ m) (a : Nat) (ha : a < m) :
    cycleCount (rowWord m (fun _ => false) (4 * a + 3)) = 1 ∧
      cycleCount (rowWord m (fun _ => false) (4 * a + 5)) = 0 ∧
      Band (4 * m + 4) 3 (4 * a + 5) ∧ Closes (rowWord m (fun _ => false) (4 * a + 5)) := by
  obtain ⟨h1, h2⟩ := row_subset m (fun _ => false) a ha
  have hf := (row_filters m (fun _ => false) hm).2 (4 * a + 5) ⟨by omega, by omega⟩
  refine ⟨h1, ?_, hf.1.mpr (by omega), hf.2 (by omega)⟩
  have : ¬ 0 < cycleCount (rowWord m (fun _ => false) (4 * a + 5)) := fun h => by
    have := h2.mp h
    simp at this
  omega

/-- **Edge subsets of the row.** For `3 ≤ k ≤ 2 + 4m` the number of edge subsets with the degrees
of the cell `(3, k)` is the count of `row_count_k`, and each of them solves the weighted equation
`0^6 1^{2+4m}`. -/
theorem row_solutions (m : Nat) (T : Nat → Bool) (k : Nat) (hk : 3 ≤ k ∧ k ≤ 2 + 4 * m) :
    (allBoolLists (8 + 4 * m)).countP (fun sel => decide (cycleDegrees sel = rowWord m T k)) =
      (if k % 4 = 3 ∨ (k % 4 = 1 ∧ T ((k - 3) / 4) = true) then 1 else 0) ∧
    (∀ sel, sel.length = 8 + 4 * m → cycleDegrees sel = rowWord m T k →
      cycleSum (rowOrder m T) sel = binaryValue (twoRunBits 6 (2 + 4 * m))) := by
  refine ⟨?_, fun sel hs h => ?_⟩
  · have := count_degrees (rowWord m T k) (by
      intro e
      have := length_rowWord m T k
      rw [e] at this
      simp at this
      omega)
    rw [length_rowWord] at this
    rw [this, row_count_k m T k hk]
  · exact (switch_solution 6 (2 + 4 * m) 3 k (by omega) (by omega) (rowOrder m T)
      (rowOrder_perm m T) sel (by rw [length_rowOrder]; exact hs) h).1

end TwoRunHoles
end OpenNotebook
