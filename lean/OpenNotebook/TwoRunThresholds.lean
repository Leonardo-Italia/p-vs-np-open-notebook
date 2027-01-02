import OpenNotebook.TwoRunFamilies

set_option autoImplicit false
set_option warningAsError true

/-!
# Quadratic size of the threshold rectangles after closure filtering (Note 06)

The family of the paragraph *Quadratic size even after closure filtering* in the section
*Threshold rectangles for directed anchor gaps* of Note 06, for every even `L ≥ 4`.

The zero run has length `L` and the one run length `L + 2`; slot `s` of the zero run is column
`s - 1` and slot `s` of the one run is column `L + s - 1`. The traversal is
`A₁, …, A_L, B_L, B_{L-1}, …, B₁, B_{L+1}, B_{L+2}` with the positions of `B₂` and `B_{L+2}`
exchanged.

* `thrOrder_perm`: one cycle through the `2L + 2` columns.
* `thr_arc`: the open arc from `A_i` to `B_k` consists of the higher zero-run slots through `L` and
  the higher one-run slots through `L`.
* `thr_gap`: for odd `3 ≤ i, k < L`, the directed gap from `A_i` to `B_k` exists exactly at the
  switch cell `(i, k)`, so its rectangle is a singleton.
* `thr_cells`: at that cell the gap joins opposite switch pins through an even number of flips, so
  the cell has no selection, although it passes the band (`h = 2L`), parity and closure.
* `thr_designated`: there are `L/2 - 1` odd slots `3 ≤ i < L` on each side, hence `(L/2 - 1)²`
  distinct nonempty incompatible rectangles.
-/

namespace OpenNotebook
namespace TwoRunThresholds

open DegreeBalance CarryProfiles TwoRunCertificates TwoRunFamilies

/-- The traversal: the zero run in increasing order, then `B_L, …, B₃`, then
`B_{L+2}, B₁, B_{L+1}, B₂`. -/
def thrOrder (L : Nat) : List Nat :=
  List.range L ++ ((List.range (L - 2)).map (fun t => 2 * L - 1 - t) ++ [2 * L + 1, L, 2 * L, L + 1])

theorem mem_thrOrder (L v : Nat) (hL : 4 ≤ L) : v ∈ thrOrder L ↔ v < 2 * L + 2 := by
  unfold thrOrder
  simp only [List.mem_append, List.mem_range, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro (h | ⟨t, ht, rfl⟩ | h) <;> omega
  · intro hv
    by_cases h1 : v < L
    · exact Or.inl h1
    · by_cases h2 : L + 2 ≤ v ∧ v ≤ 2 * L - 1
      · exact Or.inr (Or.inl ⟨2 * L - 1 - v, by omega, by omega⟩)
      · exact Or.inr (Or.inr (by omega))

theorem thrOrder_nodup (L : Nat) (hL : 4 ≤ L) : (thrOrder L).Nodup := by
  unfold thrOrder
  rw [List.nodup_append, List.nodup_append]
  refine ⟨List.nodup_range, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    exact List.nodup_range.imp_of_mem (fun {a b} ha hb h e => by
      have := List.mem_range.mp ha
      have := List.mem_range.mp hb
      exact h (by omega))
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_false_eq_true]
    omega
  · intro a ha b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  · intro a ha b hb
    have := List.mem_range.mp ha
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      have := List.mem_range.mp ht
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega

/-- The traversal is a single cycle through all `2L + 2` columns. -/
theorem thrOrder_perm (L : Nat) (hL : 4 ≤ L) : (thrOrder L).Perm (List.range (L + (L + 2))) := by
  rw [List.perm_ext_iff_of_nodup (thrOrder_nodup L hL) List.nodup_range]
  intro v
  rw [mem_thrOrder L v hL, List.mem_range]
  omega

theorem length_thrOrder (L : Nat) (hL : 4 ≤ L) : (thrOrder L).length = 2 * L + 2 := by
  rw [(thrOrder_perm L hL).length_eq, List.length_range]
  omega

/-- **The arc from `A_i` to `B_k`.** Strictly between them the traversal visits `A_{i+1}, …, A_L`
and `B_L, …, B_{k+1}`. -/
theorem thr_arc (L i k : Nat) (hL : 4 ≤ L) (hi : 1 ≤ i ∧ i ≤ L) (hk : 3 ≤ k ∧ k ≤ L) :
    (thrOrder L)[i - 1]? = some (i - 1) ∧ (thrOrder L)[2 * L - k]? = some (L + k - 1) ∧
      ((thrOrder L).drop i).take ((L - i) + (L - k)) =
        List.range' i (L - i) ++ (List.range (L - k)).map (fun t => 2 * L - 1 - t) := by
  have hA : ∀ n, n < L → (thrOrder L)[n]? = some n := by
    intro n hn
    unfold thrOrder
    rw [List.getElem?_append_left (by simpa using hn)]
    simp [hn]
  have hB : ∀ t, t < L - 2 → (thrOrder L)[L + t]? = some (2 * L - 1 - t) := by
    intro t ht
    unfold thrOrder
    rw [List.getElem?_append_right (by simp), List.length_range, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using ht)]
    simp [ht]
  refine ⟨hA _ (by omega), ?_, ?_⟩
  · rw [show 2 * L - k = L + (L - k) by omega, hB _ (by omega)]
    congr 1
    omega
  · apply List.ext_getElem?
    intro n
    rw [List.getElem?_take, List.getElem?_drop]
    by_cases hn : n < L - i + (L - k)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
      by_cases hn' : n < L - i
      · rw [hA _ (by omega), List.getElem?_append_left (by simpa using hn'),
          List.getElem?_range' hn', Nat.one_mul]
      · rw [show i + n = L + (n - (L - i)) by omega, hB _ (by omega),
          List.getElem?_append_right (by simp only [List.length_range']; omega),
          List.length_range', List.getElem?_map, List.getElem?_range (by omega)]
        all_goals simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hn), List.getElem?_eq_none]
      simp only [List.length_append, List.length_range', List.length_map, List.length_range]
      omega

/-! ## Degree words -/

/-- The degree word of the switch cell `(i, k)`. -/
def thrWord (L i k : Nat) : List Nat := (thrOrder L).map (switchDeg L i k)

theorem length_thrWord (L i k : Nat) (hL : 4 ≤ L) : (thrWord L i k).length = 2 * L + 2 := by
  rw [thrWord, List.length_map, length_thrOrder L hL]

/-- The degree word at `3 ≤ i ≤ L`, `3 ≤ k ≤ L`: the zero run `0^{i-1} 2 1^{L-i}`, the descending
one-run slots `1^{L-k} 0 2^{k-3}` and the last four degrees `(1,2,1,2)`. -/
theorem thrWord_eq (L i k : Nat) (hL : 4 ≤ L) (hi : 1 ≤ i ∧ i ≤ L) (hk : 3 ≤ k ∧ k ≤ L) :
    thrWord L i k =
      (List.replicate (i - 1) 0 ++ 2 :: List.replicate (L - i) 1) ++
        ((List.replicate (L - k) 1 ++ 0 :: List.replicate (k - 3) 2) ++ [1, 2, 1, 2]) := by
  unfold thrWord thrOrder
  rw [List.map_append, List.map_append, List.map_map]
  congr 1
  · exact map_range_piece L (i - 1) (L - i) (by omega) 0 2 1 _ (fun v hv => by
      unfold switchDeg zeroDeg
      repeat' split
      all_goals omega)
  · congr 1
    · exact map_range_piece (L - 2) (L - k) (k - 3) (by omega) 1 0 2 _ (fun t ht => by
        simp only [Function.comp_def]
        unfold switchDeg oneDeg
        repeat' split
        all_goals omega)
    · have d : ∀ v, L ≤ v → switchDeg L i k v = oneDeg L k v := fun v hv => by
        unfold switchDeg
        exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      have d1 : oneDeg L k (2 * L + 1) = 1 := by
        unfold oneDeg
        repeat' split
        all_goals omega
      have d2 : oneDeg L k L = 2 := by
        unfold oneDeg
        repeat' split
        all_goals omega
      have d3 : oneDeg L k (2 * L) = 1 := by
        unfold oneDeg
        repeat' split
        all_goals omega
      have d4 : oneDeg L k (L + 1) = 2 := by
        unfold oneDeg
        repeat' split
        all_goals omega
      simp only [List.map_cons, List.map_nil, d _ (by omega : L ≤ 2 * L + 1), d _ (Nat.le_refl L),
        d _ (by omega : L ≤ 2 * L), d _ (by omega : L ≤ L + 1), d1, d2, d3, d4]

/-! ## The incompatible cells -/

/-- Opposite pins two and zero joined by an even number of flips have no path selection. -/
theorem ps_gap (A B : List Nat) (t : Nat) (ht : t % 2 = 0) (x : Nat) (exit : Option Nat) :
    ¬ PathSelection (A ++ 2 :: (List.replicate t 1 ++ 0 :: B)) x exit := by
  rw [pathSelection_append]
  rintro ⟨y, _, h⟩
  obtain ⟨_, z, hz, h2, h3⟩ := (ps_cons _ _ _ _).mp h
  rw [pathSelection_append] at h3
  obtain ⟨w, h4, h5⟩ := h3
  have := (ps_flips t z w).mp h4
  obtain ⟨_, u, _, h6, _⟩ := (ps_cons _ _ _ _).mp h5
  omega

/-- **The directed gap is a singleton.** For odd `3 ≤ i, k < L` and any switches `(j, k')`, the
slots `A_i` and `B_k` are anchors and every vertex of the arc between them has degree one exactly
when `(j, k') = (i, k)`. -/
theorem thr_gap (L i k j k' : Nat) (hi : 3 ≤ i ∧ i < L) (hk : 3 ≤ k ∧ k < L) :
    (zeroDeg j (i - 1) ≠ 1 ∧ oneDeg L k' (L + k - 1) ≠ 1 ∧
      (∀ s, i < s → s ≤ L → zeroDeg j (s - 1) = 1) ∧
      (∀ s, k < s → s ≤ L → oneDeg L k' (L + s - 1) = 1)) ↔ j = i ∧ k' = k := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have a1 := h3 (i + 1) (by omega) (by omega)
    have a2 := h4 (k + 1) (by omega) (by omega)
    unfold zeroDeg at h1 a1
    unfold oneDeg at h2 a2
    repeat' split at h1
    all_goals (repeat' split at a1) <;> (repeat' split at h2) <;> (repeat' split at a2)
    all_goals omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, fun s hs _ => ?_, fun s hs _ => ?_⟩
    · unfold zeroDeg
      repeat' split
      all_goals omega
    · unfold oneDeg
      repeat' split
      all_goals omega
    · unfold zeroDeg
      repeat' split
      all_goals omega
    · unfold oneDeg
      repeat' split
      all_goals omega

/-- **Incompatible cells passing every earlier filter.** For odd `3 ≤ i, k < L` the cell `(i, k)`
has no selection, yet it passes the band and parity with `h = 2L` and the closure test. -/
theorem thr_cells (L : Nat) (hL : 4 ≤ L) (hLe : L % 2 = 0) (i k : Nat) (hi : 3 ≤ i ∧ i < L)
    (hk : 3 ≤ k ∧ k < L) (hio : i % 2 = 1) (hko : k % 2 = 1) :
    cycleCount (thrWord L i k) = 0 ∧ internal L (thrOrder L) = 2 * L ∧ Band (2 * L) i k ∧
      Closes (thrWord L i k) := by
  have hw := thrWord_eq L i k hL ⟨by omega, by omega⟩ ⟨hk.1, by omega⟩
  refine ⟨?_, ?_, by unfold Band; omega, ?_⟩
  · apply cycleCount_of_none
    intro x
    rw [hw]
    have e : (List.replicate (i - 1) 0 ++ 2 :: List.replicate (L - i) 1) ++
        ((List.replicate (L - k) 1 ++ 0 :: List.replicate (k - 3) 2) ++ [1, 2, 1, 2]) =
        List.replicate (i - 1) 0 ++ 2 :: (List.replicate ((L - i) + (L - k)) 1 ++
          0 :: (List.replicate (k - 3) 2 ++ [1, 2, 1, 2])) := by
      rw [← List.replicate_append_replicate]
      simp only [List.append_assoc, List.cons_append]
    rw [e]
    exact ps_gap _ _ _ (by omega) x (some x)
  · rw [internal_eq, length_pathEdges]
    have hind : (thrOrder L ++ (thrOrder L).take 1).map (fun v => decide (v < L)) =
        List.replicate L true ++ (List.replicate (L + 2) false ++ [true]) := by
      have ht : (thrOrder L).take 1 = [0] := by
        obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
        unfold thrOrder
        rw [List.range_succ_eq_map]
        rfl
      rw [ht]
      unfold thrOrder
      rw [List.map_append, List.map_append, List.map_append, List.map_map]
      have e1 : (List.range L).map (fun v => decide (v < L)) = List.replicate L true := by
        apply List.ext_getElem
        · simp
        · intro n h1 _
          simp only [List.length_map, List.length_range] at h1
          simp [h1]
      have e2 : (List.range (L - 2)).map ((fun v => decide (v < L)) ∘ fun t => 2 * L - 1 - t) =
          List.replicate (L - 2) false := by
        apply List.ext_getElem
        · simp
        · intro n h1 _
          simp only [List.length_map, List.length_range] at h1
          simp only [List.getElem_map, List.getElem_range, Function.comp_apply,
            List.getElem_replicate, decide_eq_false_iff_not]
          omega
      have e3 : [2 * L + 1, L, 2 * L, L + 1].map (fun v => decide (v < L)) = [false, false, false, false] := by
        simp only [List.map_cons, List.map_nil, List.cons.injEq, decide_eq_false_iff_not, and_true]
        omega
      have e4 : [0].map (fun v => decide (v < L)) = [true] := by
        simp only [List.map_cons, List.map_nil, List.cons.injEq, decide_eq_true_eq, and_true]
        omega
      rw [e1, e2, e3, e4, show [false, false, false, false] = List.replicate 4 false from rfl,
        List.replicate_append_replicate, show L - 2 + 4 = L + 2 by omega]
      simp only [List.append_assoc]
    rw [hind]
    obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    have h1 := GroupedInstance.changes_replicate_append n true false (List.replicate (L + 1) false ++ [true])
    have h2 := GroupedInstance.changes_replicate_append (L + 1) false true []
    rw [show false :: (List.replicate (L + 1) false ++ [true]) = List.replicate (L + 2) false ++ [true]
      from by rw [List.replicate_succ]; rfl] at h1
    rw [show List.replicate (L + 1 + 1) false ++ [true] = List.replicate (L + 2) false ++ [true]
      from rfl] at h2
    rw [← hn] at h1
    rw [h1, h2]
    have hc1 : RunTrees.changes [true] = 0 := rfl
    have hc2 : (if (false != true) = true then 1 else 0) = 1 := rfl
    have hc3 : (if (true != false) = true then 1 else 0) = 1 := rfl
    rw [List.length_append, length_thrOrder L hL, List.length_take, length_thrOrder L hL]
    omega
  · unfold Closes
    rw [length_thrWord L i k hL, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hw]
    simp only [altSum_append, altSum_replicate, List.length_append, List.length_replicate,
      List.length_cons, altSum]
    repeat' split
    all_goals omega

/-- **Quadratically many rectangles.** Each side has `L/2 - 1` odd slots `3 ≤ i < L`, so the
designated cells give `(L/2 - 1)²` distinct singleton rectangles. -/
theorem thr_designated (L : Nat) (hL : 4 ≤ L) (hLe : L % 2 = 0) :
    (List.range' 3 (L - 2)).countP (fun i => decide (i % 2 = 1)) = L / 2 - 1 := by
  have h := countP_parity 1 (L / 2)
  rw [show 2 * (L / 2) = 2 + (L - 2) by omega, ← List.range'_append_1, List.countP_append] at h
  have e : (List.range' 1 2).countP (fun k => decide (k % 2 = 1 % 2)) = 1 := by decide
  rw [e] at h
  have e2 : (List.range' (1 + 2) (L - 2)).countP (fun k => decide (k % 2 = 1 % 2)) =
      (List.range' 3 (L - 2)).countP (fun i => decide (i % 2 = 1)) := rfl
  omega

end TwoRunThresholds
end OpenNotebook
