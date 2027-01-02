import OpenNotebook.ThresholdGadgets

set_option autoImplicit false
set_option warningAsError true

/-!
# Four rectangles suffice on a family of growing width (Note 06)

The family of the section *Planning an adaptive partition before extracting cycle maps* of
Note 06, in the carry model of `TwoRunCertificates`, with `M` pairs and tails of length `m`; the
section takes `M = m²`.

In bit order the zero run has the prefix `A₁, A₂` (columns `0, 1`), the pairs `A_{2i+3}, A_{2i+4}`
(columns `2 + 2i, 3 + 2i`, `i < M`) and the tail `A_{2M+3+r}` (column `2 + 2M + r`, `r < m`); its
length is `p = 2 + 2M + m`. The one run has the prefix `B₁, …, B₄` (columns `p, …, p + 3`), the
pairs (columns `p + 4 + 2i, p + 5 + 2i`) and the tail (column `p + 4 + 2M + r`); its length is
`q = 4 + 2M + m`. The traversal is

1. the zero-run prefix, then the zero-run pairs in pair order, each reversed;
2. `B₁, B₂`, the two tails interleaved `A, B` in increasing tail slot, then `B₃, B₄`;
3. the one-run pairs in pair order, each reversed, closing to `A₁`.

* `fourOrder_perm`: one cycle through the `p + q` columns.
* `four_no_pin`: no vertex has a permanent pin on the full grid.
* `four_count`, `four_total`, `four_solutions`: with both switches at the first bit slot of a
  reversed pair, each of the `M²` cells has exactly one selection, which solves the weighted
  equation.
* `four_signatures`: all these cells lie in one complementary signature product.
* `four_width`: there are `2m + 2` crossing selection edges, so the width is `2m + 3`, and its
  square is at least `N` when `M = m²`.
* `four_segments`: on the rectangle after both prefixes the witnesses `A₁, B₁, B₃` pin, and the
  mixed term `H(R)` of their three segments is `m²`.
-/

namespace OpenNotebook
namespace FourRectangles

open DegreeBalance CarryProfiles TwoRunCertificates TwoRunFamilies

/-! ## The traversal -/

/-- The zero-run prefix and the reversed zero-run pairs. -/
def part1 (M : Nat) : List Nat := [0, 1] ++ (List.range M).flatMap (fun i => [3 + 2 * i, 2 + 2 * i])

/-- The interleaved tails between `B₁, B₂` and `B₃, B₄`. -/
def tails (M m : Nat) : List Nat :=
  (List.range m).flatMap (fun r => [2 + 2 * M + r, (2 + 2 * M + m) + 4 + 2 * M + r])

def part2 (M m : Nat) : List Nat :=
  [2 + 2 * M + m, (2 + 2 * M + m) + 1] ++ (tails M m ++ [(2 + 2 * M + m) + 2, (2 + 2 * M + m) + 3])

/-- The reversed one-run pairs. -/
def part3 (M m : Nat) : List Nat :=
  (List.range M).flatMap (fun i => [(2 + 2 * M + m) + 5 + 2 * i, (2 + 2 * M + m) + 4 + 2 * i])

def fourOrder (M m : Nat) : List Nat := part1 M ++ (part2 M m ++ part3 M m)

theorem mem_part1 (M v : Nat) : v ∈ part1 M ↔ v < 2 + 2 * M := by
  unfold part1
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range]
  constructor
  · rintro ((h | h) | ⟨i, hi, h | h⟩) <;> omega
  · intro hv
    by_cases h : v < 2
    · left
      omega
    · right
      exact ⟨(v - 2) / 2, by omega, by omega⟩

theorem mem_tails (M m v : Nat) : v ∈ tails M m ↔
    (2 + 2 * M ≤ v ∧ v < 2 + 2 * M + m) ∨
      ((2 + 2 * M + m) + 4 + 2 * M ≤ v ∧ v < (2 + 2 * M + m) + 4 + 2 * M + m) := by
  unfold tails
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨r, hr, h | h⟩ <;> omega
  · rintro (h | h)
    · exact ⟨v - (2 + 2 * M), by omega, by omega⟩
    · exact ⟨v - ((2 + 2 * M + m) + 4 + 2 * M), by omega, by omega⟩

theorem mem_part3 (M m v : Nat) : v ∈ part3 M m ↔
    (2 + 2 * M + m) + 4 ≤ v ∧ v < (2 + 2 * M + m) + 4 + 2 * M := by
  unfold part3
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, h | h⟩ <;> omega
  · intro hv
    exact ⟨(v - ((2 + 2 * M + m) + 4)) / 2, by omega, by omega⟩

theorem mem_fourOrder (M m v : Nat) :
    v ∈ fourOrder M m ↔ v < (2 + 2 * M + m) + (4 + 2 * M + m) := by
  unfold fourOrder part2
  simp only [List.mem_append, mem_part1, mem_tails, mem_part3, List.mem_cons, List.not_mem_nil,
    or_false]
  omega

theorem fourOrder_nodup (M m : Nat) : (fourOrder M m).Nodup := by
  have n1 : (part1 M).Nodup := by
    unfold part1
    rw [List.nodup_append]
    refine ⟨by simp, ?_, ?_⟩
    · apply nodup_flatMap_of _ _ List.nodup_range
      · intro i _
        simp [List.nodup_cons]
      · intro a b x _ _ ha hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        omega
    · intro a ha b hb
      obtain ⟨i, _, hb⟩ := List.mem_flatMap.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      omega
  have nt : (tails M m).Nodup := by
    apply nodup_flatMap_of _ _ List.nodup_range
    · intro r _
      simp [List.nodup_cons] <;> omega
    · intro a b x ha' hb' ha hb
      have := List.mem_range.mp ha'
      have := List.mem_range.mp hb'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      omega
  have n3 : (part3 M m).Nodup := by
    apply nodup_flatMap_of _ _ List.nodup_range
    · intro i _
      simp [List.nodup_cons]
    · intro a b x _ _ ha hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      omega
  have n2 : (part2 M m).Nodup := by
    unfold part2
    rw [List.nodup_append, List.nodup_append]
    refine ⟨by simp, ⟨nt, by simp, ?_⟩, ?_⟩
    · intro a ha b hb
      rw [mem_tails] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    · intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases List.mem_append.mp hb with hb | hb
      · rw [mem_tails] at hb
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        omega
  unfold fourOrder
  rw [List.nodup_append, List.nodup_append]
  refine ⟨n1, ⟨n2, n3, ?_⟩, ?_⟩
  · intro a ha b hb
    rw [mem_part3] at hb
    unfold part2 at ha
    simp only [List.mem_append, mem_tails, List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  · intro a ha b hb
    rw [mem_part1] at ha
    unfold part2 at hb
    simp only [List.mem_append, mem_tails, mem_part3, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    omega

/-- **One cycle through all `p + q` columns.** -/
theorem fourOrder_perm (M m : Nat) :
    (fourOrder M m).Perm (List.range ((2 + 2 * M + m) + (4 + 2 * M + m))) := by
  rw [List.perm_ext_iff_of_nodup (fourOrder_nodup M m) List.nodup_range]
  intro v
  rw [mem_fourOrder, List.mem_range]

theorem length_fourOrder (M m : Nat) :
    (fourOrder M m).length = (2 + 2 * M + m) + (4 + 2 * M + m) := by
  rw [(fourOrder_perm M m).length_eq, List.length_range]

/-! ## Degree words of the designated cells -/

/-- The degree word of the switch cell `(j, k)`. -/
def fourWord (M m j k : Nat) : List Nat := (fourOrder M m).map (switchDeg (2 + 2 * M + m) j k)

theorem part1_word (M m u k : Nat) (hu : 1 ≤ u ∧ u ≤ M) :
    (part1 M).map (switchDeg (2 + 2 * M + m) (2 * u + 1) k) = [0, 0] ++ pairs M u [0, 0] [1, 2] [1, 1] := by
  unfold part1 pairs
  rw [List.map_append, List.map_flatMap]
  congr 1
  · simp only [List.map_cons, List.map_nil]
    unfold switchDeg zeroDeg
    repeat' split
    all_goals first | rfl | (exfalso; omega)
  · apply IdentityMatrix.flatMap_congr'
    intro i hi
    have := List.mem_range.mp hi
    simp only [List.map_cons, List.map_nil]
    unfold switchDeg zeroDeg
    repeat' split
    all_goals first | rfl | (exfalso; omega)

theorem part2_word (M m j v : Nat) (hj : j ≤ 2 * M + 2) (hv : 1 ≤ v ∧ v ≤ M) :
    (part2 M m).map (switchDeg (2 + 2 * M + m) j (2 * v + 3)) =
      [2, 2] ++ (List.replicate (2 * m) 1 ++ [2, 2]) := by
  unfold part2 tails
  rw [List.map_append, List.map_append, List.map_flatMap]
  have e : ∀ r ∈ List.range m,
      [2 + 2 * M + r, (2 + 2 * M + m) + 4 + 2 * M + r].map (switchDeg (2 + 2 * M + m) j (2 * v + 3)) =
        [1, 1] := by
    intro r hr
    have := List.mem_range.mp hr
    simp only [List.map_cons, List.map_nil]
    unfold switchDeg zeroDeg oneDeg
    repeat' split
    all_goals first | rfl | (exfalso; omega)
  rw [IdentityMatrix.flatMap_congr' _ _ _ e, flatMap_range_const,
    show [1, 1] = List.replicate 2 1 from rfl, List.flatten_replicate_replicate, Nat.mul_comm m 2]
  congr 1
  · simp only [List.map_cons, List.map_nil]
    unfold switchDeg oneDeg
    repeat' split
    all_goals first | rfl | (exfalso; omega)
  · congr 1
    simp only [List.map_cons, List.map_nil]
    unfold switchDeg oneDeg
    repeat' split
    all_goals first | rfl | (exfalso; omega)

theorem part3_word (M m j v : Nat) (hv : 1 ≤ v ∧ v ≤ M) :
    (part3 M m).map (switchDeg (2 + 2 * M + m) j (2 * v + 3)) = pairs M v [2, 2] [1, 0] [1, 1] := by
  unfold part3 pairs
  rw [List.map_flatMap]
  apply IdentityMatrix.flatMap_congr'
  intro i hi
  have := List.mem_range.mp hi
  simp only [List.map_cons, List.map_nil]
  unfold switchDeg oneDeg
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-- **The degree word of a designated cell** `(2u + 1, 2v + 3)`: the zero-run prefix pins, the
zero-run pairs `(0,0), (1,2), (1,1)`, the one-run prefix pairs `(2,2)` around `2m` flips, and the
one-run pairs `(2,2), (1,0), (1,1)`. -/
theorem fourWord_eq (M m u v : Nat) (hu : 1 ≤ u ∧ u ≤ M) (hv : 1 ≤ v ∧ v ≤ M) :
    fourWord M m (2 * u + 1) (2 * v + 3) =
      ([0, 0] ++ pairs M u [0, 0] [1, 2] [1, 1]) ++
        (([2, 2] ++ (List.replicate (2 * m) 1 ++ [2, 2])) ++ pairs M v [2, 2] [1, 0] [1, 1]) := by
  unfold fourWord fourOrder
  rw [List.map_append, List.map_append, part1_word M m u _ hu, part2_word M m _ v (by omega) hv,
    part3_word M m _ v hv]

theorem length_fourWord (M m j k : Nat) :
    (fourWord M m j k).length = (2 + 2 * M + m) + (4 + 2 * M + m) := by
  rw [fourWord, List.length_map, length_fourOrder]

/-! ## Path selections and counts -/

theorem ps_pins (x y : Nat) :
    (PathSelection [0, 0] x (some y) ↔ x = 0 ∧ y = 0) ∧
      (PathSelection [2, 2] x (some y) ↔ x = 1 ∧ y = 1) := by
  rw [ps_pair, ps_pair]
  constructor <;> omega

theorem four_ps (M m u v : Nat) (hu : 1 ≤ u ∧ u ≤ M) (hv : 1 ≤ v ∧ v ≤ M) (x : Nat) :
    PathSelection (fourWord M m (2 * u + 1) (2 * v + 3)) x (some x) ↔ x = 0 := by
  rw [fourWord_eq M m u v hu hv]
  simp only [pathSelection_append]
  constructor
  · rintro ⟨z, ⟨a, h1, h2⟩, b, ⟨c, h3, d, h4, h5⟩, h6⟩
    have := ((ps_pins x a).1).mp h1
    have := (ps_first M u hu a z).mp h2
    have := ((ps_pins z c).2).mp h3
    have := (ps_flips _ c d).mp h4
    have := ((ps_pins d b).2).mp h5
    have := (ps_third M v hv b x).mp h6
    omega
  · rintro rfl
    refine ⟨1, ⟨0, ((ps_pins 0 0).1).mpr ⟨rfl, rfl⟩, (ps_first M u hu 0 1).mpr ⟨rfl, rfl⟩⟩, 1,
      ⟨1, ((ps_pins 1 1).2).mpr ⟨rfl, rfl⟩, 1, (ps_flips _ 1 1).mpr ⟨by omega, by omega⟩,
        ((ps_pins 1 1).2).mpr ⟨rfl, rfl⟩⟩, (ps_third M v hv 1 0).mpr ⟨rfl, rfl⟩⟩

/-- **Every designated cell has exactly one selection.** Starting at zero, the zero-run prefix
pins zero, the active pair takes zero to one, the two one-run prefix pairs pin one around an even
number of tail flips, and the active one-run pair returns one to zero. -/
theorem four_count (M m u v : Nat) (hu : 1 ≤ u ∧ u ≤ M) (hv : 1 ≤ v ∧ v ≤ M) :
    cycleCount (fourWord M m (2 * u + 1) (2 * v + 3)) = 1 := by
  rw [cycleCount_eq, ite_eq_left_of_eq_true _ _ (eq_true ((four_ps M m u v hu hv 0).mpr rfl)),
    ite_eq_right_of_eq_false _ _ (eq_false (fun h => by
      have := (four_ps M m u v hu hv 1).mp h
      omega))]

/-- **`M²` feasible cells**, that is `m⁴ = Θ(N²)` for `M = m²`. -/
theorem four_total (M m : Nat) :
    ((List.range' 1 M).map (fun u => ((List.range' 1 M).map (fun v =>
      cycleCount (fourWord M m (2 * u + 1) (2 * v + 3)))).sum)).sum = M * M := by
  have inner : ∀ u ∈ List.range' 1 M, ((List.range' 1 M).map (fun v =>
      cycleCount (fourWord M m (2 * u + 1) (2 * v + 3)))).sum = M := by
    intro u hu
    have hu' := List.mem_range'_1.mp hu
    rw [List.map_congr_left (fun v hv => by
      have := List.mem_range'_1.mp hv
      exact four_count M m u v ⟨by omega, by omega⟩ ⟨by omega, by omega⟩), List.map_const',
      List.length_range', List.sum_replicate_nat, Nat.mul_one]
  rw [List.map_congr_left inner, List.map_const', List.length_range', List.sum_replicate_nat]

/-- **Edge subsets.** Each designated cell has exactly one edge subset with its degrees, and it
solves the weighted equation `0^p 1^q`. -/
theorem four_solutions (M m u v : Nat) (hu : 1 ≤ u ∧ u ≤ M) (hv : 1 ≤ v ∧ v ≤ M) :
    (allBoolLists ((2 + 2 * M + m) + (4 + 2 * M + m))).countP
        (fun sel => decide (cycleDegrees sel = fourWord M m (2 * u + 1) (2 * v + 3))) = 1 ∧
    (∀ sel, sel.length = (2 + 2 * M + m) + (4 + 2 * M + m) →
      cycleDegrees sel = fourWord M m (2 * u + 1) (2 * v + 3) →
      cycleSum (fourOrder M m) sel = binaryValue (twoRunBits (2 + 2 * M + m) (4 + 2 * M + m))) := by
  refine ⟨?_, fun sel hs h => ?_⟩
  · have := count_degrees (fourWord M m (2 * u + 1) (2 * v + 3)) (by
      intro e
      have := length_fourWord M m (2 * u + 1) (2 * v + 3)
      rw [e] at this
      simp at this
      omega)
    rw [length_fourWord] at this
    rw [this, four_count M m u v hu hv]
  · exact (switch_solution (2 + 2 * M + m) (4 + 2 * M + m) (2 * u + 1) (2 * v + 3) (by omega)
      (by omega) (fourOrder M m) (fourOrder_perm M m) sel (by rw [length_fourOrder]; exact hs) h).1

/-! ## One complementary signature product -/

/-- The signature of the zero run at the switch `j`, sign `-1` at the first position. -/
def sigA (M m j : Nat) : Int :=
  altSum ((fourOrder M m).map (fun v => if v < 2 + 2 * M + m then zeroDeg j v else 0))

/-- The signature of the one run at the switch `k`. -/
def sigB (M m k : Nat) : Int :=
  altSum ((fourOrder M m).map (fun v => if v < 2 + 2 * M + m then 0 else oneDeg (2 + 2 * M + m) k v))

theorem altSum_const_pairs (a b : Nat) (n : Nat) :
    altSum ((List.range n).flatMap (fun _ => [a, b])) = n * ((b : Int) - a) := by
  rw [ReturnExcursions.altSum_flatMap _ (fun _ => by simp)]
  exact ReturnExcursions.sum_range_const n _ _ (fun _ _ => by simp only [altSum]; omega)

theorem altSum_four (M m : Nat) (f : Nat → Nat) :
    altSum ((fourOrder M m).map f) =
      altSum ((part1 M).map f) +
        (altSum ([2 + 2 * M + m, (2 + 2 * M + m) + 1].map f) + (altSum ((tails M m).map f) +
          altSum ([(2 + 2 * M + m) + 2, (2 + 2 * M + m) + 3].map f)) +
        altSum ((part3 M m).map f)) := by
  have l1 : ((part1 M).map f).length % 2 = 0 := by
    rw [List.length_map, part1, List.length_append, ThresholdGadgets.length_flatMap_two]
    simp only [List.length_cons, List.length_nil, List.length_range]
    omega
  have lt : ((tails M m).map f).length % 2 = 0 := by
    rw [List.length_map, tails, ThresholdGadgets.length_flatMap_two]
    omega
  have l2 : ((part2 M m).map f).length % 2 = 0 := by
    rw [List.length_map, part2, List.length_append, List.length_append, tails,
      ThresholdGadgets.length_flatMap_two]
    simp only [List.length_cons, List.length_nil, List.length_range]
    omega
  unfold fourOrder
  rw [List.map_append, List.map_append, altSum_append, ite_eq_left_of_eq_true _ _ (eq_true l1),
    altSum_append, ite_eq_left_of_eq_true _ _ (eq_true l2)]
  have l0 : ([2 + 2 * M + m, (2 + 2 * M + m) + 1].map f).length % 2 = 0 := by simp
  unfold part2
  rw [List.map_append, List.map_append, altSum_append, ite_eq_left_of_eq_true _ _ (eq_true l0),
    altSum_append, ite_eq_left_of_eq_true _ _ (eq_true lt)]

/-- **All designated cells lie in one complementary signature product**: the zero run has
signature `1 - m` and the one run `m - 1` at every designated switch, and every designated cell
passes closure. -/
theorem four_signatures (M m u v : Nat) (hu : 1 ≤ u ∧ u ≤ M) (hv : 1 ≤ v ∧ v ≤ M) :
    sigA M m (2 * u + 1) = 1 - (m : Int) ∧ sigB M m (2 * v + 3) = (m : Int) - 1 ∧
      altSum (fourWord M m (2 * u + 1) (2 * v + 3)) = sigA M m (2 * u + 1) + sigB M m (2 * v + 3) ∧
      Closes (fourWord M m (2 * u + 1) (2 * v + 3)) := by
  have hsplit : altSum (fourWord M m (2 * u + 1) (2 * v + 3)) =
      sigA M m (2 * u + 1) + sigB M m (2 * v + 3) := by
    unfold fourWord sigA sigB
    rw [← ReturnExcursions.altSum_map_add]
    congr 1
    apply List.map_congr_left
    intro w _
    unfold switchDeg
    split <;> simp
  have sA : sigA M m (2 * u + 1) = 1 - (m : Int) := by
    unfold sigA
    rw [altSum_four]
    have e1 : (part1 M).map (fun w => if w < 2 + 2 * M + m then zeroDeg (2 * u + 1) w else 0) =
        (part1 M).map (switchDeg (2 + 2 * M + m) (2 * u + 1) 5) := by
      apply List.map_congr_left
      intro w hw
      have := (mem_part1 M w).mp hw
      unfold switchDeg
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have et : (tails M m).map (fun w => if w < 2 + 2 * M + m then zeroDeg (2 * u + 1) w else 0) =
        (List.range m).flatMap (fun _ => [1, 0]) := by
      unfold tails
      rw [List.map_flatMap]
      apply IdentityMatrix.flatMap_congr'
      intro r hr
      have := List.mem_range.mp hr
      simp only [List.map_cons, List.map_nil]
      unfold zeroDeg
      repeat' split
      all_goals first | rfl | (exfalso; omega)
    have e3 : (part3 M m).map (fun w => if w < 2 + 2 * M + m then zeroDeg (2 * u + 1) w else 0) =
        (List.range M).flatMap (fun _ => [0, 0]) := by
      unfold part3
      rw [List.map_flatMap]
      apply IdentityMatrix.flatMap_congr'
      intro i _
      simp only [List.map_cons, List.map_nil]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have s1 : [2 + 2 * M + m, (2 + 2 * M + m) + 1].map
        (fun w => if w < 2 + 2 * M + m then zeroDeg (2 * u + 1) w else 0) = [0, 0] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      constructor <;> split <;> omega
    have s2 : [(2 + 2 * M + m) + 2, (2 + 2 * M + m) + 3].map
        (fun w => if w < 2 + 2 * M + m then zeroDeg (2 * u + 1) w else 0) = [0, 0] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      constructor <;> split <;> omega
    rw [e1, et, e3, s1, s2, part1_word M m u 5 hu, altSum_append,
      ThresholdGadgets.altSum_pairs M u hu _ _ _ rfl rfl rfl rfl rfl, ThresholdGadgets.altSum_zeros,
      altSum_const_pairs]
    simp [altSum]
    omega
  have sB : sigB M m (2 * v + 3) = (m : Int) - 1 := by
    unfold sigB
    rw [altSum_four]
    have e1 : (part1 M).map (fun w => if w < 2 + 2 * M + m then 0 else oneDeg (2 + 2 * M + m) (2 * v + 3) w) =
        [0, 0] ++ (List.range M).flatMap (fun _ => [0, 0]) := by
      unfold part1
      rw [List.map_append, List.map_flatMap]
      congr 1
      · simp only [List.map_cons, List.map_nil]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
          ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      · apply IdentityMatrix.flatMap_congr'
        intro i hi
        have := List.mem_range.mp hi
        simp only [List.map_cons, List.map_nil]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
          ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have et : (tails M m).map (fun w => if w < 2 + 2 * M + m then 0 else oneDeg (2 + 2 * M + m) (2 * v + 3) w) =
        (List.range m).flatMap (fun _ => [0, 1]) := by
      unfold tails
      rw [List.map_flatMap]
      apply IdentityMatrix.flatMap_congr'
      intro r hr
      have := List.mem_range.mp hr
      simp only [List.map_cons, List.map_nil]
      unfold oneDeg
      repeat' split
      all_goals first | rfl | (exfalso; omega)
    have e3 : (part3 M m).map (fun w => if w < 2 + 2 * M + m then 0 else oneDeg (2 + 2 * M + m) (2 * v + 3) w) =
        (part3 M m).map (switchDeg (2 + 2 * M + m) 3 (2 * v + 3)) := by
      apply List.map_congr_left
      intro w hw
      have := (mem_part3 M m w).mp hw
      unfold switchDeg
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have s1 : [2 + 2 * M + m, (2 + 2 * M + m) + 1].map
        (fun w => if w < 2 + 2 * M + m then 0 else oneDeg (2 + 2 * M + m) (2 * v + 3) w) = [2, 2] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      unfold oneDeg
      constructor <;> (repeat' split) <;> omega
    have s2 : [(2 + 2 * M + m) + 2, (2 + 2 * M + m) + 3].map
        (fun w => if w < 2 + 2 * M + m then 0 else oneDeg (2 + 2 * M + m) (2 * v + 3) w) = [2, 2] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      unfold oneDeg
      constructor <;> (repeat' split) <;> omega
    rw [e1, et, e3, s1, s2, part3_word M m 3 v hv, altSum_append,
      ThresholdGadgets.altSum_pairs M v hv _ _ _ rfl rfl rfl rfl rfl, ThresholdGadgets.altSum_zeros,
      altSum_const_pairs]
    simp [altSum]
    omega
  refine ⟨sA, sB, hsplit, ?_⟩
  unfold Closes
  rw [length_fourWord, hsplit, sA, sB, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  omega

/-! ## No permanent pin, and the width -/

/-- **No permanent pin on the full grid.** Every vertex is the switch of some cell, and some other
cell gives it a degree other than that of the switch, so no degree is identically zero or
identically two. -/
theorem four_no_pin (M m v : Nat) (hv : v < (2 + 2 * M + m) + (4 + 2 * M + m)) :
    ¬ (∀ j k, 1 ≤ j ∧ j ≤ 2 + 2 * M + m → 1 ≤ k ∧ k ≤ 4 + 2 * M + m →
        switchDeg (2 + 2 * M + m) j k v = 0) ∧
      ¬ (∀ j k, 1 ≤ j ∧ j ≤ 2 + 2 * M + m → 1 ≤ k ∧ k ≤ 4 + 2 * M + m →
        switchDeg (2 + 2 * M + m) j k v = 2) := by
  by_cases hA : v < 2 + 2 * M + m
  · constructor
    · intro h
      have := h (v + 1) 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      unfold switchDeg zeroDeg at this
      simp only [hA, ↓reduceIte, Nat.lt_irrefl] at this
      omega
    · intro h
      by_cases h0 : v = 0
      · have := h 2 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        subst h0
        unfold switchDeg zeroDeg at this
        simp only [hA, ↓reduceIte] at this
        repeat' split at this
        all_goals omega
      · have := h 1 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        unfold switchDeg zeroDeg at this
        simp only [hA, ↓reduceIte] at this
        repeat' split at this
        all_goals omega
  · constructor
    · intro h
      by_cases h0 : v = 2 + 2 * M + m
      · have := h 1 2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        unfold switchDeg oneDeg at this
        simp only [hA, ↓reduceIte] at this
        repeat' split at this
        all_goals omega
      · have := h 1 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        unfold switchDeg oneDeg at this
        simp only [hA, ↓reduceIte] at this
        repeat' split at this
        all_goals omega
    · intro h
      have := h 1 (v - (2 + 2 * M + m) + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      unfold switchDeg oneDeg at this
      simp only [hA, ↓reduceIte] at this
      repeat' split at this
      all_goals omega

theorem changes_tails (n : Nat) : ∀ m : Nat,
    RunTrees.changes (false :: ((List.replicate m [true, false]).flatten ++
      (List.replicate (n + 1) false ++ [true]))) = 2 * m + 1
  | 0 => by
    show RunTrees.changes (List.replicate (n + 2) false ++ [true]) = 1
    rw [GroupedInstance.changes_replicate_append (n + 1) false true []]
    rfl
  | m + 1 => by
    rw [List.replicate_succ, List.flatten_cons]
    show RunTrees.changes (false :: true :: false :: ((List.replicate m [true, false]).flatten ++
      (List.replicate (n + 1) false ++ [true]))) = _
    rw [RunTrees.changes_cons_cons, RunTrees.changes_cons_cons, changes_tails n m]
    simp
    omega

/-- **The width grows as `√N`.** The tails alternate, so there are `2m + 2` crossing selection
edges: `h = N - 2m - 2` and the width `N - h + 1` is `2m + 3`, whose square is at least `N` when
`M = m²`. -/
theorem four_width (M m : Nat) :
    internal (2 + 2 * M + m) (fourOrder M m) = (2 + 2 * M + m) + (4 + 2 * M + m) - (2 * m + 2) ∧
      (2 + 2 * M + m) + (4 + 2 * M + m) - internal (2 + 2 * M + m) (fourOrder M m) + 1 = 2 * m + 3 ∧
      (M = m * m → (2 + 2 * M + m) + (4 + 2 * M + m) ≤ (2 * m + 3) * (2 * m + 3)) := by
  have htake : (fourOrder M m).take 1 = [0] := rfl
  have hind : (fourOrder M m ++ (fourOrder M m).take 1).map (fun w => decide (w < 2 + 2 * M + m)) =
      List.replicate (1 + 2 * M + 1) true ++ (false :: (false :: ((List.replicate m [true, false]).flatten ++
        (List.replicate (2 * M + 1 + 1) false ++ [true])))) := by
    rw [htake]
    have e1 : (part1 M).map (fun w => decide (w < 2 + 2 * M + m)) = List.replicate (1 + 2 * M + 1) true := by
      unfold part1
      rw [List.map_append, List.map_flatMap, IdentityMatrix.flatMap_congr' _ _ (fun _ => [true, true])
        (fun i hi => by
          have := List.mem_range.mp hi
          simp only [List.map_cons, List.map_nil, List.cons.injEq, decide_eq_true_eq, and_true]
          omega), List.flatMap_def, List.map_const', List.length_range,
        show [true, true] = List.replicate 2 true from rfl, List.flatten_replicate_replicate]
      simp only [List.map_cons, List.map_nil, decide_eq_true (show 0 < 2 + 2 * M + m by omega),
        decide_eq_true (show 1 < 2 + 2 * M + m by omega)]
      rw [show [true, true] = List.replicate 2 true from rfl, List.replicate_append_replicate]
      congr 1
      omega
    have et : (tails M m).map (fun w => decide (w < 2 + 2 * M + m)) =
        (List.replicate m [true, false]).flatten := by
      unfold tails
      rw [List.map_flatMap, IdentityMatrix.flatMap_congr' _ _ (fun _ => [true, false])
        (fun r hr => by
          have := List.mem_range.mp hr
          simp only [List.map_cons, List.map_nil, List.cons.injEq, decide_eq_true_eq,
            decide_eq_false_iff_not, and_true]
          omega), List.flatMap_def, List.map_const', List.length_range]
    have e3 : (part3 M m).map (fun w => decide (w < 2 + 2 * M + m)) = List.replicate (2 * M) false := by
      unfold part3
      rw [List.map_flatMap, IdentityMatrix.flatMap_congr' _ _ (fun _ => [false, false])
        (fun i _ => by
          simp only [List.map_cons, List.map_nil, List.cons.injEq, decide_eq_false_iff_not, and_true]
          omega), List.flatMap_def, List.map_const', List.length_range,
        show [false, false] = List.replicate 2 false from rfl, List.flatten_replicate_replicate,
        Nat.mul_comm M 2]
    unfold fourOrder part2
    simp only [List.map_append, e1, et, e3, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    simp only [show decide (2 + 2 * M + m < 2 + 2 * M + m) = false by simp,
      show decide (2 + 2 * M + m + 1 < 2 + 2 * M + m) = false by simp,
      show decide (2 + 2 * M + m + 2 < 2 + 2 * M + m) = false by simp,
      show decide (2 + 2 * M + m + 3 < 2 + 2 * M + m) = false by simp,
      decide_eq_true (show 0 < 2 + 2 * M + m by omega)]
    congr 3
  have hlen : (fourOrder M m ++ (fourOrder M m).take 1).length =
      (2 + 2 * M + m) + (4 + 2 * M + m) + 1 := by
    rw [List.length_append, htake, length_fourOrder]
    rfl
  have hc : RunTrees.changes (List.replicate (1 + 2 * M + 1) true ++ (false :: (false ::
      ((List.replicate m [true, false]).flatten ++ (List.replicate (2 * M + 1 + 1) false ++ [true]))))) =
      2 * m + 2 := by
    rw [GroupedInstance.changes_replicate_append (1 + 2 * M) true false, RunTrees.changes_cons_cons,
      changes_tails (2 * M + 1) m]
    simp
  have hint : internal (2 + 2 * M + m) (fourOrder M m) =
      (2 + 2 * M + m) + (4 + 2 * M + m) - (2 * m + 2) := by
    rw [internal_eq, length_pathEdges, hind, hlen, hc]
    omega
  refine ⟨hint, by omega, fun hM => ?_⟩
  have sq : (2 * m + 3) * (2 * m + 3) = 4 * (m * m) + 12 * m + 9 := by grind
  rw [sq, hM]
  omega

/-! ## The mixed term of the large rectangle -/

/-- A zero-run column with slot in `J = [3, p]`. -/
def inJ (M m w : Nat) : Bool := decide (2 ≤ w ∧ w < 2 + 2 * M + m)

/-- A one-run column with slot in `K = [5, q]`. -/
def inK (M m w : Nat) : Bool := decide ((2 + 2 * M + m) + 4 ≤ w)

/-- The segment after `A₁`: `A₂` and the reversed zero-run pairs. -/
def seg1 (M : Nat) : List Nat := 1 :: (List.range M).flatMap (fun i => [3 + 2 * i, 2 + 2 * i])

/-- The segment after `B₁`: `B₂` and the interleaved tails. -/
def seg2 (M m : Nat) : List Nat := ((2 + 2 * M + m) + 1) :: tails M m

/-- The segment after `B₃`: `B₄` and the reversed one-run pairs, up to the closing edge. -/
def seg3 (M m : Nat) : List Nat := ((2 + 2 * M + m) + 3) :: part3 M m

/-- **`H(R) = m²` on the rectangle after both prefixes.** On `R = [3, p] × [5, q]` the witnesses
`A₁`, `B₁` and `B₃` have the constant degrees `0`, `2` and `2`. They cut the cycle into three
open segments: the first holds the `2M` zero-run pair slots of `R`, the second the `m + m` tail
slots, the third the `2M` one-run pair slots. Only the middle segment is mixed, so the mixed term
`H(R) = Σ_s a_s b_s` is `m²`. -/
theorem four_segments (M m : Nat) :
    (∀ j k, 3 ≤ j ∧ j ≤ 2 + 2 * M + m → 5 ≤ k ∧ k ≤ 4 + 2 * M + m →
      switchDeg (2 + 2 * M + m) j k 0 = 0 ∧ switchDeg (2 + 2 * M + m) j k (2 + 2 * M + m) = 2 ∧
        switchDeg (2 + 2 * M + m) j k ((2 + 2 * M + m) + 2) = 2) ∧
    fourOrder M m = [0] ++ (seg1 M ++ ([2 + 2 * M + m] ++ (seg2 M m ++
      ([(2 + 2 * M + m) + 2] ++ seg3 M m)))) ∧
    (seg1 M).countP (inJ M m) = 2 * M ∧ (seg1 M).countP (inK M m) = 0 ∧
    (seg2 M m).countP (inJ M m) = m ∧ (seg2 M m).countP (inK M m) = m ∧
    (seg3 M m).countP (inJ M m) = 0 ∧ (seg3 M m).countP (inK M m) = 2 * M ∧
    (seg1 M).countP (inJ M m) * (seg1 M).countP (inK M m) +
      (seg2 M m).countP (inJ M m) * (seg2 M m).countP (inK M m) +
      (seg3 M m).countP (inJ M m) * (seg3 M m).countP (inK M m) = m * m := by
  have pair_count : ∀ (p : Nat → Bool) (c : Nat) (F G : Nat → Nat) (n : Nat),
      (∀ i, i < n → [F i, G i].countP p = c) →
      ((List.range n).flatMap (fun i => [F i, G i])).countP p = n * c := by
    intro p c F G n h
    rw [List.countP_flatMap, List.map_congr_left (f := List.countP p ∘ fun i => [F i, G i])
      (g := fun _ => c) (fun i hi => h i (List.mem_range.mp hi)),
      List.map_const', List.length_range, List.sum_replicate_nat]
  have c1 : (seg1 M).countP (inJ M m) = 2 * M := by
    unfold seg1
    rw [List.countP_cons, pair_count _ 2 _ _ M (fun i hi => by
      simp only [List.countP_cons, List.countP_nil, inJ, decide_eq_true_eq]
      split <;> split <;> omega)]
    simp [inJ]
    omega
  have c2 : (seg1 M).countP (inK M m) = 0 := by
    unfold seg1
    rw [List.countP_cons, pair_count _ 0 _ _ M (fun i hi => by
      simp only [List.countP_cons, List.countP_nil, inK, decide_eq_true_eq]
      split <;> split <;> omega)]
    simp [inK]
  have c3 : (seg2 M m).countP (inJ M m) = m := by
    unfold seg2 tails
    rw [List.countP_cons, pair_count _ 1 _ _ m (fun r hr => by
      simp only [List.countP_cons, List.countP_nil, inJ, decide_eq_true_eq]
      split <;> split <;> omega)]
    simp [inJ]
  have c4 : (seg2 M m).countP (inK M m) = m := by
    unfold seg2 tails
    rw [List.countP_cons, pair_count _ 1 _ _ m (fun r hr => by
      simp only [List.countP_cons, List.countP_nil, inK, decide_eq_true_eq]
      split <;> split <;> omega)]
    simp [inK]
  have c5 : (seg3 M m).countP (inJ M m) = 0 := by
    unfold seg3 part3
    rw [List.countP_cons, pair_count _ 0 _ _ M (fun i hi => by
      simp only [List.countP_cons, List.countP_nil, inJ, decide_eq_true_eq]
      split <;> split <;> omega)]
    simp [inJ]
  have c6 : (seg3 M m).countP (inK M m) = 2 * M := by
    unfold seg3 part3
    rw [List.countP_cons, pair_count _ 2 _ _ M (fun i hi => by
      simp only [List.countP_cons, List.countP_nil, inK, decide_eq_true_eq]
      split <;> split <;> omega)]
    simp [inK]
    omega
  refine ⟨fun j k hj hk => ?_, by simp [fourOrder, part1, part2, seg1, seg2, seg3], c1, c2, c3, c4,
    c5, c6, by rw [c1, c2, c3, c4, c5, c6, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero]⟩
  unfold switchDeg zeroDeg oneDeg
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> omega

end FourRectangles
end OpenNotebook
