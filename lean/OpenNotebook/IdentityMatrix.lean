import OpenNotebook.ExactOneLayout
import OpenNotebook.CarryProfiles
import OpenNotebook.SignatureBound

set_option autoImplicit false
set_option warningAsError true

/-!
# Four runs with an identity matrix of switch compatibilities (Note 06)

The Note 06 section *Four runs with an identity matrix of global switch compatibilities*, in the
carry model of `CarryCycles`. For `m ≥ 1` the target runs in bit order have lengths
`(3m+2, 1, 2m, 1)` and bits `(0,1,0,1)`. Columns are numbered from zero in bit order:
`H_i = i - 1` for `i ≤ m+2`, `A_l = m+1+l`, `U = 3m+2`, `B_l = 3m+2+l` for `l ≤ 2m`, and `V = 5m+3`.
The cycle consists of the blocks `(H_i, A_{2i}, B_{2i-1}, A_{2i-1}, B_{2i})` for `i = 1, …, m`,
followed by `(H_{m+1}, V, H_{m+2}, U)`. `profile m j k` is the carry vector with rises at
`A_{2j-1}` and `B_{2k-1}` and both singletons resetting the carry.

* `pair_degrees`, `types_accept`, `type_words`, `outputs`: the degree pairs by block, the
  identity relation on pair types, the bit words of equal types and the outgoing bits
  `b, c-b, a-c+b, d-a+c-b`.
* `order_perm`, `profile_feasible`, `required_word`: the cycle is a permutation of the
  `5m+4` columns, the profile is admissible, and its required degrees are the anchored word.
* `identity`, `identity_count`, `solutions`: selecting `A_{2j-1}` and `B_{2k-1}` extends exactly
  when `j = k`, then with a unique edge subset, which solves the weighted equation.
* `distinct_rows`, `label_bound`, `rect_bound`: the rows have distinct completion sets, a label
  answering every second-axis query needs `m` values, and a cover of the accepting cells by
  all-accepting rectangles needs `m` rectangles.
-/

namespace OpenNotebook
namespace IdentityMatrix

open ExactOneLayout (slotDegree)
open CarryProfiles

/-! ## Degree pairs and the identity relation on types -/

theorem slotDegree_lt (s i : Nat) (h : i < s) : slotDegree s i = 0 := by
  simp [slotDegree, h]

theorem slotDegree_self (s : Nat) : slotDegree s s = 2 := by
  simp [slotDegree]

theorem slotDegree_gt (s i : Nat) (h : s < i) : slotDegree s i = 1 := by
  have a : ¬ i < s := by omega
  have b : i ≠ s := by omega
  simp [slotDegree, a, b]

/-- The degree pair of `(A_{2i-1}, A_{2i})` (or of the `B` pair) in block `i` when the run rises
at its `(2j-1)`-th labelled slot: `(0,0)` before the chosen block, `(2,1)` at it, `(1,1)` after. -/
def pairType (i j : Nat) : Nat × Nat := if i < j then (0, 0) else if i = j then (2, 1) else (1, 1)

theorem pair_degrees (i j : Nat) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (slotDegree (2 * j - 1) (2 * i - 1), slotDegree (2 * j - 1) (2 * i)) = pairType i j := by
  unfold pairType
  by_cases h1 : i < j
  · rw [slotDegree_lt _ _ (by omega), slotDegree_lt _ _ (by omega)]
    simp [h1]
  · by_cases h2 : i = j
    · subst h2
      rw [slotDegree_self, slotDegree_gt _ _ (by omega)]
      simp
    · rw [slotDegree_gt _ _ (by omega), slotDegree_gt _ _ (by omega)]
      simp [h1, h2]

/-- Between zero edge bits the word `(b, c, a, d)` of pairs `(a,b), (c,d)` of the three types
accepts exactly when the types are equal. -/
theorem types_accept : ∀ p ∈ [((0 : Nat), (0 : Nat)), (2, 1), (1, 1)],
    ∀ q ∈ [((0 : Nat), (0 : Nat)), (2, 1), (1, 1)],
      (PathSelection [p.2, q.1, p.1, q.2] 0 (some 0) ↔ p = q) := by
  decide

/-- The bit words of equal types: `0000`, `1110` and `1010`, after the entering zero. -/
theorem type_words :
    PathEdges [0, 0, 0, 0] [0, 0, 0, 0, 0] (some 0) ∧ PathEdges [1, 2, 2, 1] [0, 1, 1, 1, 0] (some 0) ∧
      PathEdges [1, 1, 1, 1] [0, 1, 0, 1, 0] (some 0) := by
  simp [PathEdges]

/-- Starting at zero, the outgoing bits of `(b, c, a, d)` are `b, c-b, a-c+b, d-a+c-b`. -/
theorem outputs (a b c d : Nat) :
    SwitchRelations.intOutputs [b, c, a, d] 0 =
      [(b : Int), (c : Int) - b, (a : Int) - c + b, (d : Int) - a + c - b] := by
  simp only [SwitchRelations.intOutputs, List.cons.injEq, and_true]
  omega

/-- The four degrees `(A_{2i}, B_{2i-1}, A_{2i-1}, B_{2i})` of block `i`. -/
def block (j k i : Nat) : List Nat :=
  [slotDegree (2 * j - 1) (2 * i), slotDegree (2 * k - 1) (2 * i - 1),
    slotDegree (2 * j - 1) (2 * i - 1), slotDegree (2 * k - 1) (2 * i)]

theorem pairType_mem (i j : Nat) : pairType i j ∈ [((0 : Nat), (0 : Nat)), (2, 1), (1, 1)] := by
  unfold pairType
  by_cases h1 : i < j
  · simp [h1]
  · by_cases h2 : i = j
    · simp [h2]
    · simp [h1, h2]

theorem block_iff (j k i : Nat) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    PathSelection (block j k i) 0 (some 0) ↔ pairType i j = pairType i k := by
  have e : block j k i = [(pairType i j).2, (pairType i k).1, (pairType i j).1, (pairType i k).2] := by
    rw [← pair_degrees i j hi hj, ← pair_degrees i k hi hk]
    rfl
  rw [e]
  exact types_accept _ (pairType_mem i j) _ (pairType_mem i k)

theorem pairType_diag (j k : Nat) : pairType j j = pairType j k ↔ j = k := by
  constructor
  · intro h
    unfold pairType at h
    by_cases h1 : j < k
    · simp [h1] at h
    · by_cases h2 : j = k
      · exact h2
      · simp [h1, h2] at h
  · rintro rfl
    rfl

/-- The segments after the anchors `H_1, …, H_{m+1}`: the blocks, then `(V, H_{m+2}, U)`. -/
def blocks (m j k : Nat) : List (List Nat) :=
  (List.range m).map (fun i => block j k (i + 1)) ++ [[0, 0, 0]]

/-- The anchored degree word of the cycle. -/
def word (m j k : Nat) : List Nat := (blocks m j k).flatMap (fun b => 0 :: b)

theorem blocks_ne (m j k : Nat) : blocks m j k ≠ [] := by
  simp [blocks]

/-- **Identity.** The anchored word has a selection exactly when `j = k`. -/
theorem identity (m j k : Nat) (hj : 1 ≤ j ∧ j ≤ m) (hk : 1 ≤ k ∧ k ≤ m) :
    CycleSelection (word m j k) ↔ j = k := by
  unfold word
  rw [ExactOneLayout.anchored_iff _ (blocks_ne m j k)]
  constructor
  · intro h
    have hm : block j k j ∈ blocks m j k := by
      apply List.mem_append_left
      refine List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hj.1]
    have hb := h _ hm
    rw [block_iff j k j hj.1 hj.1 hk.1] at hb
    exact (pairType_diag j k).mp hb
  · rintro rfl b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      exact (block_iff j j (i + 1) (by omega) hj.1 hj.1).mpr rfl
    · rw [List.mem_singleton.mp hb]
      decide

/-- The selection is unique when it exists. -/
theorem identity_count (m j k : Nat) (hj : 1 ≤ j ∧ j ≤ m) (hk : 1 ≤ k ∧ k ≤ m) :
    cycleCount (word m j k) = if j = k then 1 else 0 := by
  have hid := identity m j k hj hk
  unfold word at hid ⊢
  rw [ExactOneLayout.anchored_iff _ (blocks_ne m j k)] at hid
  rw [ExactOneLayout.anchored_count _ (blocks_ne m j k)]
  by_cases e : j = k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hid.mpr e)), ite_eq_left_of_eq_true _ _ (eq_true e)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => e (hid.mp h))),
      ite_eq_right_of_eq_false _ _ (eq_false e)]

/-! ## The numerical instance -/

/-- The target bits: ones exactly at the singleton columns `U = 3m+2` and `V = 5m+3`. -/
def bitF (m v : Nat) : Bool := decide (v = 3 * m + 2 ∨ v = 5 * m + 3)

def bits (m : Nat) : List Bool := (List.range (5 * m + 4)).map (bitF m)

/-- The outgoing carries: one from the rise at `A_{2j-1}` to the end of the first zero run and
from the rise at `B_{2k-1}` to the end of the second; zero elsewhere. -/
def carryF (m j k v : Nat) : Bool :=
  decide ((m + 2 * j ≤ v ∧ v < 3 * m + 2) ∨ (3 * m + 1 + 2 * k ≤ v ∧ v < 5 * m + 3))

def profile (m j k : Nat) : List Bool := (List.range (5 * m + 4)).map (carryF m j k)

/-- The columns of block `i`: `(H_i, A_{2i}, B_{2i-1}, A_{2i-1}, B_{2i})`. -/
def blockCols (m i : Nat) : List Nat :=
  [i - 1, m + 1 + 2 * i, 3 * m + 1 + 2 * i, m + 2 * i, 3 * m + 2 + 2 * i]

/-- The traversal of the cycle: the blocks, then `(H_{m+1}, V, H_{m+2}, U)`. -/
def order (m : Nat) : List Nat :=
  (List.range m).flatMap (fun i => blockCols m (i + 1)) ++ [m, 5 * m + 3, m + 1, 3 * m + 2]

/-- The degree of each column under the profile: zero at every `H`, `U` and `V`, and the switch
degrees along the two zero runs. -/
def colDeg (m j k v : Nat) : Nat :=
  if v < m + 2 then 0
  else if v < 3 * m + 2 then slotDegree (2 * j - 1) (v - (m + 1))
  else if v < 3 * m + 3 then 0
  else if v < 5 * m + 3 then slotDegree (2 * k - 1) (v - (3 * m + 2))
  else 0

theorem bits_length (m : Nat) : (bits m).length = 5 * m + 4 := by simp [bits]

theorem mem_order (m v : Nat) : v ∈ order m ↔ v < 5 * m + 4 := by
  unfold order
  rw [List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨i, hi, hv⟩ | hv)
    · have := List.mem_range.mp hi
      simp only [blockCols, List.mem_cons, List.not_mem_nil, or_false] at hv
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      omega
  · intro hv
    by_cases h1 : v < m
    · left
      refine ⟨v, List.mem_range.mpr h1, ?_⟩
      simp only [blockCols, List.mem_cons, List.not_mem_nil, or_false]
      omega
    · by_cases h2 : v < m + 2
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · by_cases h3 : v < 3 * m + 2
        · left
          refine ⟨(v - m) / 2 - 1, List.mem_range.mpr (by omega), ?_⟩
          simp only [blockCols, List.mem_cons, List.not_mem_nil, or_false]
          omega
        · by_cases h4 : v = 3 * m + 2
          · right
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            omega
          · by_cases h5 : v < 5 * m + 3
            · left
              refine ⟨(v - 3 * m - 1) / 2 - 1, List.mem_range.mpr (by omega), ?_⟩
              simp only [blockCols, List.mem_cons, List.not_mem_nil, or_false]
              omega
            · right
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              omega

theorem order_nodup (m : Nat) : (order m).Nodup := by
  unfold order
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · apply nodup_flatMap_of _ _ List.nodup_range
    · intro i hi
      have := List.mem_range.mp hi
      simp only [blockCols, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, not_false_eq_true]
      omega
    · intro a b x ha hb hxa hxb
      have := List.mem_range.mp ha
      have := List.mem_range.mp hb
      simp only [blockCols, List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
      omega
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      not_false_eq_true]
    omega
  · intro a ha b hb
    obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
    have := List.mem_range.mp hi
    simp only [blockCols, List.mem_cons, List.not_mem_nil, or_false] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega

/-- All `5m+4` columns occur exactly once. -/
theorem order_perm (m : Nat) : (order m).Perm (List.range (bits m).length) := by
  rw [bits_length, List.perm_ext_iff_of_nodup (order_nodup m) List.nodup_range]
  intro v
  rw [mem_order, List.mem_range]

theorem toNat_bitF (m v : Nat) :
    (bitF m v).toNat = if v = 3 * m + 2 ∨ v = 5 * m + 3 then 1 else 0 := by
  by_cases h : v = 3 * m + 2 ∨ v = 5 * m + 3 <;> simp [bitF, h]

theorem toNat_carryF (m j k v : Nat) :
    (carryF m j k v).toNat =
      if (m + 2 * j ≤ v ∧ v < 3 * m + 2) ∨ (3 * m + 1 + 2 * k ≤ v ∧ v < 5 * m + 3) then 1 else 0 := by
  by_cases h : (m + 2 * j ≤ v ∧ v < 3 * m + 2) ∨ (3 * m + 1 + 2 * k ≤ v ∧ v < 5 * m + 3) <;>
    simp [carryF, h]

/-- The carry entering column `v`, with `c₀ = 0`. -/
theorem prev_eq (m j k v : Nat) (hj : 1 ≤ j) :
    (if v = 0 then 0 else (carryF m j k (v - 1)).toNat) = (carryF m j k (v - 1)).toNat := by
  cases v with
  | zero =>
    have : carryF m j k (0 - 1) = false := decide_eq_false (by omega)
    rw [this]
    rfl
  | succ v => rfl

/-- The profile is admissible. -/
theorem profile_feasible (m j k : Nat) (hj : 1 ≤ j ∧ j ≤ m) (hk : 1 ≤ k ∧ k ≤ m) :
    CarryFeasible (bits m) false (profile m j k) := by
  apply carryFeasible_fun
  · intro v hv
    rw [prev_eq m j k v hj.1, toNat_bitF, toNat_carryF, toNat_carryF]
    repeat' split
    all_goals omega
  · intro _
    have : ¬ ((m + 2 * j ≤ 5 * m + 4 - 1 ∧ 5 * m + 4 - 1 < 3 * m + 2) ∨
        (3 * m + 1 + 2 * k ≤ 5 * m + 4 - 1 ∧ 5 * m + 4 - 1 < 5 * m + 3)) := by omega
    exact decide_eq_false this

/-- The required degree of each column is `colDeg`. -/
theorem required_colDeg (m j k : Nat) (hj : 1 ≤ j ∧ j ≤ m) (hk : 1 ≤ k ∧ k ≤ m) (v : Nat)
    (hv : v < 5 * m + 4) : requiredAt (bits m) (profile m j k) v = colDeg m j k v := by
  unfold bits profile
  rw [requiredAt_fun _ _ _ v hv, prev_eq m j k v hj.1, toNat_bitF, toNat_carryF, toNat_carryF]
  unfold colDeg slotDegree
  repeat' split
  all_goals omega

theorem flatMap_congr' {α β : Type} (l : List α) (f g : α → List β) (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem map_flatMap' {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ) :
    (l.flatMap f).map g = l.flatMap (fun a => (f a).map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, ih, List.flatMap_cons]

theorem flatMap_map' {α β γ : Type} (l : List α) (h : α → β) (f : β → List γ) :
    (l.map h).flatMap f = l.flatMap (fun a => f (h a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.flatMap_cons, ih, List.flatMap_cons]

theorem colDeg_H (m j k v : Nat) (h : v < m + 2) : colDeg m j k v = 0 := by
  simp [colDeg, h]

theorem colDeg_A (m j k v : Nat) (h1 : m + 2 ≤ v) (h2 : v < 3 * m + 2) :
    colDeg m j k v = slotDegree (2 * j - 1) (v - (m + 1)) := by
  have a : ¬ v < m + 2 := by omega
  simp [colDeg, a, h2]

theorem colDeg_B (m j k v : Nat) (h1 : 3 * m + 3 ≤ v) (h2 : v < 5 * m + 3) :
    colDeg m j k v = slotDegree (2 * k - 1) (v - (3 * m + 2)) := by
  have a : ¬ v < m + 2 := by omega
  have b : ¬ v < 3 * m + 2 := by omega
  have c : ¬ v < 3 * m + 3 := by omega
  simp [colDeg, a, b, c, h2]

theorem colDeg_U (m j k : Nat) : colDeg m j k (3 * m + 2) = 0 := by
  unfold colDeg
  repeat' split
  all_goals omega

theorem colDeg_V (m j k : Nat) : colDeg m j k (5 * m + 3) = 0 := by
  unfold colDeg
  repeat' split
  all_goals omega

theorem block_cols (m j k i : Nat) (hi : i < m) :
    (blockCols m (i + 1)).map (colDeg m j k) = 0 :: block j k (i + 1) := by
  simp only [blockCols, List.map_cons, List.map_nil, block]
  rw [colDeg_H m j k (i + 1 - 1) (by omega), colDeg_A m j k (m + 1 + 2 * (i + 1)) (by omega) (by omega),
    colDeg_B m j k (3 * m + 1 + 2 * (i + 1)) (by omega) (by omega),
    colDeg_A m j k (m + 2 * (i + 1)) (by omega) (by omega),
    colDeg_B m j k (3 * m + 2 + 2 * (i + 1)) (by omega) (by omega)]
  have e1 : m + 1 + 2 * (i + 1) - (m + 1) = 2 * (i + 1) := by omega
  have e2 : 3 * m + 1 + 2 * (i + 1) - (3 * m + 2) = 2 * (i + 1) - 1 := by omega
  have e3 : m + 2 * (i + 1) - (m + 1) = 2 * (i + 1) - 1 := by omega
  have e4 : 3 * m + 2 + 2 * (i + 1) - (3 * m + 2) = 2 * (i + 1) := by omega
  rw [e1, e2, e3, e4]

theorem order_colDeg (m j k : Nat) : (order m).map (colDeg m j k) = word m j k := by
  unfold order word blocks
  rw [List.map_append, map_flatMap', List.flatMap_append, flatMap_map']
  congr 1
  · apply flatMap_congr'
    intro i hi
    exact block_cols m j k i (List.mem_range.mp hi)
  · simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [colDeg_H m j k m (by omega), colDeg_V, colDeg_H m j k (m + 1) (by omega), colDeg_U]

/-- **The required degrees are the anchored word.** -/
theorem required_word (m j k : Nat) (hj : 1 ≤ j ∧ j ≤ m) (hk : 1 ≤ k ∧ k ≤ m) :
    (order m).map (requiredAt (bits m) (profile m j k)) = word m j k := by
  rw [← order_colDeg m j k]
  apply List.map_congr_left
  intro v hv
  exact required_colDeg m j k hj hk v ((mem_order m v).mp hv)

theorem word_ne (m j k : Nat) : word m j k ≠ [] := by
  simp [word, blocks]

theorem word_length (m j k : Nat) : (word m j k).length = 5 * m + 4 := by
  rw [← order_colDeg, List.length_map]
  have := (order_perm m).length_eq
  rw [this, List.length_range, bits_length]

/-- Selecting `A_{2j-1}` and `B_{2k-1}` extends to a selection with the required degrees. -/
def Extends (m j k : Nat) : Prop :=
  ∃ sel, cycleDegrees sel = (order m).map (requiredAt (bits m) (profile m j k))

/-- **Selecting `A_{2j-1}` and `B_{2k-1}` extends precisely when `j = k`**, with a unique edge
subset then. -/
theorem identity_count_sel (m j k : Nat) (hj : 1 ≤ j ∧ j ≤ m) (hk : 1 ≤ k ∧ k ≤ m) :
    (allBoolLists (5 * m + 4)).countP (fun sel => decide
        (cycleDegrees sel = (order m).map (requiredAt (bits m) (profile m j k)))) =
      if j = k then 1 else 0 := by
  rw [required_word m j k hj hk, ← word_length m j k, count_degrees _ (word_ne m j k),
    identity_count m j k hj hk]

theorem extends_iff (m j k : Nat) (hj : 1 ≤ j ∧ j ≤ m) (hk : 1 ≤ k ∧ k ≤ m) :
    Extends m j k ↔ j = k := by
  unfold Extends
  rw [required_word m j k hj hk, SwitchRelations.selectable_iff _ (word_ne m j k),
    identity_count m j k hj hk]
  by_cases e : j = k
  · simp [e]
  · simp [e]

/-- The extending selections are solutions of the weighted equation. -/
theorem solutions (m j k : Nat) (hj : 1 ≤ j ∧ j ≤ m) (hk : 1 ≤ k ∧ k ≤ m) (sel : List Bool)
    (h : cycleDegrees sel = (order m).map (requiredAt (bits m) (profile m j k))) :
    cycleSum (order m) sel = binaryValue (bits m) := by
  have hlen : sel.length = (order m).length := by
    rw [← cycleDegrees_length sel, h, List.length_map]
  exact (cycleSolution_iff (order m) (bits m) (order_perm m) sel hlen).mpr
    ⟨profile m j k, profile_feasible m j k hj hk, h⟩

/-! ## Row equivalence and rectangle covers -/

/-- The rows have distinct completion sets, witnessed by the columns. -/
theorem distinct_rows (m j j' : Nat) (hj : 1 ≤ j ∧ j ≤ m) (hj' : 1 ≤ j' ∧ j' ≤ m) (ne : j ≠ j') :
    Extends m j j ∧ ¬ Extends m j' j :=
  ⟨(extends_iff m j j hj hj).mpr rfl, fun h => ne ((extends_iff m j' j hj' hj).mp h).symm⟩

/-- A label sent from the first axis that answers every second-axis query of a relation that is
the identity on `1, …, m` takes at least `m` values. -/
theorem label_bound_of (m L : Nat) (R : Nat → Nat → Prop)
    (hR : ∀ j k, 1 ≤ j → j ≤ m → 1 ≤ k → k ≤ m → (R j k ↔ j = k))
    (label : Nat → Nat) (answer : Nat → Nat → Prop) (hL : ∀ j, 1 ≤ j → j ≤ m → label j < L)
    (hans : ∀ j k, 1 ≤ j → j ≤ m → 1 ≤ k → k ≤ m → (answer (label j) k ↔ R j k)) : m ≤ L := by
  let f : Nat → Nat := fun i => label (i + 1)
  have hinj : ∀ x, x ∈ List.range m → ∀ y, y ∈ List.range m → f x = f y → x = y := by
    intro x hx y hy hxy
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    have h1 : answer (label (x + 1)) (x + 1) :=
      (hans _ _ (by omega) (by omega) (by omega) (by omega)).mpr
        ((hR _ _ (by omega) (by omega) (by omega) (by omega)).mpr rfl)
    have h2 : answer (label (y + 1)) (x + 1) := by
      have e : label (x + 1) = label (y + 1) := hxy
      rw [← e]
      exact h1
    have := (hR _ _ (by omega) (by omega) (by omega) (by omega)).mp
      ((hans _ _ (by omega) (by omega) (by omega) (by omega)).mp h2)
    omega
  have hnd := SignatureBound.nodup_map_of_inj f (List.range m) hinj List.nodup_range
  have hsub : (List.range m).map f ⊆ List.range L := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have := List.mem_range.mp hi
    exact List.mem_range.mpr (hL _ (by omega) (by omega))
  have := List.Nodup.length_le_of_subset hnd hsub
  simpa using this

/-- A Cartesian rectangle of first-axis and second-axis choices. -/
structure Rect where
  rows : Nat → Prop
  cols : Nat → Prop

/-- The empty rectangle. -/
def Rect.empty : Rect := ⟨fun _ => False, fun _ => False⟩

theorem mem_getD {α : Type} (l : List α) (d : α) (x : α) (h : x ∈ l) :
    ∃ t, t < l.length ∧ l.getD t d = x := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨t, ht, e⟩ := ih h
      exact ⟨t + 1, by simpa using ht, by simpa using e⟩

theorem getD_mem {α : Type} (l : List α) (d : α) (t : Nat) (h : t < l.length) : l.getD t d ∈ l := by
  induction l generalizing t with
  | nil => exact absurd h (Nat.not_lt_zero t)
  | cons a l ih =>
    cases t with
    | zero => exact List.mem_cons_self
    | succ t =>
      rw [List.getD_cons_succ]
      exact List.mem_cons_of_mem a (ih t (by simpa using h))

/-- A cover of the accepting cells by all-accepting rectangles of a relation that is the
identity on `1, …, m` has at least `m` rectangles. -/
theorem rect_bound_of (m : Nat) (R : Nat → Nat → Prop)
    (hR : ∀ j k, 1 ≤ j → j ≤ m → 1 ≤ k → k ≤ m → (R j k ↔ j = k)) (rects : List Rect)
    (acc : ∀ r ∈ rects, ∀ j k, 1 ≤ j → j ≤ m → 1 ≤ k → k ≤ m → r.rows j → r.cols k → R j k)
    (cover : ∀ j k, 1 ≤ j → j ≤ m → 1 ≤ k → k ≤ m → R j k → ∃ r ∈ rects, r.rows j ∧ r.cols k) :
    m ≤ rects.length := by
  have hch : ∀ i, i < m → ∃ t, t < rects.length ∧
      (rects.getD t Rect.empty).rows (i + 1) ∧ (rects.getD t Rect.empty).cols (i + 1) := by
    intro i hi
    obtain ⟨r, hr, hrow, hcol⟩ := cover (i + 1) (i + 1) (by omega) (by omega) (by omega) (by omega)
      ((hR _ _ (by omega) (by omega) (by omega) (by omega)).mpr rfl)
    obtain ⟨t, ht, e⟩ := mem_getD rects Rect.empty r hr
    exact ⟨t, ht, e ▸ hrow, e ▸ hcol⟩
  let f : Nat → Nat := fun i => if h : i < m then Classical.choose (hch i h) else 0
  have f_spec : ∀ i, i < m → f i < rects.length ∧
      (rects.getD (f i) Rect.empty).rows (i + 1) ∧ (rects.getD (f i) Rect.empty).cols (i + 1) := by
    intro i hi
    simp only [f, hi, ↓reduceDIte]
    exact Classical.choose_spec (hch i hi)
  have hinj : ∀ x, x ∈ List.range m → ∀ y, y ∈ List.range m → f x = f y → x = y := by
    intro x hx y hy hxy
    have hx' := List.mem_range.mp hx
    have hy' := List.mem_range.mp hy
    obtain ⟨ht, hrx, _⟩ := f_spec x hx'
    obtain ⟨_, _, hcy⟩ := f_spec y hy'
    rw [← hxy] at hcy
    have := acc _ (getD_mem rects Rect.empty _ ht) (x + 1) (y + 1) (by omega) (by omega) (by omega)
      (by omega) hrx hcy
    have := (hR _ _ (by omega) (by omega) (by omega) (by omega)).mp this
    omega
  have hnd := SignatureBound.nodup_map_of_inj f (List.range m) hinj List.nodup_range
  have hsub : (List.range m).map f ⊆ List.range rects.length := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    exact List.mem_range.mpr (f_spec i (List.mem_range.mp hi)).1
  have := List.Nodup.length_le_of_subset hnd hsub
  simpa using this

/-- **Row equivalence.** A label from the first axis that answers every second-axis query of the
instance takes at least `m` values. -/
theorem label_bound (m L : Nat) (label : Nat → Nat) (answer : Nat → Nat → Prop)
    (hL : ∀ j, 1 ≤ j → j ≤ m → label j < L)
    (hans : ∀ j k, 1 ≤ j → j ≤ m → 1 ≤ k → k ≤ m → (answer (label j) k ↔ Extends m j k)) : m ≤ L :=
  label_bound_of m L (Extends m) (fun j k a b c d => extends_iff m j k ⟨a, b⟩ ⟨c, d⟩) label answer hL hans

/-- **Rectangle covers.** A union of all-accepting Cartesian rectangles covering the accepting
cells of the instance has at least `m` rectangles. -/
theorem rect_bound (m : Nat) (rects : List Rect)
    (acc : ∀ r ∈ rects, ∀ j k, 1 ≤ j → j ≤ m → 1 ≤ k → k ≤ m → r.rows j → r.cols k → Extends m j k)
    (cover : ∀ j k, 1 ≤ j → j ≤ m → 1 ≤ k → k ≤ m → Extends m j k → ∃ r ∈ rects, r.rows j ∧ r.cols k) :
    m ≤ rects.length :=
  rect_bound_of m (Extends m) (fun j k a b c d => extends_iff m j k ⟨a, b⟩ ⟨c, d⟩) rects acc cover

end IdentityMatrix
end OpenNotebook
