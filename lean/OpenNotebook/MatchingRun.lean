import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# One matching graph for a run (Note 01)

This module formalizes the Note 01 section *One matching graph for a run with two correlated
terminals per wire*. A graph is a list of edges on natural-number vertices, a selection is a Boolean
mask over the edges, and a deletion pattern assigns `1` to deleted vertices. `PM E n del M` says that
`M` is a perfect matching of the vertices below `n` that are not deleted: every such vertex meets
exactly one selected edge and every deleted vertex meets none.

A bit `u` with value `i` is encoded by retaining the terminal `uᵢ` and deleting `u₁₋ᵢ`.

* `zero_column`: the zero column on `c₀ c₁ x₀ x₁ y₀ y₁ d₀ d₁` with the seven edges
  `c₀x₀, y₀d₀, c₀y₁, x₁d₁, c₁d₁, x₁y₀, x₀y₁` has, on coded inputs, exactly one perfect matching
  when `x + y + c = 2d` and none otherwise; `accepted_tuples` lists these tuples `0000, 0111, 1101,
  1011`. `column_table` extends this to an arbitrary deletion of the two `d` rails: a matching
  exists only on a coded outgoing carry.
* `one_column`: swapping the two rails at every port gives `x + y + c = 1 + 2d`.
* `off_code`: deleting all eight vertices leaves a perfect matching.
* `chain_spec`: joining consecutive columns by `d₀c'₀, d₁c'₁` and fixing the two exterior carries
  by deletions, a perfect matching exists exactly when the carry sequence determined by the
  column equations ends at the coded exterior carry, and it is then unique.
* `length_chain`, `chain_bound`: a run of `L + 1` columns has `9(L + 1) - 2` edges on the
  `8(L + 1)` vertices below `8(L + 1)`.
* `zero_run`: with exterior carries `0, 1` the run accepts exactly the inputs with one switch
  position: both selection bits zero before it, both one at it, exactly one afterwards.

The block-consistency formulation for shared selection wires is not modelled.
-/

namespace OpenNotebook.MatchingRun

open OpenNotebook

abbrev Edge := Nat × Nat

/-- Number of selected edges of `E` at `v` under the mask `M`. -/
def deg : List Edge → List Bool → Nat → Nat
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | e :: E, b :: M, v => (if e.1 = v ∨ e.2 = v then b.toNat else 0) + deg E M v

/-- `M` is a perfect matching of the non-deleted vertices below `n`; `del v = 1` for a deleted
vertex `v`. -/
def PM (E : List Edge) (n : Nat) (del : Nat → Nat) (M : List Bool) : Prop :=
  M.length = E.length ∧ ∀ v, v < n → deg E M v + del v = 1

/-- The Boolean test of `PM`. -/
def pmb (E : List Edge) (n : Nat) (del : Nat → Nat) (M : List Bool) : Bool :=
  M.length == E.length && (List.range n).all (fun v => deg E M v + del v == 1)

theorem pm_iff (E : List Edge) (n : Nat) (del : Nat → Nat) (M : List Bool) :
    PM E n del M ↔ pmb E n del M = true := by
  simp [PM, pmb]

theorem deg_append : ∀ (E₁ E₂ : List Edge) (M₁ M₂ : List Bool) (v : Nat),
    M₁.length = E₁.length → deg (E₁ ++ E₂) (M₁ ++ M₂) v = deg E₁ M₁ v + deg E₂ M₂ v
  | [], _, [], _, _, _ => by simp [deg]
  | [], _, _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, _, [], _, _, h => absurd h (by simp)
  | e :: E₁, E₂, b :: M₁, M₂, v, h => by
    simp only [List.cons_append, deg]
    rw [deg_append E₁ E₂ M₁ M₂ v (by simpa using h)]
    omega

theorem deg_zero_of : ∀ (E : List Edge) (M : List Bool) (v : Nat),
    (∀ e, e ∈ E → e.1 ≠ v ∧ e.2 ≠ v) → deg E M v = 0
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | e :: E, b :: M, v, h => by
    have he := h e List.mem_cons_self
    simp only [deg]
    rw [deg_zero_of E M v (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    simp only [show ¬ (e.1 = v ∨ e.2 = v) by omega, ↓reduceIte]

/-- Shift an edge by `s`. -/
def shiftE (s : Nat) (e : Edge) : Edge := (s + e.1, s + e.2)

theorem deg_shift : ∀ (E : List Edge) (M : List Bool) (s k : Nat),
    deg (E.map (shiftE s)) M (s + k) = deg E M k
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | e :: E, b :: M, s, k => by
    simp only [List.map_cons, deg, shiftE, Nat.add_left_cancel_iff]
    rw [deg_shift E M s k]

/-! ## One column -/

/-- The zero column on the local vertices `c₀ c₁ x₀ x₁ y₀ y₁ d₀ d₁ = 0, …, 7`. -/
def zeroCol : List Edge := [(0, 2), (4, 6), (0, 5), (3, 7), (1, 7), (3, 4), (2, 5)]

/-- Deletions at the eight ports of a column. -/
def portDel (g0 g1 x y d0 d1 : Nat) : Nat → Nat
  | 0 => g0
  | 1 => g1
  | 2 => x
  | 3 => 1 - x
  | 4 => y
  | 5 => 1 - y
  | 6 => d0
  | 7 => d1
  | _ => 0

/-- Column deletions: the `c` rails by `g0, g1`, coded selection bits `x, y` (deleting `x₀` when
`x = 1`), and the `d` rails by `d0, d1`. -/
def colDel (g0 g1 x y d0 d1 : Bool) : Nat → Nat :=
  portDel g0.toNat g1.toNat x.toNat y.toNat d0.toNat d1.toNat

/-- The column equation `x + y + c = 2d`, read as the outgoing carry. -/
def step (x y c : Bool) : Option Bool :=
  if (x.toNat + y.toNat + c.toNat) % 2 = 0 then some (decide (x.toNat + y.toNat + c.toNat = 2))
  else none

theorem step_eq (x y c d : Bool) : step x y c = some d ↔ x.toNat + y.toNat + c.toNat = 2 * d.toNat := by
  cases x <;> cases y <;> cases c <;> cases d <;> decide

/-- On coded inputs `(c, x, y, d)` the zero column has one perfect matching if `x + y + c = 2d`
and none otherwise. -/
theorem zero_column : ∀ c x y d : Bool,
    (allBoolLists 7).countP (pmb zeroCol 8 (colDel c (!c) x y d (!d))) =
      if x.toNat + y.toNat + c.toNat = 2 * d.toNat then 1 else 0 := by
  decide

/-- The accepted tuples `(c, x, y, d)` are `0000`, `0111`, `1101` and `1011`. -/
theorem accepted_tuples : ∀ c x y d : Bool,
    x.toNat + y.toNat + c.toNat = 2 * d.toNat ↔
      (c, x, y, d) = (false, false, false, false) ∨ (c, x, y, d) = (false, true, true, true) ∨
      (c, x, y, d) = (true, true, false, true) ∨ (c, x, y, d) = (true, false, true, true) := by
  decide

/-- With coded `c, x, y` a perfect matching needs a coded outgoing carry. -/
theorem column_table : ∀ c x y d0 d1 : Bool,
    (allBoolLists 7).countP (pmb zeroCol 8 (colDel c (!c) x y d0 d1)) =
      if d0 ≠ d1 ∧ step x y c = some d0 then 1 else 0 := by
  decide

/-- The one column: the zero column with the two rails swapped at every port. -/
def oneCol : List Edge := [(1, 3), (5, 7), (1, 4), (2, 6), (0, 6), (2, 5), (3, 4)]

/-- Exchange the two rails of a port. -/
def swapRail (k : Nat) : Nat := if k % 2 = 0 then k + 1 else k - 1

theorem oneCol_eq : oneCol = zeroCol.map (fun e => (swapRail e.1, swapRail e.2)) := by decide

/-- On coded inputs the one column accepts exactly `x + y + c = 1 + 2d`. -/
theorem one_column : ∀ c x y d : Bool,
    (allBoolLists 7).countP (pmb oneCol 8 (colDel c (!c) x y d (!d))) =
      if x.toNat + y.toNat + c.toNat = 1 + 2 * d.toNat then 1 else 0 := by
  decide

/-- Off the code the deletion signature has other members: deleting all eight vertices leaves the
empty perfect matching. -/
theorem off_code : (allBoolLists 7).countP (pmb zeroCol 8 (fun _ => 1)) = 1 := by
  decide

/-! ## Runs of columns -/

/-- Column `i` on the vertices `8i, …, 8i + 7`. -/
def colEdges (i : Nat) : List Edge := zeroCol.map (shiftE (8 * i))

/-- The two join edges `d₀c'₀` and `d₁c'₁` between columns `i` and `i + 1`. -/
def joinEdges (i : Nat) : List Edge := [(8 * i + 6, 8 * i + 8), (8 * i + 7, 8 * i + 9)]

/-- A run of `L + 1` zero columns. -/
def chainEdges : Nat → List Edge
  | 0 => colEdges 0
  | L + 1 => chainEdges L ++ joinEdges L ++ colEdges (L + 1)

/-- A run of `L + 1` columns has `8(L + 1)` vertices and `9(L + 1) - 2` edges. -/
theorem length_chain (L : Nat) : (chainEdges L).length + 2 = 9 * (L + 1) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [chainEdges, List.length_append, List.length_append]
    simp only [joinEdges, colEdges, zeroCol, List.length_map, List.length_cons, List.length_nil]
    omega

/-- Deletions of the run of `L + 1` columns: coded `cin` at the first column, coded `xs i, ys i`
at column `i`, and the `d` rails of the last column by `d0, d1`. -/
def chainDel (xs ys : Nat → Bool) (cin : Bool) (L : Nat) (d0 d1 : Bool) (v : Nat) : Nat :=
  portDel (if v / 8 = 0 then cin.toNat else 0) (if v / 8 = 0 then 1 - cin.toNat else 0)
    (xs (v / 8)).toNat (ys (v / 8)).toNat (if v / 8 = L then d0.toNat else 0)
    (if v / 8 = L then d1.toNat else 0) (v % 8)

/-- Perfect matchings of the run with its exterior deletions. -/
def ChainPM (xs ys : Nat → Bool) (cin : Bool) (L : Nat) (d0 d1 : Bool) (M : List Bool) : Prop :=
  PM (chainEdges L) (8 * (L + 1)) (chainDel xs ys cin L d0 d1) M

/-- The carry into column `i`, if the column equations allow one. -/
def carry (xs ys : Nat → Bool) (cin : Bool) : Nat → Option Bool
  | 0 => some cin
  | i + 1 => (carry xs ys cin i).bind (step (xs i) (ys i))

theorem chainDel_at (xs ys : Nat → Bool) (cin : Bool) (L : Nat) (d0 d1 : Bool) (i k : Nat)
    (hk : k < 8) : chainDel xs ys cin L d0 d1 (8 * i + k) =
      portDel (if i = 0 then cin.toNat else 0) (if i = 0 then 1 - cin.toNat else 0)
        (xs i).toNat (ys i).toNat (if i = L then d0.toNat else 0) (if i = L then d1.toNat else 0) k := by
  have h1 : (8 * i + k) / 8 = i := by omega
  have h2 : (8 * i + k) % 8 = k := by omega
  simp only [chainDel, h1, h2]

theorem chain_bound : ∀ (L : Nat) (e : Edge), e ∈ chainEdges L → e.1 < 8 * (L + 1) ∧ e.2 < 8 * (L + 1)
  | 0, e, he => by
    simp only [chainEdges, colEdges, zeroCol, shiftE, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
  | L + 1, e, he => by
    rw [chainEdges, List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · have := chain_bound L e he
      exact ⟨by omega, by omega⟩
    · simp only [joinEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨by omega, by omega⟩
    · simp only [colEdges, zeroCol, shiftE, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

theorem col_low (i : Nat) (M : List Bool) (v : Nat) (hv : v < 8 * i) : deg (colEdges i) M v = 0 := by
  apply deg_zero_of
  intro e he
  simp only [colEdges, zeroCol, shiftE, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩

theorem deg_join (L : Nat) (j0 j1 : Bool) (v : Nat) : deg (joinEdges L) [j0, j1] v =
    (if 8 * L + 6 = v ∨ 8 * L + 8 = v then j0.toNat else 0) +
      (if 8 * L + 7 = v ∨ 8 * L + 9 = v then j1.toNat else 0) := by
  simp only [joinEdges, deg, Nat.add_zero]

theorem toNat_not (b : Bool) : (!b).toNat = 1 - b.toNat := by cases b <;> rfl

/-- At the old vertices the join edges account exactly for the change of deletions. -/
theorem join_old (xs ys : Nat → Bool) (cin : Bool) (L : Nat) (d0 d1 j0 j1 : Bool) (i k : Nat)
    (hi : i ≤ L) (hk : k < 8) :
    deg (joinEdges L) [j0, j1] (8 * i + k) + chainDel xs ys cin (L + 1) d0 d1 (8 * i + k) =
      chainDel xs ys cin L j0 j1 (8 * i + k) := by
  rw [deg_join, chainDel_at _ _ _ _ _ _ _ _ hk, chainDel_at _ _ _ _ _ _ _ _ hk]
  have a0 := Bool.toNat_le j0
  have a1 := Bool.toNat_le j1
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [portDel]; (repeat' split) <;> omega)

/-- At the new column the join edges account exactly for the deletions of its `c` rails. -/
theorem join_new (xs ys : Nat → Bool) (cin : Bool) (L : Nat) (d0 d1 j0 j1 : Bool) (k : Nat)
    (hk : k < 8) :
    deg (joinEdges L) [j0, j1] (8 * (L + 1) + k) + chainDel xs ys cin (L + 1) d0 d1 (8 * (L + 1) + k) =
      colDel j0 j1 (xs (L + 1)) (ys (L + 1)) d0 d1 k := by
  rw [deg_join, chainDel_at _ _ _ _ _ _ _ _ hk]
  have a0 := Bool.toNat_le j0
  have a1 := Bool.toNat_le j1
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [portDel, colDel, ↓reduceIte]; (repeat' split) <;> omega)

/-- A selection of the run of `L + 2` columns splits into a selection of the first `L + 1`
columns, the two join edges and a selection of the last column. -/
theorem chain_split (xs ys : Nat → Bool) (cin : Bool) (L : Nat) (d0 d1 : Bool) (M₁ : List Bool)
    (j0 j1 : Bool) (M₂ : List Bool) (h₁ : M₁.length = (chainEdges L).length) :
    ChainPM xs ys cin (L + 1) d0 d1 (M₁ ++ [j0, j1] ++ M₂) ↔
      ChainPM xs ys cin L j0 j1 M₁ ∧ PM zeroCol 8 (colDel j0 j1 (xs (L + 1)) (ys (L + 1)) d0 d1) M₂ := by
  have hdeg : ∀ v, deg (chainEdges (L + 1)) (M₁ ++ [j0, j1] ++ M₂) v =
      deg (chainEdges L) M₁ v + deg (joinEdges L) [j0, j1] v + deg (colEdges (L + 1)) M₂ v := by
    intro v
    rw [chainEdges, deg_append _ _ _ _ _ (by simp [joinEdges, h₁]), deg_append _ _ _ _ _ h₁]
  have hshift : ∀ k, deg (colEdges (L + 1)) M₂ (8 * (L + 1) + k) = deg zeroCol M₂ k :=
    fun k => deg_shift zeroCol M₂ (8 * (L + 1)) k
  have hout : ∀ v, 8 * (L + 1) ≤ v → deg (chainEdges L) M₁ v = 0 := fun v hv =>
    deg_zero_of _ _ _ (fun e he => by
      have := chain_bound L e he
      exact ⟨by omega, by omega⟩)
  have hlen : (chainEdges (L + 1)).length = (chainEdges L).length + 2 + 7 := by
    simp [chainEdges, joinEdges, colEdges, zeroCol]
  simp only [ChainPM, PM]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨⟨h₁, fun v hv => ?_⟩, ⟨?_, fun k hk => ?_⟩⟩
    · obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < 8 ∧ v = 8 * i + k := ⟨v / 8, v % 8, by omega, by omega⟩
      have hv' := h (8 * i + k) (by omega)
      rw [hdeg, col_low _ _ _ (by omega)] at hv'
      have := join_old xs ys cin L d0 d1 j0 j1 i k (by omega) hk
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil] at hl
      simp only [zeroCol, List.length_cons, List.length_nil]
      omega
    · have hv' := h (8 * (L + 1) + k) (by omega)
      rw [hdeg, hout _ (by omega), hshift] at hv'
      have := join_new xs ys cin L d0 d1 j0 j1 k hk
      omega
  · rintro ⟨⟨_, h1⟩, ⟨hl2, h2⟩⟩
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, hlen, h₁, hl2, zeroCol]
    · obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < 8 ∧ v = 8 * i + k := ⟨v / 8, v % 8, by omega, by omega⟩
      rw [hdeg]
      by_cases hi : i ≤ L
      · rw [col_low _ _ _ (by omega)]
        have := join_old xs ys cin L d0 d1 j0 j1 i k hi hk
        have := h1 (8 * i + k) (by omega)
        omega
      · have hiL : i = L + 1 := by omega
        subst hiL
        rw [hout _ (by omega), hshift]
        have := join_new xs ys cin L d0 d1 j0 j1 k hk
        have := h2 k hk
        omega

theorem split_mask (M : List Bool) (n : Nat) (h : M.length = n + 2 + 7) :
    ∃ M₁ j0 j1 M₂, M = M₁ ++ [j0, j1] ++ M₂ ∧ M₁.length = n ∧ M₂.length = 7 := by
  have h1 : (M.take n).length = n := by simp only [List.length_take]; omega
  have hlen : (M.drop n).length = 9 := by simp only [List.length_drop]; omega
  cases hd : M.drop n with
  | nil => rw [hd] at hlen; simp at hlen
  | cons j0 t =>
    cases t with
    | nil => rw [hd] at hlen; simp at hlen
    | cons j1 M₂ =>
      refine ⟨M.take n, j0, j1, M₂, ?_, h1, ?_⟩
      · calc M = M.take n ++ M.drop n := (List.take_append_drop n M).symm
          _ = M.take n ++ [j0, j1] ++ M₂ := by rw [hd]; simp
      · rw [hd] at hlen
        simp only [List.length_cons] at hlen
        omega

theorem count_pos_iff (n : Nat) (p : List Bool → Bool) :
    0 < (allBoolLists n).countP p ↔ ∃ M, M.length = n ∧ p M = true := by
  rw [List.countP_pos_iff]
  simp only [mem_allBoolLists]

theorem unique_of_count (n : Nat) (p : List Bool → Bool) (h : (allBoolLists n).countP p ≤ 1)
    (M M' : List Bool) (hM : M.length = n) (hM' : M'.length = n) (pM : p M = true)
    (pM' : p M' = true) : M = M' := by
  by_cases hne : M = M'
  · exact hne
  · exfalso
    have hsub : [M, M'] ⊆ (allBoolLists n).filter p := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact List.mem_filter.mpr ⟨(mem_allBoolLists n _).mpr hM, pM⟩
      · exact List.mem_filter.mpr ⟨(mem_allBoolLists n _).mpr hM', pM'⟩
    have hnd : [M, M'].Nodup := by simp [hne]
    have := List.Nodup.length_le_of_subset hnd hsub
    rw [← List.countP_eq_length_filter] at this
    simp only [List.length_cons, List.length_nil] at this
    omega

/-- The column with coded `c, x, y`: existence and uniqueness of its perfect matching. -/
theorem column_spec (c x y d0 d1 : Bool) :
    ((∃ M, PM zeroCol 8 (colDel c (!c) x y d0 d1) M) ↔ d0 ≠ d1 ∧ step x y c = some d0) ∧
      ∀ M M', PM zeroCol 8 (colDel c (!c) x y d0 d1) M →
        PM zeroCol 8 (colDel c (!c) x y d0 d1) M' → M = M' := by
  have ht := column_table c x y d0 d1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨M, hM⟩
    have hpos := (count_pos_iff 7 _).mpr ⟨M, hM.1, (pm_iff _ _ _ _).mp hM⟩
    rw [ht] at hpos
    by_cases hs : d0 ≠ d1 ∧ step x y c = some d0
    · exact hs
    · simp only [hs, ↓reduceIte] at hpos
      omega
  · intro hs
    have h1 : (allBoolLists 7).countP (pmb zeroCol 8 (colDel c (!c) x y d0 d1)) = 1 := by
      rw [ht]; simp [hs.1, hs.2]
    obtain ⟨M, _, hp⟩ := (count_pos_iff 7 (pmb zeroCol 8 (colDel c (!c) x y d0 d1))).mp (by omega)
    exact ⟨M, (pm_iff _ _ _ _).mpr hp⟩
  · intro M M' hM hM'
    have hle : (allBoolLists 7).countP (pmb zeroCol 8 (colDel c (!c) x y d0 d1)) ≤ 1 := by
      rw [ht]; split <;> omega
    exact unique_of_count 7 _ hle M M' hM.1 hM'.1 ((pm_iff _ _ _ _).mp hM) ((pm_iff _ _ _ _).mp hM')

theorem chain_zero (xs ys : Nat → Bool) (cin : Bool) (d0 d1 : Bool) (M : List Bool) :
    ChainPM xs ys cin 0 d0 d1 M ↔ PM zeroCol 8 (colDel cin (!cin) (xs 0) (ys 0) d0 d1) M := by
  have hdel : ∀ v, v < 8 → chainDel xs ys cin 0 d0 d1 v = colDel cin (!cin) (xs 0) (ys 0) d0 d1 v := by
    intro v hv
    have := chainDel_at xs ys cin 0 d0 d1 0 v hv
    rw [show 8 * 0 + v = v by omega] at this
    rw [this, colDel, toNat_not]
    rfl
  have hdeg : ∀ v, deg (chainEdges 0) M v = deg zeroCol M v := by
    intro v
    have := deg_shift zeroCol M (8 * 0) v
    rw [show 8 * 0 + v = v by omega] at this
    exact this
  simp only [ChainPM, PM, hdeg]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨by simpa [chainEdges, colEdges] using hl, fun v hv => ?_⟩
    rw [← hdel v hv]
    exact h v (by omega)
  · rintro ⟨hl, h⟩
    refine ⟨by simpa [chainEdges, colEdges] using hl, fun v hv => ?_⟩
    rw [hdel v (by omega)]
    exact h v (by omega)

/-- Perfect matchings of a run exist exactly when the carry sequence forced by the column
equations reaches the coded exterior carry, and they are then unique. -/
theorem chain_spec (xs ys : Nat → Bool) (cin : Bool) : ∀ (L : Nat) (d0 d1 : Bool),
    ((∃ M, ChainPM xs ys cin L d0 d1 M) ↔ d0 ≠ d1 ∧ carry xs ys cin (L + 1) = some d0) ∧
      ∀ M M', ChainPM xs ys cin L d0 d1 M → ChainPM xs ys cin L d0 d1 M' → M = M'
  | 0, d0, d1 => by
    have hc := column_spec cin (xs 0) (ys 0) d0 d1
    simp only [chain_zero]
    refine ⟨?_, hc.2⟩
    rw [hc.1]
    rfl
  | L + 1, d0, d1 => by
    have hlen : (chainEdges (L + 1)).length = (chainEdges L).length + 2 + 7 := by
      simp [chainEdges, joinEdges, colEdges, zeroCol]
    have hcarry : carry xs ys cin (L + 1 + 1) =
        (carry xs ys cin (L + 1)).bind (step (xs (L + 1)) (ys (L + 1))) := rfl
    have coded : ∀ j0 j1 M₁, ChainPM xs ys cin L j0 j1 M₁ →
        j1 = !j0 ∧ carry xs ys cin (L + 1) = some j0 := by
      intro j0 j1 M₁ hM₁
      obtain ⟨hne, hcar⟩ := (chain_spec xs ys cin L j0 j1).1.mp ⟨M₁, hM₁⟩
      refine ⟨?_, hcar⟩
      cases j0 <;> cases j1 <;> simp_all
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨M, hM⟩
      obtain ⟨M₁, j0, j1, M₂, rfl, hl₁, _⟩ := split_mask M _ (hlen ▸ hM.1)
      obtain ⟨h₁, h₂⟩ := (chain_split xs ys cin L d0 d1 M₁ j0 j1 M₂ hl₁).mp hM
      obtain ⟨rfl, hcar⟩ := coded j0 j1 M₁ h₁
      obtain ⟨hne, hs⟩ := (column_spec j0 (xs (L + 1)) (ys (L + 1)) d0 d1).1.mp ⟨M₂, h₂⟩
      refine ⟨hne, ?_⟩
      rw [hcarry, hcar]
      exact hs
    · rintro ⟨hne, hcar⟩
      rw [hcarry] at hcar
      cases hc : carry xs ys cin (L + 1) with
      | none => rw [hc] at hcar; exact absurd hcar (by simp)
      | some c =>
        rw [hc] at hcar
        obtain ⟨M₁, hM₁⟩ := (chain_spec xs ys cin L c (!c)).1.mpr ⟨by cases c <;> simp, hc⟩
        obtain ⟨M₂, hM₂⟩ := (column_spec c (xs (L + 1)) (ys (L + 1)) d0 d1).1.mpr ⟨hne, hcar⟩
        exact ⟨M₁ ++ [c, !c] ++ M₂, (chain_split xs ys cin L d0 d1 M₁ c (!c) M₂ hM₁.1).mpr ⟨hM₁, hM₂⟩⟩
    · intro M M' hM hM'
      obtain ⟨M₁, j0, j1, M₂, rfl, hl₁, _⟩ := split_mask M _ (hlen ▸ hM.1)
      obtain ⟨M₁', j0', j1', M₂', rfl, hl₁', _⟩ := split_mask M' _ (hlen ▸ hM'.1)
      obtain ⟨h₁, h₂⟩ := (chain_split xs ys cin L d0 d1 M₁ j0 j1 M₂ hl₁).mp hM
      obtain ⟨h₁', h₂'⟩ := (chain_split xs ys cin L d0 d1 M₁' j0' j1' M₂' hl₁').mp hM'
      obtain ⟨rfl, hc⟩ := coded j0 j1 M₁ h₁
      obtain ⟨rfl, hc'⟩ := coded j0' j1' M₁' h₁'
      have hj : j0 = j0' := by rw [hc] at hc'; exact Option.some.inj hc'
      subst hj
      rw [(chain_spec xs ys cin L j0 (!j0)).2 M₁ M₁' h₁ h₁',
        (column_spec j0 (xs (L + 1)) (ys (L + 1)) d0 d1).2 M₂ M₂' h₂ h₂']

/-! ## A zero run with exterior carries `0, 1` -/

theorem step_false (x y : Bool) :
    (step x y false = some false ↔ x = false ∧ y = false) ∧
      (step x y false = some true ↔ x = true ∧ y = true) := by
  cases x <;> cases y <;> decide

theorem step_true (x y : Bool) :
    step x y true ≠ some false ∧ (step x y true = some true ↔ x ≠ y) := by
  cases x <;> cases y <;> decide

/-- From carry `0`, the carries stay `0` while both selection bits are zero, rise at a column with
both bits one, and stay `1` afterwards exactly while one bit is one. -/
theorem run_carry (xs ys : Nat → Bool) : ∀ n,
    (carry xs ys false n = some false ↔ ∀ i, i < n → xs i = false ∧ ys i = false) ∧
    (carry xs ys false n = some true ↔ ∃ j, j < n ∧ (∀ i, i < j → xs i = false ∧ ys i = false) ∧
      xs j = true ∧ ys j = true ∧ ∀ i, j < i → i < n → xs i ≠ ys i)
  | 0 => by simp [carry]
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := run_carry xs ys n
    have hc : carry xs ys false (n + 1) = (carry xs ys false n).bind (step (xs n) (ys n)) := rfl
    rw [hc]
    cases hcn : carry xs ys false n with
    | none =>
      simp only [Option.bind_none, reduceCtorEq, false_iff]
      refine ⟨fun h => ?_, fun ⟨j, hj, h1, h2, h3, h4⟩ => ?_⟩
      · have := ih0.mpr (fun i hi => h i (by omega))
        rw [hcn] at this
        exact absurd this (by simp)
      · by_cases hjn : j = n
        · subst hjn
          have := ih0.mpr h1
          rw [hcn] at this
          exact absurd this (by simp)
        · have := ih1.mpr ⟨j, by omega, h1, h2, h3, fun i hi1 hi2 => h4 i hi1 (by omega)⟩
          rw [hcn] at this
          exact absurd this (by simp)
    | some c =>
      simp only [Option.bind_some]
      cases c with
      | false =>
        have hz := ih0.mp hcn
        obtain ⟨s0, s1⟩ := step_false (xs n) (ys n)
        rw [s0, s1]
        constructor
        · constructor
          · rintro ⟨h1, h2⟩ i hi
            by_cases hin : i = n
            · subst hin; exact ⟨h1, h2⟩
            · exact hz i (by omega)
          · intro h
            exact h n (by omega)
        · constructor
          · rintro ⟨h1, h2⟩
            exact ⟨n, by omega, hz, h1, h2, fun i hi1 hi2 => absurd hi2 (by omega)⟩
          · rintro ⟨j, hj, _, h2, h3, _⟩
            by_cases hjn : j = n
            · subst hjn; exact ⟨h2, h3⟩
            · have := (hz j (by omega)).1
              rw [h2] at this
              exact absurd this (by simp)
      | true =>
        obtain ⟨j₀, hj₀, a1, a2, a3, a4⟩ := ih1.mp hcn
        obtain ⟨t0, t1⟩ := step_true (xs n) (ys n)
        rw [t1]
        constructor
        · constructor
          · intro h; exact absurd h t0
          · intro h
            have := (h j₀ (by omega)).1
            rw [a2] at this
            exact absurd this (by simp)
        · constructor
          · intro h
            exact ⟨j₀, by omega, a1, a2, a3, fun i hi1 hi2 => by
              by_cases hin : i = n
              · subst hin; exact h
              · exact a4 i hi1 (by omega)⟩
          · rintro ⟨j, hj, h1, h2, h3, h4⟩
            by_cases hjn : j = n
            · subst hjn
              have := (h1 j₀ hj₀).1
              rw [a2] at this
              exact absurd this (by simp)
            · exact h4 n (by omega) (by omega)

/-- A run of `L + 1` zero columns with exterior carries `0, 1` accepts exactly the inputs with one
switch position `j`: both selection bits zero before `j`, both one at `j`, exactly one after. -/
theorem zero_run (xs ys : Nat → Bool) (L : Nat) :
    (∃ M, ChainPM xs ys false L true false M) ↔
      ∃ j, j ≤ L ∧ (∀ i, i < j → xs i = false ∧ ys i = false) ∧ xs j = true ∧ ys j = true ∧
        ∀ i, j < i → i ≤ L → xs i ≠ ys i := by
  rw [(chain_spec xs ys false L true false).1, (run_carry xs ys (L + 1)).2]
  constructor
  · rintro ⟨_, j, hj, h1, h2, h3, h4⟩
    exact ⟨j, by omega, h1, h2, h3, fun i hi1 hi2 => h4 i hi1 (by omega)⟩
  · rintro ⟨j, hj, h1, h2, h3, h4⟩
    exact ⟨by decide, j, by omega, h1, h2, h3, fun i hi1 hi2 => h4 i hi1 (by omega)⟩

end OpenNotebook.MatchingRun
