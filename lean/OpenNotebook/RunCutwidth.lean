import OpenNotebook.RunTrees

set_option autoImplicit false
set_option warningAsError true

/-!
# A family of run cutwidth three (Note 06)

Runs are labelled `0, …, r - 1` in bit order. Two fragments per run are arranged in the cyclic
order `0, 1, …, r - 1, r - 1, …, 1, 0`. The selection wires between consecutive fragments join
runs `j, j + 1` on the forward pass, `j + 1, j` on the reverse pass, and `r - 1` and `0` to
themselves at the turns; wires inside a fragment join a run to itself. The carry wires join
consecutive runs.

`family_cut` proves that every proper prefix of the bit order is crossed by two selection wires
and one carry wire, whatever the wires inside the fragments, and `family_width` that the width of
the bit order is three. The counting algorithm and its running time are not formalized.
-/

namespace OpenNotebook

namespace RunCutwidth

open RunTrees

def forwardWires (r : Nat) : List (Nat × Nat) := (List.range (r - 1)).map (fun j => (j, j + 1))
def backwardWires (r : Nat) : List (Nat × Nat) :=
  (List.range (r - 1)).reverse.map (fun j => (j + 1, j))

/-- Selection wires between consecutive fragments of the cyclic order. -/
def selectionWires (r : Nat) : List (Nat × Nat) :=
  forwardWires r ++ [(r - 1, r - 1)] ++ backwardWires r ++ [(0, 0)]

/-- Carry wires between consecutive runs. -/
def carryWires (r : Nat) : List (Nat × Nat) := (List.range (r - 1)).map (fun j => (j, j + 1))

/-- Wires inside fragments. -/
def loopWires (L : List Nat) : List (Nat × Nat) := L.map (fun a => (a, a))

theorem countP_range_succ_eq (n k : Nat) :
    (List.range n).countP (fun j => decide (j + 1 = k)) = if 0 < k ∧ k ≤ n then 1 else 0 := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    repeat' split
    all_goals omega

theorem crosses_range_succ (k j : Nat) :
    Crosses (List.range k) (j, j + 1) = decide (j + 1 = k) := by
  unfold Crosses
  simp only [List.mem_range]
  by_cases h1 : j < k <;> by_cases h2 : j + 1 < k <;> by_cases h3 : j + 1 = k <;>
    simp [h1, h2, h3] <;> omega

theorem crosses_range_pred (k j : Nat) :
    Crosses (List.range k) (j + 1, j) = decide (j + 1 = k) := by
  unfold Crosses
  simp only [List.mem_range]
  by_cases h1 : j < k <;> by_cases h2 : j + 1 < k <;> by_cases h3 : j + 1 = k <;>
    simp [h1, h2, h3] <;> omega

theorem crosses_loop (S : List Nat) (a : Nat) : Crosses S (a, a) = false := by
  simp [Crosses]

theorem cut_forward (r k : Nat) :
    cut (forwardWires r) (List.range k) = if 0 < k ∧ k ≤ r - 1 then 1 else 0 := by
  unfold cut forwardWires
  rw [List.countP_map]
  rw [← countP_range_succ_eq]
  apply List.countP_congr
  intro j _
  simp only [Function.comp, crosses_range_succ]

theorem cut_backward (r k : Nat) :
    cut (backwardWires r) (List.range k) = if 0 < k ∧ k ≤ r - 1 then 1 else 0 := by
  unfold cut backwardWires
  rw [List.countP_map, (List.reverse_perm _).countP_eq]
  rw [← countP_range_succ_eq]
  apply List.countP_congr
  intro j _
  simp only [Function.comp, crosses_range_pred]

theorem cut_loops (L : List Nat) (S : List Nat) : cut (loopWires L) S = 0 := by
  unfold cut loopWires
  rw [List.countP_map, List.countP_eq_zero]
  intro a _
  simp [Function.comp, crosses_loop]

/-- **Two selection wires and one carry wire cross every proper prefix.** -/
theorem family_cut (r k : Nat) (L : List Nat) :
    cut (selectionWires r ++ loopWires L) (List.range k) = (if 0 < k ∧ k < r then 2 else 0) ∧
      cut (carryWires r) (List.range k) = (if 0 < k ∧ k < r then 1 else 0) := by
  have hf := cut_forward r k
  have hb := cut_backward r k
  have hl := cut_loops L (List.range k)
  have hc : cut (carryWires r) (List.range k) = cut (forwardWires r) (List.range k) := rfl
  unfold cut at hf hb hl hc ⊢
  unfold selectionWires
  simp only [List.countP_append, List.countP_cons, List.countP_nil, crosses_loop,
    Bool.false_eq_true, ↓reduceIte] at hf hb hl hc ⊢
  rw [hf, hb, hl, hc, hf]
  constructor <;> repeat' split
  all_goals omega

/-- **Width three.** For `r ≥ 2` runs the bit order has width exactly three. -/
theorem family_width (r : Nat) (hr : 2 ≤ r) (L : List Nat) :
    linearWidth (selectionWires r ++ loopWires L ++ carryWires r) (List.range r) = 3 := by
  have hcut : ∀ k, k ≤ r → cut (selectionWires r ++ loopWires L ++ carryWires r)
      ((List.range r).take k) = if 0 < k ∧ k < r then 3 else 0 := by
    intro k hk
    rw [List.take_range, Nat.min_eq_left hk]
    have := family_cut r k L
    unfold cut at this ⊢
    rw [List.countP_append, this.1, this.2]
    split <;> omega
  apply Nat.le_antisymm
  · apply linearWidth_le
    intro k hk
    rw [List.length_range] at hk
    rw [hcut k hk]
    split <;> omega
  · have := cut_take_le (selectionWires r ++ loopWires L ++ carryWires r) (List.range r) 1
    rw [hcut 1 (by omega)] at this
    simp only [show 0 < 1 ∧ 1 < r from ⟨by omega, by omega⟩] at this
    exact this

end RunCutwidth

end OpenNotebook
