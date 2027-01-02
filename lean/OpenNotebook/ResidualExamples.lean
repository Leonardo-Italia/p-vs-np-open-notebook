import OpenNotebook.MatchingRun
import OpenNotebook.OccurrenceNormalization
import OpenNotebook.PaddingCount

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite examples and the `K₂,₃` replacement of Note 01

This module checks the finite examples of the Note 01 sections on the residual decision core and
proves the `K₂,₃` replacement of *Sharpness with coupled components* for every positive triple
system.

* `nine_cycle_table`: on the nine-cycle whose slots read `x,x,x,y,z,y,z,y,z`, setting only `x` true
  leaves exactly one completion and setting only `y` true leaves none (the full table over the
  eight boundary assignments is given).
* `k23_table`: the matching component `K₂,₃` with marks deleted by the true literals has exactly
  two perfect matchings when one mark is deleted and none otherwise.
* `replace_iff`, `replace_rows`: replacing every row by a `K₂,₃` component with six private edge
  variables gives a residual of five positive triples per row that, with the boundary bits fixed,
  is satisfiable exactly when the starting system is satisfied; `comp_sum` is the counting
  argument of one component.
* `cyclic_counts`: the consecutive cyclic triples on six variables have three satisfying
  assignments, those on four none, and those on nine three, one for each choice of every third
  variable; `cyclic_sum` is the summation argument for four variables.
* `k4_system`: the rows of the vertices of `K₄` on its six edge variables have the three perfect
  matchings as satisfying assignments, and every variable occurs twice.
* `collapse_changes_answer`: `E(x,x,y)` forces `(x,y) = (0,1)`, `E(x,y,y)` forces `(1,0)`, together
  they are unsatisfiable, while the exact-one constraint on their common support `{x, y}` accepts
  both assignments.
-/

namespace OpenNotebook.ResidualExamples

open OpenNotebook OpenNotebook.MatchingRun OpenNotebook.OccurrenceNormalization

/-! ## The nine-cycle -/

/-- The boundary variable of slot `i`: `x = 9`, `y = 10`, `z = 11` in the order `x,x,x,y,z,y,z,y,z`. -/
def nineSlot (i : Nat) : Nat := [9, 9, 9, 10, 11, 10, 11, 10, 11].getD i 0

/-- Clause `i` of the nine-cycle: its two incident edge variables and its boundary slot. -/
def nineCycle : List Clause := (List.range 9).map (fun i => ((i + 8) % 9, i, nineSlot i))

/-- Completions of the nine edge variables for a boundary assignment `(x, y, z)`. -/
def nineCount (x y z : Bool) : Nat :=
  (allBoolLists 9).countP (fun e => formulaSat nineCycle (e ++ [x, y, z]))

/-- Only `x` true leaves one completion (a path on six vertices); only `y` true leaves none (an
isolated vertex between two removed ones). -/
theorem nine_cycle_table :
    nineCount true false false = 1 ∧ nineCount false true false = 0 ∧
    nineCount false false true = 0 ∧ nineCount false false false = 0 ∧
    nineCount true true false = 0 ∧ nineCount true false true = 0 ∧
    nineCount false true true = 0 ∧ nineCount true true true = 1 := by
  decide +kernel

/-- Each boundary variable occurs at three slots. -/
theorem nine_slots : (List.range 9).countP (fun i => nineSlot i = 9) = 3 ∧
    (List.range 9).countP (fun i => nineSlot i = 10) = 3 ∧
    (List.range 9).countP (fun i => nineSlot i = 11) = 3 := by
  decide

/-! ## The `K₂,₃` component -/

/-- `K₂,₃` with unmarked vertices `0, 1` and marks `2, 3, 4`. -/
def k23 : List Edge := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]

/-- Marks deleted by the true literals `a, b, c`. -/
def markDel (a b c : Bool) (v : Nat) : Nat :=
  if v = 2 then a.toNat else if v = 3 then b.toNat else if v = 4 then c.toNat else 0

/-- The component is covered exactly when one mark is deleted, and then by both bijections. -/
theorem k23_table : ∀ a b c : Bool,
    (allBoolLists 6).countP (pmb k23 5 (markDel a b c)) =
      if a.toNat + b.toNat + c.toNat = 1 then 2 else 0 := by
  decide

/-- The five rows of the component of a row `(a, b, c)` on the private edge variables
`f, …, f + 5`: the two unmarked vertices and the three marks with their literals. -/
def compRows (a b c f : Nat) : List Clause :=
  [(f, f + 1, f + 2), (f + 3, f + 4, f + 5), (f, f + 3, a), (f + 1, f + 4, b), (f + 2, f + 5, c)]

/-- The residual of a triple system `F` on the variables below `n`. -/
def replace (n : Nat) (F : List Clause) : List Clause :=
  (List.range F.length).flatMap (fun k =>
    compRows (F.getD k (0, 0, 0)).1 (F.getD k (0, 0, 0)).2.1 (F.getD k (0, 0, 0)).2.2 (n + 6 * k))

theorem sat_flatMap (τ : Nat → Bool) (l : List Nat) (g : Nat → List Clause) :
    Sat τ (l.flatMap g) ↔ ∀ k, k ∈ l → Sat τ (g k) := by
  constructor
  · intro h k hk c hc
    exact h c (List.mem_flatMap.mpr ⟨k, hk, hc⟩)
  · intro h c hc
    obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp hc
    exact h k hk c hc

theorem comp_sum (τ : Nat → Bool) (a b c f : Nat) (h : Sat τ (compRows a b c f)) :
    (τ a).toNat + (τ b).toNat + (τ c).toNat = 1 := by
  simp only [compRows, sat_cons, sat_nil, E, and_true] at h
  omega

/-- The extension of boundary bits to the private edge variables. -/
def extend (n : Nat) (F : List Clause) (σ : Nat → Bool) (w : Nat) : Bool :=
  if w < n then σ w
  else
    let r := F.getD ((w - n) / 6) (0, 0, 0)
    let j := (w - n) % 6
    if j = 0 then !σ r.1 else if j = 1 then σ r.1 else if j = 4 then σ r.2.2
    else if j = 5 then !σ r.2.2 else false

theorem extend_at (n : Nat) (F : List Clause) (σ : Nat → Bool) (k j : Nat) (hj : j < 6) :
    extend n F σ (n + 6 * k + j) =
      if j = 0 then !σ (F.getD k (0, 0, 0)).1 else if j = 1 then σ (F.getD k (0, 0, 0)).1
      else if j = 4 then σ (F.getD k (0, 0, 0)).2.2 else if j = 5 then !σ (F.getD k (0, 0, 0)).2.2
      else false := by
  have h1 : ¬ (n + 6 * k + j < n) := by omega
  have h2 : (n + 6 * k + j - n) / 6 = k := by omega
  have h3 : (n + 6 * k + j - n) % 6 = j := by omega
  simp only [extend, h1, h2, h3, ↓reduceIte]

theorem comp_sat (n : Nat) (F : List Clause) (σ : Nat → Bool) (k : Nat)
    (hr : (σ (F.getD k (0, 0, 0)).1).toNat + (σ (F.getD k (0, 0, 0)).2.1).toNat +
      (σ (F.getD k (0, 0, 0)).2.2).toNat = 1)
    (hlt : (F.getD k (0, 0, 0)).1 < n ∧ (F.getD k (0, 0, 0)).2.1 < n ∧ (F.getD k (0, 0, 0)).2.2 < n) :
    Sat (extend n F σ) (compRows (F.getD k (0, 0, 0)).1 (F.getD k (0, 0, 0)).2.1
      (F.getD k (0, 0, 0)).2.2 (n + 6 * k)) := by
  have e0 := extend_at n F σ k 0 (by omega)
  have e1 := extend_at n F σ k 1 (by omega)
  have e2 := extend_at n F σ k 2 (by omega)
  have e3 := extend_at n F σ k 3 (by omega)
  have e4 := extend_at n F σ k 4 (by omega)
  have e5 := extend_at n F σ k 5 (by omega)
  simp (config := { decide := true }) only [Nat.add_zero, ↓reduceIte] at e0 e1 e2 e3 e4 e5
  have ea : extend n F σ (F.getD k (0, 0, 0)).1 = σ (F.getD k (0, 0, 0)).1 := by
    simp only [extend, hlt.1, ↓reduceIte]
  have eb : extend n F σ (F.getD k (0, 0, 0)).2.1 = σ (F.getD k (0, 0, 0)).2.1 := by
    simp only [extend, hlt.2.1, ↓reduceIte]
  have ec : extend n F σ (F.getD k (0, 0, 0)).2.2 = σ (F.getD k (0, 0, 0)).2.2 := by
    simp only [extend, hlt.2.2, ↓reduceIte]
  simp only [compRows, sat_cons, sat_nil, E, and_true, e0, e1, e2, e3, e4, e5, ea, eb, ec]
  revert hr
  generalize σ (F.getD k (0, 0, 0)).1 = u
  generalize σ (F.getD k (0, 0, 0)).2.1 = v
  generalize σ (F.getD k (0, 0, 0)).2.2 = w
  cases u <;> cases v <;> cases w <;> decide

/-- With the boundary bits fixed, the residual is satisfiable exactly when the starting system
is satisfied. -/
theorem replace_iff (n : Nat) (F : List Clause) (σ : Nat → Bool)
    (hF : ∀ c, c ∈ F → c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n) :
    (∃ τ, (∀ v, v < n → τ v = σ v) ∧ Sat τ (replace n F)) ↔ Sat σ F := by
  have getD_mem : ∀ k, k < F.length → F.getD k (0, 0, 0) ∈ F := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem hk
  constructor
  · rintro ⟨τ, hτ, hs⟩ c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have hg : F.getD k (0, 0, 0) = F[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    have := comp_sum τ _ _ _ _ ((sat_flatMap τ _ _).mp hs k (List.mem_range.mpr hk))
    rw [hg] at this
    obtain ⟨h1, h2, h3⟩ := hF F[k] (List.getElem_mem hk)
    simp only [E]
    rw [← hτ _ h1, ← hτ _ h2, ← hτ _ h3]
    exact this
  · intro hs
    refine ⟨extend n F σ, fun v hv => by simp only [extend, hv, ↓reduceIte], ?_⟩
    apply (sat_flatMap _ _ _).mpr
    intro k hk
    have hk' := List.mem_range.mp hk
    exact comp_sat n F σ k (hs _ (getD_mem k hk')) (hF _ (getD_mem k hk'))

/-- The residual has five rows per source row. -/
theorem replace_rows (n : Nat) (F : List Clause) :
    (replace n F).length = 5 * F.length := by
  simp only [replace, List.length_flatMap, compRows, List.length_cons, List.length_nil]
  rw [List.map_const', List.sum_replicate_nat, List.length_range]
  omega

/-! ## Cyclic triples and `K₄` -/

/-- The consecutive cyclic triples `(xᵢ, xᵢ₊₁, xᵢ₊₂)` modulo `n`. -/
def cyclicTriples (n : Nat) : List Clause := (List.range n).map (fun i => (i, (i + 1) % n, (i + 2) % n))

/-- Six variables retain three assignments, four retain none, nine retain three. -/
theorem cyclic_counts : satCount 6 (cyclicTriples 6) = 3 ∧ satCount 4 (cyclicTriples 4) = 0 ∧
    satCount 9 (cyclicTriples 9) = 3 := by
  decide +kernel

/-- Every third variable of the nine cyclic triples is a satisfying assignment. -/
theorem every_third : ∀ s, s < 3 →
    formulaSat (cyclicTriples 9) ((List.range 9).map (fun i => decide (i % 3 = s))) = true := by
  decide

/-- The summation argument on four variables: the row sums add up to three times the total. -/
theorem cyclic_sum (σ : Nat → Bool) (h : Sat σ (cyclicTriples 4)) : False := by
  simp only [cyclicTriples, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, sat_cons, sat_nil, E, Nat.reduceAdd, Nat.reduceMod] at h
  omega

/-- The rows of the vertices of `K₄` on its edge variables `01, 02, 03, 12, 13, 23 = 0, …, 5`. -/
def k4System : List Clause := [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)]

/-- Its satisfying assignments are the three perfect matchings of `K₄`, and every variable
occurs twice. -/
theorem k4_system : satCount 6 k4System = 3 ∧ ∀ w, w < 6 → occ w k4System = 2 := by
  refine ⟨by decide, ?_⟩
  intro w hw
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Collapsing repeated slots -/

/-- `E(x,x,y)` forces `(0,1)`, `E(x,y,y)` forces `(1,0)`, both together have no solution, and the
exact-one constraint on the support `{x, y}` accepts both. -/
theorem collapse_changes_answer :
    (∀ x y : Bool, formulaSat [(0, 0, 1)] [x, y] = true ↔ (x, y) = (false, true)) ∧
    (∀ x y : Bool, formulaSat [(0, 1, 1)] [x, y] = true ↔ (x, y) = (true, false)) ∧
    satCount 2 [(0, 0, 1), (0, 1, 1)] = 0 ∧
    (allBoolLists 2).countP (fun l => decide ((l.getD 0 false).toNat + (l.getD 1 false).toNat = 1)) = 2 := by
  decide

end OpenNotebook.ResidualExamples
