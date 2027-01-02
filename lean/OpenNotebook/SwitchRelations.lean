import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# An exact-one relation among three switches (Note 06)

The finite certificates of the Note 06 sections *Eliminating cycle bits can leave an exact-one
constraint on three switches* and *Two copies splice exactly, but their switch cannot be shared by
a stable shuffle*, in the carry model of `CarryCycles` and `CarryCounting`.

The instance has run lengths `(4,3,3,3)`, target bits `0000 111 000 111` in increasing bit order,
and boundary carries `(0,1,0,1,0)`; the selection cycle is traversed in the order
`(3,12,6,2,1,9,4,5,11,0,10,8,7)`. `profile a b c d` is the carry vector with the four switches at
the one-based slots `a, b, c, d`; `required_word` shows that its required degrees are
`(0,2,1)` before, at and after the switch in a zero run and `(2,0,1)` in a one run.

* `count_eq`, `exact_one`: with the fourth switch at slot 1 and the first three restricted to the
  pairs `(2,4), (3,1), (1,3)`, encoded by `false, true`, the number of selections with the
  required degrees is one when `u + v + w = 1` and zero otherwise.
* `witness_*`: the three witnesses of the table are selections with the required degrees and
  solve the weighted equation.
* `integer_closure`: the rejected triple `(2,3,1)` passes integer closure from seed 1.
* `not_pairwise`: no conjunction of unary and binary constraints on the switch coordinates,
  even together with integer closure, describes feasibility on any domain containing the four
  triples `(2,3,1), (2,3,3), (2,1,1), (4,3,1)`.
* `splice_count`, `splice_total`, `splice_equated`: the 26-column splice multiplies the counts of
  the two copies on the displayed cube, with nine solutions, five of them with equal first
  logical bits.
* `share_first`, `share_second`, `share_third`: the sharing certificate; a copy whose shared
  coordinate has degrees `p^a 1^{L-a}` has no selection for any `a ≤ L` and any values of the
  other two coordinates.
-/

namespace OpenNotebook
namespace SwitchRelations

/-! ## The instance -/

/-- The target bits `0000 111 000 111`, least significant first. -/
def bits : List Bool :=
  [false, false, false, false, true, true, true, false, false, false, true, true, true]

/-- The traversal order of the selection cycle. -/
def order : List Nat := [3, 12, 6, 2, 1, 9, 4, 5, 11, 0, 10, 8, 7]

/-- Degrees of a run of length `L`, in slot order, with its switch at the one-based slot `s`:
`(0,2,1)` before, at and after the switch in a zero run and `(2,0,1)` in a one run. -/
def runDegrees (zero : Bool) (L s : Nat) : List Nat :=
  (List.range L).map (fun i =>
    if i + 1 < s then (if zero then 0 else 2) else if i + 1 = s then (if zero then 2 else 0) else 1)

/-- The degree word in traversal order, from the degree lists of the runs in bit order. -/
def word (runs : List (List Nat)) : List Nat := order.map (fun v => runs.flatten.getD v 0)

/-- The degree word with the four switches at the one-based slots `a, b, c, d`. -/
def switchWord (a b c d : Nat) : List Nat :=
  word [runDegrees true 4 a, runDegrees false 3 b, runDegrees true 3 c, runDegrees false 3 d]

/-- The outgoing carries `c₁, …, c₁₃` with boundary carries `(0,1,0,1,0)` and the switches at the
one-based slots `a, b, c, d`: the two zero runs rise and the two one runs fall. -/
def profile (a b c d : Nat) : List Bool :=
  (List.range 13).map (fun v =>
    if v < 4 then decide (a ≤ v + 1)
    else if v < 7 then decide (v - 3 < b)
    else if v < 10 then decide (c ≤ v - 6)
    else decide (v - 9 < d))

theorem order_perm : order.Perm (List.range bits.length) := by decide

/-- The profile is admissible and has the boundary carries `c₄ = 1, c₇ = 0, c₁₀ = 1, c₁₃ = 0`. -/
theorem profile_feasible :
    ∀ a ∈ [1, 2, 3, 4], ∀ b ∈ [1, 2, 3], ∀ c ∈ [1, 2, 3], ∀ d ∈ [1, 2, 3],
      CarryFeasible bits false (profile a b c d) ∧
        (profile a b c d).getD 3 false = true ∧ (profile a b c d).getD 6 false = false ∧
        (profile a b c d).getD 9 false = true ∧ (profile a b c d).getD 12 false = false := by
  have h : ∀ a ∈ [1, 2, 3, 4], ∀ b ∈ [1, 2, 3], ∀ c ∈ [1, 2, 3], ∀ d ∈ [1, 2, 3],
      profile a b c d ∈ carryVectors bits false ∧
        (profile a b c d).getD 3 false = true ∧ (profile a b c d).getD 6 false = false ∧
        (profile a b c d).getD 9 false = true ∧ (profile a b c d).getD 12 false = false := by
    decide
  intro a ha b hb c hc d hd
  obtain ⟨hm, rest⟩ := h a ha b hb c hc d hd
  exact ⟨(mem_carryVectors _ _ _).mp hm, rest⟩

/-- The required degrees of the profile are those of the switch positions. -/
theorem required_word :
    ∀ a ∈ [1, 2, 3, 4], ∀ b ∈ [1, 2, 3], ∀ c ∈ [1, 2, 3], ∀ d ∈ [1, 2, 3],
      order.map (requiredAt bits (profile a b c d)) = switchWord a b c d := by
  decide

/-! ## Selections with prescribed degrees -/

/-- A nonempty degree word is realized by some cyclic selection exactly when some seed closes. -/
theorem selectable_iff (D : List Nat) (hD : D ≠ []) :
    (∃ sel, cycleDegrees sel = D) ↔ 0 < cycleCount D := by
  rw [← count_degrees D hD, List.countP_pos_iff]
  constructor
  · rintro ⟨sel, h⟩
    refine ⟨sel, (mem_allBoolLists _ _).mpr ?_, by simp [h]⟩
    rw [← h, cycleDegrees_length]
  · rintro ⟨sel, _, h⟩
    exact ⟨sel, of_decide_eq_true h⟩

/-! ## The exact-one relation -/

/-- First coordinate: slot 2 for `false`, slot 4 for `true`. -/
def first (u : Bool) : Nat := if u then 4 else 2

/-- Second coordinate: slot 3 for `false`, slot 1 for `true`. -/
def second (v : Bool) : Nat := if v then 1 else 3

/-- Third coordinate: slot 1 for `false`, slot 3 for `true`. -/
def third (w : Bool) : Nat := if w then 3 else 1

theorem first_mem (u : Bool) : first u ∈ [1, 2, 3, 4] := by cases u <;> decide
theorem second_mem (v : Bool) : second v ∈ [1, 2, 3] := by cases v <;> decide
theorem third_mem (w : Bool) : third w ∈ [1, 2, 3] := by cases w <;> decide

/-- The degree word of a point of the cube, with the fourth switch at slot 1. -/
def cubeWord (u v w : Bool) : List Nat := switchWord (first u) (second v) (third w) 1

theorem cube_required (u v w : Bool) :
    order.map (requiredAt bits (profile (first u) (second v) (third w) 1)) = cubeWord u v w :=
  required_word _ (first_mem u) _ (second_mem v) _ (third_mem w) 1 (by decide)

theorem cubeWord_ne (u v w : Bool) : cubeWord u v w ≠ [] := by
  cases u <;> cases v <;> cases w <;> decide

theorem cubeWord_length (u v w : Bool) : (cubeWord u v w).length = 13 := by
  cases u <;> cases v <;> cases w <;> decide

theorem cube_count (u v w : Bool) :
    cycleCount (cubeWord u v w) = if u.toNat + v.toNat + w.toNat = 1 then 1 else 0 := by
  cases u <;> cases v <;> cases w <;> decide

/-- **Counting form.** The selections with the required degrees of the profile number one on
the exact-one points of the cube and zero elsewhere. -/
theorem count_eq (u v w : Bool) :
    (allBoolLists 13).countP (fun sel => decide
        (cycleDegrees sel = order.map (requiredAt bits (profile (first u) (second v) (third w) 1)))) =
      if u.toNat + v.toNat + w.toNat = 1 then 1 else 0 := by
  rw [cube_required, ← cubeWord_length u v w, count_degrees _ (cubeWord_ne u v w), cube_count]

/-- **Exact one.** After eliminating the selection bits, the relation on the cube is
`u + v + w = 1`. -/
theorem exact_one (u v w : Bool) :
    (∃ sel, cycleDegrees sel =
        order.map (requiredAt bits (profile (first u) (second v) (third w) 1))) ↔
      u.toNat + v.toNat + w.toNat = 1 := by
  rw [cube_required, selectable_iff _ (cubeWord_ne u v w), cube_count]
  by_cases e : u.toNat + v.toNat + w.toNat = 1
  · simp [e]
  · simp [e]

/-! ## The witnesses of the table -/

/-- A selection is a solution of the weighted equation when its degrees are required by an
admissible carry vector. -/
theorem solves (sel : List Bool) (c : List Bool) (hc : CarryFeasible bits false c)
    (hdeg : cycleDegrees sel = order.map (requiredAt bits c)) :
    cycleSum order sel = binaryValue bits := by
  have hlen : sel.length = order.length := by
    rw [← cycleDegrees_length sel, hdeg, List.length_map]
  exact (cycleSolution_iff order bits order_perm sel hlen).mpr ⟨c, hc, hdeg⟩

/-- The witness for `(2,3,3)`. -/
def witness233 : List Bool :=
  [true, false, false, true, true, true, true, true, false, false, false, false, false]

/-- The witness for `(2,1,1)`. -/
def witness211 : List Bool :=
  [false, true, false, true, true, false, false, true, false, false, false, true, true]

/-- The witness for `(4,3,1)`. -/
def witness431 : List Bool :=
  [true, false, false, false, false, true, true, true, false, false, false, true, true]

theorem witness_233 :
    cycleDegrees witness233 = order.map (requiredAt bits (profile 2 3 3 1)) ∧
      cycleSum order witness233 = binaryValue bits := by
  have hd : cycleDegrees witness233 = order.map (requiredAt bits (profile 2 3 3 1)) := by decide
  exact ⟨hd, solves _ _ (profile_feasible 2 (by decide) 3 (by decide) 3 (by decide) 1
    (by decide)).1 hd⟩

theorem witness_211 :
    cycleDegrees witness211 = order.map (requiredAt bits (profile 2 1 1 1)) ∧
      cycleSum order witness211 = binaryValue bits := by
  have hd : cycleDegrees witness211 = order.map (requiredAt bits (profile 2 1 1 1)) := by decide
  exact ⟨hd, solves _ _ (profile_feasible 2 (by decide) 1 (by decide) 1 (by decide) 1
    (by decide)).1 hd⟩

theorem witness_431 :
    cycleDegrees witness431 = order.map (requiredAt bits (profile 4 3 1 1)) ∧
      cycleSum order witness431 = binaryValue bits := by
  have hd : cycleDegrees witness431 = order.map (requiredAt bits (profile 4 3 1 1)) := by decide
  exact ⟨hd, solves _ _ (profile_feasible 4 (by decide) 3 (by decide) 1 (by decide) 1
    (by decide)).1 hd⟩

/-! ## Integer closure -/

/-- The integer outputs `xᵢ = dᵢ - xᵢ₋₁` around a degree word, from a seed. -/
def intOutputs : List Nat → Int → List Int
  | [], _ => []
  | d :: rest, x => ((d : Int) - x) :: intOutputs rest ((d : Int) - x)

/-- A degree word passes integer closure when the outputs from a binary seed return to it. -/
def IntClosed (D : List Nat) : Prop :=
  (intOutputs D 0).getLast? = some 0 ∨ (intOutputs D 1).getLast? = some 1

/-- The rejected `(2,3,1)` passes integer closure with seed 1: its first three outputs are
`0, 1, -1` and the final output is 1. -/
theorem integer_closure :
    intOutputs (switchWord 2 3 1 1) 1 = [0, 1, -1, 2, 0, 1, 1, 1, 0, 0, 0, 1, 1] := by decide

theorem intOutputs_of_path (D : List Nat) (e : Nat) (f : Nat) (hD : D ≠ [])
    (h : PathSelection D e (some f)) : (intOutputs D e).getLast? = some (f : Int) := by
  induction D generalizing e with
  | nil => exact absurd rfl hD
  | cons s rest ih =>
    obtain ⟨_, x, _, sum, tail⟩ := h
    have hx : ((s : Int) - e) = x := by omega
    cases rest with
    | nil =>
      obtain ⟨_, hb⟩ := tail
      have := hb f rfl
      simp only [intOutputs, List.getLast?_singleton, hx, this]
    | cons s' rest' =>
      have := ih x (by simp) tail
      simp only [intOutputs, hx] at this ⊢
      rw [List.getLast?_cons_cons]
      exact this

/-- A selection closes in the integers as well. -/
theorem intClosed_of_selection (D : List Nat) (hD : D ≠ []) (h : ∃ sel, cycleDegrees sel = D) :
    IntClosed D := by
  have hpos := (selectable_iff D hD).mp h
  unfold cycleCount at hpos
  by_cases h0 : PathSelection D 0 (some 0)
  · left
    exact intOutputs_of_path D 0 0 hD h0
  · by_cases h1 : PathSelection D 1 (some 1)
    · right
      exact intOutputs_of_path D 1 1 hD h1
    · simp [h0, h1] at hpos

/-! ## No description by unary and binary constraints -/

/-- A point of three switch coordinates. -/
def triple (a b c : Nat) : Fin 3 → Nat := fun k => if k.val = 0 then a else if k.val = 1 then b else c

/-- A constraint reading two switch coordinates; a unary constraint repeats a coordinate. -/
structure PairConstraint where
  i : Fin 3
  j : Fin 3
  rel : Nat → Nat → Bool

/-- Whether a point satisfies a constraint. -/
def PairConstraint.holds (k : PairConstraint) (x : Fin 3 → Nat) : Bool := k.rel (x k.i) (x k.j)

/-- Feasibility of the switch coordinates with the fourth switch at slot 1. -/
def Feasible (x : Fin 3 → Nat) : Prop := ∃ sel, cycleDegrees sel = switchWord (x 0) (x 1) (x 2) 1

theorem switchWord_ne (a b c d : Nat) : switchWord a b c d ≠ [] := by
  simp [switchWord, word, order]

theorem feasible_iff (x : Fin 3 → Nat) : Feasible x ↔ 0 < cycleCount (switchWord (x 0) (x 1) (x 2) 1) :=
  selectable_iff _ (switchWord_ne _ _ _ _)

/-- Every pair of entries of `(2,3,1)` occurs in a feasible triple. -/
theorem pairs_covered :
    ∀ i j : Fin 3, ∃ w ∈ [triple 2 3 3, triple 4 3 1, triple 2 1 1],
      w i = triple 2 3 1 i ∧ w j = triple 2 3 1 j := by
  decide

/-- **No binary description.** On any domain containing `(2,3,1), (2,3,3), (4,3,1), (2,1,1)`,
feasibility is not a conjunction of unary and binary constraints on the switch coordinates, even
together with integer closure. -/
theorem not_pairwise (Dom : (Fin 3 → Nat) → Prop) (d231 : Dom (triple 2 3 1))
    (d233 : Dom (triple 2 3 3)) (d431 : Dom (triple 4 3 1)) (d211 : Dom (triple 2 1 1))
    (cs : List PairConstraint) :
    ¬ ∀ x, Dom x → (Feasible x ↔
      IntClosed (switchWord (x 0) (x 1) (x 2) 1) ∧ ∀ k ∈ cs, k.holds x = true) := by
  intro h
  have feas : ∀ w ∈ [triple 2 3 3, triple 4 3 1, triple 2 1 1], Feasible w ∧ Dom w := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨(feasible_iff _).mpr (by decide), d233⟩
    · exact ⟨(feasible_iff _).mpr (by decide), d431⟩
    · exact ⟨(feasible_iff _).mpr (by decide), d211⟩
  have holds : ∀ k ∈ cs, k.holds (triple 2 3 1) = true := by
    intro k hk
    obtain ⟨w, hw, ei, ej⟩ := pairs_covered k.i k.j
    obtain ⟨fw, dw⟩ := feas w hw
    have := ((h w dw).mp fw).2 k hk
    simp only [PairConstraint.holds] at this ⊢
    rw [← ei, ← ej]
    exact this
  have closed : IntClosed (switchWord (triple 2 3 1 0) (triple 2 3 1 1) (triple 2 3 1 2) 1) := by
    right
    decide
  have := (feasible_iff _).mp ((h _ d231).mpr ⟨closed, holds⟩)
  exact absurd this (by decide)

/-! ## Splicing two copies -/

/-- The 26-column cycle: the edge from column 10 to column 8 of each copy is reconnected to the
other copy's column 8; the second copy's columns are shifted by 13. -/
def order26 : List Nat :=
  [3, 12, 6, 2, 1, 9, 4, 5, 11, 0, 10, 21, 20, 16, 25, 19, 15, 14, 22, 17, 18, 24, 13, 23, 8, 7]

/-- The concatenated target bits. -/
def bits26 : List Bool := bits ++ bits

theorem order26_perm : order26.Perm (List.range bits26.length) := by decide

/-- The profile of the concatenation, with carry zero at the join. -/
def profile26 (u v w u' v' w' : Bool) : List Bool :=
  profile (first u) (second v) (third w) 1 ++ profile (first u') (second v') (third w') 1

/-- The spliced degree word. -/
def spliceWord (u v w u' v' w' : Bool) : List Nat :=
  order26.map (requiredAt bits26 (profile26 u v w u' v' w'))

/-- Admissible carry vectors concatenate when the first ends with carry zero. -/
theorem carryFeasible_append (b1 b2 : List Bool) (incoming : Bool) (c1 c2 : List Bool)
    (h1 : CarryFeasible b1 incoming c1) (h2 : CarryFeasible b2 false c2) :
    CarryFeasible (b1 ++ b2) incoming (c1 ++ c2) := by
  induction b1 generalizing incoming c1 with
  | nil =>
    cases c1 with
    | nil =>
      have : incoming = false := h1
      subst this
      exact h2
    | cons _ _ => exact absurd h1 id
  | cons t rest ih =>
    cases c1 with
    | nil => exact absurd h1 id
    | cons out cs =>
      obtain ⟨l, r, tail⟩ := h1
      exact ⟨l, r, ih out cs tail⟩

theorem profile26_feasible (u v w u' v' w' : Bool) :
    CarryFeasible bits26 false (profile26 u v w u' v' w') :=
  carryFeasible_append _ _ _ _ _
    (profile_feasible _ (first_mem u) _ (second_mem v) _ (third_mem w) 1 (by decide)).1
    (profile_feasible _ (first_mem u') _ (second_mem v') _ (third_mem w') 1 (by decide)).1

theorem spliceWord_ne (u v w u' v' w' : Bool) : spliceWord u v w u' v' w' ≠ [] := by
  simp [spliceWord, order26]

theorem spliceWord_length (u v w u' v' w' : Bool) : (spliceWord u v w u' v' w').length = 26 := by
  simp [spliceWord, order26]

/-- **The splice is exact on the cube.** The spliced cycle has as many selections as the two
copies together. -/
theorem splice_cycleCount (u v w u' v' w' : Bool) :
    cycleCount (spliceWord u v w u' v' w') = cycleCount (cubeWord u v w) * cycleCount (cubeWord u' v' w') := by
  cases u <;> cases v <;> cases w <;> cases u' <;> cases v' <;> cases w' <;> decide

theorem splice_count (u v w u' v' w' : Bool) :
    (allBoolLists 26).countP (fun sel => decide (cycleDegrees sel = spliceWord u v w u' v' w')) =
      (if u.toNat + v.toNat + w.toNat = 1 then 1 else 0) *
        (if u'.toNat + v'.toNat + w'.toNat = 1 then 1 else 0) := by
  rw [← spliceWord_length u v w u' v' w', count_degrees _ (spliceWord_ne u v w u' v' w'),
    splice_cycleCount, cube_count, cube_count]

/-- The points of the cube. -/
def cube : List (Bool × Bool × Bool) :=
  [false, true].flatMap (fun u => [false, true].flatMap (fun v => [false, true].map (fun w => (u, v, w))))

/-- Nine solutions on the displayed cube. -/
theorem splice_total :
    ((cube.flatMap (fun p => cube.map (fun q => (p, q)))).map (fun pq =>
      cycleCount (spliceWord pq.1.1 pq.1.2.1 pq.1.2.2 pq.2.1 pq.2.2.1 pq.2.2.2))).sum = 9 := by
  decide +kernel

/-- Equating the first logical bits externally leaves five: four with that bit zero and one
with it one. -/
theorem splice_equated :
    ((cube.flatMap (fun p => cube.map (fun q => (p, q)))).map (fun pq =>
      if pq.1.1 = pq.2.1 ∧ pq.1.1 = false then
        cycleCount (spliceWord pq.1.1 pq.1.2.1 pq.1.2.2 pq.2.1 pq.2.2.1 pq.2.2.2) else 0)).sum = 4 ∧
    ((cube.flatMap (fun p => cube.map (fun q => (p, q)))).map (fun pq =>
      if pq.1.1 = pq.2.1 ∧ pq.1.1 = true then
        cycleCount (spliceWord pq.1.1 pq.1.2.1 pq.1.2.2 pq.2.1 pq.2.2.1 pq.2.2.2) else 0)).sum = 1 := by
  decide +kernel

/-! ## The sharing certificate -/

/-- The degrees `p^a 1^{L-a}` of a copy that misses the shared switch. -/
def missedRun (p L a : Nat) : List Nat := List.replicate a p ++ List.replicate (L - a) 1

theorem word_ne (runs : List (List Nat)) : word runs ≠ [] := by
  simp [word, order]

/-- Shared first coordinate (`L = 4`, `p = 0`): no selection for any `a ≤ 4`. -/
theorem share_first : ∀ a ∈ List.range 5, ∀ v w : Bool,
    ¬ ∃ sel, cycleDegrees sel = word [missedRun 0 4 a, runDegrees false 3 (second v),
      runDegrees true 3 (third w), runDegrees false 3 1] := by
  intro a ha v w h
  have := (selectable_iff _ (word_ne _)).mp h
  revert this
  have hall : ∀ a ∈ List.range 5, ∀ v ∈ [false, true], ∀ w ∈ [false, true],
      cycleCount (word [missedRun 0 4 a, runDegrees false 3 (second v),
        runDegrees true 3 (third w), runDegrees false 3 1]) = 0 := by decide
  rw [hall a ha v (by cases v <;> decide) w (by cases w <;> decide)]
  exact Nat.lt_irrefl 0

/-- Shared second coordinate (`L = 3`, `p = 2`): no selection for any `a ≤ 3`. -/
theorem share_second : ∀ a ∈ List.range 4, ∀ u w : Bool,
    ¬ ∃ sel, cycleDegrees sel = word [runDegrees true 4 (first u), missedRun 2 3 a,
      runDegrees true 3 (third w), runDegrees false 3 1] := by
  intro a ha u w h
  have := (selectable_iff _ (word_ne _)).mp h
  revert this
  have hall : ∀ a ∈ List.range 4, ∀ u ∈ [false, true], ∀ w ∈ [false, true],
      cycleCount (word [runDegrees true 4 (first u), missedRun 2 3 a,
        runDegrees true 3 (third w), runDegrees false 3 1]) = 0 := by decide
  rw [hall a ha u (by cases u <;> decide) w (by cases w <;> decide)]
  exact Nat.lt_irrefl 0

/-- Shared third coordinate (`L = 3`, `p = 0`): no selection for any `a ≤ 3`. -/
theorem share_third : ∀ a ∈ List.range 4, ∀ u v : Bool,
    ¬ ∃ sel, cycleDegrees sel = word [runDegrees true 4 (first u), runDegrees false 3 (second v),
      missedRun 0 3 a, runDegrees false 3 1] := by
  intro a ha u v h
  have := (selectable_iff _ (word_ne _)).mp h
  revert this
  have hall : ∀ a ∈ List.range 4, ∀ u ∈ [false, true], ∀ v ∈ [false, true],
      cycleCount (word [runDegrees true 4 (first u), runDegrees false 3 (second v),
        missedRun 0 3 a, runDegrees false 3 1]) = 0 := by decide
  rw [hall a ha u (by cases u <;> decide) v (by cases v <;> decide)]
  exact Nat.lt_irrefl 0

end SwitchRelations
end OpenNotebook
