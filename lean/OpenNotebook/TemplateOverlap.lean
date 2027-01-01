import OpenNotebook.CrossoverBlocks

set_option autoImplicit false
set_option warningAsError true

/-!
# Distinct template occurrences cannot overlap (Note 17, *An induced-pattern test*)

A template of width `k` is a set of local selector paths on the columns `0, …, k-1`. It occurs at
`a` in a selector graph when the edges induced on the columns `a, …, a+k-1` are exactly the
translated template edges; the numerical edges and the outgoing selector arcs are ignored. The
templates are the 16- and 22-column blocks of Note 12, the crossover `X` and the phase-zero end pin
`F` of Note 11, and the pin `P` and the two-path swap `S` of Note 10.

* `case_count`: in the four groups `{16, 22}`, `{X, F}`, `{X, P, S}`, `{P, S}`, the ordered pairs
  of templates with overlapping intervals starting at `0` and `s`, omitting the same template at
  the same start, are `301` cases; `pinned_case_count` counts the `630` two-sided cases of the
  five patterns `P, S, X, F` and the one pin of the pinned decoder, also checked below;
* `all_conflict`: in each case the combined edges either give a column three distinct neighbors
  or contain an edge that one of the two induced tests forbids;
* `no_overlap`: hence in a selector graph of maximum degree two, two distinct occurrences of
  templates of one group never overlap.
-/

namespace OpenNotebook.TemplateOverlap

open OpenNotebook

/-- A template: its width and its local selector paths. -/
structure Template where
  width : Nat
  paths : List (List Nat)
deriving DecidableEq

/-- The column path visiting the pairs `(2i, 2i+1)` in the given order. -/
def pairPath (order : List Nat) : List Nat := order.flatMap (fun i => [2 * i, 2 * i + 1])

def short : Template := ⟨16, [pairPath [6, 5, 4, 3, 2, 1, 0, 7]]⟩
def long : Template := ⟨22, [pairPath [5, 10, 0, 9, 8, 3, 7, 6, 4, 2, 1]]⟩
def crossX : Template := ⟨18, [bipartiteCrossing]⟩
def pinF : Template := ⟨12, [bipartiteZeroPin]⟩
def pinP : Template := ⟨12, [pinPath]⟩
def swapS : Template := ⟨12, [swapP, swapQ]⟩
def pinOne : Template := ⟨12, [bipartiteOnePin]⟩

/-- The four groups of the checker. -/
def noteGroups : List (List Template) :=
  [[short, long], [crossX, pinF], [crossX, pinP, swapS], [pinP, swapS]]

/-- The five patterns of the pinned decoder: pin and swap, the crossing and the two straight
pins. -/
def pinnedGroup : List Template := [pinP, swapS, crossX, pinF, pinOne]

def groups : List (List Template) := noteGroups ++ [pinnedGroup]

/-- The edges of the template paths. -/
def tEdges (T : Template) : List (Nat × Nat) := T.paths.flatMap (fun p => p.zip p.tail)

/-- `{x, y}` is an edge of the template. -/
def TEdge (T : Template) (x y : Nat) : Bool :=
  (tEdges T).any (fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x))

/-- The template edges lie inside its columns. -/
def WellFormed (T : Template) : Bool := (tEdges T).all (fun e => e.1 < T.width && e.2 < T.width)

set_option maxRecDepth 100000 in
theorem groups_wf : ∀ g ∈ groups, ∀ T ∈ g, WellFormed T = true := by decide +kernel

/-- The template occurs at `a` in the selector graph `G`: on the columns `a, …, a + k - 1` the
induced edges are exactly the translated template edges. -/
def Occurs (G : Nat → Nat → Prop) (T : Template) (a : Nat) : Prop :=
  ∀ u v, a ≤ u → u < a + T.width → a ≤ v → v < a + T.width →
    (G u v ↔ TEdge T (u - a) (v - a) = true)

/-- Every column has at most two distinct neighbors. -/
def MaxDegTwo (G : Nat → Nat → Prop) : Prop :=
  ∀ x y₁ y₂ y₃, G x y₁ → G x y₂ → G x y₃ → y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃

/-- Neighbors of `x` among the combined edges of `T₁` at `0` and `T₂` at `s`. -/
def nbrs (T₁ T₂ : Template) (s x : Nat) : List Nat :=
  (List.range (T₁.width + s + T₂.width)).filter
    (fun y => TEdge T₁ x y || (decide (s ≤ x) && decide (s ≤ y) && TEdge T₂ (x - s) (y - s)))

/-- The finite test for `T₁` at `0` and `T₂` at `s`. -/
def conflict (T₁ T₂ : Template) (s : Nat) : Bool :=
  (tEdges T₂).any (fun e => decide (e.1 + s < T₁.width) && decide (e.2 + s < T₁.width) &&
      !TEdge T₁ (e.1 + s) (e.2 + s)) ||
  (tEdges T₁).any (fun e => decide (s ≤ e.1) && decide (e.1 < s + T₂.width) &&
      decide (s ≤ e.2) && decide (e.2 < s + T₂.width) && !TEdge T₂ (e.1 - s) (e.2 - s)) ||
  (List.range (T₁.width + s + T₂.width)).any (fun x => decide (3 ≤ (nbrs T₁ T₂ s x).length))

/-- The cases of a list of groups: both template orders, every start `s ≥ 0` of the second
template with overlapping intervals, omitting the same template at the same start. -/
def casesOf (gs : List (List Template)) : List (Template × Template × Nat) :=
  gs.flatMap (fun g => g.flatMap (fun T₁ => g.flatMap (fun T₂ =>
    ((List.range T₁.width).filter (fun s => T₁ != T₂ || s != 0)).map (fun s => (T₁, T₂, s)))))

def cases : List (Template × Template × Nat) := casesOf groups

set_option maxRecDepth 100000 in
/-- The 301 cases of the four groups. -/
theorem case_count : (casesOf noteGroups).length = 301 := by decide +kernel

/-- The pinned checker instead lets the offset `k` of the second template run over
`1 - m ≤ k < n`, omitting the same template at `k = 0`; here `i = k + m - 1`. -/
def twoSided (g : List Template) : List (Template × Template × Nat) :=
  g.flatMap (fun T₁ => g.flatMap (fun T₂ =>
    ((List.range (T₁.width + T₂.width - 1)).filter
      (fun i => T₁ != T₂ || i + 1 != T₂.width)).map (fun i => (T₁, T₂, i))))

set_option maxRecDepth 100000 in
/-- The 630 cases of the pinned checker; by symmetry they are covered by the one-sided cases. -/
theorem pinned_case_count : (twoSided pinnedGroup).length = 630 := by decide +kernel

set_option maxRecDepth 100000 in
/-- **All 301 cases conflict.** -/
theorem all_conflict : ∀ c ∈ cases, conflict c.1 c.2.1 c.2.2 = true := by
  decide +kernel

theorem mem_cases (g : List Template) (hg : g ∈ groups) (T₁ T₂ : Template) (h₁ : T₁ ∈ g)
    (h₂ : T₂ ∈ g) (s : Nat) (hs : s < T₁.width) (hne : T₁ ≠ T₂ ∨ s ≠ 0) :
    (T₁, T₂, s) ∈ cases := by
  simp only [cases, casesOf, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  refine ⟨g, hg, T₁, h₁, T₂, h₂, s, ⟨hs, ?_⟩, rfl⟩
  rcases hne with h | h
  · simp [h]
  · simp [h]

theorem tedge_of_mem (T : Template) (e : Nat × Nat) (he : e ∈ tEdges T) :
    TEdge T e.1 e.2 = true := by
  unfold TEdge
  rw [List.any_eq_true]
  exact ⟨e, he, by simp⟩

theorem mem_of_tedge (T : Template) (x y : Nat) (h : TEdge T x y = true) :
    ∃ e ∈ tEdges T, (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x) := by
  unfold TEdge at h
  rw [List.any_eq_true] at h
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, ?_⟩
  simpa using h

theorem tedge_lt (T : Template) (hT : WellFormed T = true) (x y : Nat) (h : TEdge T x y = true) :
    x < T.width ∧ y < T.width := by
  obtain ⟨e, he, hxy⟩ := mem_of_tedge T x y h
  unfold WellFormed at hT
  rw [List.all_eq_true] at hT
  have := hT e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

/-- **Soundness of the finite test.** If `T₁` occurs at `a` and `T₂` at `a + s` in a selector
graph of maximum degree two, the test finds no conflict. -/
theorem conflict_sound (G : Nat → Nat → Prop) (hG : MaxDegTwo G) (T₁ T₂ : Template)
    (hw₁ : WellFormed T₁ = true) (hw₂ : WellFormed T₂ = true) (a s : Nat)
    (h₁ : Occurs G T₁ a) (h₂ : Occurs G T₂ (a + s)) : conflict T₁ T₂ s = false := by
  unfold conflict
  simp only [Bool.or_eq_false_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨e, he, hc⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have hT := tedge_of_mem T₂ e he
    have hl := tedge_lt T₂ hw₂ _ _ hT
    have hG2 := (h₂ (a + s + e.1) (a + s + e.2) (by omega) (by omega) (by omega) (by omega)).2
      (by rw [show a + s + e.1 - (a + s) = e.1 by omega, show a + s + e.2 - (a + s) = e.2 by omega]
          exact hT)
    have hG1 := (h₁ (a + s + e.1) (a + s + e.2) (by omega) (by omega) (by omega) (by omega)).1 hG2
    rw [show a + s + e.1 - a = e.1 + s by omega, show a + s + e.2 - a = e.2 + s by omega, h3]
      at hG1
    exact Bool.false_ne_true hG1
  · rw [← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨e, he, hc⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
    have hT := tedge_of_mem T₁ e he
    have hl := tedge_lt T₁ hw₁ _ _ hT
    have hG1 := (h₁ (a + e.1) (a + e.2) (by omega) (by omega) (by omega) (by omega)).2
      (by rw [show a + e.1 - a = e.1 by omega, show a + e.2 - a = e.2 by omega]; exact hT)
    have hG2 := (h₂ (a + e.1) (a + e.2) (by omega) (by omega) (by omega) (by omega)).1 hG1
    rw [show a + e.1 - (a + s) = e.1 - s by omega, show a + e.2 - (a + s) = e.2 - s by omega, h5]
      at hG2
    exact Bool.false_ne_true hG2
  · rw [← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨x, _, hx⟩
    simp only [decide_eq_true_eq] at hx
    -- every combined neighbor of `x` is a neighbor of `a + x` in `G`
    have hadj : ∀ y ∈ nbrs T₁ T₂ s x, G (a + x) (a + y) := by
      intro y hy
      simp only [nbrs, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        at hy
      rcases hy.2 with h | ⟨⟨hsx, hsy⟩, h⟩
      · have hl := tedge_lt T₁ hw₁ _ _ h
        exact (h₁ (a + x) (a + y) (by omega) (by omega) (by omega) (by omega)).2
          (by rw [show a + x - a = x by omega, show a + y - a = y by omega]; exact h)
      · have hl := tedge_lt T₂ hw₂ _ _ h
        exact (h₂ (a + x) (a + y) (by omega) (by omega) (by omega) (by omega)).2
          (by rw [show a + x - (a + s) = x - s by omega, show a + y - (a + s) = y - s by omega]
              exact h)
    have hnd : (nbrs T₁ T₂ s x).Nodup := List.nodup_range.filter _
    match hl : nbrs T₁ T₂ s x, hnd, hadj with
    | y₁ :: y₂ :: y₃ :: rest, hnd, hadj =>
      have d12 : y₁ ≠ y₂ := fun h => by
        simp only [List.nodup_cons, List.mem_cons] at hnd; exact hnd.1 (Or.inl h)
      have d13 : y₁ ≠ y₃ := fun h => by
        simp only [List.nodup_cons, List.mem_cons] at hnd; exact hnd.1 (Or.inr (Or.inl h))
      have d23 : y₂ ≠ y₃ := fun h => by
        simp only [List.nodup_cons, List.mem_cons] at hnd; exact hnd.2.1 (Or.inl h)
      rcases hG (a + x) (a + y₁) (a + y₂) (a + y₃) (hadj y₁ (by simp)) (hadj y₂ (by simp))
        (hadj y₃ (by simp)) with h | h | h
      · exact d12 (by omega)
      · exact d13 (by omega)
      · exact d23 (by omega)
    | [], _, _ => simp [hl] at hx
    | [_], _, _ => simp [hl] at hx
    | [_, _], _, _ => simp [hl] at hx

/-- **Distinct occurrences cannot overlap.** In a selector graph of maximum degree two, two
occurrences of templates of one group, at `a ≤ b < a + k₁`, are the same occurrence. -/
theorem no_overlap_le (G : Nat → Nat → Prop) (hG : MaxDegTwo G) (g : List Template)
    (hg : g ∈ groups) (T₁ T₂ : Template) (h₁ : T₁ ∈ g) (h₂ : T₂ ∈ g) (a b : Nat) (hab : a ≤ b)
    (hov : b < a + T₁.width) (o₁ : Occurs G T₁ a) (o₂ : Occurs G T₂ b) : T₁ = T₂ ∧ a = b := by
  apply Classical.byContradiction
  intro hne
  have hne' : T₁ ≠ T₂ ∨ b - a ≠ 0 := by
    by_cases h : T₁ = T₂
    · right; intro h0; exact hne ⟨h, by omega⟩
    · left; exact h
  have hc := all_conflict _ (mem_cases g hg T₁ T₂ h₁ h₂ (b - a) (by omega) hne')
  have hs := conflict_sound G hG T₁ T₂ (groups_wf g hg T₁ h₁) (groups_wf g hg T₂ h₂) a (b - a) o₁
    (by rw [show a + (b - a) = b by omega]; exact o₂)
  simp only at hc
  rw [hs] at hc
  exact Bool.false_ne_true hc

/-- **Distinct occurrences cannot overlap**, in either order. -/
theorem no_overlap (G : Nat → Nat → Prop) (hG : MaxDegTwo G) (g : List Template)
    (hg : g ∈ groups) (T₁ T₂ : Template) (h₁ : T₁ ∈ g) (h₂ : T₂ ∈ g) (a b : Nat)
    (hov₁ : b < a + T₁.width) (hov₂ : a < b + T₂.width) (o₁ : Occurs G T₁ a)
    (o₂ : Occurs G T₂ b) : T₁ = T₂ ∧ a = b := by
  rcases Nat.le_total a b with hab | hba
  · exact no_overlap_le G hG g hg T₁ T₂ h₁ h₂ a b hab hov₁ o₁ o₂
  · have := no_overlap_le G hG g hg T₂ T₁ h₂ h₁ b a hba hov₂ o₂ o₁
    exact ⟨this.1.symm, this.2.symm⟩

end OpenNotebook.TemplateOverlap
