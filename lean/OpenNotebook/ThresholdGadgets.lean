import OpenNotebook.ReturnExcursions

set_option autoImplicit false
set_option warningAsError true

/-!
# Realizing thresholds by neutral gadgets (Note 06)

The section *A neutral threshold-conflict gadget inside one closure class* of Note 06, for every
layout, in the carry model of `TwoRunCertificates`.

The bit order of each run is a list of disjoint consecutive pairs (`Layout`): `none` is a
selector pair, `some g` the pair of gadget `g` in that run. Pair `i` of the zero run holds the
columns `2i, 2i + 1`, and pair `i` of the one run the columns `p + 2i, p + 2i + 1`, where `p` is
the length of the zero run. Each gadget `g < G` has exactly one pair in each run (`Fits`), placed
anywhere; its threshold `thr g s` is the number of selectors before its pair. The cycle traverses
the gadgets in increasing order, each `A, B, B, A`, then the zero-run selector pairs and the
one-run selector pairs in bit order, each reversed. A designated switch is the first slot of a
selector pair; `rank s σ` is the number of the selector at the position `σ`.

* `gadOrder_perm`: the traversal uses every physical slot exactly once; `map_rank`: the selectors
  are numbered `1, …, P` in bit order.
* `gadget_block`, `gadWord_eq`: the two zero-run degrees of a gadget are `1 - u` and the two
  one-run degrees `1 + v`, with `u, v` recording whether the switch is later than the pair; the
  selector pairs are `(0,0), (1,2), (1,1)` in the zero run and `(2,2), (1,0), (1,1)` in the one
  run, before, at and after the designated one.
* `ps_gadget`, `gad_segments`: the gadget transfers of the table, and the single transfers
  `0 ↦ 1` and `1 ↦ 0` of the two selector segments.
* `gad_ps`, `gad_count`: the closing seed is zero, and a designated cell has exactly one
  selection if no gadget has both switches later than its pairs, none otherwise.
  `gad_solutions` transfers this to edge subsets, which solve the weighted equation.
* `gad_signatures`: the signed degree sums of the two runs are `+1` and `-1` on every designated
  cell, so all of them lie in one complementary class product, and every such cell passes
  closure.
* `rowLen_iff`, `gad_rows`, `gad_total`: the accepted cells of row `j` are the prefix `k ≤ L_j`
  with `L_j = min ({Q} ∪ {b_g : a_g < j})`, and the designated cells have `Σ_j L_j` selections.
* `realize`: every list of thresholds `a_g ≤ P`, `b_g ≤ Q` is realized by a layout.
-/

namespace OpenNotebook
namespace ThresholdGadgets

open DegreeBalance CarryProfiles TwoRunCertificates TwoRunFamilies

/-! ## Layouts of one run -/

/-- The bit order of one run, pair by pair: `none` is a selector pair, `some g` the pair of
gadget `g`. -/
abbrev Layout := List (Option Nat)

/-- The layout holds exactly one pair of each gadget `g < G`, and no other gadget. -/
def Fits (G : Nat) (s : Layout) : Prop := ∀ g, s.count (some g) = if g < G then 1 else 0

/-- The position of the first pair of gadget `g`. -/
def posOf (g : Nat) : Layout → Nat
  | [] => 0
  | x :: s => if x = some g then 0 else posOf g s + 1

/-- The positions of the selector pairs, in bit order. -/
def selIdx : Layout → List Nat
  | [] => []
  | none :: s => 0 :: (selIdx s).map (· + 1)
  | some _ :: s => (selIdx s).map (· + 1)

/-- The threshold of gadget `g`: the number of selectors before its pair. -/
def thr (g : Nat) (s : Layout) : Nat := (s.take (posOf g s)).count none

/-- The number of the selector at the position `σ`: one plus the selectors before it. -/
def rank (s : Layout) (σ : Nat) : Nat := (s.take σ).count none + 1

theorem posOf_spec (g : Nat) : ∀ s : Layout, some g ∈ s →
    posOf g s < s.length ∧ s[posOf g s]? = some (some g)
  | [], h => by simp at h
  | x :: s, h => by
    by_cases hx : x = some g
    · subst hx
      simp [posOf]
    · have hs : some g ∈ s := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      obtain ⟨h1, h2⟩ := posOf_spec g s hs
      simp only [posOf, hx, ↓reduceIte, List.length_cons, List.getElem?_cons_succ]
      exact ⟨by omega, h2⟩

/-- A gadget that occurs once sits at its first position. -/
theorem posOf_eq (g : Nat) : ∀ (s : Layout) (i : Nat), s[i]? = some (some g) →
    s.count (some g) = 1 → posOf g s = i
  | [], i, h, _ => by simp at h
  | x :: s, 0, h, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [posOf]
  | x :: s, i + 1, h, hc => by
    rw [List.getElem?_cons_succ] at h
    have hm : some g ∈ s := List.mem_of_getElem? h
    have hx : x ≠ some g := by
      intro e
      subst e
      rw [List.count_cons_self] at hc
      have := List.count_pos_iff.mpr hm
      omega
    have hc' : s.count (some g) = 1 := by
      rw [List.count_cons] at hc
      have : (x == some g) = false := by simpa using hx
      simpa [this] using hc
    simp only [posOf, hx, ↓reduceIte, posOf_eq g s i h hc']

theorem mem_selIdx : ∀ (s : Layout) (i : Nat), i ∈ selIdx s ↔ s[i]? = some none
  | [], i => by simp [selIdx]
  | none :: s, 0 => by simp [selIdx]
  | none :: s, i + 1 => by
    rw [List.getElem?_cons_succ, ← mem_selIdx s i]
    simp [selIdx]
  | some _ :: s, 0 => by simp [selIdx]
  | some _ :: s, i + 1 => by
    rw [List.getElem?_cons_succ, ← mem_selIdx s i]
    simp [selIdx]

theorem selIdx_nodup : ∀ s : Layout, (selIdx s).Nodup
  | [] => List.nodup_nil
  | none :: s => by
    simp only [selIdx]
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨b, _, hb⟩ := List.mem_map.mp h
      omega
    · rw [List.Nodup, List.pairwise_map]
      exact (selIdx_nodup s).imp (fun h => by omega)
  | some _ :: s => by
    simp only [selIdx]
    rw [List.Nodup, List.pairwise_map]
    exact (selIdx_nodup s).imp (fun h => by omega)

theorem length_selIdx : ∀ s : Layout, (selIdx s).length = s.count none
  | [] => rfl
  | none :: s => by
    simp only [selIdx, List.length_cons, List.length_map, length_selIdx s, List.count_cons_self]
  | some _ :: s => by
    simp only [selIdx, List.length_map, length_selIdx s, List.count_cons]
    simp

/-- The count of selectors before a position grows with the position. -/
theorem count_take_mono (s : Layout) (i i' : Nat) (h : i ≤ i') :
    (s.take i).count none ≤ (s.take i').count none := by
  have e : s.take i = (s.take i').take i := by
    rw [List.take_take, Nat.min_eq_left h]
  rw [e]
  exact (List.take_sublist _ _).count_le _

/-- A selector at position `σ` is counted once more by the prefix through it. -/
theorem count_take_succ (s : Layout) (σ : Nat) (h : s[σ]? = some none) :
    (s.take (σ + 1)).count none = (s.take σ).count none + 1 := by
  rw [List.take_add_one, h, List.count_append]
  simp

theorem count_take_succ_some (s : Layout) (i g : Nat) (h : s[i]? = some (some g)) :
    (s.take (i + 1)).count none = (s.take i).count none := by
  rw [List.take_add_one, h, List.count_append]
  simp

/-- Selectors are ordered by their numbers. -/
theorem rank_lt_iff (s : Layout) (i σ : Nat) (hi : s[i]? = some none) (hσ : s[σ]? = some none) :
    i < σ ↔ rank s i < rank s σ := by
  unfold rank
  constructor
  · intro h
    have := count_take_succ s i hi
    have := count_take_mono s (i + 1) σ h
    omega
  · intro h
    by_cases hc : σ < i
    · have := count_take_succ s σ hσ
      have := count_take_mono s (σ + 1) i hc
      omega
    · have : i ≠ σ := fun e => by subst e; omega
      omega

/-- A gadget is before a selector exactly when its threshold is below the selector number. -/
theorem pos_lt_iff (s : Layout) (i g σ : Nat) (hi : s[i]? = some (some g))
    (hσ : s[σ]? = some none) : i < σ ↔ (s.take i).count none < rank s σ := by
  unfold rank
  have hne : i ≠ σ := fun e => by
    subst e
    rw [hi] at hσ
    cases hσ
  constructor
  · intro h
    have := count_take_mono s i σ (by omega)
    omega
  · intro h
    by_cases hc : σ < i
    · have := count_take_succ s σ hσ
      have := count_take_mono s (σ + 1) i hc
      omega
    · omega

theorem rank_le (s : Layout) (σ : Nat) (hσ : s[σ]? = some none) :
    1 ≤ rank s σ ∧ rank s σ ≤ s.count none := by
  unfold rank
  refine ⟨by omega, ?_⟩
  rw [← count_take_succ s σ hσ]
  exact (List.take_sublist _ _).count_le _

/-- **The selectors are numbered `1, …, P` in bit order.** -/
theorem map_rank : ∀ s : Layout, (selIdx s).map (rank s) = List.range' 1 (s.count none)
  | [] => rfl
  | none :: s => by
    simp only [selIdx, List.map_cons, List.map_map, List.count_cons_self]
    have e : (selIdx s).map (rank (none :: s) ∘ (· + 1)) = (selIdx s).map (fun σ => rank s σ + 1) := by
      apply List.map_congr_left
      intro σ _
      simp [rank, List.take_succ_cons]
    rw [e, show rank (none :: s) 0 = 1 from rfl, List.range'_succ]
    congr 1
    rw [show (selIdx s).map (fun σ => rank s σ + 1) = ((selIdx s).map (rank s)).map (fun x => 1 + x) by
      rw [List.map_map]
      apply List.map_congr_left
      intro σ _
      simp [Nat.add_comm]]
    rw [map_rank s, List.map_add_range']
  | some h :: s => by
    simp only [selIdx, List.map_map]
    have e : (selIdx s).map (rank (some h :: s) ∘ (· + 1)) = (selIdx s).map (rank s) := by
      apply List.map_congr_left
      intro σ _
      simp [rank, List.take_succ_cons]
    rw [e, map_rank s]
    simp

theorem lt_of_getElem? {s : Layout} {i : Nat} {x : Option Nat} (h : s[i]? = some x) : i < s.length := by
  by_cases hc : i < s.length
  · exact hc
  · rw [List.getElem?_eq_none (by omega)] at h
    cases h

theorem exists_getElem? (s : Layout) (i : Nat) (h : i < s.length) : ∃ x, s[i]? = some x :=
  ⟨s[i], List.getElem?_eq_getElem h⟩

theorem fits_mem {G : Nat} {s : Layout} (h : Fits G s) (g : Nat) : some g ∈ s ↔ g < G := by
  rw [← List.count_pos_iff, h g]
  split <;> constructor <;> intro <;> omega

theorem fits_pos {G : Nat} {s : Layout} (h : Fits G s) {g : Nat} (hg : g < G) :
    posOf g s < s.length ∧ s[posOf g s]? = some (some g) :=
  posOf_spec g s ((fits_mem h g).mpr hg)

theorem fits_at {G : Nat} {s : Layout} (h : Fits G s) {i g : Nat} (hi : s[i]? = some (some g)) :
    g < G ∧ posOf g s = i := by
  have hg := (fits_mem h g).mp (List.mem_of_getElem? hi)
  refine ⟨hg, posOf_eq g s i hi ?_⟩
  rw [h g]
  simp [hg]

/-! ## The traversal -/

/-- The four columns of gadget `g`, traversed `A, B, B, A`. -/
def gadgetCols (sa sb : Layout) (g : Nat) : List Nat :=
  [2 * posOf g sa, 2 * sa.length + 2 * posOf g sb, 2 * sa.length + 2 * posOf g sb + 1,
    2 * posOf g sa + 1]

/-- The selector pairs of one run in bit order, each reversed; the run starts at column `c`. -/
def selCols (c : Nat) (s : Layout) : List Nat :=
  (selIdx s).flatMap (fun i => [c + 2 * i + 1, c + 2 * i])

/-- The whole traversal: all gadgets, then the zero-run selectors, then the one-run selectors. -/
def gadOrder (G : Nat) (sa sb : Layout) : List Nat :=
  (List.range G).flatMap (gadgetCols sa sb) ++ (selCols 0 sa ++ selCols (2 * sa.length) sb)

theorem mem_selCols (c : Nat) (s : Layout) (v : Nat) :
    v ∈ selCols c s ↔ c ≤ v ∧ s[(v - c) / 2]? = some none := by
  unfold selCols
  simp only [List.mem_flatMap, mem_selIdx, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, hv⟩
    have e : (v - c) / 2 = i := by omega
    rw [e]
    exact ⟨by omega, hi⟩
  · rintro ⟨hc, hv⟩
    exact ⟨(v - c) / 2, hv, by omega⟩

theorem selCols_nodup (c : Nat) (s : Layout) : (selCols c s).Nodup :=
  nodup_flatMap_of _ _ (selIdx_nodup s) (fun i _ => by simp [List.nodup_cons])
    (fun a b x _ _ ha hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      omega)

theorem mem_gadgetCols {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) {g : Nat}
    (hg : g < G) (v : Nat) :
    v ∈ gadgetCols sa sb g ↔ (v < 2 * sa.length ∧ v / 2 = posOf g sa) ∨
      (2 * sa.length ≤ v ∧ v < 2 * sa.length + 2 * sb.length ∧
        (v - 2 * sa.length) / 2 = posOf g sb) := by
  have a1 := (fits_pos hA hg).1
  have b1 := (fits_pos hB hg).1
  simp only [gadgetCols, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem mem_gadOrder {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) (v : Nat) :
    v ∈ gadOrder G sa sb ↔ v < 2 * sa.length + 2 * sb.length := by
  unfold gadOrder
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, mem_selCols]
  constructor
  · rintro (⟨g, hg, hv⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · have := (mem_gadgetCols hA hB hg v).mp hv
      omega
    · have := lt_of_getElem? h
      omega
    · have := lt_of_getElem? h
      omega
  · intro hv
    by_cases hlt : v < 2 * sa.length
    · obtain ⟨x, hx⟩ := exists_getElem? sa (v / 2) (by omega)
      cases x with
      | none =>
        refine Or.inr (Or.inl ⟨Nat.zero_le _, ?_⟩)
        rw [Nat.sub_zero]
        exact hx
      | some g =>
        obtain ⟨hg, hp⟩ := fits_at hA hx
        exact Or.inl ⟨g, hg, (mem_gadgetCols hA hB hg v).mpr (Or.inl ⟨hlt, hp.symm⟩)⟩
    · obtain ⟨x, hx⟩ := exists_getElem? sb ((v - 2 * sa.length) / 2) (by omega)
      cases x with
      | none => exact Or.inr (Or.inr ⟨by omega, hx⟩)
      | some g =>
        obtain ⟨hg, hp⟩ := fits_at hB hx
        exact Or.inl ⟨g, hg, (mem_gadgetCols hA hB hg v).mpr (Or.inr ⟨by omega, hv, hp.symm⟩)⟩

theorem gadOrder_nodup {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) :
    (gadOrder G sa sb).Nodup := by
  unfold gadOrder
  rw [List.nodup_append, List.nodup_append]
  refine ⟨?_, ⟨selCols_nodup _ _, selCols_nodup _ _, ?_⟩, ?_⟩
  · apply nodup_flatMap_of _ _ List.nodup_range
    · intro g hg
      have a1 := (fits_pos hA (List.mem_range.mp hg)).1
      simp [gadgetCols, List.nodup_cons]
      omega
    · intro a b x ha hb hxa hxb
      have ha' := List.mem_range.mp ha
      have hb' := List.mem_range.mp hb
      rw [mem_gadgetCols hA hB ha'] at hxa
      rw [mem_gadgetCols hA hB hb'] at hxb
      by_cases hx : x < 2 * sa.length
      · have e : posOf a sa = posOf b sa := by omega
        have h1 := (fits_pos hA ha').2
        rw [e, (fits_pos hA hb').2] at h1
        simpa using h1.symm
      · have e : posOf a sb = posOf b sb := by omega
        have h1 := (fits_pos hB ha').2
        rw [e, (fits_pos hB hb').2] at h1
        simpa using h1.symm
  · intro a ha b hb e
    subst e
    rw [mem_selCols] at ha hb
    have := lt_of_getElem? ha.2
    omega
  · intro x hx y hy e
    subst e
    obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp hx
    have hg' := List.mem_range.mp hg
    rw [mem_gadgetCols hA hB hg'] at hx
    rcases List.mem_append.mp hy with hy | hy
    · rw [mem_selCols, Nat.sub_zero] at hy
      have hlt := lt_of_getElem? hy.2
      have e : x / 2 = posOf g sa := by omega
      rw [e, (fits_pos hA hg').2] at hy
      cases hy.2
    · rw [mem_selCols] at hy
      have e : (x - 2 * sa.length) / 2 = posOf g sb := by omega
      rw [e, (fits_pos hB hg').2] at hy
      cases hy.2

/-- **Every physical slot is used exactly once.** -/
theorem gadOrder_perm {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) :
    (gadOrder G sa sb).Perm (List.range (2 * sa.length + 2 * sb.length)) := by
  rw [List.perm_ext_iff_of_nodup (gadOrder_nodup hA hB) List.nodup_range]
  intro v
  rw [mem_gadOrder hA hB, List.mem_range]

theorem length_gadOrder {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) :
    (gadOrder G sa sb).length = 2 * sa.length + 2 * sb.length := by
  rw [(gadOrder_perm hA hB).length_eq, List.length_range]

/-! ## Degree words -/

/-- The degree word of the designated cell: the switches are the first slots of the selector pairs
at the positions `σ` of the zero run and `τ` of the one run. -/
def gadWord (G : Nat) (sa sb : Layout) (σ τ : Nat) : List Nat :=
  (gadOrder G sa sb).map (switchDeg (2 * sa.length) (2 * σ + 1) (2 * τ + 1))

/-- The gadget degrees: `1 - u` on both zero-run slots and `1 + v` on both one-run slots, where
`u, v` record whether the switch of the run is later than the gadget pair. -/
theorem gadget_block {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) {g σ τ : Nat}
    (hg : g < G) (hσ : sa[σ]? = some none) (hτ : sb[τ]? = some none) :
    (gadgetCols sa sb g).map (switchDeg (2 * sa.length) (2 * σ + 1) (2 * τ + 1)) =
      gadgetWord (decide (thr g sa < rank sa σ)) (decide (thr g sb < rank sb τ)) := by
  obtain ⟨a1, a2⟩ := fits_pos hA hg
  obtain ⟨b1, b2⟩ := fits_pos hB hg
  have hu := pos_lt_iff sa (posOf g sa) g σ a2 hσ
  have hv := pos_lt_iff sb (posOf g sb) g τ b2 hτ
  have na : posOf g sa ≠ σ := fun e => by
    rw [e, hσ] at a2
    cases a2
  have nb : posOf g sb ≠ τ := fun e => by
    rw [e, hτ] at b2
    cases b2
  have d1 : decide (2 * posOf g sa + 1 < 2 * σ + 1) = decide (thr g sa < rank sa σ) :=
    decide_eq_decide.mpr (by unfold thr; rw [← hu]; omega)
  have d2 : decide (2 * posOf g sa + 1 + 1 < 2 * σ + 1) = decide (thr g sa < rank sa σ) :=
    decide_eq_decide.mpr (by unfold thr; rw [← hu]; omega)
  have d3 : decide (2 * sa.length + 2 * posOf g sb + 1 < 2 * sa.length + (2 * τ + 1)) =
      decide (thr g sb < rank sb τ) :=
    decide_eq_decide.mpr (by unfold thr; rw [← hv]; omega)
  have d4 : decide (2 * sa.length + 2 * posOf g sb + 1 + 1 < 2 * sa.length + (2 * τ + 1)) =
      decide (thr g sb < rank sb τ) :=
    decide_eq_decide.mpr (by unfold thr; rw [← hv]; omega)
  simp only [gadgetCols, List.map_cons, List.map_nil, gadgetWord]
  rw [gadget_degrees (2 * sa.length) (2 * σ + 1) (2 * τ + 1) (2 * posOf g sa) (by omega) (by omega),
    gadget_degrees (2 * sa.length) (2 * σ + 1) (2 * τ + 1) (2 * posOf g sa + 1) (by omega)
      (by omega),
    gadget_degrees_one (2 * sa.length) (2 * σ + 1) (2 * τ + 1) (2 * sa.length + 2 * posOf g sb)
      (by omega) (by omega),
    gadget_degrees_one (2 * sa.length) (2 * σ + 1) (2 * τ + 1) (2 * sa.length + 2 * posOf g sb + 1)
      (by omega) (by omega), d1, d2, d3, d4]

/-- Selector degrees by number: before, at and after the designated number `u`. -/
theorem selector_pairs (s : Layout) (σ : Nat) (hσ : s[σ]? = some none) (F : Nat → List Nat)
    (before mid after : List Nat)
    (hF : ∀ i, s[i]? = some none → F i = if i < σ then before else if i = σ then mid else after) :
    (selIdx s).flatMap F = pairs (s.count none) (rank s σ) before mid after := by
  have e : ∀ i ∈ selIdx s, F i = (fun r => if r < rank s σ then before else if r = rank s σ then mid
      else after) (rank s i) := by
    intro i hi
    have hi' := (mem_selIdx s i).mp hi
    have h1 := rank_lt_iff s i σ hi' hσ
    have h2 := rank_lt_iff s σ i hσ hi'
    rw [hF i hi']
    by_cases c1 : i < σ
    · simp only [c1, ↓reduceIte, h1.mp c1]
    · by_cases c2 : i = σ
      · subst c2
        simp
      · have : rank s σ < rank s i := h2.mp (by omega)
        rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false c2)]
        dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have key : (selIdx s).flatMap (fun i => (fun r => if r < rank s σ then before
      else if r = rank s σ then mid else after) (rank s i)) =
      ((selIdx s).map (rank s)).flatMap (fun r => if r < rank s σ then before
        else if r = rank s σ then mid else after) := by
    rw [List.flatMap_map]
  rw [IdentityMatrix.flatMap_congr' _ _ _ e, key, map_rank, List.range'_eq_map_range,
    List.flatMap_map]
  unfold pairs
  apply IdentityMatrix.flatMap_congr'
  intro i _
  rw [Nat.add_comm 1 i]

theorem selA_word (sa : Layout) (σ K : Nat) (hσ : sa[σ]? = some none) :
    (selCols 0 sa).map (switchDeg (2 * sa.length) (2 * σ + 1) K) =
      pairs (sa.count none) (rank sa σ) [0, 0] [1, 2] [1, 1] := by
  unfold selCols
  rw [List.map_flatMap]
  apply selector_pairs sa σ hσ
  intro i hi
  have := lt_of_getElem? hi
  simp only [List.map_cons, List.map_nil]
  unfold switchDeg zeroDeg
  repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem selB_word (sa sb : Layout) (J τ : Nat) (hτ : sb[τ]? = some none) :
    (selCols (2 * sa.length) sb).map (switchDeg (2 * sa.length) J (2 * τ + 1)) =
      pairs (sb.count none) (rank sb τ) [2, 2] [1, 0] [1, 1] := by
  unfold selCols
  rw [List.map_flatMap]
  apply selector_pairs sb τ hτ
  intro i _
  simp only [List.map_cons, List.map_nil]
  unfold switchDeg oneDeg
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-- **The degree word of a designated cell.** The gadget words, then the zero-run selector pairs
`(0,0)` before the designated one, `(1,2)` at it and `(1,1)` after it, then the one-run pairs
`(2,2)`, `(1,0)` and `(1,1)`. -/
theorem gadWord_eq {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) {σ τ : Nat}
    (hσ : sa[σ]? = some none) (hτ : sb[τ]? = some none) :
    gadWord G sa sb σ τ =
      (List.range G).flatMap (fun g =>
        gadgetWord (decide (thr g sa < rank sa σ)) (decide (thr g sb < rank sb τ))) ++
      (pairs (sa.count none) (rank sa σ) [0, 0] [1, 2] [1, 1] ++
        pairs (sb.count none) (rank sb τ) [2, 2] [1, 0] [1, 1]) := by
  unfold gadWord gadOrder
  rw [List.map_append, List.map_append, List.map_flatMap, selA_word sa σ _ hσ, selB_word sa sb _ τ hτ,
    IdentityMatrix.flatMap_congr' _ _ _ (fun g hg => gadget_block hA hB (List.mem_range.mp hg) hσ hτ)]

theorem length_gadWord {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) (σ τ : Nat) :
    (gadWord G sa sb σ τ).length = 2 * sa.length + 2 * sb.length := by
  rw [gadWord, List.length_map, length_gadOrder hA hB]

/-! ## Path selections -/

/-- The gadget transfer: identity when neither switch is later, `0 ↦ 0` only when exactly one is,
empty when both are. -/
theorem ps_gadget (u v : Bool) : ∀ x y, PathSelection (gadgetWord u v) x (some y) ↔
    x ≤ 1 ∧ y = x ∧ ¬(u = true ∧ v = true) ∧ (x = 1 → u = false ∧ v = false) := by
  apply TwoRunHoles.ps_table _ _ (fun x y h => ⟨h.1, by have := h.2.1; omega⟩)
  intro x hx y hy
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
    rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> cases u <;> cases v <;> decide

theorem ps_gadgets (U V : Nat → Bool) : ∀ (G x y : Nat),
    PathSelection ((List.range G).flatMap (fun g => gadgetWord (U g) (V g))) x (some y) ↔
      x ≤ 1 ∧ y = x ∧ (∀ g, g < G → ¬(U g = true ∧ V g = true)) ∧
        (x = 1 → ∀ g, g < G → U g = false ∧ V g = false)
  | 0, x, y => by
    simp only [List.range_zero, List.flatMap_nil]
    rw [show ([] : List Nat) = List.replicate 0 1 from rfl, ps_flips]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega, fun g hg => absurd hg (by omega), fun _ g hg => absurd hg (by omega)⟩
    · rintro ⟨h1, h2, -, -⟩
      exact ⟨h1, by omega⟩
  | G + 1, x, y => by
    rw [List.range_succ, List.flatMap_append, pathSelection_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    constructor
    · rintro ⟨z, h1, h2⟩
      obtain ⟨hx, hz, hA, hB⟩ := (ps_gadgets U V G x z).mp h1
      obtain ⟨_, hy, hC, hD⟩ := (ps_gadget (U G) (V G) z y).mp h2
      refine ⟨hx, by omega, fun g hg => ?_, fun h1 g hg => ?_⟩
      · by_cases e : g = G
        · rw [e]
          exact hC
        · exact hA g (by omega)
      · by_cases e : g = G
        · rw [e]
          exact hD (by omega)
        · exact hB h1 g (by omega)
    · rintro ⟨hx, hy, hA, hB⟩
      exact ⟨x, (ps_gadgets U V G x x).mpr ⟨hx, rfl, fun g hg => hA g (by omega),
        fun h g hg => hB h g (by omega)⟩,
        (ps_gadget (U G) (V G) x y).mpr ⟨hx, hy, hA G (by omega), fun h => hB h G (by omega)⟩⟩

/-- The seed on the closing edge must be zero, and no gadget may have both switches later. -/
theorem gad_ps {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) {σ τ : Nat}
    (hσ : sa[σ]? = some none) (hτ : sb[τ]? = some none) (x : Nat) :
    PathSelection (gadWord G sa sb σ τ) x (some x) ↔
      x = 0 ∧ ∀ g, g < G → ¬(thr g sa < rank sa σ ∧ thr g sb < rank sb τ) := by
  have ru := rank_le sa σ hσ
  have rv := rank_le sb τ hτ
  rw [gadWord_eq hA hB hσ hτ, pathSelection_append]
  constructor
  · rintro ⟨z, h1, h2⟩
    obtain ⟨_, hz, hc, _⟩ := (ps_gadgets _ _ G x z).mp h1
    rw [pathSelection_append] at h2
    obtain ⟨w, h3, h4⟩ := h2
    have := (ps_first _ _ ru z w).mp h3
    have := (ps_third _ _ rv w x).mp h4
    refine ⟨by omega, fun g hg => ?_⟩
    simpa using hc g hg
  · rintro ⟨rfl, hc⟩
    refine ⟨0, (ps_gadgets _ _ G 0 0).mpr ⟨by omega, rfl, fun g hg => by simpa using hc g hg,
      fun h => absurd h (by omega)⟩, ?_⟩
    rw [pathSelection_append]
    exact ⟨1, (ps_first _ _ ru 0 1).mpr ⟨rfl, rfl⟩, (ps_third _ _ rv 1 0).mpr ⟨rfl, rfl⟩⟩

/-- **The count of a designated cell.** One selection when no gadget has both switches later
than its pairs, none otherwise. -/
theorem gad_count {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) {σ τ : Nat}
    (hσ : sa[σ]? = some none) (hτ : sb[τ]? = some none) :
    cycleCount (gadWord G sa sb σ τ) =
      if ∀ g, g < G → ¬(thr g sa < rank sa σ ∧ thr g sb < rank sb τ) then 1 else 0 := by
  have h1 : ¬ PathSelection (gadWord G sa sb σ τ) 1 (some 1) :=
    fun h => by have := (gad_ps hA hB hσ hτ 1).mp h; omega
  rw [cycleCount_eq, ite_eq_right_of_eq_false _ _ (eq_false h1), Nat.add_zero]
  by_cases hc : ∀ g, g < G → ¬(thr g sa < rank sa σ ∧ thr g sb < rank sb τ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((gad_ps hA hB hσ hτ 0).mpr ⟨rfl, hc⟩)),
      ite_eq_left_of_eq_true _ _ (eq_true hc)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc ((gad_ps hA hB hσ hτ 0).mp h).2)),
      ite_eq_right_of_eq_false _ _ (eq_false hc)]

/-- The selector segments: the zero-run one takes zero to one and the one-run one takes one to
zero, and nothing else, so together they fix the closing seed at zero. -/
theorem gad_segments {sa sb : Layout} {σ τ : Nat} (hσ : sa[σ]? = some none)
    (hτ : sb[τ]? = some none) (x y : Nat) :
    (PathSelection ((selCols 0 sa).map (switchDeg (2 * sa.length) (2 * σ + 1) (2 * τ + 1))) x
        (some y) ↔ x = 0 ∧ y = 1) ∧
    (PathSelection ((selCols (2 * sa.length) sb).map (switchDeg (2 * sa.length) (2 * σ + 1)
        (2 * τ + 1))) x (some y) ↔ x = 1 ∧ y = 0) := by
  rw [selA_word sa σ _ hσ, selB_word sa sb _ τ hτ]
  exact ⟨ps_first _ _ (rank_le sa σ hσ) x y, ps_third _ _ (rank_le sb τ hτ) x y⟩

/-! ## One complementary class -/

/-- The signed degree sum of the zero run with its switch at the slot `J`, sign `-1` first. -/
def sigA (G : Nat) (sa sb : Layout) (J : Nat) : Int :=
  altSum ((gadOrder G sa sb).map (fun v => if v < 2 * sa.length then zeroDeg J v else 0))

/-- The signed degree sum of the one run with its switch at the slot `K`. -/
def sigB (G : Nat) (sa sb : Layout) (K : Nat) : Int :=
  altSum ((gadOrder G sa sb).map (fun v => if v < 2 * sa.length then 0 else oneDeg (2 * sa.length) K v))

theorem length_flatMap_two (f g : Nat → Nat) : ∀ l : List Nat,
    (l.flatMap (fun i => [f i, g i])).length = 2 * l.length
  | [] => rfl
  | i :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_two f g l, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- The signed sum along the traversal splits into the gadgets and the two selector segments. -/
theorem altSum_gadOrder (G : Nat) (sa sb : Layout) (f : Nat → Nat) :
    altSum ((gadOrder G sa sb).map f) =
      ((List.range G).map (fun g => altSum ((gadgetCols sa sb g).map f))).sum +
        (altSum ((selCols 0 sa).map f) + altSum ((selCols (2 * sa.length) sb).map f)) := by
  unfold gadOrder
  have l1 : (((List.range G).flatMap (gadgetCols sa sb)).map f).length % 2 = 0 := by
    rw [List.length_map, ReturnExcursions.length_flatMap_const _ 4 (fun _ => rfl)]
    omega
  have l2 : ((selCols 0 sa).map f).length % 2 = 0 := by
    rw [List.length_map, selCols, length_flatMap_two]
    omega
  rw [List.map_append, List.map_append, altSum_append, altSum_append,
    ite_eq_left_of_eq_true _ _ (eq_true l1), ite_eq_left_of_eq_true _ _ (eq_true l2), List.map_flatMap,
    ReturnExcursions.altSum_flatMap _ (fun g => by simp [gadgetCols])]

theorem altSum_pairs (m u : Nat) (hu : 1 ≤ u ∧ u ≤ m) (B A Z : List Nat) (hB : B.length % 2 = 0)
    (hB0 : altSum B = 0) (hA : A.length % 2 = 0) (hZ : Z.length % 2 = 0) (hZ0 : altSum Z = 0) :
    altSum (pairs m u B A Z) = altSum A := by
  rw [pairs_eq m u hu, altSum_append, altSum_append, TwoRunHoles.altSum_flatten_replicate B hB hB0,
    TwoRunHoles.altSum_flatten_replicate Z hZ hZ0, TwoRunHoles.length_flatten_replicate]
  have : (u - 1) * B.length % 2 = 0 := by
    rw [Nat.mul_mod, hB, Nat.mul_zero, Nat.zero_mod]
  simp only [this, hA, ↓reduceIte]
  omega

theorem altSum_zeros : ∀ l : List Nat, altSum (l.flatMap (fun _ => [0, 0])) = 0
  | [] => rfl
  | i :: l => by
    rw [List.flatMap_cons, altSum_append, altSum_zeros l]
    simp [altSum]

/-- **All designated cells lie in one complementary class product.** The zero run has signature
`+1` and the one run `-1` at every designated switch, whatever the layout; the signed degree sum
of the cell is their sum, and the cell passes closure. -/
theorem gad_signatures {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) {σ τ : Nat}
    (hσ : sa[σ]? = some none) (hτ : sb[τ]? = some none) :
    sigA G sa sb (2 * σ + 1) = 1 ∧ sigB G sa sb (2 * τ + 1) = -1 ∧
      altSum (gadWord G sa sb σ τ) = sigA G sa sb (2 * σ + 1) + sigB G sa sb (2 * τ + 1) ∧
      Closes (gadWord G sa sb σ τ) := by
  have hsplit : altSum (gadWord G sa sb σ τ) = sigA G sa sb (2 * σ + 1) + sigB G sa sb (2 * τ + 1) := by
    unfold gadWord sigA sigB
    rw [← ReturnExcursions.altSum_map_add]
    congr 1
    apply List.map_congr_left
    intro v _
    unfold switchDeg
    split <;> simp
  have hgA : ∀ g ∈ List.range G, altSum ((gadgetCols sa sb g).map
      (fun v => if v < 2 * sa.length then zeroDeg (2 * σ + 1) v else 0)) = 0 := by
    intro g hg
    have hg' := List.mem_range.mp hg
    have a1 := (fits_pos hA hg').1
    have e := congrArg (fun l => l.head?) (gadget_block hA hB hg' hσ hτ)
    have e' := congrArg (fun l => l.getLast?) (gadget_block hA hB hg' hσ hτ)
    simp only [gadgetCols, List.map_cons, List.map_nil, List.head?_cons, gadgetWord,
      List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at e e'
    unfold switchDeg at e e'
    simp only [gadgetCols, List.map_cons, List.map_nil, altSum]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * posOf g sa < 2 * sa.length))] at e ⊢
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * posOf g sa + 1 < 2 * sa.length))] at e' ⊢
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 2 * sa.length + 2 * posOf g sb <
      2 * sa.length)), ite_eq_right_of_eq_false _ _ (eq_false (by omega :
      ¬ 2 * sa.length + 2 * posOf g sb + 1 < 2 * sa.length)), e, e']
    omega
  have hgB : ∀ g ∈ List.range G, altSum ((gadgetCols sa sb g).map
      (fun v => if v < 2 * sa.length then 0 else oneDeg (2 * sa.length) (2 * τ + 1) v)) = 0 := by
    intro g hg
    have hg' := List.mem_range.mp hg
    have a1 := (fits_pos hA hg').1
    have e := gadget_block hA hB hg' hσ hτ
    simp only [gadgetCols, List.map_cons, List.map_nil, gadgetWord, List.cons.injEq] at e
    obtain ⟨-, e2, e3, -⟩ := e
    unfold switchDeg at e2 e3
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 2 * sa.length + 2 * posOf g sb <
      2 * sa.length))] at e2
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 2 * sa.length + 2 * posOf g sb + 1 <
      2 * sa.length))] at e3
    simp only [gadgetCols, List.map_cons, List.map_nil, altSum]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * posOf g sa < 2 * sa.length)),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * posOf g sa + 1 < 2 * sa.length)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ 2 * sa.length + 2 * posOf g sb <
      2 * sa.length)), ite_eq_right_of_eq_false _ _ (eq_false (by omega :
      ¬ 2 * sa.length + 2 * posOf g sb + 1 < 2 * sa.length)), e2, e3]
    omega
  have sA : sigA G sa sb (2 * σ + 1) = 1 := by
    unfold sigA
    rw [altSum_gadOrder, List.map_congr_left hgA]
    have e1 : (selCols 0 sa).map (fun v => if v < 2 * sa.length then zeroDeg (2 * σ + 1) v else 0) =
        (selCols 0 sa).map (switchDeg (2 * sa.length) (2 * σ + 1) (2 * τ + 1)) := by
      apply List.map_congr_left
      intro v hv
      have := lt_of_getElem? ((mem_selCols 0 sa v).mp hv).2
      unfold switchDeg
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have e2 : (selCols (2 * sa.length) sb).map
        (fun v => if v < 2 * sa.length then zeroDeg (2 * σ + 1) v else 0) =
        (selIdx sb).flatMap (fun _ => [0, 0]) := by
      unfold selCols
      rw [List.map_flatMap]
      apply IdentityMatrix.flatMap_congr'
      intro i _
      simp only [List.map_cons, List.map_nil]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rw [e1, e2, selA_word sa σ _ hσ, altSum_zeros,
      altSum_pairs _ _ (rank_le sa σ hσ) _ _ _ rfl rfl rfl rfl rfl,
      ReturnExcursions.sum_range_const G 0 _ (fun _ _ => rfl)]
    simp [altSum]
  have sB : sigB G sa sb (2 * τ + 1) = -1 := by
    unfold sigB
    rw [altSum_gadOrder, List.map_congr_left hgB]
    have e1 : (selCols (2 * sa.length) sb).map
        (fun v => if v < 2 * sa.length then 0 else oneDeg (2 * sa.length) (2 * τ + 1) v) =
        (selCols (2 * sa.length) sb).map (switchDeg (2 * sa.length) (2 * σ + 1) (2 * τ + 1)) := by
      apply List.map_congr_left
      intro v hv
      have := ((mem_selCols _ sb v).mp hv).1
      unfold switchDeg
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have e2 : (selCols 0 sa).map
        (fun v => if v < 2 * sa.length then 0 else oneDeg (2 * sa.length) (2 * τ + 1) v) =
        (selIdx sa).flatMap (fun _ => [0, 0]) := by
      unfold selCols
      rw [List.map_flatMap]
      apply IdentityMatrix.flatMap_congr'
      intro i hi
      have := lt_of_getElem? ((mem_selIdx sa i).mp hi)
      simp only [List.map_cons, List.map_nil]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rw [e1, e2, selB_word sa sb _ τ hτ, altSum_zeros,
      altSum_pairs _ _ (rank_le sb τ hτ) _ _ _ rfl rfl rfl rfl rfl,
      ReturnExcursions.sum_range_const G 0 _ (fun _ _ => rfl)]
    simp [altSum]
  refine ⟨sA, sB, hsplit, ?_⟩
  unfold Closes
  rw [length_gadWord hA hB, hsplit, sA, sB]
  simp only [show (2 * sa.length + 2 * sb.length) % 2 = 0 by omega, ↓reduceIte]
  decide

/-! ## Rows, the total count, and edge subsets -/

/-- `L_j = min ({Q} ∪ {b_g : g < G, a_g < j})`, as a running minimum over the gadgets. -/
def rowLen (a b : Nat → Nat) (Q j : Nat) : Nat → Nat
  | 0 => Q
  | G + 1 => if a G < j then min (rowLen a b Q j G) (b G) else rowLen a b Q j G

theorem rowLen_le (a b : Nat → Nat) (Q j : Nat) : ∀ G, rowLen a b Q j G ≤ Q
  | 0 => Nat.le_refl Q
  | G + 1 => by
    have := rowLen_le a b Q j G
    unfold rowLen
    split <;> omega

/-- The accepted columns of row `j` form the prefix `k ≤ L_j`. -/
theorem rowLen_iff (a b : Nat → Nat) (Q j : Nat) : ∀ G k,
    (k ≤ Q ∧ ∀ g, g < G → ¬(a g < j ∧ b g < k)) ↔ k ≤ rowLen a b Q j G
  | 0, k => by
    simp only [rowLen]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, fun g hg => absurd hg (by omega)⟩
  | G + 1, k => by
    have ih := rowLen_iff a b Q j G k
    unfold rowLen
    constructor
    · rintro ⟨hk, h⟩
      have h1 := ih.mp ⟨hk, fun g hg => h g (by omega)⟩
      have h2 := h G (by omega)
      split <;> omega
    · intro hk
      have : k ≤ rowLen a b Q j G := by split at hk <;> omega
      obtain ⟨hkQ, h⟩ := ih.mpr this
      refine ⟨hkQ, fun g hg => ?_⟩
      by_cases e : g = G
      · rw [e]
        split at hk <;> omega
      · exact h g (by omega)

theorem sum_prefix (L : Nat) : ∀ Q : Nat,
    ((List.range' 1 Q).map (fun k => if k ≤ L then 1 else 0)).sum = min L Q
  | 0 => by simp
  | Q + 1 => by
    rw [← List.range'_append_1, List.map_append, List.sum_append, sum_prefix L Q]
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    split <;> omega

/-- **Accepted rows are prefixes.** A designated cell has one selection exactly when the number of
its one-run selector is at most `L_j`, where `j` numbers its zero-run selector. -/
theorem gad_rows {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) {σ τ : Nat}
    (hσ : sa[σ]? = some none) (hτ : sb[τ]? = some none) :
    cycleCount (gadWord G sa sb σ τ) =
      if rank sb τ ≤ rowLen (fun g => thr g sa) (fun g => thr g sb) (sb.count none) (rank sa σ) G
      then 1 else 0 := by
  rw [gad_count hA hB hσ hτ]
  have e := rowLen_iff (fun g => thr g sa) (fun g => thr g sb) (sb.count none) (rank sa σ) G
    (rank sb τ)
  have hk := (rank_le sb τ hτ).2
  by_cases hc : ∀ g, g < G → ¬(thr g sa < rank sa σ ∧ thr g sb < rank sb τ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (e.mp ⟨hk, hc⟩))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (e.mpr h).2))]

/-- **The count of the designated subgrid is `Σ_j L_j`.** Summing over all designated cells, with
`j = 1, …, P` numbering the zero-run selectors. -/
theorem gad_total {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) :
    ((selIdx sa).map (fun σ => ((selIdx sb).map (fun τ => cycleCount (gadWord G sa sb σ τ))).sum)).sum =
      ((List.range' 1 (sa.count none)).map
        (fun j => rowLen (fun g => thr g sa) (fun g => thr g sb) (sb.count none) j G)).sum := by
  have inner : ∀ σ ∈ selIdx sa, ((selIdx sb).map (fun τ => cycleCount (gadWord G sa sb σ τ))).sum =
      rowLen (fun g => thr g sa) (fun g => thr g sb) (sb.count none) (rank sa σ) G := by
    intro σ hσ
    have hσ' := (mem_selIdx sa σ).mp hσ
    rw [List.map_congr_left (fun τ hτ => gad_rows hA hB hσ' ((mem_selIdx sb τ).mp hτ))]
    rw [show (selIdx sb).map (fun τ => if rank sb τ ≤ rowLen (fun g => thr g sa) (fun g => thr g sb)
        (sb.count none) (rank sa σ) G then 1 else 0) =
        ((selIdx sb).map (rank sb)).map (fun k => if k ≤ rowLen (fun g => thr g sa)
          (fun g => thr g sb) (sb.count none) (rank sa σ) G then 1 else 0) by rw [List.map_map]; rfl]
    rw [map_rank, sum_prefix]
    exact Nat.min_eq_left (rowLen_le _ _ _ _ _)
  rw [List.map_congr_left inner]
  rw [show (selIdx sa).map (fun σ => rowLen (fun g => thr g sa) (fun g => thr g sb) (sb.count none)
      (rank sa σ) G) = ((selIdx sa).map (rank sa)).map (fun j => rowLen (fun g => thr g sa)
        (fun g => thr g sb) (sb.count none) j G) by rw [List.map_map]; rfl, map_rank]

/-- **Edge subsets of a designated cell.** Their number is the count of `gad_count`, and each of
them solves the weighted equation `0^p 1^q`. -/
theorem gad_solutions {G : Nat} {sa sb : Layout} (hA : Fits G sa) (hB : Fits G sb) {σ τ : Nat}
    (hσ : sa[σ]? = some none) (hτ : sb[τ]? = some none) :
    (allBoolLists (2 * sa.length + 2 * sb.length)).countP
        (fun sel => decide (cycleDegrees sel = gadWord G sa sb σ τ)) =
      (if ∀ g, g < G → ¬(thr g sa < rank sa σ ∧ thr g sb < rank sb τ) then 1 else 0) ∧
    (∀ sel, sel.length = 2 * sa.length + 2 * sb.length → cycleDegrees sel = gadWord G sa sb σ τ →
      cycleSum (gadOrder G sa sb) sel = binaryValue (twoRunBits (2 * sa.length) (2 * sb.length))) := by
  have hσl := lt_of_getElem? hσ
  have hτl := lt_of_getElem? hτ
  refine ⟨?_, fun sel hs h => ?_⟩
  · have := count_degrees (gadWord G sa sb σ τ) (by
      intro e
      have := length_gadWord hA hB σ τ
      rw [e] at this
      simp at this
      omega)
    rw [length_gadWord hA hB] at this
    rw [this, gad_count hA hB hσ hτ]
  · exact (switch_solution (2 * sa.length) (2 * sb.length) (2 * σ + 1) (2 * τ + 1) (by omega)
      (by omega) (gadOrder G sa sb) (gadOrder_perm hA hB) sel
      (by rw [length_gadOrder hA hB]; exact hs) h).1

/-! ## Every list of thresholds is realized -/

theorem posOf_append (g : Nat) : ∀ l₁ l₂ : Layout,
    posOf g (l₁ ++ l₂) = if some g ∈ l₁ then posOf g l₁ else l₁.length + posOf g l₂
  | [], l₂ => by simp
  | x :: l₁, l₂ => by
    rw [List.cons_append]
    by_cases hx : x = some g
    · subst hx
      simp [posOf]
    · have hm : (some g ∈ x :: l₁) ↔ some g ∈ l₁ := by
        rw [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact absurd h.symm hx
          · exact h
        · exact Or.inr
      simp only [posOf, hx, ↓reduceIte, posOf_append g l₁ l₂, List.length_cons]
      by_cases h : some g ∈ l₁
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hm.mpr h))]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hm.mp h')))]
        omega

/-- Thresholds of a concatenation. -/
theorem thr_append (g : Nat) (l₁ l₂ : Layout) :
    thr g (l₁ ++ l₂) = if some g ∈ l₁ then thr g l₁ else l₁.count none + thr g l₂ := by
  unfold thr
  rw [posOf_append]
  by_cases h : some g ∈ l₁
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h),
      List.take_append_of_le_length (Nat.le_of_lt (posOf_spec g l₁ h).1)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
      List.take_length_add_append, List.count_append]

theorem thr_of_no_selector (g : Nat) (l : Layout) (h : l.count none = 0) : thr g l = 0 := by
  unfold thr
  have := (List.take_sublist (posOf g l) l).count_le none
  omega

/-- The gadgets of threshold `t`, in increasing order. -/
def thrBlock (a : Nat → Nat) (G t : Nat) : Layout :=
  ((List.range G).filter (fun g => decide (a g = t))).map some

/-- The layout that places the gadgets of threshold `t` after `t` selectors. -/
def build (a : Nat → Nat) (G : Nat) : Nat → Layout
  | 0 => thrBlock a G 0
  | t + 1 => build a G t ++ none :: thrBlock a G (t + 1)

theorem count_map_some (g : Nat) : ∀ l : List Nat, (l.map some).count (some g) = l.count g
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.count_cons, List.count_cons, count_map_some g l]
    by_cases hx : x = g <;> simp [hx]

theorem count_thrBlock (a : Nat → Nat) (G t : Nat) :
    (thrBlock a G t).count none = 0 ∧
      ∀ g, (thrBlock a G t).count (some g) = if g < G ∧ a g = t then 1 else 0 := by
  refine ⟨List.count_eq_zero.mpr (by simp [thrBlock]), fun g => ?_⟩
  unfold thrBlock
  rw [count_map_some]
  by_cases h : a g = t
  · rw [List.count_filter (by simpa using h), List.count_range]
    by_cases hg : g < G
    · simp [hg, h]
    · simp [hg]
  · rw [List.count_eq_zero.mpr (by simp [h])]
    simp [h]

theorem build_spec (a : Nat → Nat) (G : Nat) : ∀ t,
    (build a G t).count none = t ∧
    (∀ g, (build a G t).count (some g) = if g < G ∧ a g ≤ t then 1 else 0) ∧
    (∀ g, g < G → a g ≤ t → thr g (build a G t) = a g)
  | 0 => by
    obtain ⟨h1, h2⟩ := count_thrBlock a G 0
    refine ⟨h1, fun g => ?_, fun g _ hg => ?_⟩
    · show (thrBlock a G 0).count (some g) = _
      rw [h2 g]
      by_cases c : g < G ∧ a g = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true c), ite_eq_left_of_eq_true _ _ (eq_true ⟨c.1, by omega⟩)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false c),
          ite_eq_right_of_eq_false _ _ (eq_false (fun c' => c ⟨c'.1, by omega⟩))]
    · show thr g (thrBlock a G 0) = a g
      rw [thr_of_no_selector g _ h1]
      omega
  | t + 1 => by
    obtain ⟨i1, i2, i3⟩ := build_spec a G t
    obtain ⟨h1, h2⟩ := count_thrBlock a G (t + 1)
    have cnone : (none :: thrBlock a G (t + 1)).count none = 1 := by
      rw [List.count_cons_self, h1]
    have csome : ∀ g, (none :: thrBlock a G (t + 1)).count (some g) =
        if g < G ∧ a g = t + 1 then 1 else 0 := by
      intro g
      rw [List.count_cons, h2 g]
      simp
    refine ⟨?_, fun g => ?_, fun g hg hgt => ?_⟩
    · show (build a G t ++ none :: thrBlock a G (t + 1)).count none = t + 1
      rw [List.count_append, i1, cnone]
    · show (build a G t ++ none :: thrBlock a G (t + 1)).count (some g) = _
      rw [List.count_append, i2 g, csome g]
      by_cases c1 : g < G
      · by_cases c2 : a g ≤ t
        · simp only [c1, c2, true_and, ↓reduceIte, show a g ≠ t + 1 by omega, show a g ≤ t + 1 by omega]
        · by_cases c3 : a g = t + 1
          · simp only [c1, c3, true_and, ↓reduceIte, Nat.le_refl, show ¬ t + 1 ≤ t by omega]
          · simp only [c1, c2, c3, true_and, ↓reduceIte, show ¬ a g ≤ t + 1 by omega]
      · simp [c1]
    · show thr g (build a G t ++ none :: thrBlock a G (t + 1)) = a g
      rw [thr_append]
      by_cases c : a g ≤ t
      · have hm : some g ∈ build a G t := by
          rw [← List.count_pos_iff, i2 g]
          simp [hg, c]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hm), i3 g hg c]
      · have hm : some g ∉ build a G t := by
          rw [← List.count_pos_iff, i2 g]
          simp [c]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hm), i1,
          show none :: thrBlock a G (t + 1) = [none] ++ thrBlock a G (t + 1) from rfl, thr_append,
          thr_of_no_selector g _ h1]
        simp
        omega

/-- **Every list of quadrants is realized.** For all thresholds `a_g ≤ P` and `b_g ≤ Q` of
`G` gadgets, the layouts placing each gadget pair after `a_g`, respectively `b_g`, selectors
hold `P` and `Q` selectors, fit the gadgets and have these thresholds. -/
theorem realize (G P Q : Nat) (a b : Nat → Nat) (ha : ∀ g, g < G → a g ≤ P)
    (hb : ∀ g, g < G → b g ≤ Q) :
    Fits G (build a G P) ∧ Fits G (build b G Q) ∧ (build a G P).count none = P ∧
      (build b G Q).count none = Q ∧
      ∀ g, g < G → thr g (build a G P) = a g ∧ thr g (build b G Q) = b g := by
  obtain ⟨a1, a2, a3⟩ := build_spec a G P
  obtain ⟨b1, b2, b3⟩ := build_spec b G Q
  refine ⟨fun g => ?_, fun g => ?_, a1, b1, fun g hg => ⟨a3 g hg (ha g hg), b3 g hg (hb g hg)⟩⟩
  · rw [a2 g]
    by_cases hg : g < G
    · simp [hg, ha g hg]
    · simp [hg]
  · rw [b2 g]
    by_cases hg : g < G
    · simp [hg, hb g hg]
    · simp [hg]

end ThresholdGadgets
end OpenNotebook
