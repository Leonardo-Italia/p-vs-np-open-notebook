import OpenNotebook.MatchingExchange

set_option autoImplicit false
set_option warningAsError true

/-!
# The three-path obstruction (Note 01)

This module checks the matching part of *A reachable obstruction with initial and final slack
three* in the Note 01 section *Forced-edge propagation preserves slack but can exhaust the bridge
rule*. One path `M_1, U_1, M_2, ..., U_{r-1}, M_r` has the vertices `0, ..., 2r - 2`: mark
`M_{a+1}` is the vertex `2a` and `U_{a+1}` is `2a + 1` (`pathE`). Only marks are deleted.

* `exactly_one_mark`: if deleting a set of marks leaves a perfect matching, exactly one mark is
  deleted. The proof is a prefix-sum law along the path (`prefix_law`).
* `path_iff`: deleting a set of marks leaves a perfect matching exactly when it deletes one mark.
* `use_det`, `unique_matching`: the perfect matching is then unique up to order.
* `complementary`, `not_forced`: deleting the first or the last mark gives complementary edge
  selections, so no path edge is forced in either direction.
* `shared_marks`: if the marks of index `a` of the three paths all carry the variable `x_a`, every
  path has a perfect matching exactly when one `x_a` is true.
* `unmarked_independent`: no edge joins two unmarked vertices, so the internal matching number is
  zero and `d = 3(r - 1)`.

The ternary preimage with the gadgets `w, a, c, e` and the slack computation for it are not
formalized.
-/

namespace OpenNotebook.ThreePaths

open OpenNotebook.MatchingExchange

/-- The path on `0, ..., 2r - 2`. -/
def pathE (r : Nat) : List Edge := (List.range (2 * r - 2)).map (fun k => (k, k + 1))

theorem mem_pathE {r : Nat} {p : Edge} : p ∈ pathE r ↔ ∃ k, k < 2 * r - 2 ∧ p = (k, k + 1) := by
  simp only [pathE, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

theorem path_simple (r : Nat) : Simple (2 * r - 1) (pathE r) := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := mem_pathE.mp hp
  simp only
  omega

/-- No edge joins two unmarked vertices. -/
theorem unmarked_independent (r : Nat) (p : Edge) (hp : p ∈ pathE r) :
    p.1 % 2 = 0 ∨ p.2 % 2 = 0 := by
  obtain ⟨k, _, rfl⟩ := mem_pathE.mp hp
  simp only
  omega

/-- The number of copies of the edge `(k, k + 1)` in `M`. -/
def use (M : List Edge) (k : Nat) : Nat := M.countP (fun p => decide (p = (k, k + 1)))

theorem cov_path (M : List Edge) (hM : ∀ p, p ∈ M → ∃ k, p = (k, k + 1)) (v : Nat) :
    cov M v = use M v + (if v = 0 then 0 else use M (v - 1)) := by
  induction M with
  | nil => simp [cov, use]
  | cons p M ih =>
    obtain ⟨k, rfl⟩ := hM p List.mem_cons_self
    have ih' := ih (fun q hq => hM q (List.mem_cons_of_mem _ hq))
    rw [cov_cons, ih']
    simp only [use, List.countP_cons, decide_eq_true_eq, Prod.mk.injEq]
    repeat' split
    all_goals omega

theorem use_high {r : Nat} {M : List Edge} (hM : ∀ p, p ∈ M → p ∈ pathE r) (k : Nat)
    (hk : 2 * r - 2 ≤ k) : use M k = 0 := by
  unfold use
  rw [List.countP_eq_zero]
  intro p hp h
  obtain ⟨k', hk', rfl⟩ := mem_pathE.mp (hM p hp)
  simp only [decide_eq_true_eq, Prod.mk.injEq] at h
  omega

/-- The degree condition at a vertex of the path. -/
theorem path_deg {r : Nat} {D : Nat → Bool} {M : List Edge}
    (hM : IsPM (2 * r - 1) (pathE r) D M) (v : Nat) (hv : v < 2 * r - 1) :
    use M v + (if v = 0 then 0 else use M (v - 1)) + (D v).toNat = 1 := by
  have h := hM.2 v hv
  rw [cov_path M (fun p hp => by
    obtain ⟨k, _, hk⟩ := mem_pathE.mp (hM.1 p hp)
    exact ⟨k, hk⟩)] at h
  exact h

/-- The deleted marks among the first `i` marks. -/
def marks (D : Nat → Bool) (i : Nat) : Nat := tot i (fun a => (D (2 * a)).toNat)

theorem marks_succ (D : Nat → Bool) (i : Nat) : marks D (i + 1) = marks D i + (D (2 * i)).toNat :=
  rfl

/-- The prefix-sum law: after the mark `M_{i+1}` the edge `(2i, 2i+1)` is used exactly when no
mark up to `M_{i+1}` is deleted, and the edge `(2i+1, 2i+2)` exactly when one is. -/
theorem prefix_law {r : Nat} {D : Nat → Bool} {M : List Edge}
    (hM : IsPM (2 * r - 1) (pathE r) D M) (hD : ∀ v, D v = true → v % 2 = 0) :
    ∀ i, i < r → marks D (i + 1) + use M (2 * i) = 1
  | 0, hr => by
    have h := path_deg hM 0 (by omega)
    simp only [↓reduceIte, Nat.add_zero] at h
    simp only [marks, tot, Nat.mul_zero]
    omega
  | i + 1, hr => by
    have ih := prefix_law hM hD i (by omega)
    have hodd : D (2 * i + 1) = false := by
      cases h : D (2 * i + 1)
      · rfl
      · have := hD _ h
        omega
    have h1 := path_deg hM (2 * i + 1) (by omega)
    have h2 := path_deg hM (2 * i + 2) (by omega)
    simp only [show 2 * i + 1 ≠ 0 by omega, show 2 * i + 2 ≠ 0 by omega, ↓reduceIte,
      show 2 * i + 1 - 1 = 2 * i by omega, show 2 * i + 2 - 1 = 2 * i + 1 by omega, hodd,
      Bool.toNat_false, Nat.add_zero] at h1 h2
    rw [marks_succ, show 2 * (i + 1) = 2 * i + 2 by omega]
    omega

/-- Deleting a set of marks leaves a perfect matching only if exactly one mark is deleted. -/
theorem exactly_one_mark {r : Nat} (hr : 1 ≤ r) {D : Nat → Bool}
    (hD : ∀ v, D v = true → v % 2 = 0) (hF : Feasible (2 * r - 1) (pathE r) D) : marks D r = 1 := by
  obtain ⟨M, hM⟩ := hF
  have h := prefix_law hM hD (r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega, use_high hM.1 _ (by omega)] at h
  omega

/-- The matching after deleting the mark `M_{a+1}`. -/
def pathM (r a : Nat) : List Edge :=
  ((List.range (2 * r - 2)).filter
    (fun k => decide ((k < 2 * a ∧ k % 2 = 0) ∨ (2 * a ≤ k ∧ k % 2 = 1)))).map (fun k => (k, k + 1))

theorem countP_range_single (k : Nat) (P : Nat → Bool) (hP : ∀ x, P x = true → x = k) :
    ∀ N, (List.range N).countP P = if k < N ∧ P k = true then 1 else 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.countP_append, countP_range_single k P hP N]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
    by_cases hN : P N = true
    · have hk := hP N hN
      subst hk
      simp only [Nat.lt_irrefl, false_and, ↓reduceIte, hN, Nat.lt_succ_self, and_self]
    · by_cases hk : P k = true
      · have : k ≠ N := fun h => hN (h ▸ hk)
        by_cases hkN : k < N
        · simp only [hkN, hk, and_self, ↓reduceIte, hN, show k < N + 1 by omega,
            Bool.false_eq_true]
        · simp only [hkN, hk, and_true, ↓reduceIte, hN, show ¬ k < N + 1 by omega,
            Bool.false_eq_true]
      · simp only [hk, ↓reduceIte, hN, Bool.false_eq_true, and_false]

theorem use_pathM (r a k : Nat) : use (pathM r a) k =
    if k < 2 * r - 2 ∧ ((k < 2 * a ∧ k % 2 = 0) ∨ (2 * a ≤ k ∧ k % 2 = 1)) then 1 else 0 := by
  unfold use pathM
  rw [List.countP_map, List.countP_filter]
  rw [countP_range_single k _ (fun x hx => by
    simp only [Function.comp, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hx
    exact hx.1.1)]
  by_cases h : (k < 2 * a ∧ k % 2 = 0) ∨ (2 * a ≤ k ∧ k % 2 = 1)
  · simp only [Function.comp, h, decide_true, Bool.and_true, and_true]
  · simp only [Function.comp, h, decide_false, Bool.and_false, and_false, Bool.false_eq_true]

/-- Deleting only the mark `M_{a+1}` leaves the perfect matching `pathM r a`. -/
theorem pathM_pm {r a : Nat} (ha : a < r) :
    IsPM (2 * r - 1) (pathE r) (fun v => decide (v = 2 * a)) (pathM r a) := by
  have hsub : ∀ p, p ∈ pathM r a → p ∈ pathE r := by
    intro p hp
    simp only [pathM, List.mem_map, List.mem_filter, List.mem_range] at hp
    obtain ⟨k, ⟨hk, _⟩, rfl⟩ := hp
    exact mem_pathE.mpr ⟨k, hk, rfl⟩
  refine ⟨hsub, fun v hv => ?_⟩
  rw [cov_path _ (fun p hp => by
    obtain ⟨k, _, hk⟩ := mem_pathE.mp (hsub p hp)
    exact ⟨k, hk⟩), use_pathM, use_pathM]
  by_cases hva : v = 2 * a
  · simp only [hva, decide_true, Bool.toNat_true]
    repeat' split
    all_goals omega
  · simp only [hva, decide_false, Bool.toNat_false]
    repeat' split
    all_goals omega

theorem tot_zero_of {f : Nat → Nat} : ∀ N, tot N f = 0 → ∀ b, b < N → f b = 0
  | 0, _, b, hb => absurd hb (Nat.not_lt_zero _)
  | N + 1, h, b, hb => by
    simp only [tot] at h
    by_cases hbN : b = N
    · subst hbN
      omega
    · exact tot_zero_of N (by omega) b (by omega)

theorem tot_one_of {f : Nat → Nat} : ∀ N, tot N f = 1 →
    ∃ a, a < N ∧ f a = 1 ∧ ∀ b, b < N → b ≠ a → f b = 0
  | 0, h => by simp [tot] at h
  | N + 1, h => by
    simp only [tot] at h
    by_cases hN : f N = 0
    · obtain ⟨a, ha, hfa, hb⟩ := tot_one_of (f := f) N (by omega)
      refine ⟨a, by omega, hfa, fun b hb' hba => ?_⟩
      by_cases hbN : b = N
      · subst hbN
        exact hN
      · exact hb b (by omega) hba
    · refine ⟨N, Nat.lt_succ_self N, by omega, fun b hb' hbN => ?_⟩
      exact tot_zero_of (f := f) N (by omega) b (by omega)

/-- Deleting a set of marks leaves a perfect matching exactly when one mark is deleted. -/
theorem path_iff {r : Nat} (hr : 1 ≤ r) (D : Nat → Bool) (hD : ∀ v, D v = true → v % 2 = 0) :
    Feasible (2 * r - 1) (pathE r) D ↔ marks D r = 1 := by
  refine ⟨exactly_one_mark hr hD, fun h => ?_⟩
  obtain ⟨a, ha, hfa, hb⟩ := tot_one_of r h
  refine ⟨pathM r a, ⟨(pathM_pm ha).1, fun v hv => ?_⟩⟩
  have key : D v = decide (v = 2 * a) := by
    by_cases hva : v = 2 * a
    · subst hva
      simp only [decide_true]
      cases hd : D (2 * a)
      · rw [hd] at hfa
        simp at hfa
      · rfl
    · simp only [hva, decide_false]
      cases hd : D v
      · rfl
      · have h2 := hD v hd
        have := hb (v / 2) (by omega) (by omega)
        rw [show 2 * (v / 2) = v by omega, hd] at this
        simp at this
  rw [key]
  exact (pathM_pm ha).2 v hv

/-- The edge selection of a perfect matching of the path is determined by the deleted marks. -/
theorem use_det {r : Nat} {D : Nat → Bool} {M : List Edge} (hM : IsPM (2 * r - 1) (pathE r) D M)
    (hD : ∀ v, D v = true → v % 2 = 0) (k : Nat) :
    use M k = if 2 * r - 2 ≤ k then 0 else if k % 2 = 0 then 1 - marks D (k / 2 + 1)
      else marks D (k / 2 + 1) := by
  by_cases hk : 2 * r - 2 ≤ k
  · simp only [hk, ↓reduceIte]
    exact use_high hM.1 k hk
  · simp only [hk, ↓reduceIte]
    have hp := prefix_law hM hD (k / 2) (by omega)
    by_cases he : k % 2 = 0
    · simp only [he, ↓reduceIte]
      rw [show 2 * (k / 2) = k by omega] at hp
      omega
    · simp only [he, ↓reduceIte]
      have h1 := path_deg hM k (by omega)
      have hodd : D k = false := by
        cases h : D k
        · rfl
        · have := hD _ h
          omega
      simp only [show k ≠ 0 by omega, ↓reduceIte, hodd, Bool.toNat_false, Nat.add_zero] at h1
      rw [show 2 * (k / 2) = k - 1 by omega] at hp
      omega

theorem count_eq_use (M : List Edge) (k : Nat) : M.count (k, k + 1) = use M k := by
  unfold use
  rw [List.count_eq_countP]
  congr 1

/-- The perfect matching of the path is unique up to order. -/
theorem unique_matching {r : Nat} {D : Nat → Bool} {M M' : List Edge}
    (hM : IsPM (2 * r - 1) (pathE r) D M) (hM' : IsPM (2 * r - 1) (pathE r) D M')
    (hD : ∀ v, D v = true → v % 2 = 0) : M.Perm M' := by
  rw [List.perm_iff_count]
  intro p
  obtain ⟨a, b⟩ := p
  by_cases hb : b = a + 1
  · subst hb
    rw [count_eq_use, count_eq_use, use_det hM hD, use_det hM' hD]
  · have h0 : ∀ N : List Edge, (∀ q, q ∈ N → q ∈ pathE r) → N.count (a, b) = 0 := by
      intro N hN
      rw [List.count_eq_zero]
      intro hq
      obtain ⟨k, _, hk⟩ := mem_pathE.mp (hN _ hq)
      simp only [Prod.mk.injEq] at hk
      omega
    rw [h0 M hM.1, h0 M' hM'.1]

/-- Deleting the first or the last mark gives complementary edge selections. -/
theorem complementary (r k : Nat) (hr : 1 ≤ r) (hk : k < 2 * r - 2) :
    use (pathM r 0) k + use (pathM r (r - 1)) k = 1 := by
  rw [use_pathM, use_pathM]
  repeat' split
  all_goals omega

/-- No path edge is forced in either direction. -/
theorem not_forced (r k : Nat) (hr : 1 ≤ r) (hk : k < 2 * r - 2) :
    (∃ a, a < r ∧ use (pathM r a) k = 1) ∧ (∃ a, a < r ∧ use (pathM r a) k = 0) := by
  have h := complementary r k hr hk
  by_cases h0 : use (pathM r 0) k = 1
  · exact ⟨⟨0, by omega, h0⟩, ⟨r - 1, by omega, by omega⟩⟩
  · exact ⟨⟨r - 1, by omega, by omega⟩, ⟨0, by omega, by omega⟩⟩

/-- The deletion set of a mark variable `x`: mark `M_{a+1}` is deleted when `x a` is true. -/
def markSet (x : Nat → Bool) (v : Nat) : Bool := if v % 2 = 0 then x (v / 2) else false

/-- Three paths whose marks of index `a` all carry the variable `x a`: every path has a perfect
matching exactly when exactly one `x a` with `a < r` is true. -/
theorem shared_marks {r : Nat} (hr : 1 ≤ r) (x : Nat → Bool) :
    (∀ c, c < 3 → Feasible (2 * r - 1) (pathE r) (markSet x)) ↔
      tot r (fun a => (x a).toNat) = 1 := by
  have hD : ∀ v, markSet x v = true → v % 2 = 0 := by
    intro v h
    unfold markSet at h
    by_cases hv : v % 2 = 0
    · exact hv
    · simp only [hv, ↓reduceIte, Bool.false_eq_true] at h
  have hm : marks (markSet x) r = tot r (fun a => (x a).toNat) := by
    unfold marks
    apply tot_congr
    intro a _
    simp only [markSet, show 2 * a % 2 = 0 by omega, show 2 * a / 2 = a by omega, ↓reduceIte]
  rw [← hm, ← path_iff hr _ hD]
  exact ⟨fun h => h 0 (by omega), fun h _ _ => h⟩

end OpenNotebook.ThreePaths
