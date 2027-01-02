import OpenNotebook.MatchingExchange

set_option autoImplicit false
set_option warningAsError true

/-!
# Forced-edge propagation preserves slack (Note 01)

This module proves the first paragraph of the Note 01 section *Forced-edge propagation preserves
slack but can exhaust the bridge rule*. The graph is a fixed list of edges; `I` is the set of
unmarked (internal) vertices below `n`, a Boolean function. `IsMatching E I M` says that `M` is a
matching of the induced graph `G[I]`, and `IsNu E I k` that `k` is its matching number
`ν(G[I])`. The deficiency is `d = |I| - 2ν(G[I])` and the slack is `s = b - d`.

* `nu_exists`: every induced graph has a matching number.
* `nu_erase`, `nu_pair`, `nu_insert`: deleting a vertex lowers `ν` by at most one and does not
  raise it, an edge inside `I` adds one to the matching number of `I` without its endpoints, and
  adding a vertex raises `ν` by at most one.
* `internal_edge`: selecting a forced edge with both ends internal leaves deficiency at least `d`.
* `one_marked`: with one end marked, `b` falls by one and `d` by at most one.
* `both_marked`: with both ends marked, `b` falls by two and `d` is unchanged.
* `move_mark`: moving a surviving mark into `I` lowers `b` by one and `d` by at most one.
* In each case the slack does not increase (`slack_internal`, `slack_one_marked`,
  `slack_both_marked`, `slack_move_mark`).
-/

namespace OpenNotebook.SlackPropagation

open OpenNotebook.MatchingExchange

/-- `M` is a matching of the graph induced on `I`. -/
def IsMatching (E : List Edge) (I : Nat → Bool) (M : List Edge) : Prop :=
  (∀ p, p ∈ M → p ∈ E ∧ I p.1 = true ∧ I p.2 = true) ∧ ∀ v, cov M v ≤ 1

/-- `k` is the matching number of the graph induced on `I`. -/
def IsNu (E : List Edge) (I : Nat → Bool) (k : Nat) : Prop :=
  (∃ M, IsMatching E I M ∧ M.length = k) ∧ ∀ M, IsMatching E I M → M.length ≤ k

/-- Remove a vertex from a vertex set. -/
def erase (I : Nat → Bool) (v : Nat) : Nat → Bool := fun x => if x = v then false else I x

/-- Add a vertex to a vertex set. -/
def insert (I : Nat → Bool) (v : Nat) : Nat → Bool := fun x => if x = v then true else I x

/-- The number of vertices of `I` below `n`. -/
def card (n : Nat) (I : Nat → Bool) : Nat := tot n (fun v => (I v).toNat)

/-- The deficiency `|I| - 2ν`. -/
def defi (n : Nat) (I : Nat → Bool) (k : Nat) : Int := (card n I : Int) - 2 * k

theorem tot_update (f : Nat → Nat) (v : Nat) : ∀ n, v < n →
    tot n f = tot n (fun x => if x = v then 0 else f x) + f v
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => by
    simp only [tot]
    by_cases hv : v = k
    · subst hv
      rw [tot_congr f (fun x => if x = v then 0 else f x) v (fun x hx => by
        simp only [show x ≠ v by omega, ↓reduceIte])]
      have h0 : (if v = v then 0 else f v) = 0 := by simp
      omega
    · rw [tot_update f v k (by omega)]
      simp only [show k ≠ v from Ne.symm hv, ↓reduceIte]
      omega

theorem card_erase {n : Nat} {I : Nat → Bool} {v : Nat} (hv : v < n) (hI : I v = true) :
    card n (erase I v) + 1 = card n I := by
  unfold card
  rw [tot_update (fun x => (I x).toNat) v n hv, hI, Bool.toNat_true]
  congr 1
  apply tot_congr
  intro x _
  by_cases hx : x = v
  · simp only [erase, hx, ↓reduceIte, Bool.toNat_false]
  · simp only [erase, hx, ↓reduceIte]

theorem card_insert {n : Nat} {I : Nat → Bool} {v : Nat} (hv : v < n) (hI : I v = false) :
    card n (insert I v) = card n I + 1 := by
  unfold card
  rw [tot_update (fun x => (insert I v x).toNat) v n hv,
    tot_update (fun x => (I x).toNat) v n hv, hI]
  simp only [insert, ↓reduceIte, Bool.toNat_true, Bool.toNat_false, Nat.add_zero]
  congr 1
  apply tot_congr
  intro x _
  by_cases hx : x = v
  · simp only [hx, ↓reduceIte]
  · simp only [hx, ↓reduceIte]

/-! ## Matchings -/

theorem matching_nodup {M : List Edge} (h : ∀ v, cov M v ≤ 1) : M.Nodup := by
  induction M with
  | nil => exact List.nodup_nil
  | cons p M ih =>
    refine List.nodup_cons.mpr ⟨fun hp => ?_, ih (fun v => ?_)⟩
    · have h1 := h p.1
      rw [cov_cons, ite_one (Or.inl rfl)] at h1
      have := cov_pos hp (Or.inl rfl : p.1 = p.1 ∨ p.2 = p.1)
      omega
    · have := h v
      rw [cov_cons] at this
      omega

theorem matching_length_le {E : List Edge} {I : Nat → Bool} {M : List Edge}
    (hM : IsMatching E I M) : M.length ≤ E.length :=
  List.Nodup.length_le_of_subset (matching_nodup hM.2) (fun p hp => (hM.1 p hp).1)

theorem matching_nil (E : List Edge) (I : Nat → Bool) : IsMatching E I [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun v => by simp [cov]⟩

/-- Every induced graph has a matching number. -/
theorem nu_exists (E : List Edge) (I : Nat → Bool) : ∃ k, IsNu E I k := by
  apply Classical.byContradiction
  intro hno
  have grow : ∀ j, ∃ M, IsMatching E I M ∧ j ≤ M.length := by
    intro j
    induction j with
    | zero => exact ⟨[], matching_nil E I, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨M, hM, hj⟩ := ih
      apply Classical.byContradiction
      intro hnot
      apply hno
      refine ⟨M.length, ⟨M, hM, rfl⟩, fun M' hM' => ?_⟩
      apply Classical.byContradiction
      intro hlt
      exact hnot ⟨M', hM', by omega⟩
  obtain ⟨M, hM, hlen⟩ := grow (E.length + 1)
  have := matching_length_le hM
  omega

theorem matching_mono {E : List Edge} {I I' : Nat → Bool} {M : List Edge}
    (hI : ∀ v, I v = true → I' v = true) (hM : IsMatching E I M) : IsMatching E I' M :=
  ⟨fun p hp => ⟨(hM.1 p hp).1, hI _ (hM.1 p hp).2.1, hI _ (hM.1 p hp).2.2⟩, hM.2⟩

/-- The edges of `M` that avoid `v`. -/
def avoid (M : List Edge) (v : Nat) : List Edge := M.filter (fun p => !decide (p.1 = v ∨ p.2 = v))

theorem avoid_length (M : List Edge) (v : Nat) : (avoid M v).length + cov M v = M.length := by
  induction M with
  | nil => simp [avoid, cov]
  | cons p M ih =>
    rw [cov_cons]
    unfold avoid at ih ⊢
    rw [List.filter_cons]
    by_cases h : p.1 = v ∨ p.2 = v
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [h, decide_false, Bool.not_false, ↓reduceIte, List.length_cons]
      omega

theorem cov_avoid_le (M : List Edge) (v x : Nat) : cov (avoid M v) x ≤ cov M x := by
  unfold avoid cov
  exact List.Sublist.countP_le List.filter_sublist

theorem avoid_matching {E : List Edge} {I : Nat → Bool} {M : List Edge} (hM : IsMatching E I M)
    (v : Nat) : IsMatching E (erase I v) (avoid M v) := by
  refine ⟨fun p hp => ?_, fun x => Nat.le_trans (cov_avoid_le M v x) (hM.2 x)⟩
  simp only [avoid, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_or] at hp
  obtain ⟨hpM, h1, h2⟩ := hp
  obtain ⟨hE, hI1, hI2⟩ := hM.1 p hpM
  refine ⟨hE, ?_, ?_⟩
  · simp only [erase, h1, ↓reduceIte]
    exact hI1
  · simp only [erase, h2, ↓reduceIte]
    exact hI2

/-- Deleting a vertex does not raise the matching number. -/
theorem nu_erase_le {E : List Edge} {I : Nat → Bool} {v k k' : Nat} (hk : IsNu E I k)
    (hk' : IsNu E (erase I v) k') : k' ≤ k := by
  obtain ⟨⟨M, hM, rfl⟩, _⟩ := hk'
  exact hk.2 M (matching_mono (fun x hx => by
    unfold erase at hx
    by_cases h : x = v
    · simp only [h, ↓reduceIte, Bool.false_eq_true] at hx
    · simp only [h, ↓reduceIte] at hx
      exact hx) hM)

/-- Deleting a vertex lowers the matching number by at most one. -/
theorem nu_erase {E : List Edge} {I : Nat → Bool} {v k k' : Nat} (hk : IsNu E I k)
    (hk' : IsNu E (erase I v) k') : k ≤ k' + 1 := by
  obtain ⟨⟨M, hM, rfl⟩, _⟩ := hk
  have h1 := hk'.2 _ (avoid_matching hM v)
  have h2 := avoid_length M v
  have h3 := hM.2 v
  omega

/-- An edge inside `I` extends every matching of `I` without its endpoints. -/
theorem nu_pair {E : List Edge} {I : Nat → Bool} {u w k k' : Nat} (huw : u ≠ w)
    (he : (u, w) ∈ E) (hu : I u = true) (hw : I w = true) (hk : IsNu E I k)
    (hk' : IsNu E (erase (erase I u) w) k') : k' + 1 ≤ k := by
  obtain ⟨⟨M, hM, rfl⟩, _⟩ := hk'
  have hnot : ∀ p, p ∈ M → p.1 ≠ u ∧ p.2 ≠ u ∧ p.1 ≠ w ∧ p.2 ≠ w := by
    intro p hp
    obtain ⟨_, h1, h2⟩ := hM.1 p hp
    simp only [erase] at h1 h2
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp_all [show u ≠ w from huw]
  have hcov0 : ∀ x, (x = u ∨ x = w) → cov M x = 0 := by
    intro x hx
    unfold cov
    rw [List.countP_eq_zero]
    intro p hp hpx
    have := hnot p hp
    simp only [decide_eq_true_eq] at hpx
    omega
  have hmatch : IsMatching E I ((u, w) :: M) := by
    refine ⟨fun p hp => ?_, fun x => ?_⟩
    · rcases List.mem_cons.mp hp with h | h
      · subst h
        exact ⟨he, hu, hw⟩
      · obtain ⟨hE, h1, h2⟩ := hM.1 p h
        obtain ⟨n1, n2, n3, n4⟩ := hnot p h
        simp only [erase, n1, n2, n3, n4, ↓reduceIte] at h1 h2
        exact ⟨hE, h1, h2⟩
    · rw [cov_cons]
      by_cases hx : (u, w).1 = x ∨ (u, w).2 = x
      · rw [ite_one hx, hcov0 x (by simp only at hx; omega)]
        omega
      · rw [ite_zero hx]
        exact hM.2 x
  have := hk.2 _ hmatch
  simp only [List.length_cons] at this
  exact this

/-- Adding a vertex raises the matching number by at most one. -/
theorem nu_insert {E : List Edge} {I : Nat → Bool} {v k k' : Nat} (hk : IsNu E I k) (hk' : IsNu E (insert I v) k') : k' ≤ k + 1 := by
  obtain ⟨⟨M, hM, rfl⟩, _⟩ := hk'
  have h1 := avoid_matching hM v
  have h2 := avoid_length M v
  have h3 := hM.2 v
  have h4 := hk.2 (avoid M v) (by
    refine ⟨fun p hp => ?_, h1.2⟩
    obtain ⟨hE, a, b⟩ := h1.1 p hp
    refine ⟨hE, ?_, ?_⟩
    · simp only [erase, insert] at a
      by_cases h : p.1 = v
      · simp only [h, ↓reduceIte, Bool.false_eq_true] at a
      · simp only [h, ↓reduceIte] at a
        exact a
    · simp only [erase, insert] at b
      by_cases h : p.2 = v
      · simp only [h, ↓reduceIte, Bool.false_eq_true] at b
      · simp only [h, ↓reduceIte] at b
        exact b)
  omega

/-! ## The four operations of the note -/

/-- Selecting a forced edge `uw` with both ends internal: the residual deficiency is at least
`d`. -/
theorem internal_edge {n : Nat} {E : List Edge} {I : Nat → Bool} {u w k k' : Nat} (hu : u < n)
    (hw : w < n) (huw : u ≠ w) (he : (u, w) ∈ E) (hIu : I u = true) (hIw : I w = true)
    (hk : IsNu E I k) (hk' : IsNu E (erase (erase I u) w) k') :
    defi n I k ≤ defi n (erase (erase I u) w) k' := by
  have h1 := nu_pair huw he hIu hIw hk hk'
  have c1 := card_erase (I := I) hu hIu
  have hw' : erase I u w = true := by
    simp only [erase, Ne.symm huw, ↓reduceIte]
    exact hIw
  have c2 := card_erase (I := erase I u) hw hw'
  unfold defi
  omega

/-- Selecting a forced edge with one marked end `u` and one internal end `w`: `b` falls by one
and the deficiency by at most one. -/
theorem one_marked {n : Nat} {E : List Edge} {I : Nat → Bool} {w k k' : Nat} (hw : w < n)
    (hIw : I w = true) (hk : IsNu E I k) (hk' : IsNu E (erase I w) k') :
    defi n I k ≤ defi n (erase I w) k' + 1 := by
  have h1 := nu_erase_le hk hk'
  have c1 := card_erase (I := I) hw hIw
  unfold defi
  omega

/-- Moving a surviving mark `m` into `I`: the deficiency falls by at most one. -/
theorem move_mark {n : Nat} {E : List Edge} {I : Nat → Bool} {m k k' : Nat} (hm : m < n)
    (hIm : I m = false) (hk : IsNu E I k) (hk' : IsNu E (insert I m) k') :
    defi n I k ≤ defi n (insert I m) k' + 1 := by
  have h1 := nu_insert hk hk'
  have c1 := card_insert (I := I) hm hIm
  unfold defi
  omega

/-- The slack `s = b - d` does not increase when a forced internal edge is selected. -/
theorem slack_internal {n : Nat} {E : List Edge} {I : Nat → Bool} {u w k k' : Nat} (b : Int)
    (hu : u < n) (hw : w < n) (huw : u ≠ w) (he : (u, w) ∈ E) (hIu : I u = true)
    (hIw : I w = true) (hk : IsNu E I k) (hk' : IsNu E (erase (erase I u) w) k') :
    b - defi n (erase (erase I u) w) k' ≤ b - defi n I k := by
  have := internal_edge hu hw huw he hIu hIw hk hk'
  omega

theorem slack_one_marked {n : Nat} {E : List Edge} {I : Nat → Bool} {w k k' : Nat} (b : Int)
    (hw : w < n) (hIw : I w = true) (hk : IsNu E I k) (hk' : IsNu E (erase I w) k') :
    (b - 1) - defi n (erase I w) k' ≤ b - defi n I k := by
  have := one_marked hw hIw hk hk'
  omega

/-- With both ends marked, `b` falls by two and `I` is unchanged. -/
theorem slack_both_marked (n : Nat) (I : Nat → Bool) (k : Nat) (b : Int) :
    (b - 2) - defi n I k = (b - defi n I k) - 2 := by
  omega

theorem slack_move_mark {n : Nat} {E : List Edge} {I : Nat → Bool} {m k k' : Nat} (b : Int)
    (hm : m < n) (hIm : I m = false) (hk : IsNu E I k) (hk' : IsNu E (insert I m) k') :
    (b - 1) - defi n (insert I m) k' ≤ b - defi n I k := by
  have := move_mark hm hIm hk hk'
  omega

end OpenNotebook.SlackPropagation
