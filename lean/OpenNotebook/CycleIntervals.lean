import OpenNotebook.CycleWeights

set_option autoImplicit false
set_option warningAsError true

/-!
# Intervals of a selection cycle (Note 02, *Contracting intervals in both orders*)

The positions `0, …, N - 1` of a cycle are joined cyclically, position `j` to `cyclicNext N j`.
A set of positions is an *arc* when it is a cyclic interval `a, a + 1, …, a + s - 1` (indices
modulo `N`).

* `size_eq`: the size of a set is the number of its internal edges plus the number of its *ends*,
  the positions in the set whose successor is not in the set.
* `arc_iff`: a set with `0 < s < N` elements is an arc exactly when it has exactly one end, that
  is, exactly when it induces `s - 1` cycle edges.
* `interval_iff`: the note's criterion. For a selection cycle, a proper nonempty set of columns
  occupies an arc of the cyclic order exactly when it induces one cycle edge fewer than its size.
  This holds for any set of columns, in particular for a proper bit interval.
-/

namespace OpenNotebook.CycleIntervals

open OpenNotebook

/-- The number of positions of `p` whose successor is also in `p`: the internal edges. -/
def inner (N : Nat) (p : Nat → Bool) : Nat :=
  (List.range N).countP (fun j => p j && p (cyclicNext N j))

/-- The number of positions of `p` whose successor is not in `p`. -/
def ends (N : Nat) (p : Nat → Bool) : Nat :=
  (List.range N).countP (fun j => p j && !p (cyclicNext N j))

def size (N : Nat) (p : Nat → Bool) : Nat := (List.range N).countP p

/-- `p` is the cyclic interval of length `s` starting at `a`. -/
def IsArc (N : Nat) (p : Nat → Bool) : Prop :=
  ∃ a s, a < N ∧ ∀ j, j < N → p j = decide (a ≤ j ∧ j < a + s ∨ j + N < a + s)

theorem countP_split {α : Type} (l : List α) (p q : α → Bool) :
    l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && !q x) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, ih]
    cases p x <;> cases q x <;> simp <;> omega

theorem size_eq (N : Nat) (p : Nat → Bool) : size N p = inner N p + ends N p :=
  countP_split _ _ _

theorem countP_two {α : Type} (l : List α) (P : α → Bool) (hl : l.Nodup) (a b : α) (hab : a ≠ b)
    (ha : a ∈ l) (hb : b ∈ l) (hPa : P a = true) (hPb : P b = true) : 2 ≤ l.countP P := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hab
    · have := List.countP_pos_iff.mpr ⟨b, hb', hPb⟩
      simp only [hPa, ↓reduceIte]
      omega
    · have := List.countP_pos_iff.mpr ⟨a, ha', hPa⟩
      simp only [hPb, ↓reduceIte]
      omega
    · have := ih hl.2 ha' hb'
      omega

theorem countP_eq_one (N c : Nat) (hc : c < N) :
    (List.range N).countP (fun j => decide (j = c)) = 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.countP_append]
    by_cases h : c < N
    · rw [ih h]
      simp
      omega
    · have hc' : c = N := by omega
      subst hc'
      have : (List.range c).countP (fun j => decide (j = c)) = 0 := by
        rw [List.countP_eq_zero]
        intro j hj
        rw [List.mem_range] at hj
        simp
        omega
      rw [this]
      simp

theorem countP_false (N : Nat) (p : Nat → Bool) (h : ∀ j, j < N → p j = false) :
    (List.range N).countP p = 0 := by
  rw [List.countP_eq_zero]
  intro j hj
  rw [h j (List.mem_range.mp hj)]
  simp

theorem countP_true (N : Nat) (p : Nat → Bool) (h : ∀ j, j < N → p j = true) :
    (List.range N).countP p = N := by
  rw [List.countP_eq_length.mpr (fun j hj => h j (List.mem_range.mp hj)), List.length_range]

/-- **Monotone Boolean sequences.** If `q` never goes from one to zero on `0, …, M - 1`, it is zero
before some threshold and one from there on. -/
theorem monotone_threshold (q : Nat → Bool) : ∀ M,
    (∀ k, k + 1 < M → q k = true → q (k + 1) = true) →
      ∃ t, t ≤ M ∧ ∀ k, k < M → q k = decide (t ≤ k) := by
  intro M
  induction M with
  | zero => intro _; exact ⟨0, Nat.le_refl _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ M ih =>
    intro hmono
    obtain ⟨t, ht, hq⟩ := ih (fun k hk h => hmono k (by omega) h)
    cases hM : q M
    · -- `q M = false`, so `q` vanishes below `M` as well
      refine ⟨M + 1, Nat.le_refl _, fun k hk => ?_⟩
      have hkM : k ≤ M := by omega
      by_cases hkm : k = M
      · subst hkm
        simp [hM]
      · have : t = M := by
          apply Classical.byContradiction
          intro htM
          have h1 : q (M - 1) = true := by rw [hq (M - 1) (by omega)]; simp; omega
          have := hmono (M - 1) (by omega) h1
          rw [show M - 1 + 1 = M by omega, hM] at this
          exact Bool.noConfusion this
        rw [hq k (by omega), this]
        simp
        omega
    · refine ⟨t, by omega, fun k hk => ?_⟩
      by_cases hkm : k = M
      · subst hkm
        rw [hM]
        simp
        omega
      · exact hq k (by omega)

/-- **Arcs are the sets with one end.** A set of positions with `0 < s < N` elements is a cyclic
interval exactly when exactly one of its positions has its successor outside. -/
theorem arc_iff_ends (N : Nat) (p : Nat → Bool) (h0 : 0 < size N p) (h1 : size N p < N) :
    IsArc N p ↔ ends N p = 1 := by
  have hnext : ∀ j, j < N → cyclicNext N j = if j + 1 < N then j + 1 else 0 := fun _ _ => rfl
  constructor
  · rintro ⟨a, s, ha, hp⟩
    -- the arc is proper and nonempty
    have hs0 : 0 < s := by
      apply Classical.byContradiction
      intro hs
      have := countP_false N p (fun j hj => by rw [hp j hj]; simp; omega)
      unfold size at h0
      omega
    have hsN : s < N := by
      apply Classical.byContradiction
      intro hs
      have := countP_true N p (fun j hj => by rw [hp j hj]; simp; omega)
      unfold size at h1
      omega
    -- the unique end is the last position of the arc
    let c := if a + s - 1 < N then a + s - 1 else a + s - 1 - N
    have hc : c < N := by simp only [c]; split <;> omega
    unfold ends
    rw [List.countP_congr (q := fun j => decide (j = c)) (fun j hj => by
      have hj' := List.mem_range.mp hj
      rw [hp j hj', hp (cyclicNext N j) (cyclicNext_lt hj'), hnext j hj']
      simp only [c]
      split <;> split <;> simp <;> omega)]
    exact countP_eq_one N c hc
  · intro hends
    -- the unique end `e`
    obtain ⟨e, he, hpe⟩ := List.countP_pos_iff.mp (show 0 < ends N p by omega)
    rw [List.mem_range] at he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpe
    have huniq : ∀ j, j < N → p j = true → p (cyclicNext N j) = false → j = e := by
      intro j hj hpj hnj
      apply Classical.byContradiction
      intro hne
      have := countP_two (List.range N) (fun j => p j && !p (cyclicNext N j)) List.nodup_range
        j e hne (List.mem_range.mpr hj) (List.mem_range.mpr he) (by simp [hpj, hnj])
        (by simp [hpe.1, hpe.2])
      unfold ends at hends
      omega
    -- positions read from the successor of `e`
    let pos : Nat → Nat := fun k => if e + 1 + k < N then e + 1 + k else e + 1 + k - N
    have hpos : ∀ k, k < N → pos k < N := by intro k hk; simp only [pos]; split <;> omega
    have hpos_next : ∀ k, k + 1 < N → cyclicNext N (pos k) = pos (k + 1) := by
      intro k hk
      rw [hnext _ (hpos k (by omega))]
      simp only [pos]
      split <;> split <;> split <;> omega
    have hmono : ∀ k, k + 1 < N → p (pos k) = true → p (pos (k + 1)) = true := by
      intro k hk hq
      apply Classical.byContradiction
      intro hq'
      have hf : p (cyclicNext N (pos k)) = false := by
        rw [hpos_next k hk]
        simpa using hq'
      have := huniq (pos k) (hpos k (by omega)) hq hf
      simp only [pos] at this
      split at this <;> omega
    obtain ⟨t, htN, hq⟩ := monotone_threshold (fun k => p (pos k)) N hmono
    have hlast : pos (N - 1) = e := by simp only [pos]; split <;> omega
    have hfirst : pos 0 = cyclicNext N e := by rw [hnext e he]; simp only [pos]; split <;> omega
    have ht1 : t ≤ N - 1 := by
      have := hq (N - 1) (by omega)
      simp only [hlast, hpe.1] at this
      exact of_decide_eq_true this.symm
    have ht0 : 0 < t := by
      have := hq 0 (by omega)
      simp only [hfirst, hpe.2] at this
      have := of_decide_eq_false this.symm
      omega
    refine ⟨pos t, N - t, hpos t (by omega), fun j hj => ?_⟩
    -- `j` is read at the index `k`
    let k := if e + 1 ≤ j then j - (e + 1) else j + N - (e + 1)
    have hk : k < N := by simp only [k]; split <;> omega
    have hjk : pos k = j := by simp only [pos, k]; split <;> split <;> omega
    have := hq k hk
    simp only [hjk] at this
    rw [this]
    simp only [pos, k]
    apply decide_eq_decide.mpr
    split <;> split <;> omega

/-- **The edge count criterion.** A set of positions with `0 < s < N` elements is a cyclic
interval exactly when it induces `s - 1` cycle edges. -/
theorem arc_iff (N : Nat) (p : Nat → Bool) (h0 : 0 < size N p) (h1 : size N p < N) :
    IsArc N p ↔ inner N p + 1 = size N p := by
  rw [arc_iff_ends N p h0 h1, size_eq]
  omega

theorem countP_getD {α : Type} (l : List α) (d : α) (f : α → Bool) :
    l.countP f = (List.range l.length).countP (fun j => f (l.getD j d)) := by
  have e : l = (List.range l.length).map (fun j => l.getD j d) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h1]
  conv => lhs; rw [e]
  rw [List.countP_map]
  rfl

/-- **Note 02: intervals in both orders.** Let `order` list the columns `0, …, N - 1` of a
selection cycle in cyclic order, and let `S` be a set of columns with `0 < s < N` elements among
them. The positions of `S` form an interval of the cycle exactly when `S` induces `s - 1` cycle
edges. -/
theorem interval_iff (N : Nat) (order : List Nat) (hperm : order.Perm (List.range N))
    (S : Nat → Bool) (h0 : 0 < (List.range N).countP S) (h1 : (List.range N).countP S < N) :
    IsArc N (fun j => S (order.getD j 0)) ↔
      (cyclicEdges order).countP (fun e => e.all S) + 1 = (List.range N).countP S := by
  have hlen : order.length = N := by simpa using hperm.length_eq
  subst hlen
  have hsize : size order.length (fun j => S (order.getD j 0)) =
      (List.range order.length).countP S := by
    unfold size
    rw [← hperm.countP_eq S, countP_getD order 0 S]
  have hinner : (cyclicEdges order).countP (fun e => e.all S) =
      inner order.length (fun j => S (order.getD j 0)) := by
    rw [countP_getD (cyclicEdges order) [] _, cyclicEdges_length]
    unfold inner
    apply List.countP_congr
    intro j hj
    rw [List.mem_range] at hj
    have hg : (cyclicEdges order).getD j [] =
        [order.getD j 0, order.getD (cyclicNext order.length j) 0] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [cyclicEdges_length]; omega),
        Option.getD_some, cyclicEdges_getElem order j hj]
      simp [List.getD_eq_getElem?_getD, hj, cyclicNext_lt hj]
    rw [hg]
    simp
  rw [hinner, ← hsize]
  exact arc_iff order.length _ (by rw [hsize]; exact h0) (by rw [hsize]; exact h1)

end OpenNotebook.CycleIntervals
