import OpenNotebook.CarryCycles
import OpenNotebook.CrossoverBlocks

set_option autoImplicit false
set_option warningAsError true

/-!
# Counting by the numerical local minima of the selector cycle (Note 12)

A single selector cycle visits the columns `0, …, N - 1` in the cyclic order `order`; its edge at
position `i` joins `order[i]` and `order[i + 1 mod N]`. A position is a local minimum when its
column is smaller than both selector neighbours. `solutions_le_pow` proves that for every
`N`-bit target the number of representing subsets is at most `2^k`, where `k` is the number of
local minima: two solutions that agree on the edge leaving each local minimum agree everywhere,
because scanning columns in increasing order determines every other bit and carry.

`sharp_family` checks the sharp family of the note for `r = 2, 3` blocks by evaluation; the
module `SharpFamily` proves its properties for every `r`. The running time and space of the scan
are not modelled.
-/

namespace OpenNotebook.LocalMinima

open OpenNotebook

/-- The cyclic successor and predecessor of a position. -/
def nextPos (N i : Nat) : Nat := if i + 1 = N then 0 else i + 1
def prevPos (N i : Nat) : Nat := if i = 0 then N - 1 else i - 1

/-- The column at position `i` is smaller than both of its selector neighbours. -/
def IsLocalMin (order : List Nat) (i : Nat) : Bool :=
  order.getD i 0 < order.getD (prevPos order.length i) 0 &&
    order.getD i 0 < order.getD (nextPos order.length i) 0

/-- The positions of the local minima. -/
def localMinima (order : List Nat) : List Nat :=
  (List.range order.length).filter (IsLocalMin order)

/-! ## The scan in increasing numerical order -/

/-- **One known bit per column.** Let every column equation hold for two selections, with
carries into column `0` equal to zero. If the selections agree on the edge leaving every local
minimum, they agree on every edge. -/
theorem scan_determines (N : Nat) (hN : 2 ≤ N) (o : Nat → Nat)
    (hlt : ∀ i, i < N → o i < N)
    (hinj : ∀ i j, i < N → j < N → o i = o j → i = j)
    (hsurj : ∀ v, v < N → ∃ i, i < N ∧ o i = v)
    (t : Nat → Bool) (s₁ s₂ c₁ c₂ : Nat → Bool)
    (eq₁ : ∀ i, i < N → (if o i = 0 then 0 else (c₁ (o i - 1)).toNat) +
      (s₁ (prevPos N i)).toNat + (s₁ i).toNat = (t (o i)).toNat + 2 * (c₁ (o i)).toNat)
    (eq₂ : ∀ i, i < N → (if o i = 0 then 0 else (c₂ (o i - 1)).toNat) +
      (s₂ (prevPos N i)).toNat + (s₂ i).toNat = (t (o i)).toNat + 2 * (c₂ (o i)).toNat)
    (guess : ∀ i, i < N → o i < o (prevPos N i) → o i < o (nextPos N i) → s₁ i = s₂ i) :
    ∀ i, i < N → s₁ i = s₂ i := by
  have claim : ∀ v, v ≤ N → (v = 0 ∨ c₁ (v - 1) = c₂ (v - 1)) ∧
      ∀ j, j < N → (o j < v ∨ o (nextPos N j) < v) → s₁ j = s₂ j := by
    intro v
    induction v with
    | zero => intro _; exact ⟨Or.inl rfl, fun j _ h => by omega⟩
    | succ v ih =>
      intro hv
      obtain ⟨hc, hs⟩ := ih (by omega)
      obtain ⟨i, hi, hoi⟩ := hsurj v (by omega)
      have hprev : prevPos N i < N := by unfold prevPos; split <;> omega
      have hnext : nextPos N i < N := by unfold nextPos; split <;> omega
      have hpi : prevPos N i ≠ i := by unfold prevPos; split <;> omega
      have hni : nextPos N i ≠ i := by unfold nextPos; split <;> omega
      have hoa : o (prevPos N i) ≠ v := fun h => hpi (hinj _ _ hprev hi (h.trans hoi.symm))
      have hob : o (nextPos N i) ≠ v := fun h => hni (hinj _ _ hnext hi (h.trans hoi.symm))
      have hnp : nextPos N (prevPos N i) = i := by
        unfold nextPos prevPos; split <;> split <;> omega
      have known : s₁ (prevPos N i) = s₂ (prevPos N i) ∨ s₁ i = s₂ i := by
        by_cases hmin : o i < o (prevPos N i) ∧ o i < o (nextPos N i)
        · exact Or.inr (guess i hi hmin.1 hmin.2)
        · have : o (prevPos N i) < v ∨ o (nextPos N i) < v := by omega
          rcases this with h | h
          · exact Or.inl (hs _ hprev (Or.inl h))
          · exact Or.inr (hs _ hi (Or.inr h))
      have e₁ := eq₁ i hi
      have e₂ := eq₂ i hi
      rw [hoi] at e₁ e₂
      have hin : (if v = 0 then 0 else (c₁ (v - 1)).toNat) =
          (if v = 0 then 0 else (c₂ (v - 1)).toNat) := by
        rcases hc with h | h
        · simp [h]
        · rw [h]
      have det : s₁ (prevPos N i) = s₂ (prevPos N i) ∧ s₁ i = s₂ i ∧ c₁ v = c₂ v := by
        generalize (if v = 0 then 0 else (c₁ (v - 1)).toNat) = x at e₁ hin
        generalize (if v = 0 then 0 else (c₂ (v - 1)).toNat) = y at e₂ hin
        subst hin
        generalize s₁ (prevPos N i) = a₁ at known e₁ ⊢
        generalize s₂ (prevPos N i) = a₂ at known e₂ ⊢
        generalize s₁ i = b₁ at known e₁ ⊢
        generalize s₂ i = b₂ at known e₂ ⊢
        generalize c₁ v = d₁ at e₁ ⊢
        generalize c₂ v = d₂ at e₂ ⊢
        revert known e₁ e₂
        cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases d₁ <;> cases d₂ <;>
          simp <;> omega
      refine ⟨Or.inr (by simpa using det.2.2), ?_⟩
      intro j hj hjv
      by_cases hlow : o j < v ∨ o (nextPos N j) < v
      · exact hs j hj hlow
      · have : o j = v ∨ o (nextPos N j) = v := by omega
        rcases this with h | h
        · have := hinj j i hj hi (h.trans hoi.symm)
          subst this
          exact det.2.1
        · have hjn : nextPos N j < N := by unfold nextPos; split <;> omega
          have hji := hinj _ i hjn hi (h.trans hoi.symm)
          have : j = prevPos N i := by
            unfold nextPos at hji
            unfold prevPos
            split at hji <;> split <;> omega
          subst this
          exact det.1
  intro i hi
  exact (claim N (Nat.le_refl N)).2 i hi (Or.inl (hlt i hi))

/-! ## From subset sums to column equations -/

theorem getElem_map_append_toNat (init : List Bool) (z : Bool) (j : Nat)
    (h1 : j < (init.map Bool.toNat ++ [z.toNat]).length) (h2 : j < (init ++ [z]).length) :
    (init.map Bool.toNat ++ [z.toNat])[j] = (init ++ [z])[j].toNat := by
  by_cases h : j < init.length
  · simp [List.getElem_append_left, h]
  · have hj : j = init.length := by simp at h2; omega
    subst hj
    simp

theorem cycleDegrees_getD (sel : List Bool) (i : Nat) (hi : i < sel.length) :
    (cycleDegrees sel).getD i 0 =
      (sel.getD (prevPos sel.length i) false).toNat + (sel.getD i false).toNat := by
  rcases List.eq_nil_or_concat sel with h | ⟨init, z, rfl⟩
  · subst h; simp at hi
  · simp only [List.concat_eq_append] at hi ⊢
    unfold cycleDegrees
    have hp : cyclicPrev ((init ++ [z]).map Bool.toNat) = z.toNat :: init.map Bool.toNat := by
      rw [List.map_append, List.map_singleton, cyclicPrev_concat]
    rw [hp]
    simp only [List.length_append, List.length_singleton] at hi ⊢
    cases i with
    | zero =>
      simp [prevPos, List.getD_eq_getElem?_getD]
      exact getElem_map_append_toNat init z _ _ _
    | succ k =>
      have hk : k < init.length := by omega
      simp [prevPos, List.getD_eq_getElem?_getD, hk, List.getElem?_append_left]
      exact getElem_map_append_toNat init z _ _ _

theorem feasible_equation : ∀ (bits : List Bool) (incoming : Bool) (carries : List Bool),
    CarryFeasible bits incoming carries → ∀ i, i < bits.length →
      (requiredDegrees bits incoming carries).getD i 0 +
          (if i = 0 then incoming.toNat else (carries.getD (i - 1) false).toNat) =
        (bits.getD i false).toNat + 2 * (carries.getD i false).toNat
  | [], _, _, _, i, hi => by simp at hi
  | t :: rest, incoming, [], h, _, _ => by simp [CarryFeasible] at h
  | t :: rest, incoming, out :: cs, h, i, hi => by
    simp only [CarryFeasible] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases i with
    | zero => simp [requiredDegrees]; omega
    | succ k =>
      have := feasible_equation rest out cs h3 k (by simpa using hi)
      simp only [requiredDegrees, List.getD_cons_succ, Nat.add_sub_cancel,
        Nat.add_one_ne_zero, ↓reduceIte]
      cases k with
      | zero => simpa using this
      | succ k' => simpa using this

/-! ## Counting through an injection -/

theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x, x ∈ l → f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem countP_le_of_inj {α β : Type} [DecidableEq β] (L : List α) (M : List β) (p : α → Bool)
    (f : α → β) (hL : L.Nodup) (hmap : ∀ x, x ∈ L → p x = true → f x ∈ M)
    (hinj : ∀ x y, x ∈ L → y ∈ L → p x = true → p y = true → f x = f y → x = y) :
    L.countP p ≤ M.length := by
  have step1 : L.countP p ≤ (L.map (fun x => M.countP (fun y => p x && f x == y))).sum := by
    rw [countP_eq_sum]
    apply sum_map_le_sum_map
    intro x hx
    split
    · rename_i h
      have : 0 < M.countP (fun y => p x && f x == y) :=
        List.countP_pos_iff.mpr ⟨f x, hmap x hx h, by simp [h]⟩
      omega
    · exact Nat.zero_le _
  rw [sum_countP_swap L M (fun x y => p x && f x == y)] at step1
  have step2 : (M.map (fun y => L.countP (fun x => p x && f x == y))).sum ≤ 1 * M.length := by
    apply sum_map_le_nat
    intro y _
    apply countP_le_one_of_unique L _ hL
    intro a b ha hb pa pb
    simp only [Bool.and_eq_true, beq_iff_eq] at pa pb
    exact hinj a b ha hb pa.1 pb.1 (pa.2.trans pb.2.symm)
  omega

theorem length_allBoolLists (n : Nat) : (allBoolLists n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := countP_allBoolLists_succ n (fun _ => true)
    simp only [List.countP_true] at this
    rw [this, ih, Nat.pow_succ]
    omega

/-! ## The bound -/

/-- **At most `2^k` solutions.** For a single selector cycle through `N ≥ 2` columns with `k`
numerical local minima, every `N`-bit target has at most `2^k` representing subsets. -/
theorem solutions_le_pow (order : List Nat) (bits : List Bool)
    (hperm : order.Perm (List.range bits.length)) (hN : 2 ≤ bits.length) :
    (allBoolLists order.length).countP (fun sel => cycleSum order sel == binaryValue bits) ≤
      2 ^ (localMinima order).length := by
  have hlen : order.length = bits.length := by simpa using hperm.length_eq
  have hnd : order.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hgetD : ∀ i (h : i < order.length), order.getD i 0 = order[i] := by
    intro i h; simp [List.getD_eq_getElem?_getD, h]
  have hlt : ∀ i, i < bits.length → order.getD i 0 < bits.length := by
    intro i hi
    rw [hgetD i (by omega)]
    exact List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem _))
  have hinj : ∀ i j, i < bits.length → j < bits.length → order.getD i 0 = order.getD j 0 →
      i = j := by
    intro i j hi hj h
    rw [hgetD i (by omega), hgetD j (by omega)] at h
    exact (List.Nodup.getElem_inj hnd).mp h
  have hsurj : ∀ v, v < bits.length → ∃ i, i < bits.length ∧ order.getD i 0 = v := by
    intro v hv
    obtain ⟨i, h, e⟩ := List.getElem_of_mem (hperm.mem_iff.mpr (List.mem_range.mpr hv))
    exact ⟨i, by omega, by rw [hgetD i h, e]⟩
  have cols : ∀ sel : List Bool, sel.length = order.length →
      cycleSum order sel = binaryValue bits → ∃ c : Nat → Bool, ∀ i, i < bits.length →
        (if order.getD i 0 = 0 then 0 else (c (order.getD i 0 - 1)).toNat) +
          (sel.getD (prevPos bits.length i) false).toNat + (sel.getD i false).toNat =
        (bits.getD (order.getD i 0) false).toNat + 2 * (c (order.getD i 0)).toNat := by
    intro sel hsl hsol
    obtain ⟨carries, feas, degs⟩ := (cycleSolution_iff order bits hperm sel hsl).mp hsol
    refine ⟨fun v => carries.getD v false, ?_⟩
    intro i hi
    have d := congrArg (fun l => l.getD i 0) degs
    rw [cycleDegrees_getD sel i (by omega), hsl, hlen] at d
    have hm : (order.map (requiredAt bits carries)).getD i 0 =
        requiredAt bits carries (order.getD i 0) := by
      simp [List.getD_eq_getElem?_getD, show i < order.length by omega]
    rw [hm] at d
    have fe := feasible_equation bits false carries feas (order.getD i 0) (hlt i hi)
    unfold requiredAt at d
    rw [← d] at fe
    simp only [Bool.toNat_false] at fe
    split at fe
    · rename_i h0; simp only [h0, ↓reduceIte] at fe ⊢; omega
    · rename_i h0; simp only [h0, ↓reduceIte] at fe ⊢; omega
  apply Nat.le_trans _ (Nat.le_of_eq (length_allBoolLists (localMinima order).length))
  apply countP_le_of_inj (allBoolLists order.length) (allBoolLists (localMinima order).length) _
    (fun sel => (localMinima order).map (fun i => sel.getD i false)) (allBoolLists_nodup _)
  · intro x _ _
    rw [mem_allBoolLists]
    simp
  · intro x y hx hy px py hf
    rw [mem_allBoolLists] at hx hy
    simp only [beq_iff_eq] at px py
    obtain ⟨c₁, e₁⟩ := cols x hx px
    obtain ⟨c₂, e₂⟩ := cols y hy py
    have guess : ∀ i, i < bits.length →
        order.getD i 0 < order.getD (prevPos bits.length i) 0 →
        order.getD i 0 < order.getD (nextPos bits.length i) 0 →
        x.getD i false = y.getD i false := by
      intro i hi h1 h2
      have hm : i ∈ localMinima order := by
        simp only [localMinima, List.mem_filter, List.mem_range, IsLocalMin, hlen,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hi, h1, h2⟩
      exact (List.map_inj_left.mp hf) i hm
    have all := scan_determines bits.length hN (fun i => order.getD i 0) hlt hinj hsurj
      (fun v => bits.getD v false) (fun i => x.getD i false) (fun i => y.getD i false) c₁ c₂
      e₁ e₂ guess
    apply List.ext_getElem (by omega)
    intro i h1 h2
    have := all i (by omega)
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this

/-! ## The sharp family -/

/-- `r` blocks of six columns, each with the local selector path `(4, 3, 0, 1, 2, 5)`. -/
def sharpOrder (r : Nat) : List Nat :=
  (List.range r).flatMap (fun j => [4, 3, 0, 1, 2, 5].map (· + 6 * j))

/-- The alternating target bits, least significant bit zero. -/
def alternatingBits (N : Nat) : List Bool := (List.range N).map (fun i => i % 2 == 1)

theorem countP_cycleSum_eq (order : List Nat) (T : Nat) :
    (allBoolLists order.length).countP (fun sel => cycleSum order sel == T) =
      subsetCount (cyclicWeights order) T := by
  rw [subsetCount_eq]
  simp only [cyclicWeights, List.length_map, cyclicEdges_length]
  rfl

/-- For `r = 2` and `r = 3` the family has `r` local minima, alternates parity around the
closed cycle, and has exactly `2^r` solutions for the alternating target, so the bound of
`solutions_le_pow` is attained. -/
theorem sharp_family :
    (localMinima (sharpOrder 2)).length = 2 ∧ Alternates (sharpOrder 2 ++ [4]) = true ∧
      (allBoolLists (sharpOrder 2).length).countP
        (fun sel => cycleSum (sharpOrder 2) sel == binaryValue (alternatingBits 12)) = 2 ^ 2 ∧
    (localMinima (sharpOrder 3)).length = 3 ∧ Alternates (sharpOrder 3 ++ [4]) = true ∧
      (allBoolLists (sharpOrder 3).length).countP
        (fun sel => cycleSum (sharpOrder 3) sel == binaryValue (alternatingBits 18)) = 2 ^ 3 := by
  rw [countP_cycleSum_eq, countP_cycleSum_eq]
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_⟩
  · decide +kernel
  · decide +kernel

/-- The five interior weights `24, 9, 3, 6, 36` of a block: the first four and the last two
both sum to the six-bit alternating target `42`. -/
theorem sharp_block_weights :
    (pathWeights [4, 3, 0, 1, 2, 5]) = [24, 9, 3, 6, 36] ∧ 24 + 9 + 3 + 6 = 42 ∧ 6 + 36 = 42 ∧
      binaryValue (alternatingBits 6) = 42 := by decide

end OpenNotebook.LocalMinima
