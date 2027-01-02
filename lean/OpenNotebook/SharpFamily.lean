import OpenNotebook.LocalMinima
import OpenNotebook.Instances

set_option autoImplicit false
set_option warningAsError true

/-!
# The sharp family of Note 12 for every number of blocks

The family has `r` blocks of six consecutive columns; block `j` is visited in the local selector
order `(4, 3, 0, 1, 2, 5)` shifted by `6j`, and the blocks are concatenated into one cycle.

* `sharp_minima`: the cycle has exactly `r` numerical local minima, for every `r ≥ 1`.
* `sharp_alternates`: it alternates numerical parity, including across the closing edge.
* `sharp_count`: for the alternating `6r`-bit target there are exactly `2^r` representing subsets,
  so the bound `solutions_le_pow` is attained for every `r ≥ 1`. The lower bound chooses, in every
  block, either the first four interior edges (weights `24, 9, 3, 6`) or the last two (`6, 36`),
  with all edges between blocks unselected.
* `sharp_weights`: for `r ≥ 2` the edge weights are distinct and below the target.
-/

namespace OpenNotebook.LocalMinima

open OpenNotebook

/-! ## Lists of blocks of six -/

theorem length_blocks {α : Type} (g : Nat → List α) (hg : ∀ j, (g j).length = 6) (r : Nat) :
    ((List.range r).flatMap g).length = 6 * r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hg]
    omega

theorem getD_blocks {α : Type} (g : Nat → List α) (hg : ∀ j, (g j).length = 6) (d : α) :
    ∀ r j k, j < r → k < 6 → ((List.range r).flatMap g).getD (6 * j + k) d = (g j).getD k d := by
  intro r
  induction r with
  | zero => intro j k hj; omega
  | succ r ih =>
    intro j k hj hk
    rw [List.range_succ, List.flatMap_append]
    have hl := length_blocks g hg r
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h : j < r
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, ih j k h hk]
    · have hjr : j = r := by omega
      subst hjr
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl,
        show 6 * j + k - 6 * j = k by omega, ← List.getD_eq_getElem?_getD]

/-! ## The order -/

/-- The local order, as a function of the position in the block. -/
def bv : Nat → Nat
  | 0 => 4
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | 4 => 2
  | _ => 5

theorem sharpOrder_succ (r : Nat) :
    sharpOrder (r + 1) = sharpOrder r ++ [4, 3, 0, 1, 2, 5].map (· + 6 * r) := by
  simp [sharpOrder, List.range_succ, List.flatMap_append]

theorem length_sharpOrder (r : Nat) : (sharpOrder r).length = 6 * r :=
  length_blocks _ (fun _ => rfl) r

theorem sharpOrder_getD (r i : Nat) (hi : i < 6 * r) :
    (sharpOrder r).getD i 0 = bv (i % 6) + 6 * (i / 6) := by
  have e : i = 6 * (i / 6) + i % 6 := by omega
  rw [e, sharpOrder, getD_blocks _ (fun _ => rfl) 0 r (i / 6) (i % 6) (by omega) (by omega)]
  rw [← e]
  have : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by omega
  rcases this with h | h | h | h | h | h <;> rw [h] <;> rfl

theorem sharpOrder_perm (r : Nat) : (sharpOrder r).Perm (List.range (6 * r)) := by
  induction r with
  | zero => exact List.Perm.refl _
  | succ r ih =>
    rw [sharpOrder_succ, show 6 * (r + 1) = 6 * r + 6 by omega, List.range_add]
    refine List.Perm.append ih ?_
    have hb : ([4, 3, 0, 1, 2, 5] : List Nat).Perm (List.range 6) := by decide
    have := hb.map (· + 6 * r)
    rw [show (fun x => 6 * r + x) = (· + 6 * r) from funext fun x => Nat.add_comm _ _]
    exact this

/-- **`r` local minima**, one per block: the column with local label zero. -/
theorem sharp_minima (r : Nat) : (localMinima (sharpOrder r)).length = r := by
  have key : ∀ i ∈ List.range (sharpOrder r).length,
      IsLocalMin (sharpOrder r) i = decide (i % 6 = 2) := by
    intro i hi
    rw [List.mem_range, length_sharpOrder] at hi
    have hv := sharpOrder_getD r
    have hnext : i % 6 ≠ 5 → nextPos (6 * r) i = i + 1 := by
      intro h
      unfold nextPos
      split <;> omega
    have hprev : i % 6 ≠ 0 → prevPos (6 * r) i = i - 1 := by
      intro h
      unfold prevPos
      split <;> omega
    have hval : ∀ k, k < 6 * r → ∀ m q, k % 6 = m → k / 6 = q →
        (sharpOrder r).getD k 0 = bv m + 6 * q := by
      intro k hk m q hm hq
      rw [hv k hk, hm, hq]
    have hq1 : (i + 1) / 6 = i / 6 ∨ i % 6 = 5 := by omega
    have hq2 : (i - 1) / 6 = i / 6 ∨ i % 6 = 0 := by omega
    rw [Bool.eq_iff_iff]
    simp only [IsLocalMin, length_sharpOrder, Bool.and_eq_true, decide_eq_true_eq]
    have : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by omega
    rcases this with h | h | h | h | h | h
    · rw [hnext (by omega), hval i hi 0 _ h rfl, hval (i + 1) (by omega) 1 (i / 6) (by omega)
        (by omega)]
      simp only [bv]
      omega
    · rw [hnext (by omega), hval i hi 1 _ h rfl, hval (i + 1) (by omega) 2 (i / 6) (by omega)
        (by omega)]
      simp only [bv]
      omega
    · rw [hnext (by omega), hprev (by omega), hval i hi 2 _ h rfl,
        hval (i + 1) (by omega) 3 (i / 6) (by omega) (by omega),
        hval (i - 1) (by omega) 1 (i / 6) (by omega) (by omega)]
      simp only [bv]
      omega
    · rw [hprev (by omega), hval i hi 3 _ h rfl, hval (i - 1) (by omega) 2 (i / 6) (by omega)
        (by omega)]
      simp only [bv]
      omega
    · rw [hprev (by omega), hval i hi 4 _ h rfl, hval (i - 1) (by omega) 3 (i / 6) (by omega)
        (by omega)]
      simp only [bv]
      omega
    · rw [hprev (by omega), hval i hi 5 _ h rfl, hval (i - 1) (by omega) 4 (i / 6) (by omega)
        (by omega)]
      simp only [bv]
      omega
  unfold localMinima
  rw [List.filter_congr key, ← List.countP_eq_length_filter, length_sharpOrder]
  clear key
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 6 * (r + 1) = 6 * r + 6 by omega, List.range_add, List.countP_append, ih,
      List.countP_map]
    have : ((List.range 6).countP ((fun i => decide (i % 6 = 2)) ∘ fun x => 6 * r + x)) =
        (List.range 6).countP (fun x => decide (x = 2)) := by
      apply List.countP_congr
      intro x hx
      rw [List.mem_range] at hx
      simp only [Function.comp, decide_eq_true_eq]
      omega
    rw [this]
    rfl

theorem alternates_append (X : List Nat) (y : Nat) (Y : List Nat)
    (h1 : Alternates (X ++ [y]) = true) (h2 : Alternates (y :: Y) = true) :
    Alternates (X ++ y :: Y) = true := by
  induction X with
  | nil => simpa using h2
  | cons x X ih =>
    cases X with
    | nil =>
      simp only [List.nil_append, List.cons_append, Alternates, Bool.and_true,
        Bool.and_eq_true] at h1 ⊢
      exact ⟨h1, h2⟩
    | cons x' X' =>
      simp only [List.cons_append, Alternates, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩

/-- **Parity alternates around the cycle**, including the closing edge back to column `4`. -/
theorem sharp_alternates (r : Nat) : Alternates (sharpOrder r ++ [4]) = true := by
  have key : ∀ r e, e % 2 = 0 → Alternates (sharpOrder r ++ [e]) = true := by
    intro r
    induction r with
    | zero => intro e _; rfl
    | succ r ih =>
      intro e he
      rw [sharpOrder_succ, List.append_assoc]
      refine alternates_append _ (4 + 6 * r) _ (ih _ (by omega)) ?_
      show Alternates [4 + 6 * r, 3 + 6 * r, 0 + 6 * r, 1 + 6 * r, 2 + 6 * r, 5 + 6 * r, e] = true
      simp only [Alternates, Bool.and_eq_true, bne_iff_ne, ne_eq, and_true]
      omega
  exact key r 4 rfl

/-! ## The selections -/

/-- The interior edges of a block chosen by `b`: the first four, or the last two. -/
def selInit (b : Bool) : List Bool :=
  if b then [false, false, false, true, true] else [true, true, true, true, false]

/-- The selection of a block; its last edge, towards the next block, is not selected. -/
def selBlock (b : Bool) : List Bool := selInit b ++ [false]

def sharpSel (r : Nat) (f : Nat → Bool) : List Bool := (List.range r).flatMap (fun j => selBlock (f j))

theorem length_selBlock (b : Bool) : (selBlock b).length = 6 := by cases b <;> rfl

theorem length_sharpSel (r : Nat) (f : Nat → Bool) : (sharpSel r f).length = 6 * r :=
  length_blocks _ (fun _ => length_selBlock _) r

theorem sharpSel_getD (r : Nat) (f : Nat → Bool) (j : Nat) (hj : j < r) :
    (sharpSel r f).getD (6 * j + 4) false = f j := by
  rw [sharpSel, getD_blocks _ (fun _ => length_selBlock _) false r j 4 hj (by omega)]
  cases f j <;> rfl

theorem cycleDegrees_append (s t : List Bool) :
    cycleDegrees ((s ++ [false]) ++ (t ++ [false])) =
      cycleDegrees (s ++ [false]) ++ cycleDegrees (t ++ [false]) := by
  unfold cycleDegrees
  simp only [List.map_append, List.map_cons, List.map_nil, Bool.toNat_false]
  generalize s.map Bool.toNat = A
  generalize t.map Bool.toNat = B
  rw [show A ++ [0] ++ (B ++ [0]) = (A ++ 0 :: B) ++ [0] by simp, cyclicPrev_concat,
    cyclicPrev_concat, cyclicPrev_concat]
  rw [show 0 :: (A ++ 0 :: B) = (0 :: A) ++ (0 :: B) by simp,
    show A ++ 0 :: B ++ [0] = (A ++ [0]) ++ (B ++ [0]) by simp]
  exact List.zipWith_append (by simp)

theorem powerDot_append (A B X Y : List Nat) (h : A.length = X.length) :
    powerDot (A ++ B) (X ++ Y) = powerDot A X + powerDot B Y := by
  unfold powerDot
  rw [List.zipWith_append h, List.sum_append]

theorem powerDot_shift (D xs : List Nat) (c : Nat) :
    powerDot D (xs.map (· + c)) = 2 ^ c * powerDot D xs := by
  induction D generalizing xs with
  | nil => simp [powerDot]
  | cons b D ih =>
    cases xs with
    | nil => simp [powerDot]
    | cons x xs =>
      have := ih xs
      simp only [powerDot, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at this ⊢
      rw [this, Nat.pow_add, Nat.mul_add, Nat.mul_left_comm (2 ^ c) b, Nat.mul_comm (2 ^ x)]

theorem cycleSum_append (P Q : List Nat) (s t : List Bool) (hP : s.length + 1 = P.length)
    (hQ : t.length + 1 = Q.length) :
    cycleSum (P ++ Q) ((s ++ [false]) ++ (t ++ [false])) =
      cycleSum P (s ++ [false]) + cycleSum Q (t ++ [false]) := by
  rw [cycleSum_eq_degrees _ _ (by simp; omega), cycleSum_eq_degrees _ _ (by simp; omega),
    cycleSum_eq_degrees _ _ (by simp; omega), cycleDegrees_append,
    powerDot_append _ _ _ _ (by rw [cycleDegrees_length]; simp; omega)]

theorem cycleSum_shift (xs : List Nat) (sel : List Bool) (c : Nat) (h : sel.length = xs.length) :
    cycleSum (xs.map (· + c)) sel = 2 ^ c * cycleSum xs sel := by
  rw [cycleSum_eq_degrees _ _ (by simpa using h), cycleSum_eq_degrees _ _ h, powerDot_shift]

theorem block_sum (b : Bool) : cycleSum [4, 3, 0, 1, 2, 5] (selBlock b) = 42 := by
  cases b <;> decide

theorem alternatingBits_succ (r : Nat) :
    alternatingBits (6 * (r + 1)) = alternatingBits (6 * r) ++ alternatingBits 6 := by
  unfold alternatingBits
  rw [show 6 * (r + 1) = 6 * r + 6 by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  rw [show (6 * r + x) % 2 = x % 2 by omega]

theorem length_alternatingBits (n : Nat) : (alternatingBits n).length = n := by
  simp [alternatingBits]

/-- **Every choice of the blocks is a solution.** -/
theorem sharpSel_sum (r : Nat) (f : Nat → Bool) :
    cycleSum (sharpOrder r) (sharpSel r f) = binaryValue (alternatingBits (6 * r)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [alternatingBits_succ, Instances.binaryValue_append, length_alternatingBits,
      show binaryValue (alternatingBits 6) = 42 by decide, sharpOrder_succ]
    have hsel : sharpSel (r + 1) f = sharpSel r f ++ selBlock (f r) := by
      simp [sharpSel, List.range_succ, List.flatMap_append]
    rw [hsel]
    cases r with
    | zero =>
      simp only [sharpOrder, sharpSel, List.range_zero, List.flatMap_nil, List.nil_append]
      rw [show ([4, 3, 0, 1, 2, 5] : List Nat).map (· + 6 * 0) = [4, 3, 0, 1, 2, 5] by decide,
        block_sum]
      rfl
    | succ r =>
      have hlast : sharpSel (r + 1) f = (sharpSel r f ++ selInit (f r)) ++ [false] := by
        simp [sharpSel, List.range_succ, List.flatMap_append, selBlock]
      rw [hlast, selBlock, cycleSum_append _ _ _ _ (by
          have := length_sharpOrder (r + 1)
          have := length_sharpSel r f
          cases hf : f r <;> simp [selInit] <;> omega) (by cases f (r + 1) <;> rfl),
        ← hlast, ih, ← selBlock,
        cycleSum_shift _ _ _ (length_selBlock _), block_sum]

/-! ## The count -/

/-- **Exactly `2^r` solutions.** For every `r ≥ 1` the alternating `6r`-bit target has exactly
`2^r` representing subsets, attaining the bound of `solutions_le_pow`. -/
theorem sharp_count (r : Nat) (hr : 1 ≤ r) :
    (allBoolLists (sharpOrder r).length).countP
      (fun sel => cycleSum (sharpOrder r) sel == binaryValue (alternatingBits (6 * r))) = 2 ^ r := by
  apply Nat.le_antisymm
  · have := solutions_le_pow (sharpOrder r) (alternatingBits (6 * r))
      (by rw [length_alternatingBits]; exact sharpOrder_perm r)
      (by rw [length_alternatingBits]; omega)
    rwa [sharp_minima] at this
  · have h := countP_le_of_inj (allBoolLists r)
      ((allBoolLists (sharpOrder r).length).filter
        (fun sel => cycleSum (sharpOrder r) sel == binaryValue (alternatingBits (6 * r))))
      (fun _ => true) (fun bs => sharpSel r (fun j => bs.getD j false)) (allBoolLists_nodup r)
      ?_ ?_
    · rw [List.countP_true, length_allBoolLists, ← List.countP_eq_length_filter] at h
      exact h
    · intro x _ _
      rw [List.mem_filter, mem_allBoolLists, length_sharpSel, length_sharpOrder, sharpSel_sum]
      simp
    · intro x y hx hy _ _ hxy
      rw [mem_allBoolLists] at hx hy
      apply List.ext_getElem (by omega)
      intro j h1 h2
      have e := congrArg (fun l => l.getD (6 * j + 4) false) hxy
      simp only [sharpSel_getD r _ j (by omega)] at e
      simpa [List.getD_eq_getElem?_getD, h1, h2] using e

/-! ## The weights -/

theorem pow_pair_le (a b m : Nat) (hab : a ≠ b) (ha : a ≤ m + 1) (hb : b ≤ m + 1) :
    2 ^ a + 2 ^ b ≤ 2 ^ (m + 1) + 2 ^ m := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have := Nat.pow_le_pow_right (by omega : 2 > 0) (show a ≤ m by omega)
    have := Nat.pow_le_pow_right (by omega : 2 > 0) hb
    omega
  · have := Nat.pow_le_pow_right (by omega : 2 > 0) (show b ≤ m by omega)
    have := Nat.pow_le_pow_right (by omega : 2 > 0) ha
    omega

theorem alternating_ge (r : Nat) :
    42 * 2 ^ (6 * r) ≤ binaryValue (alternatingBits (6 * (r + 1))) := by
  rw [alternatingBits_succ, Instances.binaryValue_append, length_alternatingBits,
    show binaryValue (alternatingBits 6) = 42 by decide]
  omega

/-- **Distinct weights below the target.** For `r ≥ 2` the cyclic edge weights of the family are
distinct and each is smaller than the alternating target. -/
theorem sharp_weights (r : Nat) (hr : 2 ≤ r) :
    (cyclicWeights (sharpOrder r)).Nodup ∧
      ∀ w ∈ cyclicWeights (sharpOrder r), w < binaryValue (alternatingBits (6 * r)) := by
  have hnd : (sharpOrder r).Nodup := (sharpOrder_perm r).nodup_iff.mpr List.nodup_range
  have hlen := length_sharpOrder r
  refine ⟨cyclicWeights_nodup _ hnd (by omega), ?_⟩
  intro w hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i < (sharpOrder r).length := by rwa [cyclicEdges_length] at hi
  rw [cyclicEdges_getElem _ i hi']
  have hget : ∀ k (h : k < (sharpOrder r).length), (sharpOrder r)[k] = bv (k % 6) + 6 * (k / 6) := by
    intro k h
    rw [← sharpOrder_getD r k (by omega)]
    simp [List.getD_eq_getElem?_getD, h]
  have hbv : ∀ k, bv k ≤ 5 := by
    intro k
    unfold bv
    split <;> omega
  have hbv5 : ∀ k, k < 6 → bv k = 5 → k = 5 := by
    intro k hk h
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bv] at h ⊢
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  have hT := alternating_ge (n + 1)
  rw [show 6 * (n + 1 + 1) = 6 * (n + 2) by omega] at hT
  have hX : 64 ≤ 2 ^ (6 * (n + 1)) :=
    Nat.pow_le_pow_right (by omega : 2 > 0) (show 6 ≤ 6 * (n + 1) by omega)
  have p5 : 2 ^ (6 * (n + 1) + 5) = 32 * 2 ^ (6 * (n + 1)) := by rw [Nat.pow_add]; omega
  have p4 : 2 ^ (6 * (n + 1) + 4) = 16 * 2 ^ (6 * (n + 1)) := by rw [Nat.pow_add]; omega
  have p3 : 2 ^ (6 * (n + 1) + 3) = 8 * 2 ^ (6 * (n + 1)) := by rw [Nat.pow_add]; omega
  have p2 : 2 ^ (6 * (n + 1) + 2) = 4 * 2 ^ (6 * (n + 1)) := by rw [Nat.pow_add]; omega
  simp only [positionWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  unfold cyclicNext
  by_cases hlast : i + 1 < (sharpOrder (n + 2)).length
  · simp only [hlast, ↓reduceIte]
    rw [hget i hi', hget (i + 1) hlast]
    by_cases h2 : i + 2 = 6 * (n + 2)
    · rw [show i % 6 = 4 by omega, show (i + 1) % 6 = 5 by omega, show i / 6 = n + 1 by omega,
        show (i + 1) / 6 = n + 1 by omega]
      simp only [bv]
      rw [show 2 + 6 * (n + 1) = 6 * (n + 1) + 2 by omega,
        show 5 + 6 * (n + 1) = 6 * (n + 1) + 5 by omega, p2, p5]
      omega
    · have ha : bv (i % 6) + 6 * (i / 6) ≤ 6 * (n + 1) + 4 := by
        have := hbv (i % 6)
        have := hbv5 (i % 6) (by omega)
        by_cases hq : i / 6 = n + 1
        · have : i % 6 ≠ 5 := by omega
          omega
        · omega
      have hb : bv ((i + 1) % 6) + 6 * ((i + 1) / 6) ≤ 6 * (n + 1) + 4 := by
        have := hbv ((i + 1) % 6)
        have := hbv5 ((i + 1) % 6) (by omega)
        by_cases hq : (i + 1) / 6 = n + 1
        · have : (i + 1) % 6 ≠ 5 := by omega
          omega
        · omega
      have hne : bv (i % 6) + 6 * (i / 6) ≠ bv ((i + 1) % 6) + 6 * ((i + 1) / 6) := by
        rw [← hget i hi', ← hget (i + 1) hlast]
        intro e
        have := (List.Nodup.getElem_inj hnd).mp e
        omega
      have := pow_pair_le _ _ _ hne ha hb
      rw [p4, p3] at this
      omega
  · simp only [hlast, ↓reduceIte]
    rw [hget i hi', hget 0 (by omega), show i % 6 = 5 by omega, show i / 6 = n + 1 by omega]
    simp only [bv]
    rw [show 5 + 6 * (n + 1) = 6 * (n + 1) + 5 by omega, p5]
    omega

end OpenNotebook.LocalMinima
