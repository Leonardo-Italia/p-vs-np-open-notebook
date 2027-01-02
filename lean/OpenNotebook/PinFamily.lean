import OpenNotebook.PinBlocks
import OpenNotebook.CarryCycles

set_option autoImplicit false
set_option warningAsError true

/-!
# The pinned family on `12r + 6` columns (Note 13, *A family on 12r+6 columns*)

The cycle of the family concatenates `r - 1` copies of the block `B` and the terminal block `H` in
consecutive numerical intervals, `famOrder m 0` for `r = m + 1`, and closes the cycle. A selection
`famSel m M Z` lists, block by block, the internal mask `M j` and the bit `Z j` of the edge leaving
the block; the last such edge is the closing edge.

* `family_sum`: the cycle sum is `V m M Z + Z_m`, where `V` adds the blocks with their shifts;
* `chain`: the sum meets the target exactly when the blocks satisfy their local equations with
  binary carries between consecutive intervals (`split_gap` at every block boundary);
* `family_witnesses`: the terminal `H` forces the closing bit to zero and every boundary to `00`,
  so the witnesses are exactly the selections with every boundary bit zero, a mask `390` or `1560`
  in every `B` and `24984` or `99864` in `H`;
* `family_choice`, `choice_labels`: each block makes an independent binary choice, and its retained
  labels are `0101` or `1010` accordingly; so the witnesses are in bijection with the `2^r`
  choices and `f = (|0101⟩ + |1010⟩)^{⊗ r}`;
* `family_weights`: the cycle visits every column `0, …, N - 1` once, and its edge weights are
  distinct and smaller than `T_N`;
* `family_union`: the columns alternate in parity along the cycle, and the edges of the cycle
  between consecutive columns are exactly the designated pairs `(2i+1, 2i+2)`, `2i + 2 ≤ N - 2`;
* `family_pages`, `chords_not_common`: the numerical edges `(2i, 2i+1)` are chords of the cycle,
  and two chords on the same page `i mod 2` never interlace along the cycle;
* `family_degree`: every column has at most three neighbors in the simple union of the cycle with
  the numerical path.
-/

namespace OpenNotebook.PinFamily

open OpenNotebook OpenNotebook.PinBlocks

/-! ## Sums along a cycle built from blocks -/

/-- The weights of the edges along the path `P`, the last one leading to the column `nx`. -/
def pathWeightsTo (P : List Nat) (nx : Nat) : List Nat :=
  List.zipWith (fun x y => 2 ^ x + 2 ^ y) P (P.tail ++ [nx])

theorem cycleSum_eq (a : Nat) (os : List Nat) (sel : List Bool) :
    cycleSum (a :: os) sel =
      (List.zipWith (fun b w => b.toNat * w) sel (pathWeightsTo (a :: os) a)).sum := by
  unfold cycleSum
  rw [cyclicWeights_cons]
  rfl

theorem length_pathWeightsTo (P : List Nat) (nx : Nat) (hP : P ≠ []) :
    (pathWeightsTo P nx).length = P.length := by
  unfold pathWeightsTo
  obtain ⟨p, P', rfl⟩ : ∃ p P', P = p :: P' := by
    cases P with
    | nil => exact absurd rfl hP
    | cons p P' => exact ⟨p, P', rfl⟩
  simp [List.length_zipWith]

theorem pathWeightsTo_append (P Q : List Nat) (q : Nat) (Q' : List Nat) (hQ : Q = q :: Q')
    (hP : P ≠ []) (nx : Nat) :
    pathWeightsTo (P ++ Q) nx = pathWeightsTo P q ++ pathWeightsTo Q nx := by
  subst hQ
  obtain ⟨p, P', rfl⟩ : ∃ p P', P = p :: P' := by
    cases P with
    | nil => exact absurd rfl hP
    | cons p P' => exact ⟨p, P', rfl⟩
  unfold pathWeightsTo
  rw [show (p :: P' ++ q :: Q').tail ++ [nx] = (P' ++ [q]) ++ (Q' ++ [nx]) by simp,
    show p :: P' ++ q :: Q' = (p :: P') ++ (q :: Q') from rfl,
    List.zipWith_append (by simp)]
  rfl

/-- The selected weight of one translated block path, whose last edge leads to `nx`. -/
theorem blockSum (p : List Nat) (hp : p ≠ []) (o nx : Nat) (s : List Bool) (z : Bool)
    (hs : s.length + 1 = p.length) :
    (List.zipWith (fun b w => b.toNat * w) (s ++ [z]) (pathWeightsTo (p.map (· + o)) nx)).sum =
      2 ^ o * selWeight (edgeWeights p) s + z.toNat * (2 ^ (p.getLastD 0 + o) + 2 ^ nx) := by
  induction p generalizing s with
  | nil => exact absurd rfl hp
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases s with
      | nil => simp [pathWeightsTo, edgeWeights, selWeight]
      | cons _ _ => simp at hs
    | cons y rest' =>
      cases s with
      | nil => simp at hs
      | cons b s' =>
        have hs' : s'.length + 1 = (y :: rest').length := by simp at hs ⊢; omega
        have e1 : pathWeightsTo ((x :: y :: rest').map (· + o)) nx =
            (2 ^ (x + o) + 2 ^ (y + o)) :: pathWeightsTo ((y :: rest').map (· + o)) nx := rfl
        have e2 : edgeWeights (x :: y :: rest') = (2 ^ x + 2 ^ y) :: edgeWeights (y :: rest') := rfl
        have e3 : (x :: y :: rest').getLastD 0 = (y :: rest').getLastD 0 := by
          simp [List.getLastD_eq_getLast?]
        rw [List.cons_append, e1, List.zipWith_cons_cons, List.sum_cons,
          ih (List.cons_ne_nil _ _) s' hs', e2, e3]
        simp only [selWeight, Nat.pow_add]
        cases b <;> simp <;> grind

/-! ## The family -/

/-- The blocks from the offset `o`: `m` copies of `B`, then `H`. -/
def famOrder : Nat → Nat → List Nat
  | 0, o => pathH.map (· + o)
  | m + 1, o => pathB.map (· + o) ++ famOrder m (o + 12)

/-- The selection: the mask of each block, then the bit of the edge leaving it. -/
def famSel : Nat → (Nat → List Bool) → (Nat → Bool) → List Bool
  | 0, M, Z => M 0 ++ [Z 0]
  | m + 1, M, Z => (M 0 ++ [Z 0]) ++ famSel m (fun j => M (j + 1)) (fun j => Z (j + 1))

/-- The masks have the lengths of their blocks. -/
def Lengths (m : Nat) (M : Nat → List Bool) : Prop :=
  (∀ j, j < m → (M j).length = 11) ∧ (M m).length = 17

theorem lengths_succ (m : Nat) (M : Nat → List Bool) (h : Lengths (m + 1) M) :
    Lengths m (fun j => M (j + 1)) :=
  ⟨fun j hj => h.1 (j + 1) (by omega), h.2⟩

/-- The blocks added with their shifts, without the low end of the closing edge. -/
def V : Nat → (Nat → List Bool) → (Nat → Bool) → Nat
  | 0, M, Z => selWeight (edgeWeights pathH) (M 0) + 2 ^ 17 * (Z 0).toNat
  | m + 1, M, Z => selWeight (edgeWeights pathB) (M 0) + 2 ^ 11 * (Z 0).toNat +
      2 ^ 12 * ((Z 0).toNat + V m (fun j => M (j + 1)) (fun j => Z (j + 1)))

theorem famOrder_cons (m o : Nat) : ∃ rest, famOrder m o = o :: rest := by
  cases m with
  | zero => exact ⟨(famOrder 0 o).tail, by simp [famOrder, pathH]⟩
  | succ m => exact ⟨(famOrder (m + 1) o).tail, by simp [famOrder, pathB]⟩

theorem famOrder_ne (m o : Nat) : famOrder m o ≠ [] := by
  obtain ⟨rest, h⟩ := famOrder_cons m o
  rw [h]
  exact List.cons_ne_nil _ _

/-- The sum along the blocks from the offset `o`, the last edge leading to `nx`. -/
theorem famSum (m : Nat) : ∀ (o nx : Nat) (M : Nat → List Bool) (Z : Nat → Bool), Lengths m M →
    (List.zipWith (fun b w => b.toNat * w) (famSel m M Z)
      (pathWeightsTo (famOrder m o) nx)).sum = 2 ^ o * V m M Z + (Z m).toNat * 2 ^ nx := by
  induction m with
  | zero =>
    intro o nx M Z hL
    simp only [famSel, famOrder, V]
    rw [blockSum pathH (by decide) o nx (M 0) (Z 0) (by rw [hL.2]; rfl)]
    have : pathH.getLastD 0 = 17 := rfl
    rw [this, Nat.pow_add]
    cases Z 0 <;> simp <;> grind
  | succ m ih =>
    intro o nx M Z hL
    obtain ⟨rest, hr⟩ := famOrder_cons m (o + 12)
    simp only [famSel, famOrder]
    rw [pathWeightsTo_append _ _ _ _ hr (by simp [pathB]) nx,
      List.zipWith_append (by
        rw [length_pathWeightsTo _ _ (by simp [pathB])]
        simp [hL.1 0 (by omega), pathB]),
      List.sum_append, blockSum pathB (by decide) o (o + 12) (M 0) (Z 0)
        (by rw [hL.1 0 (by omega)]; rfl),
      ih (o + 12) nx _ _ (lengths_succ m M hL)]
    have : pathB.getLastD 0 = 11 := rfl
    rw [this]
    simp only [V, Nat.pow_add]
    cases Z 0 <;> simp <;> grind

/-- **The cycle sum of the family.** -/
theorem family_sum (m : Nat) (M : Nat → List Bool) (Z : Nat → Bool) (hL : Lengths m M) :
    cycleSum (famOrder m 0) (famSel m M Z) = V m M Z + (Z m).toNat := by
  obtain ⟨rest, hr⟩ := famOrder_cons m 0
  rw [hr, cycleSum_eq, ← hr, famSum m 0 0 M Z hL]
  simp

/-! ## The chain of local equations -/

/-- The local equations, block by block from the bottom, with input `(c, l)`. -/
def LC : Nat → (Nat → List Bool) → (Nat → Bool) → Bool → Bool → Prop
  | 0, M, Z, c, l => Internal pathH c l false (Z 0) (M 0)
  | m + 1, M, Z, c, l => ∃ d : Bool, Internal pathB c l d (Z 0) (M 0) ∧
      LC m (fun j => M (j + 1)) (fun j => Z (j + 1)) d (Z 0)

/-- The target, block by block. -/
def TT : Nat → Nat
  | 0 => target 18
  | m + 1 => target 12 + 2 ^ 12 * TT m

theorem selWeight_B (s : List Bool) : selWeight (edgeWeights pathB) s ≤ 6141 := by
  have := selWeight_le (edgeWeights pathB) s
  have h : (edgeWeights pathB).sum = 6141 := by decide
  omega

/-- **Carries between the intervals.** -/
theorem chain (m : Nat) : ∀ (M : Nat → List Bool) (Z : Nat → Bool) (c l : Bool),
    c.toNat + l.toNat + V m M Z = TT m ↔ LC m M Z c l := by
  induction m with
  | zero =>
    intro M Z c l
    simp only [V, TT, LC, Internal]
    have : pathH.length = 18 := rfl
    rw [this]
    simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
    constructor <;> intro h <;> simp only [Nat.reduceSub] at h ⊢ <;> omega
  | succ m ih =>
    intro M Z c l
    simp only [V, TT, LC, Internal]
    have hlen : pathB.length = 12 := rfl
    rw [hlen]
    have hw := selWeight_B (M 0)
    have key := Instances.split_gap 12
      (c.toNat + l.toNat + selWeight (edgeWeights pathB) (M 0) + 2 ^ 11 * (Z 0).toNat)
      ((Z 0).toNat + V m (fun j => M (j + 1)) (fun j => Z (j + 1))) (target 12) (TT m)
      (by decide)
      (by have := Bool.toNat_le c; have := Bool.toNat_le l; have := Bool.toNat_le (Z 0)
          show _ < 8192; simp only [Nat.reducePow]; omega)
    constructor
    · intro h
      obtain ⟨d, h1, h2⟩ := key.1 (by omega)
      refine ⟨d, by simp only [Nat.reduceSub]; omega, (ih _ _ d (Z 0)).1 (by omega)⟩
    · rintro ⟨d, h1, h2⟩
      have h2' := (ih _ _ d (Z 0)).2 h2
      have := key.2 ⟨d, by simp only [Nat.reduceSub] at h1; omega, by omega⟩
      omega

theorem pow_mod_three (n : Nat) (hn : n % 2 = 0) : 2 ^ n % 3 = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
  rw [Nat.pow_mul]
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.pow_succ]
    have : (2 ^ 2) ^ t % 3 = 1 := ih (by omega)
    simp only [Nat.reducePow] at this ⊢
    omega

theorem target_add (n : Nat) (hn : n % 2 = 0) : target (12 + n) = target 12 + 2 ^ 12 * target n := by
  have h := pow_mod_three n hn
  have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
  unfold target
  rw [Nat.pow_add]
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv]
  generalize 2 ^ n = X at h hp
  omega

theorem TT_eq (m : Nat) : TT m = target (12 * m + 18) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [TT, ih, show 12 * (m + 1) + 18 = 12 + (12 * m + 18) by omega,
      target_add _ (by omega)]

/-! ## The witnesses -/

theorem LC_iff (m : Nat) : ∀ (M : Nat → List Bool) (Z : Nat → Bool), Lengths m M → ∀ c l : Bool,
    LC m M Z c l ↔ c = false ∧ l = false ∧ (∀ j, j ≤ m → Z j = false) ∧
      (∀ j, j < m → M j = PinBlocks.bitsOf 11 390 ∨ M j = PinBlocks.bitsOf 11 1560) ∧
      (M m = PinBlocks.bitsOf 17 24984 ∨ M m = PinBlocks.bitsOf 17 99864) := by
  induction m with
  | zero =>
    intro M Z hL c l
    simp only [LC]
    rw [tableH (M 0) hL.2 c l false (Z 0)]
    constructor
    · rintro ⟨⟨hc, hl, -, hz⟩, hm⟩
      exact ⟨hc, hl, fun j hj => by rw [show j = 0 by omega]; exact hz, fun j hj => absurd hj (by omega), hm⟩
    · rintro ⟨hc, hl, hz, -, hm⟩
      exact ⟨⟨hc, hl, rfl, hz 0 (by omega)⟩, hm⟩
  | succ m ih =>
    intro M Z hL c l
    simp only [LC]
    constructor
    · rintro ⟨d, h1, h2⟩
      obtain ⟨hd, hz0, hz, hb, hh⟩ := (ih _ _ (lengths_succ m M hL) d (Z 0)).1 h2
      subst hd
      rw [hz0] at h1
      rw [tableB (M 0) (hL.1 0 (by omega))] at h1
      rcases h1 with ⟨⟨hc, hl, -, -⟩, hm⟩ | ⟨⟨-, -, -, h⟩, -⟩ | ⟨⟨-, -, -, h⟩, -⟩
      · refine ⟨hc, hl, fun j hj => ?_, fun j hj => ?_, hh⟩
        · cases j with
          | zero => exact hz0
          | succ j => exact hz j (by omega)
        · cases j with
          | zero => exact hm
          | succ j => exact hb j (by omega)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rintro ⟨hc, hl, hz, hb, hh⟩
      refine ⟨false, ?_, (ih _ _ (lengths_succ m M hL) false (Z 0)).2
        ⟨rfl, hz 0 (by omega), fun j hj => hz (j + 1) (by omega), fun j hj => hb (j + 1) (by omega),
          hh⟩⟩
      rw [hz 0 (by omega), tableB (M 0) (hL.1 0 (by omega))]
      exact Or.inl ⟨⟨hc, hl, rfl, rfl⟩, hb 0 (by omega)⟩

/-- **The witnesses of the family.** For `r = m + 1` blocks on `12r + 6` columns, a selection meets
the target exactly when every boundary bit, including the closing one, is zero, every `B` uses the
mask `390` or `1560`, and `H` uses `24984` or `99864`. -/
theorem family_witnesses (m : Nat) (M : Nat → List Bool) (Z : Nat → Bool) (hL : Lengths m M) :
    cycleSum (famOrder m 0) (famSel m M Z) = target (12 * m + 18) ↔
      (∀ j, j ≤ m → Z j = false) ∧
      (∀ j, j < m → M j = PinBlocks.bitsOf 11 390 ∨ M j = PinBlocks.bitsOf 11 1560) ∧
      (M m = PinBlocks.bitsOf 17 24984 ∨ M m = PinBlocks.bitsOf 17 99864) := by
  rw [family_sum m M Z hL, ← TT_eq, show V m M Z + (Z m).toNat =
    false.toNat + (Z m).toNat + V m M Z by simp; omega, chain, LC_iff m M Z hL]
  constructor
  · rintro ⟨-, -, hz, hb, hh⟩
    exact ⟨hz, hb, hh⟩
  · rintro ⟨hz, hb, hh⟩
    exact ⟨rfl, hz m (Nat.le_refl m), hz, hb, hh⟩

/-- The mask of a block for the binary choice `b`. -/
def choiceB (b : Bool) : List Bool := if b then PinBlocks.bitsOf 11 1560 else PinBlocks.bitsOf 11 390
def choiceH (b : Bool) : List Bool := if b then PinBlocks.bitsOf 17 99864 else PinBlocks.bitsOf 17 24984

/-- **Independent binary choices.** The witnesses are exactly the selections given by a choice
`ch j` in every block, with every boundary bit zero. -/
theorem family_choice (m : Nat) (M : Nat → List Bool) (Z : Nat → Bool) (hL : Lengths m M) :
    cycleSum (famOrder m 0) (famSel m M Z) = target (12 * m + 18) ↔
      ∃ ch : Nat → Bool, (∀ j, j ≤ m → Z j = false) ∧ (∀ j, j < m → M j = choiceB (ch j)) ∧
        M m = choiceH (ch m) := by
  rw [family_witnesses m M Z hL]
  constructor
  · rintro ⟨hz, hb, hh⟩
    refine ⟨fun j => decide (j < m ∧ M j = PinBlocks.bitsOf 11 1560 ∨ j = m ∧ M j = PinBlocks.bitsOf 17 99864), hz,
      fun j hj => ?_, ?_⟩
    · rcases hb j hj with h | h
      · simp [choiceB, h, show j ≠ m by omega]
      · simp [choiceB, h, hj]
    · rcases hh with h | h
      · simp [choiceH, h]
      · simp [choiceH, h]
  · rintro ⟨ch, hz, hb, hh⟩
    refine ⟨hz, fun j hj => ?_, ?_⟩
    · rw [hb j hj]
      cases ch j <;> simp [choiceB]
    · rw [hh]
      cases ch m <;> simp [choiceH]

/-- Distinct choices give distinct witnesses, and the retained labels read `0101` or `1010`
according to the choice. -/
theorem choice_labels (b : Bool) :
    [2, 4, 8, 10].map (outBit pathB (choiceB b)) =
      (if b then [true, false, true, false] else [false, true, false, true]) ∧
    [8, 10, 14, 16].map (outBit pathH (choiceH b)) =
      (if b then [true, false, true, false] else [false, true, false, true]) ∧
    choiceB true ≠ choiceB false ∧ choiceH true ≠ choiceH false := by
  cases b <;> decide

/-! ## Part of the promises: one simple cycle with distinct weights below the target -/

theorem famOrder_perm (m : Nat) : ∀ o, (famOrder m o).Perm ((List.range (12 * m + 18)).map (· + o)) := by
  induction m with
  | zero =>
    intro o
    have hH : pathH.Perm (List.range 18) := by decide
    exact hH.map _
  | succ m ih =>
    intro o
    simp only [famOrder]
    rw [show 12 * (m + 1) + 18 = 12 + (12 * m + 18) by omega, List.range_add, List.map_append,
      List.map_map]
    refine List.Perm.append ?_ ?_
    · have hB : pathB.Perm (List.range 12) := by decide
      exact hB.map _
    · have := ih (o + 12)
      rw [show ((· + o) ∘ fun x => 12 + x) = (· + (o + 12)) from
        funext fun x => by simp only [Function.comp]; omega]
      exact this

theorem length_famOrder (m o : Nat) : (famOrder m o).length = 12 * m + 18 := by
  rw [(famOrder_perm m o).length_eq]
  simp

theorem pathWeightsTo_shift (p : List Nat) (q o : Nat) :
    pathWeightsTo (p.map (· + o)) (q + o) = (pathWeightsTo p q).map (2 ^ o * ·) := by
  induction p with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [pathWeightsTo, List.map_cons, List.map_nil, List.tail_cons, List.nil_append,
        List.zipWith_cons_cons, List.zipWith_nil_left, Nat.pow_add]
      simp only [List.cons.injEq, and_true]
      grind
    | cons y rest' =>
      have e1 : pathWeightsTo ((x :: y :: rest').map (· + o)) (q + o) =
          (2 ^ (x + o) + 2 ^ (y + o)) :: pathWeightsTo ((y :: rest').map (· + o)) (q + o) := rfl
      have e2 : pathWeightsTo (x :: y :: rest') q =
          (2 ^ x + 2 ^ y) :: pathWeightsTo (y :: rest') q := rfl
      rw [e1, e2, ih, List.map_cons, Nat.pow_add, Nat.pow_add]
      simp only [List.cons.injEq, and_true]
      grind

/-- Every weight of the blocks from the offset `o` is at most `163840 · 2^{o + 12m}`, except the
last one, which leads to `nx`. -/
theorem famWeights_le (m : Nat) : ∀ (o nx w : Nat), w ∈ pathWeightsTo (famOrder m o) nx →
    w ≤ 163840 * 2 ^ (o + 12 * m) ∨ w = 2 ^ (o + 12 * m + 17) + 2 ^ nx := by
  induction m with
  | zero =>
    intro o nx w hw
    have hinit : pathH = [0, 5, 6, 3, 4, 1, 2, 15, 16, 13, 14, 11, 12, 9, 10, 7, 8] ++ [17] := rfl
    have hsplit : pathWeightsTo (famOrder 0 o) nx =
        pathWeightsTo ([0, 5, 6, 3, 4, 1, 2, 15, 16, 13, 14, 11, 12, 9, 10, 7, 8].map (· + o))
          (17 + o) ++ [2 ^ (17 + o) + 2 ^ nx] := by
      simp only [famOrder]
      rw [hinit, List.map_append, pathWeightsTo_append _ _ (17 + o) [] (by simp) (by simp) nx]
      rfl
    rw [hsplit, pathWeightsTo_shift] at hw
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      left
      have hv' : v ≤ 163840 := by
        have : ∀ v ∈ pathWeightsTo [0, 5, 6, 3, 4, 1, 2, 15, 16, 13, 14, 11, 12, 9, 10, 7, 8] 17,
            v ≤ 163840 := by decide
        exact this v hv
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [Nat.mul_comm 163840]
      exact Nat.mul_le_mul_left _ hv'
    · right
      rw [List.mem_singleton.1 h]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.add_comm 17 o]
  | succ m ih =>
    intro o nx w hw
    obtain ⟨rest, hr⟩ := famOrder_cons m (o + 12)
    simp only [famOrder] at hw
    rw [pathWeightsTo_append _ _ _ _ hr (by simp [pathB]) nx] at hw
    rcases List.mem_append.1 hw with h | h
    · rw [show o + 12 = 12 + o by omega, pathWeightsTo_shift] at h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
      left
      have hv' : v ≤ 6144 := by
        have : ∀ v ∈ pathWeightsTo pathB 12, v ≤ 6144 := by decide
        exact this v hv
      have hp : 2 ^ o ≤ 2 ^ (o + 12 * (m + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 ^ o * v ≤ 2 ^ (o + 12 * (m + 1)) * 6144 := Nat.mul_le_mul hp hv'
        _ ≤ 163840 * 2 ^ (o + 12 * (m + 1)) := by omega
    · rcases ih (o + 12) nx w h with h' | h'
      · left
        rw [show o + 12 + 12 * m = o + 12 * (m + 1) by omega] at h'
        exact h'
      · right
        rw [h', show o + 12 + 12 * m + 17 = o + 12 * (m + 1) + 17 by omega]

theorem TT_ge (m : Nat) : 174762 * 2 ^ (12 * m) ≤ TT m := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [TT]
    rw [show 12 * (m + 1) = 12 * m + 12 by omega, Nat.pow_add]
    have : target 12 = 2730 := by decide
    simp only [Nat.reducePow] at ih ⊢
    omega

/-- **A simple cycle with distinct weights below the target.** The family visits every column
`0, …, 12r + 5` once, and its cyclic edge weights are distinct and smaller than `T_N`. -/
theorem family_weights (m : Nat) :
    (famOrder m 0).Perm (List.range (12 * m + 18)) ∧
    (cyclicWeights (famOrder m 0)).Nodup ∧
    ∀ w ∈ cyclicWeights (famOrder m 0), w < target (12 * m + 18) := by
  have hp' : (famOrder m 0).Perm (List.range (12 * m + 18)) := by
    simpa using famOrder_perm m 0
  refine ⟨hp', cyclicWeights_nodup _ (hp'.nodup_iff.2 List.nodup_range)
    (by rw [length_famOrder]; omega), ?_⟩
  intro w hw
  obtain ⟨rest, hr⟩ := famOrder_cons m 0
  have hw' : w ∈ pathWeightsTo (famOrder m 0) 0 := by
    rw [hr] at hw ⊢
    rw [cyclicWeights_cons] at hw
    exact hw
  have hT := TT_ge m
  rw [TT_eq] at hT
  have hX : 0 < 2 ^ (12 * m) := Nat.pow_pos (by decide)
  rcases famWeights_le m 0 0 w hw' with h | h
  · simp only [Nat.zero_add] at h
    omega
  · rw [h, Nat.zero_add, Nat.pow_add] at *
    simp only [Nat.reducePow] at *
    omega

/-! ## Part of the promises: parity and the common edges -/

/-- The edges along the path `P`, the last one leading to the column `nx`. -/
def pathEdgesTo (P : List Nat) (nx : Nat) : List (List Nat) :=
  List.zipWith (fun a b => [a, b]) P (P.tail ++ [nx])

theorem pathEdgesTo_append (P Q : List Nat) (q : Nat) (Q' : List Nat) (hQ : Q = q :: Q')
    (hP : P ≠ []) (nx : Nat) :
    pathEdgesTo (P ++ Q) nx = pathEdgesTo P q ++ pathEdgesTo Q nx := by
  subst hQ
  obtain ⟨p, P', rfl⟩ : ∃ p P', P = p :: P' := by
    cases P with
    | nil => exact absurd rfl hP
    | cons p P' => exact ⟨p, P', rfl⟩
  unfold pathEdgesTo
  rw [show (p :: P' ++ q :: Q').tail ++ [nx] = (P' ++ [q]) ++ (Q' ++ [nx]) by simp,
    show p :: P' ++ q :: Q' = (p :: P') ++ (q :: Q') from rfl,
    List.zipWith_append (by simp)]
  rfl

theorem pathEdgesTo_shift (p : List Nat) (q o : Nat) :
    pathEdgesTo (p.map (· + o)) (q + o) = (pathEdgesTo p q).map (·.map (· + o)) := by
  induction p with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y rest' =>
      have e1 : pathEdgesTo ((x :: y :: rest').map (· + o)) (q + o) =
          [x + o, y + o] :: pathEdgesTo ((y :: rest').map (· + o)) (q + o) := rfl
      have e2 : pathEdgesTo (x :: y :: rest') q = [x, y] :: pathEdgesTo (y :: rest') q := rfl
      rw [e1, e2, ih]
      rfl

theorem mem_shift {L : List (List Nat)} {o a b : Nat} (h : [a, b] ∈ L.map (·.map (· + o))) :
    ∃ x y, [x, y] ∈ L ∧ a = x + o ∧ b = y + o := by
  obtain ⟨e, he, hab⟩ := List.mem_map.1 h
  match e, he, hab with
  | [x, y], he, hab =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hab
    exact ⟨x, y, he, hab.1.symm, hab.2.symm⟩

theorem shift_mem {L : List (List Nat)} {o x y : Nat} (h : [x, y] ∈ L) :
    [x + o, y + o] ∈ L.map (·.map (· + o)) :=
  List.mem_map_of_mem (f := (·.map (· + o))) h

/-- The local property of an edge: opposite parities, and an edge between consecutive columns
starts at an odd column. -/
def EdgeOk (a b : Nat) : Prop :=
  a % 2 ≠ b % 2 ∧ (a + 1 = b → a % 2 = 1) ∧ (b + 1 = a → b % 2 = 1)

theorem edgeOk_shift (x y o : Nat) (ho : o % 2 = 0) (h : EdgeOk x y) : EdgeOk (x + o) (y + o) := by
  unfold EdgeOk at *
  omega

/-- `EdgeOk` as a Boolean check on a two-element list. -/
def edgeCheck : List Nat → Bool
  | [x, y] => x % 2 != y % 2 && (x + 1 != y || x % 2 == 1) && (y + 1 != x || y % 2 == 1)
  | _ => false

def pathHInit : List Nat := [0, 5, 6, 3, 4, 1, 2, 15, 16, 13, 14, 11, 12, 9, 10, 7, 8]

theorem pathH_eq : pathH = pathHInit ++ [17] := rfl

theorem pathEdgesTo_H (o nx : Nat) :
    pathEdgesTo (famOrder 0 o) nx =
      (pathEdgesTo pathHInit 17).map (·.map (· + o)) ++ [[17 + o, nx]] := by
  simp only [famOrder]
  rw [pathH_eq, List.map_append, pathEdgesTo_append _ _ (17 + o) [] (by simp) (by simp [pathHInit]) nx,
    pathEdgesTo_shift]
  rfl

theorem pathEdgesTo_succ (m o nx : Nat) :
    pathEdgesTo (famOrder (m + 1) o) nx =
      (pathEdgesTo pathB 12).map (·.map (· + o)) ++ pathEdgesTo (famOrder m (o + 12)) nx := by
  obtain ⟨rest, hr⟩ := famOrder_cons m (o + 12)
  simp only [famOrder]
  rw [pathEdgesTo_append _ _ _ _ hr (by simp [pathB]) nx, show o + 12 = 12 + o by omega,
    pathEdgesTo_shift]

/-- Every edge of the blocks from the even offset `o` to the even column `nx` is `EdgeOk`. -/
theorem famEdges_ok (m : Nat) : ∀ (o nx : Nat), o % 2 = 0 → nx % 2 = 0 →
    nx + 1 ≠ o + 12 * m + 17 → ∀ a b, [a, b] ∈ pathEdgesTo (famOrder m o) nx → EdgeOk a b := by
  induction m with
  | zero =>
    intro o nx ho hnx hne a b hab
    rw [pathEdgesTo_H] at hab
    rcases List.mem_append.1 hab with h | h
    · obtain ⟨x, y, hxy, rfl, rfl⟩ := mem_shift h
      have : ∀ x y, [x, y] ∈ pathEdgesTo pathHInit 17 → EdgeOk x y := by
        intro x y hxy
        have hall : ∀ e ∈ pathEdgesTo pathHInit 17, edgeCheck e = true := by decide
        have := hall _ hxy
        simp only [edgeCheck] at this
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
        unfold EdgeOk
        omega
      exact edgeOk_shift x y o ho (this x y hxy)
    · simp only [List.mem_singleton, List.cons.injEq, and_true] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold EdgeOk
      omega
  | succ m ih =>
    intro o nx ho hnx hne a b hab
    rw [pathEdgesTo_succ] at hab
    rcases List.mem_append.1 hab with h | h
    · obtain ⟨x, y, hxy, rfl, rfl⟩ := mem_shift h
      have : ∀ x y, [x, y] ∈ pathEdgesTo pathB 12 → EdgeOk x y := by
        intro x y hxy
        have hall : ∀ e ∈ pathEdgesTo pathB 12, edgeCheck e = true := by decide
        have := hall _ hxy
        simp only [edgeCheck] at this
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
        unfold EdgeOk
        omega
      exact edgeOk_shift x y o ho (this x y hxy)
    · exact ih (o + 12) nx (by omega) hnx (by omega) a b h

/-- Every designated pair `(2i+1, 2i+2)` inside the columns of the blocks is an edge. -/
theorem famEdges_cover (m : Nat) : ∀ (o nx i : Nat), o % 2 = 0 → o ≤ 2 * i →
    2 * i + 2 ≤ o + 12 * m + 16 →
    [2 * i + 1, 2 * i + 2] ∈ pathEdgesTo (famOrder m o) nx ∨
      [2 * i + 2, 2 * i + 1] ∈ pathEdgesTo (famOrder m o) nx := by
  induction m with
  | zero =>
    intro o nx i ho hlo hhi
    rw [pathEdgesTo_H]
    have hall : ∀ j, j < 8 → ([2 * j + 1, 2 * j + 2] ∈ pathEdgesTo pathHInit 17 ∨
        [2 * j + 2, 2 * j + 1] ∈ pathEdgesTo pathHInit 17) := by decide
    obtain ⟨j, rfl⟩ : ∃ j, i = j + o / 2 := ⟨i - o / 2, by omega⟩
    have e1 : 2 * (j + o / 2) + 1 = 2 * j + 1 + o := by omega
    have e2 : 2 * (j + o / 2) + 2 = 2 * j + 2 + o := by omega
    rw [e1, e2]
    rcases hall j (by omega) with h | h
    · exact Or.inl (List.mem_append_left _ (shift_mem h))
    · exact Or.inr (List.mem_append_left _ (shift_mem h))
  | succ m ih =>
    intro o nx i ho hlo hhi
    rw [pathEdgesTo_succ]
    by_cases hB : 2 * i + 2 ≤ o + 12
    · have hall : ∀ j, j < 6 → ([2 * j + 1, 2 * j + 2] ∈ pathEdgesTo pathB 12 ∨
          [2 * j + 2, 2 * j + 1] ∈ pathEdgesTo pathB 12) := by decide
      obtain ⟨j, rfl⟩ : ∃ j, i = j + o / 2 := ⟨i - o / 2, by omega⟩
      have e1 : 2 * (j + o / 2) + 1 = 2 * j + 1 + o := by omega
      have e2 : 2 * (j + o / 2) + 2 = 2 * j + 2 + o := by omega
      rw [e1, e2]
      rcases hall j (by omega) with h | h
      · exact Or.inl (List.mem_append_left _ (shift_mem h))
      · exact Or.inr (List.mem_append_left _ (shift_mem h))
    · rcases ih (o + 12) nx i (by omega) (by omega) (by omega) with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (List.mem_append_right _ h)

theorem cyclicEdges_famOrder (m : Nat) :
    cyclicEdges (famOrder m 0) = pathEdgesTo (famOrder m 0) 0 := by
  obtain ⟨rest, hr⟩ := famOrder_cons m 0
  rw [hr]
  rfl

/-- **Parity and common edges.** Along the cycle the columns alternate in parity, so the parity
coloring is proper on the simple union with the numerical path. An edge of the cycle between
consecutive columns starts at an odd column, and every pair `(2i+1, 2i+2)` with `2i+2 ≤ N-2` is an
edge of the cycle: the common edges are exactly these designated pairs, a matching that covers
every column except `0` and `N - 1`. The closing edge `(N-1, 0)` is selector-only. -/
theorem family_union (m : Nat) :
    (∀ a b, [a, b] ∈ cyclicEdges (famOrder m 0) → a % 2 ≠ b % 2) ∧
    (∀ a b, [a, b] ∈ cyclicEdges (famOrder m 0) → (a + 1 = b ∨ b + 1 = a) → min a b % 2 = 1) ∧
    (∀ i, 2 * i + 2 ≤ 12 * m + 16 →
      [2 * i + 1, 2 * i + 2] ∈ cyclicEdges (famOrder m 0) ∨
        [2 * i + 2, 2 * i + 1] ∈ cyclicEdges (famOrder m 0)) := by
  rw [cyclicEdges_famOrder]
  have hok := famEdges_ok m 0 0 rfl rfl (by omega)
  refine ⟨fun a b h => (hok a b h).1, fun a b h hc => ?_, fun i hi => famEdges_cover m 0 0 i rfl
    (by omega) (by omega)⟩
  have := hok a b h
  unfold EdgeOk at this
  rcases hc with hc | hc
  · rw [Nat.min_eq_left (by omega)]
    exact this.2.1 hc
  · rw [Nat.min_eq_right (by omega)]
    exact this.2.2 hc

/-! ## Part of the promises: the two pages of the numerical chords -/

/-- `x` lies strictly between the positions `p` and `q`. -/
def Between (p q x : Nat) : Prop := min p q < x ∧ x < max p q

instance (p q x : Nat) : Decidable (Between p q x) := by unfold Between; infer_instance

/-- The chords with endpoint positions `{p, q}` and `{r, s}` interlace. -/
def Crosses (p q r s : Nat) : Prop := ¬ (Between p q r ↔ Between p q s)

instance (p q r s : Nat) : Decidable (Crosses p q r s) := by unfold Crosses; infer_instance

theorem crosses_shift (p q r s c : Nat) :
    Crosses (p + c) (q + c) (r + c) (s + c) ↔ Crosses p q r s := by
  unfold Crosses Between
  simp only [Nat.min_def, Nat.max_def]
  split <;> split <;> omega

theorem not_crosses_of_low (p q r s c : Nat) (hp : p < c) (hq : q < c) (hr : c ≤ r) (hs : c ≤ s) :
    ¬ Crosses p q r s := by
  unfold Crosses Between
  simp only [Nat.min_def, Nat.max_def]
  split <;> omega

theorem not_crosses_of_high (p q r s c : Nat) (hp : c ≤ p) (hq : c ≤ q) (hr : r < c) (hs : s < c) :
    ¬ Crosses p q r s := by
  unfold Crosses Between
  simp only [Nat.min_def, Nat.max_def]
  split <;> omega

theorem idxOf_shift (l : List Nat) (u o : Nat) : (l.map (· + o)).idxOf (u + o) = l.idxOf u := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.idxOf_cons, ih]
    by_cases h : x = u
    · subst h
      simp
    · have h' : ¬ x + o = u + o := by omega
      simp only [beq_iff_eq, h, h', ↓reduceIte]

theorem mem_B_shift (v o : Nat) : v ∈ pathB.map (· + o) ↔ o ≤ v ∧ v < o + 12 := by
  have hB : ∀ x, x ∈ pathB ↔ x < 12 := fun x => by
    rw [(show pathB.Perm (List.range 12) by decide).mem_iff, List.mem_range]
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    have := (hB x).1 hx
    omega
  · intro h
    exact List.mem_map.2 ⟨v - o, (hB _).2 (by omega), by omega⟩

theorem pos_H (o u : Nat) : (famOrder 0 o).idxOf (u + o) = pathH.idxOf u := by
  simp only [famOrder]
  exact idxOf_shift pathH u o

theorem pos_B (m o u : Nat) (hu : u < 12) : (famOrder (m + 1) o).idxOf (u + o) = pathB.idxOf u := by
  simp only [famOrder]
  have hm : u + o ∈ pathB.map (· + o) := (mem_B_shift _ _).2 (by omega)
  simp only [List.idxOf_append, hm, ↓reduceIte, idxOf_shift]

theorem pos_rest (m o v : Nat) (hv : o + 12 ≤ v) :
    (famOrder (m + 1) o).idxOf v = (famOrder m (o + 12)).idxOf v + 12 := by
  simp only [famOrder]
  have hm : v ∉ pathB.map (· + o) := fun h => by have := (mem_B_shift _ _).1 h; omega
  rw [List.idxOf_append]
  simp only [hm, ↓reduceIte, List.length_map]
  rfl

theorem pos_rest_ge (m o v : Nat) (hv : o + 12 ≤ v) : 12 ≤ (famOrder (m + 1) o).idxOf v := by
  rw [pos_rest m o v hv]
  omega

theorem pos_B_lt (m o u : Nat) (hu : u < 12) : (famOrder (m + 1) o).idxOf (u + o) < 12 := by
  rw [pos_B m o u hu]
  have hB : u ∈ pathB := by
    rw [(show pathB.Perm (List.range 12) by decide).mem_iff, List.mem_range]
    exact hu
  exact List.idxOf_lt_length_of_mem hB

/-- Two numerical chords `(2i, 2i+1)` and `(2j, 2j+1)` of the blocks from the offset `o` on the
same page `i mod 2` do not interlace in the order of the cycle. -/
theorem famPages (m : Nat) : ∀ (o : Nat), o % 4 = 0 → ∀ i j, o ≤ 2 * i → o ≤ 2 * j →
    2 * i + 1 < o + 12 * m + 18 → 2 * j + 1 < o + 12 * m + 18 → i ≠ j → i % 2 = j % 2 →
    ¬ Crosses ((famOrder m o).idxOf (2 * i)) ((famOrder m o).idxOf (2 * i + 1))
      ((famOrder m o).idxOf (2 * j)) ((famOrder m o).idxOf (2 * j + 1)) := by
  induction m with
  | zero =>
    intro o ho i j hi hj hi' hj' hij hp
    have hall : ∀ a, a < 9 → ∀ b, b < 9 → a ≠ b → a % 2 = b % 2 →
        ¬ Crosses (pathH.idxOf (2 * a)) (pathH.idxOf (2 * a + 1)) (pathH.idxOf (2 * b))
          (pathH.idxOf (2 * b + 1)) := by decide
    obtain ⟨a, rfl⟩ : ∃ a, i = a + o / 2 := ⟨i - o / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, j = b + o / 2 := ⟨j - o / 2, by omega⟩
    rw [show 2 * (a + o / 2) + 1 = 2 * a + 1 + o by omega, show 2 * (a + o / 2) = 2 * a + o by omega,
      show 2 * (b + o / 2) + 1 = 2 * b + 1 + o by omega, show 2 * (b + o / 2) = 2 * b + o by omega,
      pos_H, pos_H, pos_H, pos_H]
    exact hall a (by omega) b (by omega) (by omega) (by omega)
  | succ m ih =>
    intro o ho i j hi hj hi' hj' hij hp
    have hall : ∀ a, a < 6 → ∀ b, b < 6 → a ≠ b → a % 2 = b % 2 →
        ¬ Crosses (pathB.idxOf (2 * a)) (pathB.idxOf (2 * a + 1)) (pathB.idxOf (2 * b))
          (pathB.idxOf (2 * b + 1)) := by decide
    by_cases hiB : 2 * i + 1 < o + 12 <;> by_cases hjB : 2 * j + 1 < o + 12
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + o / 2 := ⟨i - o / 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, j = b + o / 2 := ⟨j - o / 2, by omega⟩
      rw [show 2 * (a + o / 2) + 1 = 2 * a + 1 + o by omega,
        show 2 * (a + o / 2) = 2 * a + o by omega,
        show 2 * (b + o / 2) + 1 = 2 * b + 1 + o by omega,
        show 2 * (b + o / 2) = 2 * b + o by omega,
        pos_B m o _ (by omega), pos_B m o _ (by omega), pos_B m o _ (by omega),
        pos_B m o _ (by omega)]
      exact hall a (by omega) b (by omega) (by omega) (by omega)
    · apply not_crosses_of_low _ _ _ _ 12
      · rw [show 2 * i = (2 * i - o) + o by omega]
        exact pos_B_lt m o _ (by omega)
      · rw [show 2 * i + 1 = (2 * i + 1 - o) + o by omega]
        exact pos_B_lt m o _ (by omega)
      · exact pos_rest_ge m o _ (by omega)
      · exact pos_rest_ge m o _ (by omega)
    · apply not_crosses_of_high _ _ _ _ 12
      · exact pos_rest_ge m o _ (by omega)
      · exact pos_rest_ge m o _ (by omega)
      · rw [show 2 * j = (2 * j - o) + o by omega]
        exact pos_B_lt m o _ (by omega)
      · rw [show 2 * j + 1 = (2 * j + 1 - o) + o by omega]
        exact pos_B_lt m o _ (by omega)
    · rw [pos_rest m o _ (by omega), pos_rest m o _ (by omega), pos_rest m o _ (by omega),
        pos_rest m o _ (by omega), crosses_shift]
      exact ih (o + 12) (by omega) i j (by omega) (by omega) (by omega) (by omega) hij hp

/-- **Two pages for the numerical chords.** Number the positions of the cycle from column `0`.
The numerical edges `(2i, 2i+1)`, `i < N/2`, are not edges of the cycle (`family_union`), and two
of them on the same page `i mod 2` never interlace. So the cycle together with the numerical path
is a Hamiltonian cycle with two classes of pairwise non-interlacing chords. -/
theorem family_pages (m : Nat) : ∀ i j, i < 6 * m + 9 → j < 6 * m + 9 → i ≠ j → i % 2 = j % 2 →
    ¬ Crosses ((famOrder m 0).idxOf (2 * i)) ((famOrder m 0).idxOf (2 * i + 1))
      ((famOrder m 0).idxOf (2 * j)) ((famOrder m 0).idxOf (2 * j + 1)) := by
  intro i j hi hj hij hp
  exact famPages m 0 rfl i j (by omega) (by omega) (by omega) (by omega) hij hp

theorem chords_not_common (m i : Nat) :
    [2 * i, 2 * i + 1] ∉ cyclicEdges (famOrder m 0) ∧ [2 * i + 1, 2 * i] ∉ cyclicEdges (famOrder m 0) := by
  have h := (family_union m).2.1
  constructor
  · intro hm
    have := h _ _ hm (Or.inl rfl)
    rw [Nat.min_eq_left (by omega)] at this
    omega
  · intro hm
    have := h _ _ hm (Or.inr rfl)
    rw [Nat.min_eq_right (by omega)] at this
    omega

/-! ## Part of the promises: the simple degree -/

/-- Adjacency of distinct columns below `N` in the simple union of the cycle with edge list `E`
and the numerical path. -/
def UnionAdj (E : List (List Nat)) (N v w : Nat) : Prop :=
  w < N ∧ v ≠ w ∧ (v + 1 = w ∨ w + 1 = v ∨ [v, w] ∈ E ∨ [w, v] ∈ E)

instance (E : List (List Nat)) (N v w : Nat) : Decidable (UnionAdj E N v w) := by
  unfold UnionAdj; infer_instance

theorem cyclicNext_inj (n i j : Nat) (hi : i < n) (hj : j < n)
    (h : cyclicNext n i = cyclicNext n j) : i = j := by
  unfold cyclicNext at h
  split at h <;> split at h <;> omega

theorem mem_cyclicEdges (order : List Nat) (a b : Nat) (h : [a, b] ∈ cyclicEdges order) :
    ∃ i, ∃ hi : i < order.length, order[i] = a ∧
      order[cyclicNext order.length i]'(cyclicNext_lt hi) = b := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
  have hi' : i < order.length := by rwa [cyclicEdges_length] at hi
  refine ⟨i, hi', ?_⟩
  rw [cyclicEdges_getElem order i hi'] at he
  simp only [List.cons.injEq, and_true] at he
  exact he

/-- A column of a simple cycle has at most one successor. -/
theorem cyclic_out_unique (order : List Nat) (hnd : order.Nodup) (v w w' : Nat)
    (h : [v, w] ∈ cyclicEdges order) (h' : [v, w'] ∈ cyclicEdges order) : w = w' := by
  obtain ⟨i, hi, hv, hw⟩ := mem_cyclicEdges order v w h
  obtain ⟨j, hj, hv', hw'⟩ := mem_cyclicEdges order v w' h'
  have hij : i = j := (hnd.getElem_inj (hi := hi) (hj := hj)).1 (hv.trans hv'.symm)
  subst hij
  rw [← hw, ← hw']

/-- A column of a simple cycle has at most one predecessor. -/
theorem cyclic_in_unique (order : List Nat) (hnd : order.Nodup) (v w w' : Nat)
    (h : [w, v] ∈ cyclicEdges order) (h' : [w', v] ∈ cyclicEdges order) : w = w' := by
  obtain ⟨i, hi, hw, hv⟩ := mem_cyclicEdges order w v h
  obtain ⟨j, hj, hw', hv'⟩ := mem_cyclicEdges order w' v h'
  have hn : cyclicNext order.length i = cyclicNext order.length j :=
    (hnd.getElem_inj (hi := cyclicNext_lt hi) (hj := cyclicNext_lt hj)).1 (hv.trans hv'.symm)
  have hij := cyclicNext_inj _ _ _ hi hj hn
  subst hij
  rw [← hw, ← hw']

theorem countP_or_le (l : List Nat) (p q r : Nat → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.countP_cons]
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp_all <;> omega

theorem countP_unique_le_one (l : List Nat) (hl : l.Nodup) (p : Nat → Bool)
    (hu : ∀ a b, p a = true → p b = true → a = b) : l.countP p ≤ 1 :=
  countP_le_one_of_unique l p hl (fun a b _ _ ha hb => hu a b ha hb)

/-- **At most three neighbors.** Let a column `v < N` have at most one successor and one
predecessor in `E`, and let it be an end of the numerical path or share an edge of `E` with one of
its numerical neighbors. Then it has at most three neighbors in the simple union. -/
theorem degree_le_three (E : List (List Nat)) (N v : Nat)
    (hout : ∀ w w', [v, w] ∈ E → [v, w'] ∈ E → w = w')
    (hin : ∀ w w', [w, v] ∈ E → [w', v] ∈ E → w = w')
    (hshared : (v = 0 ∨ v + 1 = N) ∨
      ∃ p, (p + 1 = v ∨ v + 1 = p) ∧ ([v, p] ∈ E ∨ [p, v] ∈ E)) :
    (List.range N).countP (fun w => decide (UnionAdj E N v w)) ≤ 3 := by
  have hnd := List.nodup_range (n := N)
  have hO : (List.range N).countP (fun w => decide ([v, w] ∈ E)) ≤ 1 :=
    countP_unique_le_one _ hnd _ (fun a b ha hb => hout a b (of_decide_eq_true ha) (of_decide_eq_true hb))
  have hI : (List.range N).countP (fun w => decide ([w, v] ∈ E)) ≤ 1 :=
    countP_unique_le_one _ hnd _ (fun a b ha hb => hin a b (of_decide_eq_true ha) (of_decide_eq_true hb))
  have hU : (List.range N).countP (fun w => decide (v + 1 = w)) ≤ 1 :=
    countP_unique_le_one _ hnd _ (fun a b ha hb => by
      have := of_decide_eq_true ha; have := of_decide_eq_true hb; omega)
  have hD : (List.range N).countP (fun w => decide (w + 1 = v)) ≤ 1 :=
    countP_unique_le_one _ hnd _ (fun a b ha hb => by
      have := of_decide_eq_true ha; have := of_decide_eq_true hb; omega)
  have hnum : (List.range N).countP (fun w => decide (v + 1 = w ∨ w + 1 = v)) ≤
      (List.range N).countP (fun w => decide (v + 1 = w)) +
        (List.range N).countP (fun w => decide (w + 1 = v)) :=
    countP_or_le _ _ _ _ (fun x _ hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact hx)
  rcases hshared with hend | ⟨p, hp, hpe⟩
  · -- an end of the numerical path: one numerical neighbor
    have hnum1 : (List.range N).countP (fun w => decide (v + 1 = w ∨ w + 1 = v)) ≤ 1 := by
      rcases hend with rfl | hN
      · have : (List.range N).countP (fun w => decide (w + 1 = 0)) = 0 := by
          rw [List.countP_eq_zero]; intro a _; simp
        omega
      · have : (List.range N).countP (fun w => decide (v + 1 = w)) = 0 := by
          rw [List.countP_eq_zero]; intro a ha; simp only [List.mem_range] at ha; simp; omega
        omega
    have h3 : (List.range N).countP (fun w => decide (UnionAdj E N v w)) ≤
        (List.range N).countP (fun w => decide (v + 1 = w ∨ w + 1 = v)) +
          ((List.range N).countP (fun w => decide ([v, w] ∈ E)) +
            (List.range N).countP (fun w => decide ([w, v] ∈ E))) := by
      have e := countP_or_le (List.range N) (fun w => decide (UnionAdj E N v w))
        (fun w => decide (v + 1 = w ∨ w + 1 = v))
        (fun w => decide ([v, w] ∈ E ∨ [w, v] ∈ E)) (fun x _ hx => by
          simp only [decide_eq_true_eq, UnionAdj] at hx ⊢
          rcases hx.2.2 with h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h))
      have e2 := countP_or_le (List.range N) (fun w => decide ([v, w] ∈ E ∨ [w, v] ∈ E))
        (fun w => decide ([v, w] ∈ E)) (fun w => decide ([w, v] ∈ E)) (fun x _ hx => by
          simp only [decide_eq_true_eq] at hx ⊢
          exact hx)
      omega
    omega
  · -- an inner column sharing an edge with the numerical neighbor `p`
    rcases hpe with hvp | hpv
    · have e := countP_or_le (List.range N) (fun w => decide (UnionAdj E N v w))
        (fun w => decide (v + 1 = w ∨ w + 1 = v)) (fun w => decide ([w, v] ∈ E)) (fun x _ hx => by
          simp only [decide_eq_true_eq, UnionAdj] at hx ⊢
          rcases hx.2.2 with h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · have := hout x p h hvp
            subst this
            exact Or.inl (by omega)
          · exact Or.inr h)
      omega
    · have e := countP_or_le (List.range N) (fun w => decide (UnionAdj E N v w))
        (fun w => decide (v + 1 = w ∨ w + 1 = v)) (fun w => decide ([v, w] ∈ E)) (fun x _ hx => by
          simp only [decide_eq_true_eq, UnionAdj] at hx ⊢
          rcases hx.2.2 with h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
          · have := hin x p h hpv
            subst this
            exact Or.inl (by omega))
      omega

/-- **The simple union is subcubic.** Every column of the family has at most three neighbors in
the simple union of the cycle with the numerical path. -/
theorem family_degree (m v : Nat) (hv : v < 12 * m + 18) :
    (List.range (12 * m + 18)).countP
      (fun w => decide (UnionAdj (cyclicEdges (famOrder m 0)) (12 * m + 18) v w)) ≤ 3 := by
  have hnd : (famOrder m 0).Nodup := (family_weights m).1.nodup_iff.2 List.nodup_range
  apply degree_le_three
  · exact cyclic_out_unique _ hnd v
  · exact cyclic_in_unique _ hnd v
  · have hcov := (family_union m).2.2
    by_cases hend : v = 0 ∨ v + 1 = 12 * m + 18
    · exact Or.inl hend
    · right
      have hpar : ∃ i, v = 2 * i ∨ v = 2 * i + 1 := ⟨v / 2, by omega⟩
      rcases hpar with ⟨i, hi | hi⟩
      · -- `v = 2i` with `i ≥ 1`: the partner is `v - 1`
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        refine ⟨2 * j + 1, Or.inl (by omega), ?_⟩
        rcases hcov j (by omega) with h | h
        · right; rw [hi, show 2 * (j + 1) = 2 * j + 2 by omega]; exact h
        · left; rw [hi, show 2 * (j + 1) = 2 * j + 2 by omega]; exact h
      · -- `v = 2i + 1`: the partner is `v + 1`
        refine ⟨2 * i + 2, Or.inr (by omega), ?_⟩
        rcases hcov i (by omega) with h | h
        · left; rw [hi]; exact h
        · right; rw [hi]; exact h

end OpenNotebook.PinFamily
