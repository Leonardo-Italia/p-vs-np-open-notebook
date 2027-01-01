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
  choices and `f = (|0101⟩ + |1010⟩)^{⊗ r}`.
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

end OpenNotebook.PinFamily
