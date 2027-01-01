import OpenNotebook.Instances
import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# The blocks `B` and `H` of the pinned family (Note 13, *A family on 12r+6 columns*)

For a selector path `p` on the local columns `0, …, k - 1`, bit `j` of a mask selects the internal
edge from `p_j` to `p_{j+1}`, of weight `2^{p_j} + 2^{p_{j+1}}`. With numerical and selector input
state `(c, l)` and output `(d, b)` the internal weight must satisfy
`w + c + l + 2^{k-1} b = T_k + 2^k d`, where `T_k = 2(2^k - 1)/3`.

* `tableB`: for `B = (0, 9, 10, 7, 8, 5, 6, 3, 4, 1, 2, 11)` the complete nonempty rows are
  `00 → 00` with the masks `390, 1560`, and `01 → 01`, `10 → 01` with the mask `97`;
* `tableH`: for `H = (0, 5, 6, 3, 4, 1, 2, 15, 16, 13, 14, 11, 12, 9, 10, 7, 8, 17)` the only
  nonempty row is `00 → 00` with the masks `24984, 99864`. The `2^17` masks are not enumerated:
  the sum splits at the numerical gap between columns `6` and `7` (`H_split`, by `split_gap`),
  and the two halves are enumerated separately;
* `retained_B`, `retained_H`: the outgoing selector bits of the local columns `2, 4, 8, 10` of `B`
  and `8, 10, 14, 16` of `H` are `0101` and `1010` on the two masks of the `00` row, and `0000`
  on the mask `97`;
* `closedB`: the 12-column cycle `B`, closed by the edge from `11` to `0`, has exactly three
  witnesses, whose bits at the columns `2, 4` are `01, 10, 00`.
-/

namespace OpenNotebook.PinBlocks

open OpenNotebook

/-- The weights of the internal edges of a selector path. -/
def edgeWeights (p : List Nat) : List Nat := p.zipWith (fun a b => 2 ^ a + 2 ^ b) p.tail

/-- The weight of the edges selected by a list of bits. -/
def selWeight : List Nat → List Bool → Nat
  | w :: ws, b :: bs => (if b then w else 0) + selWeight ws bs
  | _, _ => 0

/-- The `n` low bits of a mask, bit `j` first. -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, m => (m % 2 == 1) :: bitsOf n (m / 2)

/-- The alternating target `T_k = 2(2^k - 1)/3`. -/
def target (k : Nat) : Nat := 2 * (2 ^ k - 1) / 3

/-- The internal weight condition with input `(c, l)` and output `(d, b)`. -/
def Internal (p : List Nat) (c l d b : Bool) (bits : List Bool) : Prop :=
  selWeight (edgeWeights p) bits + c.toNat + l.toNat + 2 ^ (p.length - 1) * b.toNat =
    target p.length + 2 ^ p.length * d.toNat

instance (p : List Nat) (c l d b : Bool) (bits : List Bool) :
    Decidable (Internal p c l d b bits) := by
  unfold Internal; infer_instance

/-- The selector bit leaving local column `v` along the path `p`. -/
def outBit (p : List Nat) (bits : List Bool) (v : Nat) : Bool := bits.getD (p.idxOf v) false

def pathB : List Nat := [0, 9, 10, 7, 8, 5, 6, 3, 4, 1, 2, 11]

def pathH : List Nat := [0, 5, 6, 3, 4, 1, 2, 15, 16, 13, 14, 11, 12, 9, 10, 7, 8, 17]

/-! ## The block `B` -/

/-- **The table of `B`.** -/
theorem tableB : ∀ bits, bits.length = 11 → ∀ c l d b : Bool, Internal pathB c l d b bits ↔
    ((c = false ∧ l = false ∧ d = false ∧ b = false) ∧
      (bits = bitsOf 11 390 ∨ bits = bitsOf 11 1560)) ∨
    ((c = false ∧ l = true ∧ d = false ∧ b = true) ∧ bits = bitsOf 11 97) ∨
    ((c = true ∧ l = false ∧ d = false ∧ b = true) ∧ bits = bitsOf 11 97) := by
  have h : ∀ bits ∈ allBoolLists 11, ∀ c l d b : Bool, Internal pathB c l d b bits ↔
      ((c = false ∧ l = false ∧ d = false ∧ b = false) ∧
        (bits = bitsOf 11 390 ∨ bits = bitsOf 11 1560)) ∨
      ((c = false ∧ l = true ∧ d = false ∧ b = true) ∧ bits = bitsOf 11 97) ∨
      ((c = true ∧ l = false ∧ d = false ∧ b = true) ∧ bits = bitsOf 11 97) := by
    set_option synthInstance.maxSize 2048 in decide +kernel
  intro bits hb
  exact h bits ((mem_allBoolLists 11 bits).2 hb)

/-- The retained labels of `B` at the local columns `2, 4, 8, 10`. -/
theorem retained_B :
    [2, 4, 8, 10].map (outBit pathB (bitsOf 11 390)) = [false, true, false, true] ∧
    [2, 4, 8, 10].map (outBit pathB (bitsOf 11 1560)) = [true, false, true, false] ∧
    [2, 4, 8, 10].map (outBit pathB (bitsOf 11 97)) = [false, false, false, false] ∧
    [2, 4, 8, 10].all (fun v => decide (pathB.idxOf v + 1 < pathB.length)) = true := by
  decide

/-- **The cycle `B` closed alone.** With the closing edge from `11` to `0` selected by `z`, the
witnesses are the masks `390, 1560` with `z = 0` and `97` with `z = 1`; their selector bits at the
columns `2, 4` are `01, 10, 00`. -/
theorem closedB : ∀ bits, bits.length = 11 → ∀ z : Bool,
    selWeight (edgeWeights pathB) bits + z.toNat * (2 ^ 11 + 2 ^ 0) = target 12 ↔
      (z = false ∧ (bits = bitsOf 11 390 ∨ bits = bitsOf 11 1560)) ∨
      (z = true ∧ bits = bitsOf 11 97) := by
  have h : ∀ bits ∈ allBoolLists 11, ∀ z : Bool,
      selWeight (edgeWeights pathB) bits + z.toNat * (2 ^ 11 + 2 ^ 0) = target 12 ↔
        (z = false ∧ (bits = bitsOf 11 390 ∨ bits = bitsOf 11 1560)) ∨
        (z = true ∧ bits = bitsOf 11 97) := by
    decide +kernel
  intro bits hb
  exact h bits ((mem_allBoolLists 11 bits).2 hb)

theorem closedB_pins :
    [2, 4].map (outBit pathB (bitsOf 11 390)) = [false, true] ∧
    [2, 4].map (outBit pathB (bitsOf 11 1560)) = [true, false] ∧
    [2, 4].map (outBit pathB (bitsOf 11 97)) = [false, false] := by
  decide

/-! ## The block `H`, split at a numerical gap -/

def wLow : List Nat := [33, 96, 72, 24, 18, 6]
def wHigh : List Nat := [768, 576, 192, 144, 48, 36, 12, 9, 3, 1026]

theorem edgeWeights_H : edgeWeights pathH = wLow ++ 32772 :: wHigh.map (fun w => 128 * w) := by
  decide

theorem selWeight_append (ws vs : List Nat) (xs ys : List Bool) (h : xs.length = ws.length) :
    selWeight (ws ++ vs) (xs ++ ys) = selWeight ws xs + selWeight vs ys := by
  induction ws generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [selWeight]
    | cons _ _ => simp at h
  | cons w ws ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [List.cons_append, selWeight, List.length_cons] at h ⊢
      rw [ih xs (by omega)]
      omega

theorem selWeight_map_mul (ws : List Nat) (xs : List Bool) (k : Nat) :
    selWeight (ws.map (fun w => k * w)) xs = k * selWeight ws xs := by
  induction ws generalizing xs with
  | nil => cases xs <;> simp [selWeight]
  | cons w ws ih =>
    cases xs with
    | nil => simp [selWeight]
    | cons x xs =>
      simp only [List.map_cons, selWeight, ih, Nat.mul_add]
      cases x <;> simp

theorem selWeight_le (ws : List Nat) (xs : List Bool) : selWeight ws xs ≤ ws.sum := by
  induction ws generalizing xs with
  | nil => cases xs <;> simp [selWeight]
  | cons w ws ih =>
    cases xs with
    | nil => simp [selWeight]
    | cons x xs =>
      simp only [selWeight, List.sum_cons]
      have := ih xs
      cases x <;> simp <;> omega

/-- The low half: columns `0, …, 6`, with the low end of the edge from `2` to `15`. -/
def LowEq (lo : List Bool) (x c l q : Bool) : Prop :=
  selWeight wLow lo + 4 * x.toNat + c.toNat + l.toNat = 42 + 128 * q.toNat

/-- The high half: columns `7, …, 17`, scaled by `2^7`, with the carry `q` across the gap. -/
def HighEq (hi : List Bool) (x q b d : Bool) : Prop :=
  q.toNat + 256 * x.toNat + selWeight wHigh hi + 1024 * b.toNat = 1365 + 2048 * d.toNat

instance (lo : List Bool) (x c l q : Bool) : Decidable (LowEq lo x c l q) := by
  unfold LowEq; infer_instance

instance (hi : List Bool) (x q b d : Bool) : Decidable (HighEq hi x q b d) := by
  unfold HighEq; infer_instance

/-- **The gap split.** One binary carry crosses the gap between the columns `6` and `7`. -/
theorem H_split (lo : List Bool) (x : Bool) (hi : List Bool) (hlo : lo.length = 6)
    (c l d b : Bool) :
    Internal pathH c l d b (lo ++ x :: hi) ↔ ∃ q : Bool, LowEq lo x c l q ∧ HighEq hi x q b d := by
  unfold Internal LowEq HighEq
  have hlen : pathH.length = 18 := rfl
  have ht : target 18 = 42 + 2 ^ 7 * 1365 := by decide
  rw [edgeWeights_H, selWeight_append _ _ _ _ (by rw [hlo]; rfl), hlen, ht]
  simp only [selWeight, selWeight_map_mul]
  have hb := selWeight_le wLow lo
  have hs : wLow.sum = 249 := rfl
  have key := Instances.split_gap 7 (selWeight wLow lo + 4 * x.toNat + c.toNat + l.toNat)
    (256 * x.toNat + selWeight wHigh hi + 1024 * b.toNat) 42 (1365 + 2048 * d.toNat)
    (by decide) (by have := Bool.toNat_le x; have := Bool.toNat_le c; have := Bool.toNat_le l
                    show _ < 256; omega)
  have hx : (if x = true then 32772 else 0) = 32772 * x.toNat := by cases x <;> rfl
  rw [hx]
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := key.1 (by simp only [Nat.reducePow] at h ⊢; omega)
    exact ⟨q, h1, by omega⟩
  · rintro ⟨q, h1, h2⟩
    have := key.2 ⟨q, h1, by omega⟩
    simp only [Nat.reducePow] at this ⊢
    omega

def lowList : List (List Bool × Bool × Bool × Bool × Bool) :=
  [([false, true, true, false, false, false], false, true, true, true),
    ([false, false, false, true, true, false], false, false, false, false)]

def highList : List (List Bool × Bool × Bool × Bool × Bool) :=
  [([false, false, false, false, true, true, false, false, false, false], true, true, true, false),
    ([true, true, false, false, false, false, true, true, false, false], false, false, false, false),
    ([false, false, true, true, false, false, false, false, true, true], false, false, false, false),
    ([true, false, true, true, false, false, false, false, true, true], true, false, true, true)]

theorem lowTable : ∀ lo ∈ allBoolLists 6, ∀ x c l q : Bool,
    LowEq lo x c l q ↔ (lo, x, c, l, q) ∈ lowList := by
  decide +kernel

theorem highTable : ∀ hi ∈ allBoolLists 10, ∀ x q b d : Bool,
    HighEq hi x q b d ↔ (hi, x, q, b, d) ∈ highList := by
  decide +kernel

/-- Compatible halves: the same bit on the edge from `2` to `15` and the same carry. -/
theorem combine : ∀ e₁ ∈ lowList, ∀ e₂ ∈ highList,
    e₁.2.1 = e₂.2.1 → e₁.2.2.2.2 = e₂.2.2.1 →
      (e₁.2.2.1 = false ∧ e₁.2.2.2.1 = false ∧ e₂.2.2.2.2 = false ∧ e₂.2.2.2.1 = false) ∧
      (e₁.1 ++ e₁.2.1 :: e₂.1 = bitsOf 17 24984 ∨ e₁.1 ++ e₁.2.1 :: e₂.1 = bitsOf 17 99864) := by
  decide

/-- **The table of `H`.** -/
theorem tableH : ∀ bits, bits.length = 17 → ∀ c l d b : Bool, Internal pathH c l d b bits ↔
    (c = false ∧ l = false ∧ d = false ∧ b = false) ∧
      (bits = bitsOf 17 24984 ∨ bits = bitsOf 17 99864) := by
  intro bits hb c l d b
  obtain ⟨lo, x, hi, rfl, hlo, hhi⟩ : ∃ lo x hi, bits = lo ++ x :: hi ∧ lo.length = 6 ∧
      hi.length = 10 := by
    refine ⟨bits.take 6, bits.getD 6 false, bits.drop 7, ?_, by simp [hb], by simp [hb]⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    conv => lhs; rw [← List.take_append_drop 6 bits]
    congr 1
    rw [List.drop_eq_getElem_cons (by omega)]
  rw [H_split lo x hi hlo]
  constructor
  · rintro ⟨q, h1, h2⟩
    have m₁ := (lowTable lo ((mem_allBoolLists 6 lo).2 hlo) x c l q).1 h1
    have m₂ := (highTable hi ((mem_allBoolLists 10 hi).2 hhi) x q b d).1 h2
    exact combine _ m₁ _ m₂ rfl rfl
  · rintro ⟨⟨rfl, rfl, rfl, rfl⟩, h | h⟩
    · rw [← H_split lo x hi hlo, h]
      decide
    · rw [← H_split lo x hi hlo, h]
      decide

/-- The retained labels of `H` at the local columns `8, 10, 14, 16`. -/
theorem retained_H :
    [8, 10, 14, 16].map (outBit pathH (bitsOf 17 24984)) = [false, true, false, true] ∧
    [8, 10, 14, 16].map (outBit pathH (bitsOf 17 99864)) = [true, false, true, false] ∧
    [8, 10, 14, 16].all (fun v => decide (pathH.idxOf v + 1 < pathH.length)) = true := by
  decide

end OpenNotebook.PinBlocks
