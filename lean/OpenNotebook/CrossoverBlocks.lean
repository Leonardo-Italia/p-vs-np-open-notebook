import OpenNotebook.BipartiteBlocks
import OpenNotebook.DualRankCount

set_option autoImplicit false
set_option warningAsError true

/-!
# The crossover and straight blocks of Notes 09 and 11

A block with selection path `p = (p₀, …, p_{n-1})` has selection bits `q₀, …, q_n`, with the two
terminals `q₀ = l` and `q_n = r`, incoming carry `c` and outgoing carry `d`. It accepts when
`c + Σ_j (q_j + q_{j+1}) 2^{p_j} = U + 2^n d`, where `U` is the alternating target whose least
significant bit is the phase `s`. `blockCount` counts the internal words `q₁ … q_{n-1}`.

The tables are checked by kernel evaluation of `subsetCount`, a pruned recursion that
`subsetCount_eq` proves equal to the exhaustive count. The disk embeddings and the global
planarization are not formalized.
-/

namespace OpenNotebook

/-- `Σ_j (q_j + q_{j+1}) 2^{p_j}`. -/
def portSum : List Nat → List Bool → Nat
  | a :: p, q₀ :: q₁ :: q => (q₀.toNat + q₁.toNat) * 2 ^ a + portSum p (q₁ :: q)
  | _, _ => 0

/-- The alternating target on `n` columns whose least significant bit is `s`. -/
def alternatingTarget (s : Bool) (n : Nat) : Nat :=
  ((List.range n).map (fun i => (s ^^ (i % 2 == 1)).toNat * 2 ^ i)).sum

def blockAccepts (p : List Nat) (U : Nat) (c d l r : Bool) (x : List Bool) : Bool :=
  c.toNat + portSum p (l :: (x ++ [r])) == U + 2 ^ p.length * d.toNat

/-- The number of internal selection words accepted with the given boundary setting. -/
def blockCount (p : List Nat) (U : Nat) (c d l r : Bool) : Nat :=
  (allBoolLists (p.length - 1)).countP (blockAccepts p U c d l r)

/-! ## Terminal and internal contributions -/

/-- Each terminal contributes its endpoint, each internal bit both endpoints of its edge. -/
theorem portSum_eq (a : Nat) (rest : List Nat) (x : List Bool) (l r : Bool)
    (hx : x.length = rest.length) :
    portSum (a :: rest) (l :: (x ++ [r])) =
      l.toNat * 2 ^ a + r.toNat * 2 ^ ((a :: rest).getLastD 0) +
        selectedSum x (pathWeights (a :: rest)) := by
  induction rest generalizing a x l with
  | nil =>
    cases x with
    | nil => simp [portSum, selectedSum, pathWeights]; grind
    | cons _ _ => simp at hx
  | cons b rest ih =>
    cases x with
    | nil => simp at hx
    | cons y x =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
      have step := ih b x y hx
      simp only [List.cons_append, portSum] at step ⊢
      rw [step]
      simp only [selectedSum, pathWeights, List.tail_cons, List.zipWith_cons_cons, List.sum_cons,
        List.getLastD_cons] at ⊢
      cases y <;> simp <;> grind

/-! ## A pruned count of subset sums -/

/-- Count the selections of `ws` with sum `T`, pruning targets above the remaining total. -/
def subsetCount : List Nat → Nat → Nat
  | [], T => if T = 0 then 1 else 0
  | w :: ws, T =>
    if ws.sum + w < T then 0
    else subsetCount ws T + if w ≤ T then subsetCount ws (T - w) else 0

theorem selectedSum_nil_left (ws : List Nat) : selectedSum [] ws = 0 := by
  simp [selectedSum]

theorem selectedSum_cons (b : Bool) (x : List Bool) (w : Nat) (ws : List Nat) :
    selectedSum (b :: x) (w :: ws) = b.toNat * w + selectedSum x ws := by
  simp [selectedSum, List.zipWith_cons_cons]

theorem selectedSum_le (x : List Bool) (ws : List Nat) : selectedSum x ws ≤ ws.sum := by
  induction ws generalizing x with
  | nil => simp [selectedSum]
  | cons w ws ih =>
    cases x with
    | nil => simp [selectedSum]
    | cons b x =>
      rw [selectedSum_cons, List.sum_cons]
      have := ih x
      cases b <;> simp <;> omega

/-- **The pruned recursion is exact.** -/
theorem subsetCount_eq (ws : List Nat) (T : Nat) :
    subsetCount ws T = (allBoolLists ws.length).countP (fun x => selectedSum x ws == T) := by
  induction ws generalizing T with
  | nil =>
    simp only [subsetCount, List.length_nil, allBoolLists, List.countP_cons, List.countP_nil,
      selectedSum_nil_left]
    by_cases h : T = 0
    · subst h; rfl
    · simp [h, Ne.symm h]
  | cons w ws ih =>
    simp only [subsetCount, List.length_cons]
    by_cases hp : ws.sum + w < T
    · simp only [hp, ↓reduceIte]
      symm
      rw [List.countP_eq_zero]
      intro x _
      have := selectedSum_le x (w :: ws)
      simp only [List.sum_cons] at this
      simp only [beq_iff_eq]
      omega
    · simp only [hp, ↓reduceIte]
      rw [countP_allBoolLists_succ]
      have h0 : (allBoolLists ws.length).countP (fun l => selectedSum (false :: l) (w :: ws) == T) =
          subsetCount ws T := by
        rw [ih]
        apply List.countP_congr
        intro x _
        simp [selectedSum_cons]
      rw [h0]
      congr 1
      by_cases hw : w ≤ T
      · simp only [hw, ↓reduceIte, ih]
        apply List.countP_congr
        intro x _
        simp only [selectedSum_cons, Bool.toNat_true, Nat.one_mul, beq_iff_eq]
        omega
      · simp only [hw, ↓reduceIte]
        symm
        rw [List.countP_eq_zero]
        intro x _
        simp only [selectedSum_cons, Bool.toNat_true, Nat.one_mul, beq_iff_eq]
        omega

/-- The block count through the pruned recursion. -/
def fastCount : List Nat → Nat → Bool → Bool → Bool → Bool → Nat
  | [], _, _, _, _, _ => 0
  | a :: rest, U, c, d, l, r =>
    if c.toNat + l.toNat * 2 ^ a + r.toNat * 2 ^ ((a :: rest).getLastD 0) ≤
        U + 2 ^ (rest.length + 1) * d.toNat then
      subsetCount (pathWeights (a :: rest)) (U + 2 ^ (rest.length + 1) * d.toNat -
        (c.toNat + l.toNat * 2 ^ a + r.toNat * 2 ^ ((a :: rest).getLastD 0)))
    else 0

theorem length_pathWeights (a : Nat) (rest : List Nat) :
    (pathWeights (a :: rest)).length = rest.length := by
  simp [pathWeights]

theorem blockCount_eq_fast (p : List Nat) (hp : p ≠ []) (U : Nat) (c d l r : Bool) :
    blockCount p U c d l r = fastCount p U c d l r := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a rest =>
    unfold blockCount fastCount
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hcongr : (allBoolLists rest.length).countP (blockAccepts (a :: rest) U c d l r) =
        (allBoolLists (pathWeights (a :: rest)).length).countP (fun x =>
          (c.toNat + l.toNat * 2 ^ a + r.toNat * 2 ^ ((a :: rest).getLastD 0)) +
            selectedSum x (pathWeights (a :: rest)) == U + 2 ^ (rest.length + 1) * d.toNat) := by
      rw [length_pathWeights]
      apply List.countP_congr
      intro x hx
      rw [mem_allBoolLists] at hx
      simp only [blockAccepts, portSum_eq a rest x l r hx, List.length_cons, beq_iff_eq]
      omega
    rw [hcongr]
    split
    · rw [subsetCount_eq]
      apply List.countP_congr
      intro x _
      simp only [beq_iff_eq]
      omega
    · rw [List.countP_eq_zero]
      intro x _
      simp only [beq_iff_eq]
      omega

/-! ## The seven templates of Note 09 -/

def evenTransparent : List Nat := [3, 1, 0, 2, 7, 5, 4, 6]
def oddTransparent : List Nat := [1, 2, 3, 7, 6, 5, 4, 9, 0, 10, 8]
def planarCrossing : List Nat := [1, 2, 6, 7, 0, 8, 5, 3, 11, 4, 10, 9]
def oddAlignedPin : List Nat := [3, 0, 1, 2, 5, 6, 4]
def oddOpposedPin : List Nat := [1, 0, 3, 4, 2, 5, 8, 7, 6]
def evenAlignedPin : List Nat := [1, 3, 2, 4, 0, 5, 6, 9, 8, 7]
def evenOpposedPin : List Nat := [1, 0, 3, 4, 2, 6, 5, 8, 9, 7]

theorem alternatingTarget_twelve : alternatingTarget false 12 = 2730 := by decide
theorem alternatingTarget_eighteen : alternatingTarget false 18 = 174762 := by decide

/-- A transparent block in phase `s`: exactly the settings `(c, l, c, l)`, one completion each. -/
def Transparent (p : List Nat) : Prop :=
  ∀ s c d l r : Bool, blockCount p (alternatingTarget s p.length) c d l r =
    if d = c ∧ r = l then 1 else 0

/-- A pin with carry `k` in phase zero: transparent, and the carry equals `k` in phase zero and
`¬k` in phase one. -/
def Pin (p : List Nat) (k : Bool) : Prop :=
  ∀ s c d l r : Bool, blockCount p (alternatingTarget s p.length) c d l r =
    if d = c ∧ r = l ∧ c = (k ^^ s) then 1 else 0

theorem evenTransparent_table : Transparent evenTransparent := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

theorem oddTransparent_table : Transparent oddTransparent := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

theorem planarCrossing_table : Transparent planarCrossing := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

theorem oddAlignedPin_table : Pin oddAlignedPin false := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

theorem oddOpposedPin_table : Pin oddOpposedPin true := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

theorem evenAlignedPin_table : Pin evenAlignedPin false := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

theorem evenOpposedPin_table : Pin evenOpposedPin true := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

/-- Reads a word `q₀ … q_n` written as a string of `0` and `1`. -/
def bitsOf (w : String) : List Bool := w.toList.map (· == '1')

/-- The four accepted selection words of the planar crossing in phase zero, for
`(c, b) = (0,0), (0,1), (1,0), (1,1)`. -/
theorem planarCrossing_words :
    (0 + portSum planarCrossing (bitsOf "0000111010000") = 2730 + 4096 * 0) ∧
    (0 + portSum planarCrossing (bitsOf "1100111000011") = 2730 + 4096 * 0) ∧
    (1 + portSum planarCrossing (bitsOf "0000100011110") = 2730 + 4096 * 1) ∧
    (1 + portSum planarCrossing (bitsOf "1101101111011") = 2730 + 4096 * 1) := by
  decide

/-! ## The bipartite crossover and pins of Note 11 -/

def bipartiteCrossing : List Nat := [14, 17, 16, 5, 10, 9, 6, 7, 8, 15, 12, 13, 0, 11, 4, 3, 2, 1]
def bipartiteZeroPin : List Nat := [2, 3, 4, 1, 8, 7, 10, 9, 0, 11, 6, 5]
def bipartiteOnePin : List Nat := [2, 7, 8, 1, 0, 11, 4, 5, 10, 9, 6, 3]

/-- The three paths alternate in index parity. -/
theorem bipartite_alternate :
    Alternates bipartiteCrossing = true ∧ Alternates bipartiteZeroPin = true ∧
      Alternates bipartiteOnePin = true := by decide

theorem bipartiteCrossing_table : Transparent bipartiteCrossing := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

theorem bipartiteZeroPin_table : Pin bipartiteZeroPin false := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

theorem bipartiteOnePin_table : Pin bipartiteOnePin true := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

/-- The four accepted selection words of the bipartite crossing in phase zero. -/
theorem bipartiteCrossing_words :
    (0 + portSum bipartiteCrossing (bitsOf "0100011110011111000") = 174762 + 2 ^ 18 * 0) ∧
    (0 + portSum bipartiteCrossing (bitsOf "1001000011111100011") = 174762 + 2 ^ 18 * 0) ∧
    (1 + portSum bipartiteCrossing (bitsOf "0110000011111011000") = 174762 + 2 ^ 18 * 1) ∧
    (1 + portSum bipartiteCrossing (bitsOf "1111011110001000011") = 174762 + 2 ^ 18 * 1) := by
  decide

/-- The two highest relative columns are not consecutive in the selection path, in either
direction, so the largest pair never occurs as a weight. -/
def TopNotAdjacent (p : List Nat) : Prop :=
  ∀ e ∈ List.zip p p.tail, e ≠ (p.length - 2, p.length - 1) ∧ e ≠ (p.length - 1, p.length - 2)

/-- The suffixes of Note 09 and the final zero pin of Note 11 avoid the top pair. -/
theorem suffixes_top_not_adjacent :
    TopNotAdjacent evenTransparent ∧ TopNotAdjacent oddTransparent ∧
      TopNotAdjacent bipartiteZeroPin := by
  unfold TopNotAdjacent
  decide

end OpenNotebook
