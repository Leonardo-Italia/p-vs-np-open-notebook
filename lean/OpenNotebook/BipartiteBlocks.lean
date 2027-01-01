import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# The local blocks of the bipartite reduction (Note 10)

A block has `n` consecutive columns with the alternating local target `Σ_{i odd} 2^i`, an
incoming carry `c` and an outgoing carry `d`. A selection path inside the block contributes
`2^u + 2^w` for each internal edge `{u, w}`, and each terminal edge contributes only the bit of
its endpoint inside the block. The block accepts when `c + Σ = target + 2^n d`.

The tables of the pin, the swap and the odd inverter are checked by kernel evaluation over all
boundary settings and internal selections. `pathWeights_mod_three` and `block_congruence` give
the mod-three condition of the note for any path alternating in parity. The global compiler of
Note 10 is not formalized.
-/

namespace OpenNotebook

/-- Internal edge weights along a path. -/
def pathWeights (p : List Nat) : List Nat := List.zipWith (fun a b => 2 ^ a + 2 ^ b) p p.tail

/-- The alternating local target on `n` columns, least significant bit zero. -/
def localTarget (n : Nat) : Nat := ((List.range n).filter (fun i => i % 2 = 1)).map (2 ^ ·) |>.sum

def selectedSum (x : List Bool) (ws : List Nat) : Nat :=
  (List.zipWith (fun b w => b.toNat * w) x ws).sum

/-- Consecutive entries have opposite parity. -/
def Alternates : List Nat → Bool
  | a :: b :: rest => (a % 2 != b % 2) && Alternates (b :: rest)
  | _ => true

def pinPath : List Nat := [2, 1, 4, 3, 6, 7, 10, 9, 8, 11, 0, 5]
def swapP : List Nat := [2, 1, 4, 3, 10, 9]
def swapQ : List Nat := [6, 7, 8, 11, 0, 5]
def inverterPath : List Nat := [2, 5, 6, 1, 8, 3, 0, 7, 4]

theorem localTarget_twelve : localTarget 12 = 2730 := by decide
theorem localTarget_nine : localTarget 9 = 170 := by decide

/-- The pin and swap paths alternate in parity, from an even to an odd column. -/
theorem blocks_alternate :
    Alternates pinPath = true ∧ Alternates swapP = true ∧ Alternates swapQ = true ∧
      Alternates inverterPath = true := by decide

/-- **Pin.** Only `c = d = 0` with equal terminal bits is accepted, with one internal
completion each. -/
theorem pin_table (c d l r : Bool) :
    (allBoolLists 11).countP (fun x => c.toNat + l.toNat * 2 ^ 2 + r.toNat * 2 ^ 5 +
        selectedSum x (pathWeights pinPath) == 2730 + 4096 * d.toNat) =
      if c = false ∧ d = false ∧ l = r then 1 else 0 := by
  revert c d l r
  decide +kernel

/-- **Swap.** Only `c = d = 0` with `l_P = r_Q` and `l_Q = r_P` is accepted, with one internal
completion each. -/
theorem swap_table (c d lP rP lQ rQ : Bool) :
    (allBoolLists 10).countP (fun x => c.toNat + lP.toNat * 2 ^ 2 + rP.toNat * 2 ^ 9 +
        lQ.toNat * 2 ^ 6 + rQ.toNat * 2 ^ 5 +
        selectedSum x (pathWeights swapP ++ pathWeights swapQ) == 2730 + 4096 * d.toNat) =
      if c = false ∧ d = false ∧ lP = rQ ∧ lQ = rP then 1 else 0 := by
  revert c d lP rP lQ rQ
  decide +kernel

/-- **Odd inverter.** Exactly the settings `d = ¬c` and `r = ¬l` are accepted, with one
internal completion each. -/
theorem inverter_table (c d l r : Bool) :
    (allBoolLists 8).countP (fun x => c.toNat + l.toNat * 2 ^ 2 + r.toNat * 2 ^ 4 +
        selectedSum x (pathWeights inverterPath) == 170 + 512 * d.toNat) =
      if d = !c ∧ r = !l then 1 else 0 := by
  revert c d l r
  decide +kernel

/-! ## The mod-three condition -/

theorem two_pow_mod_three (k : Nat) : (2 ^ k : Int) % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    split at ih <;> split <;> omega

theorem two_pow_mod_three_nat (k : Nat) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    split at ih <;> split <;> omega

/-- Weights joining opposite parities are divisible by three. -/
theorem weight_mod_three (a b : Nat) (h : a % 2 ≠ b % 2) : ((2 ^ a + 2 ^ b : Nat) : Int) % 3 = 0 := by
  have ha := two_pow_mod_three a
  have hb := two_pow_mod_three b
  push_cast
  split at ha <;> split at hb <;> omega

theorem pathWeights_mod_three (p : List Nat) (hp : Alternates p = true) (x : List Bool) :
    ((selectedSum x (pathWeights p) : Nat) : Int) % 3 = 0 := by
  induction p generalizing x with
  | nil => simp [selectedSum, pathWeights]
  | cons a rest ih =>
    cases rest with
    | nil => simp [selectedSum, pathWeights]
    | cons b rest' =>
      simp only [Alternates, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
      cases x with
      | nil => simp [selectedSum]
      | cons y x =>
        have tail := ih hp.2 x
        have w := weight_mod_three a b hp.1
        simp only [selectedSum, pathWeights, List.tail_cons, List.zipWith_cons_cons,
          List.sum_cons] at tail w ⊢
        push_cast at tail w ⊢
        cases y
        · simp only [Bool.toNat_false, Int.natCast_zero, Int.zero_mul, Int.zero_add] at ⊢
          exact tail
        · simp only [Bool.toNat_true, Int.natCast_one, Int.one_mul] at ⊢
          omega

/-- **The mod-three congruence.** For a block with one path alternating in parity from column
`p₀` to column `p_last`, acceptance implies
`c + (-1)^{p₀} l + (-1)^{p_last} r ≡ U + (-1)^n d (mod 3)`, written with the residues of the
powers of two. -/
theorem block_congruence (p : List Nat) (hp : Alternates p = true) (n U : Nat) (c d l r : Bool)
    (x : List Bool)
    (accept : c.toNat + l.toNat * 2 ^ (p.headD 0) + r.toNat * 2 ^ (p.getLastD 0) +
      selectedSum x (pathWeights p) = U + 2 ^ n * d.toNat) :
    ((c.toNat : Int) + l.toNat * (2 ^ (p.headD 0) % 3) + r.toNat * (2 ^ (p.getLastD 0) % 3)) % 3 =
      ((U : Int) + (2 ^ n % 3) * d.toNat) % 3 := by
  have inner := pathWeights_mod_three p hp x
  have e : ((c.toNat + l.toNat * 2 ^ (p.headD 0) + r.toNat * 2 ^ (p.getLastD 0) +
      selectedSum x (pathWeights p) : Nat) : Int) = ((U + 2 ^ n * d.toNat : Nat) : Int) :=
    congrArg _ accept
  push_cast at e
  generalize ((selectedSum x (pathWeights p) : Nat) : Int) = S at e inner
  generalize (2 : Int) ^ (p.headD 0) = A at e ⊢
  generalize (2 : Int) ^ (p.getLastD 0) = B at e ⊢
  generalize (2 : Int) ^ n = N at e ⊢
  cases l <;> cases r <;> cases d <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Int.natCast_zero, Int.natCast_one,
      Int.zero_mul, Int.one_mul, Int.mul_zero, Int.mul_one, Int.add_zero] at e ⊢ <;> omega

theorem two_pow_mod_three_cases (k : Nat) :
    ((2 : Int) ^ k % 3 = 1 ∧ k % 2 = 0) ∨ ((2 : Int) ^ k % 3 = 2 ∧ k % 2 = 1) := by
  have h := two_pow_mod_three k
  split at h
  · exact Or.inl ⟨h, by assumption⟩
  · exact Or.inr ⟨h, by omega⟩

/-- Along a path alternating in parity, the last entry has the parity of the first plus the
number of steps. -/
theorem alternates_parity (a : Nat) (rest : List Nat) (h : Alternates (a :: rest) = true) :
    ((a :: rest).getLastD 0 + a + rest.length) % 2 = 0 := by
  induction rest generalizing a with
  | nil => simp only [List.getLastD_cons, List.getLastD_nil, List.length_nil]; omega
  | cons b rest ih =>
    simp only [Alternates, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have := ih b h.2
    simp only [List.getLastD_cons, List.length_cons] at this ⊢
    omega

/-- **Transmission is forced by length.** Suppose a one-path block alternating in parity accepts
every setting in which the outgoing carry is the incoming carry, possibly inverted by `α`, and
the right terminal bit is the left one, possibly inverted by `β`. Then both bits are preserved
at even length and both are inverted at odd length. -/
theorem transmission_forced (p : List Nat) (hp : Alternates p = true) (hne : p ≠ []) (U : Nat)
    (α β : Bool)
    (acc : ∀ c l : Bool, ∃ x, c.toNat + l.toNat * 2 ^ (p.headD 0) +
      (l ^^ β).toNat * 2 ^ (p.getLastD 0) + selectedSum x (pathWeights p) =
        U + 2 ^ p.length * (c ^^ α).toNat) :
    (α = true ↔ p.length % 2 = 1) ∧ (β = true ↔ p.length % 2 = 1) := by
  have key : ∀ c l : Bool, ((c.toNat : Int) + l.toNat * (2 ^ (p.headD 0) % 3) +
      (l ^^ β).toNat * (2 ^ (p.getLastD 0) % 3)) % 3 =
        ((U : Int) + (2 ^ p.length % 3) * (c ^^ α).toNat) % 3 := fun c l => by
    obtain ⟨x, hx⟩ := acc c l
    exact block_congruence p hp p.length U c (c ^^ α) l (l ^^ β) x hx
  have k00 := key false false
  have k01 := key false true
  have k10 := key true false
  have k11 := key true true
  cases p with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have par := alternates_parity a rest hp
    simp only [List.headD_cons, List.length_cons] at k00 k01 k10 k11 par ⊢
    rcases two_pow_mod_three_cases a with ⟨ha, pa⟩ | ⟨ha, pa⟩ <;>
    rcases two_pow_mod_three_cases ((a :: rest).getLastD 0) with ⟨hb, pb⟩ | ⟨hb, pb⟩ <;>
    rcases two_pow_mod_three_cases (rest.length + 1) with ⟨hn, pn⟩ | ⟨hn, pn⟩ <;>
    rw [ha, hb, hn] at k00 k01 k10 k11 <;>
    cases α <;> cases β <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, Int.natCast_zero, Int.natCast_one, Bool.false_eq_true, false_iff, true_iff] at k00 k01 k10 k11 ⊢ <;>
    omega

/-! ## The alternating target and the output width -/

theorem localTarget_succ (n : Nat) :
    localTarget (n + 1) = localTarget n + if n % 2 = 1 then 2 ^ n else 0 := by
  unfold localTarget
  rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
  by_cases h : n % 2 = 1 <;> simp [h]

/-- `T_M = 2(2^M - 1)/3` for even `M`. -/
theorem localTarget_even (k : Nat) : 3 * localTarget (2 * k) + 2 = 2 ^ (2 * k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [e, localTarget_succ, localTarget_succ]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h0 : ¬ (2 * k) % 2 = 1 := by omega
    simp only [h1, h0, ↓reduceIte, Nat.add_zero, Nat.pow_succ] at ih ⊢
    omega

theorem localTarget_even_mod_three (k : Nat) : localTarget (2 * k) % 3 = (2 * k) % 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [e, localTarget_succ, localTarget_succ]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h0 : ¬ (2 * k) % 2 = 1 := by omega
    have hp : 2 ^ (2 * k + 1) % 3 = 2 := by
      have := two_pow_mod_three_nat (2 * k + 1)
      simp only [show ¬ (2 * k + 1) % 2 = 0 by omega, ↓reduceIte] at this
      exact this
    simp only [h1, h0, ↓reduceIte, Nat.add_zero]
    omega

/-- **Preserved even blocks.** If a one-path block alternating in parity accepts the all-zero
boundary setting with the alternating target and has even length, its length is a multiple of
six. -/
theorem preserved_length (p : List Nat) (hp : Alternates p = true) (x : List Bool)
    (accept : selectedSum x (pathWeights p) = localTarget p.length)
    (heven : p.length % 2 = 0) : p.length % 6 = 0 := by
  have inner := pathWeights_mod_three p hp x
  rw [accept] at inner
  obtain ⟨k, hk⟩ : ∃ k, p.length = 2 * k := ⟨p.length / 2, by omega⟩
  have t := localTarget_even_mod_three k
  rw [hk] at inner ⊢
  omega

/-- Every output weight, which joins two columns other than the top two, is below the target. -/
theorem top_weight_lt_target (M : Nat) (hM : 6 ≤ M) (heven : M % 2 = 0) :
    2 ^ (M - 1) + 2 ^ (M - 3) < localTarget M := by
  obtain ⟨j, rfl⟩ : ∃ j, M = j + 6 := ⟨M - 6, by omega⟩
  have e : j + 6 = j + 5 + 1 := rfl
  rw [e, localTarget_succ]
  rw [localTarget_succ (j + 4), localTarget_succ (j + 3), localTarget_succ (j + 2),
    localTarget_succ (j + 1), localTarget_succ j]
  have p5 : (j + 5) % 2 = 1 := by omega
  have p4 : ¬ (j + 4) % 2 = 1 := by omega
  have p3 : (j + 3) % 2 = 1 := by omega
  have p2 : ¬ (j + 2) % 2 = 1 := by omega
  have p1 : (j + 1) % 2 = 1 := by omega
  have p0 : ¬ j % 2 = 1 := by omega
  simp only [p5, p4, p3, p2, p1, p0, ↓reduceIte, Nat.add_zero,
    show j + 5 + 1 - 1 = j + 5 by omega, show j + 5 + 1 - 3 = j + 3 by omega]
  have : 0 < 2 ^ (j + 1) := Nat.pow_pos (by decide)
  omega

/-- **Output width.** With `m` core pairs, `k` residual cycles, `m - 1` separating pins,
`k - 1` swaps and one final pin, `M = 14m + 12(k - 1) ≤ 26m - 12` when `1 ≤ k ≤ m`. -/
theorem output_width (m k : Nat) (hk : 1 ≤ k) (hkm : k ≤ m) :
    2 * m + 12 * (m - 1) + 12 * (k - 1) + 12 = 14 * m + 12 * (k - 1) ∧
      14 * m + 12 * (k - 1) ≤ 26 * m - 12 := by
  omega

end OpenNotebook
