import OpenNotebook.CrossoverBlocks

set_option autoImplicit false
set_option warningAsError true

/-!
# The seven-column replacement of Note 12

A column with target bit `t`, carries `c, d` and selection bits `l, r` satisfies
`c + l + r = t + 2d`. The replacement has seven columns with alternating bits starting and ending
at `t`, and a selection path in numerical order. Its internal word `W ∈ {0, …, 63}` contributes
`3W`, so the block equation is `c + l + 3W + 64r = U_t + 128d` with `U₀ = 42`, `U₁ = 85`.

`sevenBlock_signature` proves that the block accepts exactly the settings of the original column
equation, each with one word `W`, and `sevenBlock_blockCount` proves the same in the path model
of Notes 09 and 11. The composition, planarity and degree arguments are not formalized.
-/

namespace OpenNotebook

def sevenTarget (t : Bool) : Nat := if t then 85 else 42

theorem sevenTarget_eq (t : Bool) : sevenTarget t = alternatingTarget t 7 := by
  cases t <;> decide

/-- The weight of the internal link from `j` to `j + 1` is `3 · 2^j`, and the terminals weigh
`1` and `64`. -/
theorem sevenBlock_weights :
    pathWeights (List.range 7) = [3, 6, 12, 24, 48, 96] ∧ (List.range 7).headD 0 = 0 ∧
      (List.range 7).getLastD 0 = 6 := by decide

/-- **The local signature.** The block equation has a solution `W < 64` exactly for the
settings of the original column equation, and then exactly one. -/
theorem sevenBlock_signature (t c d l r : Bool) :
    (List.range 64).countP (fun W =>
      c.toNat + l.toNat + 3 * W + 64 * r.toNat == sevenTarget t + 128 * d.toNat) =
      if c.toNat + l.toNat + r.toNat = t.toNat + 2 * d.toNat then 1 else 0 := by
  revert t c d l r
  decide

/-- The words of the phase `t = 0`: `W = 14` for the all-zero boundary, and for `d = 1`,
`W = 56` when `r = 0` and `W = 35` when `r = 1`. -/
theorem sevenBlock_words :
    0 + 0 + 3 * 14 + 64 * 0 = 42 + 128 * 0 ∧ 1 + 1 + 3 * 56 + 64 * 0 = 42 + 128 * 1 ∧
      1 + 0 + 3 * 35 + 64 * 1 = 42 + 128 * 1 ∧ 0 + 1 + 3 * 35 + 64 * 1 = 42 + 128 * 1 := by
  decide

/-- The same signature in the path model, with the selection path in numerical order. -/
theorem sevenBlock_blockCount (t c d l r : Bool) :
    blockCount (List.range 7) (alternatingTarget t 7) c d l r =
      if c.toNat + l.toNat + r.toNat = t.toNat + 2 * d.toNat then 1 else 0 := by
  rw [blockCount_eq_fast _ (by decide)]
  revert t c d l r
  decide +kernel

/-- **Width.** Replacing all but the highest of `N ≥ 1` columns gives `7N - 6` columns. -/
theorem subcubic_width (N : Nat) (hN : 1 ≤ N) : 7 * (N - 1) + 1 = 7 * N - 6 := by
  omega

/-- The top two bits of an even-width alternating target are `10`, so the pair of the two
highest columns exceeds the target. -/
theorem top_pair_exceeds_target (k : Nat) (hk : 1 ≤ k) :
    localTarget (2 * k) < 2 ^ (2 * k - 1) + 2 ^ (2 * k - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := localTarget_even (j + 1)
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show 2 * (j + 1) - 2 = 2 * j by omega]
  rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ,
    Nat.pow_succ] at h
  rw [Nat.pow_succ]
  omega

end OpenNotebook
