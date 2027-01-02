import OpenNotebook.PaddingCount

set_option autoImplicit false
set_option warningAsError true

/-!
# Consequences of the witness capacity (Note 02)

The witness capacity `few_run_capacity` gives `r^r 2^m ≤ 2(r+N)^r` for a single-cycle instance
with `r` constant blocks and `N` columns whose count equals that of a padded satisfiable core
with `m` padding pairs. This module derives explicit integer forms of the two asymptotic
consequences stated in Note 02.

* `poly_budget`: if `N ≤ C (m+1)^k`, then
  `m ≤ r (log₂ C + 1 + k (log₂ (m+1) + 1)) + 1`, an explicit form of `r = Ω(m / log(m+1))` for
  fixed `C` and `k`.
* `linear_budget`: if `N ≤ C m`, then `m ≤ 2^(log₂ C + 6) r + 1`, an explicit form of
  `r = Ω(m)` for fixed `C`.

`log₂` is `Nat.log2`, the integer part of the binary logarithm. The proof of `linear_budget`
uses that `(1 + a/r)^r` increases with `r` (`ratio_mono`), which follows from the
arithmetic–geometric mean inequality `amgm`.
-/

namespace OpenNotebook.CapacityBounds

open OpenNotebook

theorem pow_self_pos (s : Nat) : 0 < s ^ s := by
  cases s with
  | zero => decide
  | succ s => exact Nat.pow_pos (by omega)

/-- Dropping the factor `r^r`: the capacity inequality gives `2^m ≤ 2 (N+1)^r`. -/
theorem capacity_plain (m r N : Nat) (h : r ^ r * 2 ^ m ≤ 2 * (r + N) ^ r) :
    2 ^ m ≤ 2 * (N + 1) ^ r := by
  cases r with
  | zero => simpa using h
  | succ r =>
    have hle : r + 1 + N ≤ (r + 1) * (N + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have : N ≤ (r + 1) * N := Nat.le_mul_of_pos_left N (by omega)
      omega
    have hpow : (r + 1 + N) ^ (r + 1) ≤ (r + 1) ^ (r + 1) * (N + 1) ^ (r + 1) := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hle _
    apply Nat.le_of_mul_le_mul_left _ (pow_self_pos (r + 1))
    calc (r + 1) ^ (r + 1) * 2 ^ m ≤ 2 * (r + 1 + N) ^ (r + 1) := h
      _ ≤ 2 * ((r + 1) ^ (r + 1) * (N + 1) ^ (r + 1)) := Nat.mul_le_mul_left _ hpow
      _ = (r + 1) ^ (r + 1) * (2 * (N + 1) ^ (r + 1)) := by rw [Nat.mul_left_comm]

/-- From `2^m ≤ 2 X^r` and `X ≤ 2^L`: `m ≤ r L + 1`. -/
theorem exponent_bound (m r X L : Nat) (h : 2 ^ m ≤ 2 * X ^ r) (hX : X ≤ 2 ^ L) :
    m ≤ r * L + 1 := by
  have : 2 ^ m ≤ 2 ^ (r * L + 1) := by
    calc 2 ^ m ≤ 2 * X ^ r := h
      _ ≤ 2 * (2 ^ L) ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _)
      _ = 2 ^ (r * L + 1) := by rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm L r, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_right (by omega)).mp this

theorem le_two_pow_log2 (n : Nat) : n + 1 ≤ 2 ^ (n.log2 + 1) := Nat.lt_log2_self

/-- **Polynomially many columns.** If `N ≤ C (m+1)^k`, the capacity inequality gives
`m ≤ r (log₂ C + 1 + k (log₂ (m+1) + 1)) + 1`: for fixed `C` and `k`, `r = Ω(m / log(m+1))`. -/
theorem poly_budget (C k m r N : Nat) (hN : N ≤ C * (m + 1) ^ k)
    (h : r ^ r * 2 ^ m ≤ 2 * (r + N) ^ r) :
    m ≤ r * (C.log2 + 1 + k * ((m + 1).log2 + 1)) + 1 := by
  apply exponent_bound m r (N + 1) _ (capacity_plain m r N h)
  have hC : C + 1 ≤ 2 ^ (C.log2 + 1) := le_two_pow_log2 C
  have hm : m + 1 ≤ 2 ^ ((m + 1).log2 + 1) := Nat.le_of_lt (Nat.lt_log2_self)
  have hpos : 1 ≤ (m + 1) ^ k := Nat.pow_pos (by omega)
  calc N + 1 ≤ C * (m + 1) ^ k + (m + 1) ^ k := Nat.add_le_add hN hpos
    _ = (C + 1) * (m + 1) ^ k := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ (C.log2 + 1) * (2 ^ ((m + 1).log2 + 1)) ^ k :=
        Nat.mul_le_mul hC (Nat.pow_le_pow_left hm _)
    _ = 2 ^ (C.log2 + 1 + k * ((m + 1).log2 + 1)) := by
        rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm ((m + 1).log2 + 1) k]

/-! ## Monotonicity of `(1 + a/r)^r` -/

/-- One step: `(r+a)^r (r+1)^(r+1) ≤ (r+1+a)^(r+1) r^r`, from the arithmetic–geometric mean of
`r` copies of `r + a` and one copy of `r`. -/
theorem ratio_step (r a : Nat) : (r + a) ^ r * (r + 1) ^ (r + 1) ≤ (r + 1 + a) ^ (r + 1) * r ^ r := by
  cases r with
  | zero => simp
  | succ r =>
    have mean := amgm (List.replicate (r + 1) (r + 1 + a) ++ [r + 1])
    simp only [List.length_append, List.length_replicate, List.length_singleton,
      List.prod_append, List.prod_replicate_nat, List.prod_singleton, List.sum_append,
      List.sum_replicate_nat, List.sum_singleton] at mean
    have hsum : (r + 1) * (r + 1 + a) + (r + 1) = (r + 1) * (r + 1 + 1 + a) := by grind
    rw [hsum, Nat.mul_pow] at mean
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r + 1 by omega)
    calc (r + 1) * ((r + 1 + a) ^ (r + 1) * (r + 1 + 1) ^ (r + 1 + 1))
        = (r + 1 + 1) ^ (r + 1 + 1) * ((r + 1 + a) ^ (r + 1) * (r + 1)) := by ac_rfl
      _ ≤ (r + 1) ^ (r + 1 + 1) * (r + 1 + 1 + a) ^ (r + 1 + 1) := mean
      _ = (r + 1) * ((r + 1 + 1 + a) ^ (r + 1 + 1) * (r + 1) ^ (r + 1)) := by
          rw [Nat.pow_succ (r + 1) (r + 1)]
          ac_rfl

/-- `(1 + a/r)^r` increases with `r`: `(r+a)^r s^s ≤ (s+a)^s r^r` for `r ≤ s`. -/
theorem ratio_mono (r s a : Nat) (h : r ≤ s) : (r + a) ^ r * s ^ s ≤ (s + a) ^ s * r ^ r := by
  obtain ⟨d, rfl⟩ : ∃ d, s = r + d := ⟨s - r, by omega⟩
  induction d with
  | zero =>
    rw [Nat.add_zero, Nat.mul_comm]
    exact Nat.le_refl _
  | succ d ih =>
    have ih := ih (by omega)
    have step := ratio_step (r + d) a
    rw [show r + (d + 1) = r + d + 1 by omega]
    apply Nat.le_of_mul_le_mul_left _ (pow_self_pos (r + d))
    calc (r + d) ^ (r + d) * ((r + a) ^ r * (r + d + 1) ^ (r + d + 1))
        = ((r + a) ^ r * (r + d) ^ (r + d)) * (r + d + 1) ^ (r + d + 1) := by ac_rfl
      _ ≤ ((r + d + a) ^ (r + d) * r ^ r) * (r + d + 1) ^ (r + d + 1) := Nat.mul_le_mul_right _ ih
      _ = ((r + d + a) ^ (r + d) * (r + d + 1) ^ (r + d + 1)) * r ^ r := by ac_rfl
      _ ≤ ((r + d + 1 + a) ^ (r + d + 1) * (r + d) ^ (r + d)) * r ^ r :=
          Nat.mul_le_mul_right _ step
      _ = (r + d) ^ (r + d) * ((r + d + 1 + a) ^ (r + d + 1) * r ^ r) := by ac_rfl

/-! ## A linear column budget -/

/-- **A linear column budget.** If `N ≤ C m`, the capacity inequality gives
`m ≤ 2^(log₂ C + 6) r + 1`: for fixed `C`, `r = Ω(m)`. -/
theorem linear_budget (C m r N : Nat) (hN : N ≤ C * m) (h : r ^ r * 2 ^ m ≤ 2 * (r + N) ^ r) :
    m ≤ 2 ^ (C.log2 + 6) * r + 1 := by
  -- `K = 2^p` with `p = c + 5`, where `C < 2^c`.
  generalize hc : C.log2 + 1 = c
  have hCc : C + 1 ≤ 2 ^ c := by rw [← hc]; exact le_two_pow_log2 C
  have hK : C.log2 + 6 = c + 5 := by omega
  rw [hK]
  generalize hKdef : 2 ^ (c + 5) = K
  have hKpos : 1 ≤ K := by rw [← hKdef]; exact Nat.pow_pos (by omega)
  -- `4 (c + p) ≤ K`.
  have hL : 4 * (c + (c + 5)) ≤ K := by
    rw [← hKdef, Nat.pow_add]
    have : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    have : 2 ^ 5 = 32 := by decide
    omega
  -- `1 + C K ≤ 2^(c + p)`.
  have hCK : 1 + C * K ≤ 2 ^ (c + (c + 5)) := by
    rw [Nat.pow_add, hKdef]
    have : (C + 1) * K ≤ 2 ^ c * K := Nat.mul_le_mul_right _ hCc
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  cases r with
  | zero =>
    have := capacity_plain m 0 N h
    simp only [Nat.pow_zero, Nat.mul_one] at this
    have : m ≤ 1 := by
      have h2 : 2 ^ m ≤ 2 ^ 1 := by simpa using this
      exact (Nat.pow_le_pow_iff_right (by omega)).mp h2
    omega
  | succ r =>
    apply Nat.le_of_not_lt
    intro hlt
    -- `s = ⌈m / K⌉`, so that `m ≤ K s < m + K` and `r + 1 ≤ s`.
    generalize hs : (m + K - 1) / K = s
    have hs1 : m ≤ K * s := by
      rw [← hs]
      have := Nat.mod_lt (m + K - 1) (show 0 < K by omega)
      have : K * ((m + K - 1) / K) + (m + K - 1) % K = m + K - 1 := Nat.div_add_mod _ _
      omega
    have hs2 : K * s ≤ m + K - 1 := by
      rw [← hs]
      exact Nat.mul_div_le (m + K - 1) K
    have hrs : r + 1 ≤ s := by
      apply Nat.le_of_not_lt
      intro hsr
      have : K * s ≤ K * r := Nat.mul_le_mul_left _ (by omega)
      have : K * (r + 1) = K * r + K := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hspos : 0 < s := by omega
    -- Move from `r + 1` blocks to `s` blocks.
    have mono := ratio_mono (r + 1) s N hrs
    have h' : s ^ s * 2 ^ m ≤ 2 * (s + N) ^ s := by
      apply Nat.le_of_mul_le_mul_left _ (pow_self_pos (r + 1))
      calc (r + 1) ^ (r + 1) * (s ^ s * 2 ^ m)
          = ((r + 1) ^ (r + 1) * 2 ^ m) * s ^ s := by
            rw [Nat.mul_comm (s ^ s), ← Nat.mul_assoc]
        _ ≤ (2 * (r + 1 + N) ^ (r + 1)) * s ^ s := Nat.mul_le_mul_right _ h
        _ = 2 * ((r + 1 + N) ^ (r + 1) * s ^ s) := by rw [Nat.mul_assoc]
        _ ≤ 2 * ((s + N) ^ s * (r + 1) ^ (r + 1)) := Nat.mul_le_mul_left _ mono
        _ = (r + 1) ^ (r + 1) * (2 * (s + N) ^ s) := by
            rw [Nat.mul_comm ((s + N) ^ s), Nat.mul_left_comm]
    -- `s + N ≤ s (1 + C K)`.
    have hsN : s + N ≤ s * (1 + C * K) := by
      have : C * m ≤ C * (K * s) := Nat.mul_le_mul_left _ hs1
      have : s * (1 + C * K) = s + C * (K * s) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm s, Nat.mul_assoc]
      omega
    have h'' : 2 ^ m ≤ 2 * (1 + C * K) ^ s := by
      apply Nat.le_of_mul_le_mul_left _ (pow_self_pos s)
      calc s ^ s * 2 ^ m ≤ 2 * (s + N) ^ s := h'
        _ ≤ 2 * (s * (1 + C * K)) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsN _)
        _ = s ^ s * (2 * (1 + C * K) ^ s) := by rw [Nat.mul_pow, Nat.mul_left_comm]
    have hexp := exponent_bound m s _ _ h'' hCK
    -- `4 m ≤ 4 (c + p) s + 4 ≤ K s + 4 ≤ m + K + 3`, against `m > K (r + 1) ≥ K`.
    have : 4 * (s * (c + (c + 5))) ≤ K * s := by
      rw [Nat.mul_comm s, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hL
    have : K * (r + 1) = K * r + K := by rw [Nat.mul_add, Nat.mul_one]
    omega

/-- **Both budgets for the padded formula.** A single-cycle instance with `r` constant blocks of
total length `N`, whose solution count equals that of a padded satisfiable core with `m` padding
pairs, satisfies the bounds of `poly_budget` and `linear_budget`. -/
theorem padded_budgets (n v m : Nat) (f : List (Nat × Nat × Nat)) (hf : InRange n f) (hv : v < n)
    (hsat : 0 < satCount n f) (order : List Nat) (blocks : List (Bool × Nat))
    (hperm : order.Perm (List.range (blockBits blocks).length)) (hne : blockBits blocks ≠ [])
    (hcount : (allBoolLists order.length).countP
        (fun sel => decide (cycleSum order sel = binaryValue (blockBits blocks))) =
      satCount (n + 4 * m) (f ++ padClauses n v m)) (C k : Nat) :
    ((blockBits blocks).length ≤ C * (m + 1) ^ k →
        m ≤ blocks.length * (C.log2 + 1 + k * ((m + 1).log2 + 1)) + 1) ∧
      ((blockBits blocks).length ≤ C * m → m ≤ 2 ^ (C.log2 + 6) * blocks.length + 1) := by
  have cap := few_run_capacity n v m f hf hv hsat order blocks hperm hne hcount
  exact ⟨fun hN => poly_budget C k m _ _ hN cap, fun hN => linear_budget C m _ _ hN cap⟩

end OpenNotebook.CapacityBounds
