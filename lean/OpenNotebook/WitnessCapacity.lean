import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# Witness capacity of a few-run replacement (Note 02)

A single-cycle instance whose target has `r` constant blocks of total length `N` has at most
`2 ∏ (1 + ℓᵢ)` solutions. The arithmetic–geometric mean inequality bounds the product by
`((r + N) / r)^r`. In integer form: if the instance has at least `2^m` solutions then
`r^r 2^m ≤ 2 (r + N)^r`.

The Exact-One padding gadget contributes two completions when its attached variable is one and
three when it is zero; these local counts are checked here by evaluation.
-/

namespace OpenNotebook

/-! ## Bernoulli and the arithmetic–geometric mean inequality -/

/-- Bernoulli's inequality: `x^k (x + (k+1)(y - x)) ≤ y^(k+1)` for `x, y ≥ 0`. -/
theorem bernoulli_int (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : Nat) :
    x ^ k * (x + ((k : Int) + 1) * (y - x)) ≤ y ^ (k + 1) := by
  induction k with
  | zero => simp only [Int.pow_zero, Int.one_mul, Int.pow_succ]; omega
  | succ k ih =>
    have step : x ^ k * (x + ((k : Int) + 1) * (y - x)) * y ≤ y ^ (k + 1) * y :=
      Int.mul_le_mul_of_nonneg_right ih hy
    have ident : x ^ k * (x + ((k : Int) + 1) * (y - x)) * y =
        x ^ (k + 1) * (x + (((k + 1 : Nat) : Int) + 1) * (y - x)) +
          ((k : Int) + 1) * (x ^ k * ((y - x) * (y - x))) := by
      rw [Int.pow_succ]
      push_cast
      grind
    have nonneg : 0 ≤ ((k : Int) + 1) * (x ^ k * ((y - x) * (y - x))) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.pow_nonneg hx) (int_mul_self_nonneg _))
    rw [Int.pow_succ y (k + 1)]
    omega

/-- The two-term step of the arithmetic–geometric mean inequality. -/
theorem amgm_step (n S a : Nat) (hn : 0 < n) :
    (n + 1) ^ (n + 1) * S ^ n * a ≤ n ^ n * (S + a) ^ (n + 1) := by
  have b := bernoulli_int (((n : Int) + 1) * S) ((n : Int) * (S + a))
    (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega)) n
  have lhs : (((n : Int) + 1) * S) ^ n * (((n : Int) + 1) * S + ((n : Int) + 1) *
      ((n : Int) * (S + a) - ((n : Int) + 1) * S)) =
        (n : Int) * (((n : Int) + 1) ^ (n + 1) * (S : Int) ^ n * a) := by
    rw [Int.mul_pow, Int.pow_succ]
    grind
  have rhs : ((n : Int) * (S + a)) ^ (n + 1) = (n : Int) * ((n : Int) ^ n * ((S : Int) + a) ^ (n + 1)) := by
    rw [Int.mul_pow, Int.pow_succ (n : Int) n]
    grind
  rw [lhs, rhs] at b
  have b' : (n : Int) * (((n : Int) + 1) ^ (n + 1) * (S : Int) ^ n * a) ≤
      (n : Int) * ((n : Int) ^ n * ((S : Int) + a) ^ (n + 1)) := b
  have cast : ((n * ((n + 1) ^ (n + 1) * S ^ n * a) : Nat) : Int) ≤
      ((n * (n ^ n * (S + a) ^ (n + 1)) : Nat) : Int) := by
    push_cast
    exact b'
  exact Nat.le_of_mul_le_mul_left (Int.ofNat_le.mp cast) hn

/-- **Arithmetic–geometric mean inequality** for natural numbers:
`r^r ∏ aᵢ ≤ (Σ aᵢ)^r` for `r` numbers. -/
theorem amgm (l : List Nat) : l.length ^ l.length * l.prod ≤ l.sum ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.prod_cons, List.sum_cons]
    cases hl : l.length with
    | zero =>
      have : l = [] := List.eq_nil_of_length_eq_zero hl
      subst this
      simp
    | succ k =>
      rw [hl] at ih
      have step := amgm_step (k + 1) l.sum a (by omega)
      have pos : 0 < (k + 1) ^ (k + 1) := Nat.pow_pos (by omega)
      apply Nat.le_of_mul_le_mul_left _ pos
      calc (k + 1) ^ (k + 1) * ((k + 1 + 1) ^ (k + 1 + 1) * (a * l.prod))
          = (k + 1 + 1) ^ (k + 1 + 1) * a * ((k + 1) ^ (k + 1) * l.prod) := by grind
        _ ≤ (k + 1 + 1) ^ (k + 1 + 1) * a * l.sum ^ (k + 1) := Nat.mul_le_mul_left _ ih
        _ = (k + 1 + 1) ^ (k + 1 + 1) * l.sum ^ (k + 1) * a := by
            grind
        _ ≤ (k + 1) ^ (k + 1) * (l.sum + a) ^ (k + 1 + 1) := step
        _ = (k + 1) ^ (k + 1) * (a + l.sum) ^ (k + 1 + 1) := by rw [Nat.add_comm l.sum a]

/-! ## The capacity bound -/

theorem blocks_sum (blocks : List (Bool × Nat)) :
    (blocks.map (fun p => 1 + p.2)).sum = blocks.length + (blockBits blocks).length := by
  induction blocks with
  | nil => rfl
  | cons p blocks ih =>
    simp only [List.map_cons, List.sum_cons, ih, blockBits, List.flatMap_cons, List.length_append,
      List.length_replicate, List.length_cons] at ih ⊢
    omega

/-- **Witness capacity.** A single-cycle instance whose target splits into `r` constant blocks
of total length `N` and which has at least `2^m` solutions satisfies `r^r 2^m ≤ 2 (r + N)^r`,
that is `2^m ≤ 2 (1 + N/r)^r`. -/
theorem witness_capacity (order : List Nat) (blocks : List (Bool × Nat))
    (hperm : order.Perm (List.range (blockBits blocks).length)) (hne : blockBits blocks ≠ [])
    (m : Nat)
    (many : 2 ^ m ≤ (allBoolLists order.length).countP
        (fun sel => decide (cycleSum order sel = binaryValue (blockBits blocks)))) :
    blocks.length ^ blocks.length * 2 ^ m ≤
      2 * (blocks.length + (blockBits blocks).length) ^ blocks.length := by
  have count := solution_count_le_prod order blocks hperm hne
  have mean := amgm (blocks.map (fun p => 1 + p.2))
  rw [List.length_map, blocks_sum] at mean
  have : 2 ^ m ≤ 2 * (blocks.map (fun p => 1 + p.2)).prod := Nat.le_trans many count
  calc blocks.length ^ blocks.length * 2 ^ m
      ≤ blocks.length ^ blocks.length * (2 * (blocks.map (fun p => 1 + p.2)).prod) :=
        Nat.mul_le_mul_left _ this
    _ = 2 * (blocks.length ^ blocks.length * (blocks.map (fun p => 1 + p.2)).prod) := by
        rw [Nat.mul_left_comm]
    _ ≤ 2 * (blocks.length + (blockBits blocks).length) ^ blocks.length :=
        Nat.mul_le_mul_left _ mean

/-! ## The Exact-One padding gadget -/

/-- Completions `(a, b, c, d)` of the clause pair `(v, a, b), (a, c, d)`. -/
def paddingCompletions (v : Bool) : Nat :=
  (allBoolLists 4).countP (fun l => match l with
    | [a, b, c, d] => decide (v.toNat + a.toNat + b.toNat = 1 ∧ a.toNat + c.toNat + d.toNat = 1)
    | _ => false)

theorem paddingCompletions_true : paddingCompletions true = 2 := by decide

theorem paddingCompletions_false : paddingCompletions false = 3 := by decide

/-- A satisfiable core keeps at least `2^m` assignments after `m` paddings. -/
theorem padded_count_ge (m S₀ S₁ : Nat) (sat : 0 < S₀ + S₁) : 2 ^ m ≤ 3 ^ m * S₀ + 2 ^ m * S₁ := by
  have h : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by omega) m
  rcases Nat.eq_zero_or_pos S₁ with h1 | h1
  · have : 1 ≤ S₀ := by omega
    have := Nat.mul_le_mul h this
    omega
  · have := Nat.mul_le_mul_left (2 ^ m) h1
    omega

end OpenNotebook
