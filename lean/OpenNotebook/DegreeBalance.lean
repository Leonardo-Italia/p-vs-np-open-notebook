import OpenNotebook.LocalMinima
import OpenNotebook.PaddingCount

set_option autoImplicit false
set_option warningAsError true

/-!
# The degree-balance filter for two runs (Note 06)

In bit order let the target be `0^p 1^q`, with `p, q > 0`, and let a single selection cycle visit
the columns in any order. Let `e₀, e₁` count the cycle edges internal to the two runs and
`h = e₀ + e₁`. For a solution whose carry between the runs is one, let `j` and `k` be the
one-based switch positions of the two runs: `j - 1` columns of the zero run have outgoing carry
zero, and `k - 1` columns of the one run have outgoing carry one. `degree_balance` proves

`4 - h ≤ j + k ≤ 4 + h` and `j + k ≡ 4 + h (mod 2)`.

The proof telescopes the column equations over each run and counts incidences along the cycle,
as in the note. `zero_run_monotone` and `one_run_monotone` show that the carries switch once in
each run, so `j` and `k` are the switch positions. The exact counter built on the filter and its
running time are not formalized.
-/

namespace OpenNotebook

namespace DegreeBalance

open LocalMinima

/-! ## Sums over ranges -/

def rsum (n : Nat) (f : Nat → Nat) : Nat := ((List.range n).map f).sum

theorem rsum_zero (f : Nat → Nat) : rsum 0 f = 0 := rfl

theorem rsum_succ (n : Nat) (f : Nat → Nat) : rsum (n + 1) f = rsum n f + f n := by
  simp [rsum, List.range_succ]

theorem rsum_succ' (n : Nat) (f : Nat → Nat) : rsum (n + 1) f = f 0 + rsum n (fun i => f (i + 1)) := by
  simp [rsum, List.range_succ_eq_map, Function.comp_def]

theorem rsum_add (n m : Nat) (f : Nat → Nat) :
    rsum (n + m) f = rsum n f + rsum m (fun i => f (n + i)) := by
  simp [rsum, List.range_add, Function.comp_def]

theorem rsum_add_fun (n : Nat) (f g : Nat → Nat) :
    rsum n (fun i => f i + g i) = rsum n f + rsum n g := by
  unfold rsum
  exact sum_map_add_nat _ f g

theorem rsum_mul (n k : Nat) (f : Nat → Nat) : rsum n (fun i => k * f i) = k * rsum n f := by
  unfold rsum
  rw [mul_sum_map]

theorem rsum_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    rsum n f = rsum n g := by
  unfold rsum
  exact sum_map_congr_nat _ f g (fun i hi => h i (List.mem_range.mp hi))

theorem rsum_le (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    rsum n f ≤ rsum n g := by
  unfold rsum
  exact sum_map_le_sum_map _ f g (fun i hi => h i (List.mem_range.mp hi))

theorem rsum_const_zero (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i = 0) : rsum n f = 0 := by
  rw [rsum_congr n f (fun _ => 0) h]
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, ih (fun i hi => h i (by omega))]

theorem rsum_const_one (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i = 1) : rsum n f = n := by
  rw [rsum_congr n f (fun _ => 1) h]
  induction n with
  | zero => rfl
  | succ n ih => rw [rsum_succ, ih (fun i hi => h i (by omega))]

/-- Summing over positions through a permutation of the columns. -/
theorem rsum_perm (order : List Nat) (N : Nat) (hperm : order.Perm (List.range N))
    (F : Nat → Nat) : rsum N (fun i => F (order.getD i 0)) = rsum N F := by
  have hlen : order.length = N := by simpa using hperm.length_eq
  have hmap : (List.range N).map (fun i => order.getD i 0) = order := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, show i < order.length by omega]
  unfold rsum
  have : (List.range N).map (fun i => F (order.getD i 0)) = order.map F := by
    conv => rhs; rw [← hmap]
    rw [List.map_map]; rfl
  rw [this]
  exact (hperm.map F).sum_nat

/-- Summing over positions shifted by one along the cycle. -/
theorem rsum_next (N : Nat) (hN : 1 ≤ N) (G : Nat → Nat) :
    rsum N (fun i => G (nextPos N i)) = rsum N G := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [rsum_succ, rsum_succ']
  have hlast : nextPos (M + 1) M = 0 := by simp [nextPos]
  rw [hlast]
  have : rsum M (fun i => G (nextPos (M + 1) i)) = rsum M (fun i => G (i + 1)) := by
    apply rsum_congr
    intro i hi
    simp only [nextPos, show ¬ (i + 1 = M + 1) by omega, ↓reduceIte]
  rw [this]
  omega

theorem countP_not_add (n : Nat) (b : Nat → Bool) :
    (List.range n).countP (fun v => !(b v)) + rsum n (fun v => (b v).toNat) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.countP_append, rsum_succ]
    cases hb : b n <;> simp [hb] <;> omega

theorem countP_eq_rsum (n : Nat) (b : Nat → Bool) :
    (List.range n).countP b = rsum n (fun v => (b v).toNat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.countP_append, rsum_succ, ih]
    cases hb : b n <;> simp [hb]

/-! ## The two-run instance -/

/-- The target `0^p 1^q` in bit order. -/
def twoRunBits (p q : Nat) : List Bool := List.replicate p false ++ List.replicate q true

theorem twoRunBits_length (p q : Nat) : (twoRunBits p q).length = p + q := by
  simp [twoRunBits]

theorem twoRunBits_getD (p q v : Nat) (hv : v < p + q) :
    ((twoRunBits p q).getD v false).toNat = if v < p then 0 else 1 := by
  unfold twoRunBits
  by_cases h : v < p
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp [h, show v - p < q by omega]

/-- Every required degree of an admissible carry vector is at most two. -/
theorem feasible_required_le : ∀ (bits : List Bool) (incoming : Bool) (carries : List Bool),
    CarryFeasible bits incoming carries → ∀ i, (requiredDegrees bits incoming carries).getD i 0 ≤ 2
  | [], _, _, _, i => by simp [requiredDegrees]
  | _ :: _, _, [], h, _ => by simp [CarryFeasible] at h
  | t :: rest, incoming, out :: cs, h, i => by
    simp only [CarryFeasible] at h
    cases i with
    | zero => simp [requiredDegrees]; omega
    | succ k =>
      simp only [requiredDegrees, List.getD_cons_succ]
      exact feasible_required_le rest out cs h.2.2 k

theorem feasible_length : ∀ (bits : List Bool) (incoming : Bool) (carries : List Bool),
    CarryFeasible bits incoming carries → carries.length = bits.length
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => by simp [CarryFeasible] at h
  | _ :: _, _, [], h => by simp [CarryFeasible] at h
  | _ :: rest, _, out :: cs, h => by
    simp only [CarryFeasible] at h
    simp [feasible_length rest out cs h.2.2]

/-- The carry out of the last column is zero. -/
theorem feasible_last : ∀ (bits : List Bool) (incoming : Bool) (carries : List Bool),
    CarryFeasible bits incoming carries → bits ≠ [] →
      carries.getD (bits.length - 1) false = false
  | [], _, _, _, hne => absurd rfl hne
  | _ :: _, _, [], h, _ => by simp [CarryFeasible] at h
  | _ :: rest, _, out :: cs, h, _ => by
    simp only [CarryFeasible] at h
    cases rest with
    | nil =>
      have hl := feasible_length [] out cs h.2.2
      cases cs with
      | nil => simpa [CarryFeasible] using h.2.2
      | cons _ _ => simp at hl
    | cons t' rest' =>
      have ih := feasible_last (t' :: rest') out cs h.2.2 (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [List.getD_cons_succ]
      exact ih

def selBit (sel : List Bool) (i : Nat) : Nat := (sel.getD i false).toNat
def carryBit (carries : List Bool) (v : Nat) : Nat := (carries.getD v false).toNat

/-- Ends of the edge at position `e` in the zero run. -/
def lowEnds (order : List Nat) (p N e : Nat) : Nat :=
  (decide (order.getD e 0 < p)).toNat + (decide (order.getD (nextPos N e) 0 < p)).toNat

/-- Ends of the edge at position `e` in the one run. -/
def highEnds (order : List Nat) (p N e : Nat) : Nat :=
  (decide (p ≤ order.getD e 0)).toNat + (decide (p ≤ order.getD (nextPos N e) 0)).toNat

theorem ends_sum (a p : Nat) : (decide (a < p)).toNat + (decide (p ≤ a)).toNat = 1 := by
  by_cases h : a < p
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem prev_next (N e : Nat) : prevPos N (nextPos N e) = e := by
  unfold prevPos nextPos
  split <;> split <;> omega

/-- The sum, over the columns of the zero run, of any column quantity equals its sum over the
positions whose column lies in the run. -/
theorem rsum_low (order : List Nat) (p q : Nat) (hperm : order.Perm (List.range (p + q)))
    (F : Nat → Nat) :
    rsum p F = rsum (p + q) (fun i => (decide (order.getD i 0 < p)).toNat * F (order.getD i 0)) := by
  rw [rsum_perm order (p + q) hperm (fun v => (decide (v < p)).toNat * F v), rsum_add]
  have h1 : rsum p (fun v => (decide (v < p)).toNat * F v) = rsum p F :=
    rsum_congr p (fun v => (decide (v < p)).toNat * F v) F (fun i hi => by
      show (decide (i < p)).toNat * F i = F i
      rw [decide_eq_true hi]; simp)
  have h2 : rsum q (fun i => (decide (p + i < p)).toNat * F (p + i)) = 0 :=
    rsum_const_zero q (fun i => (decide (p + i < p)).toNat * F (p + i)) (fun i _ => by
      show (decide (p + i < p)).toNat * F (p + i) = 0
      rw [decide_eq_false (by omega)]; simp)
  rw [h1, h2, Nat.add_zero]

theorem rsum_high (order : List Nat) (p q : Nat) (hperm : order.Perm (List.range (p + q)))
    (F : Nat → Nat) :
    rsum q (fun i => F (p + i)) =
      rsum (p + q) (fun i => (decide (p ≤ order.getD i 0)).toNat * F (order.getD i 0)) := by
  rw [rsum_perm order (p + q) hperm (fun v => (decide (p ≤ v)).toNat * F v), rsum_add]
  have h1 : rsum p (fun v => (decide (p ≤ v)).toNat * F v) = 0 :=
    rsum_const_zero p (fun v => (decide (p ≤ v)).toNat * F v) (fun i hi => by
      show (decide (p ≤ i)).toNat * F i = 0
      rw [decide_eq_false (by omega)]; simp)
  have h2 : rsum q (fun i => (decide (p ≤ p + i)).toNat * F (p + i)) = rsum q (fun i => F (p + i)) :=
    rsum_congr q (fun i => (decide (p ≤ p + i)).toNat * F (p + i)) (fun i => F (p + i))
      (fun i _ => by
        show (decide (p ≤ p + i)).toNat * F (p + i) = F (p + i)
        rw [decide_eq_true (by omega)]; simp)
  rw [h1, h2, Nat.zero_add]

/-- **The degree-balance filter.** For a solution whose carry between the two runs is one, the
switch positions satisfy `4 - h ≤ j + k ≤ 4 + h` and `j + k ≡ 4 + h (mod 2)`. -/
theorem degree_balance (p q : Nat) (hp : 0 < p) (hq : 0 < q) (order : List Nat)
    (hperm : order.Perm (List.range (p + q))) (sel : List Bool) (hsel : sel.length = p + q)
    (carries : List Bool) (feas : CarryFeasible (twoRunBits p q) false carries)
    (degs : cycleDegrees sel = order.map (requiredAt (twoRunBits p q) carries))
    (hmid : carries.getD (p - 1) false = true) :
    let e₀ := (List.range (p + q)).countP (fun e =>
      decide (order.getD e 0 < p) && decide (order.getD (nextPos (p + q) e) 0 < p))
    let e₁ := (List.range (p + q)).countP (fun e =>
      decide (p ≤ order.getD e 0) && decide (p ≤ order.getD (nextPos (p + q) e) 0))
    let j := 1 + (List.range p).countP (fun v => !(carries.getD v false))
    let k := 1 + (List.range q).countP (fun i => carries.getD (p + i) false)
    4 ≤ j + k + (e₀ + e₁) ∧ j + k ≤ 4 + (e₀ + e₁) ∧ (j + k) % 2 = (4 + (e₀ + e₁)) % 2 := by
  intro e₀ e₁ j k
  have hlen : order.length = p + q := by simpa using hperm.length_eq
  have hN : 1 ≤ p + q := by omega
  -- the column equations
  have col : ∀ v, v < p + q → requiredAt (twoRunBits p q) carries v +
      (if v = 0 then 0 else carryBit carries (v - 1)) =
        (if v < p then 0 else 1) + 2 * carryBit carries v := by
    intro v hv
    have fe := feasible_equation _ false carries feas v (by rw [twoRunBits_length]; exact hv)
    rw [twoRunBits_getD p q v hv] at fe
    unfold requiredAt carryBit
    by_cases h0 : v = 0
    · simp only [h0, ↓reduceIte, Bool.toNat_false] at fe ⊢; omega
    · simp only [h0, ↓reduceIte] at fe ⊢; omega
  have hlast : carryBit carries (p + q - 1) = 0 := by
    have := feasible_last _ false carries feas (by
      intro h; have := congrArg List.length h; rw [twoRunBits_length] at this; simp at this; omega)
    rw [twoRunBits_length] at this
    unfold carryBit
    rw [this]
    rfl
  have hmid' : carryBit carries (p - 1) = 1 := by unfold carryBit; rw [hmid]; rfl
  -- degrees at positions
  have posdeg : ∀ i, i < p + q → requiredAt (twoRunBits p q) carries (order.getD i 0) =
      selBit sel (prevPos (p + q) i) + selBit sel i := by
    intro i hi
    have d := congrArg (fun l => l.getD i 0) degs
    rw [cycleDegrees_getD sel i (by omega), hsel] at d
    have hm : (order.map (requiredAt (twoRunBits p q) carries)).getD i 0 =
        requiredAt (twoRunBits p q) carries (order.getD i 0) := by
      simp [List.getD_eq_getElem?_getD, show i < order.length by omega]
    rw [hm] at d
    unfold selBit
    omega
  -- the two run sums
  have run0 : rsum p (requiredAt (twoRunBits p q) carries) = rsum p (carryBit carries) + 1 := by
    have hs := rsum_congr p _ _ (fun v hv => col v (by omega))
    rw [rsum_add_fun, rsum_add_fun, rsum_mul,
      rsum_const_zero p (fun v => if v < p then 0 else 1) (fun v hv => by simp [hv])] at hs
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [rsum_succ' p' (fun v => if v = 0 then 0 else carryBit carries (v - 1))] at hs
    simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel] at hs
    rw [show (fun i => carryBit carries i) = carryBit carries from rfl] at hs
    rw [rsum_succ p' (carryBit carries)] at hs ⊢
    simp only [Nat.add_sub_cancel] at hmid'
    omega
  have run1 : rsum q (fun i => requiredAt (twoRunBits p q) carries (p + i)) + 1 =
      q + rsum q (fun i => carryBit carries (p + i)) := by
    have hs := rsum_congr q _ _ (fun i hi => col (p + i) (by omega))
    rw [rsum_add_fun, rsum_add_fun, rsum_mul,
      rsum_const_one q (fun i => if p + i < p then 0 else 1) (fun i _ => by simp)] at hs
    have hin : rsum q (fun i => if p + i = 0 then 0 else carryBit carries (p + i - 1)) =
        rsum q (fun i => carryBit carries (p - 1 + i)) :=
      rsum_congr q _ _ (fun i _ => by simp only [show ¬ p + i = 0 by omega, ↓reduceIte,
        show p + i - 1 = p - 1 + i by omega])
    rw [hin] at hs
    have shift := rsum_succ q (fun i => carryBit carries (p - 1 + i))
    rw [rsum_succ' q (fun i => carryBit carries (p - 1 + i))] at shift
    simp only [Nat.add_zero, show ∀ i, p - 1 + (i + 1) = p + i from fun i => by omega,
      show p - 1 + q = p + q - 1 by omega] at shift
    rw [hlast, hmid'] at shift
    omega
  have hj : j + rsum p (carryBit carries) = p + 1 := by
    have := countP_not_add p (fun v => carries.getD v false)
    simp only [j]
    unfold carryBit
    omega
  have hk : k = 1 + rsum q (fun i => carryBit carries (p + i)) := by
    simp only [k]
    rw [countP_eq_rsum]
    rfl
  -- incidences
  have inc0 : rsum p (requiredAt (twoRunBits p q) carries) =
      rsum (p + q) (fun e => selBit sel e * lowEnds order p (p + q) e) := by
    rw [rsum_low order p q hperm]
    rw [rsum_congr (p + q) _ (fun i => (decide (order.getD i 0 < p)).toNat *
        selBit sel (prevPos (p + q) i) + (decide (order.getD i 0 < p)).toNat * selBit sel i)
      (fun i hi => by rw [posdeg i hi, Nat.mul_add])]
    rw [rsum_add_fun]
    rw [← rsum_next (p + q) hN (fun i => (decide (order.getD i 0 < p)).toNat *
      selBit sel (prevPos (p + q) i))]
    rw [rsum_congr (p + q) (fun i => (decide (order.getD (nextPos (p + q) i) 0 < p)).toNat *
        selBit sel (prevPos (p + q) (nextPos (p + q) i)))
      (fun i => (decide (order.getD (nextPos (p + q) i) 0 < p)).toNat * selBit sel i)
      (fun i _ => by rw [prev_next])]
    rw [← rsum_add_fun]
    apply rsum_congr
    intro e _
    unfold lowEnds
    grind
  have inc1 : rsum q (fun i => requiredAt (twoRunBits p q) carries (p + i)) =
      rsum (p + q) (fun e => selBit sel e * highEnds order p (p + q) e) := by
    rw [rsum_high order p q hperm (requiredAt (twoRunBits p q) carries)]
    rw [rsum_congr (p + q) _ (fun i => (decide (p ≤ order.getD i 0)).toNat *
        selBit sel (prevPos (p + q) i) + (decide (p ≤ order.getD i 0)).toNat * selBit sel i)
      (fun i hi => by rw [posdeg i hi, Nat.mul_add])]
    rw [rsum_add_fun]
    rw [← rsum_next (p + q) hN (fun i => (decide (p ≤ order.getD i 0)).toNat *
      selBit sel (prevPos (p + q) i))]
    rw [rsum_congr (p + q) (fun i => (decide (p ≤ order.getD (nextPos (p + q) i) 0)).toNat *
        selBit sel (prevPos (p + q) (nextPos (p + q) i)))
      (fun i => (decide (p ≤ order.getD (nextPos (p + q) i) 0)).toNat * selBit sel i)
      (fun i _ => by rw [prev_next])]
    rw [← rsum_add_fun]
    apply rsum_congr
    intro e _
    unfold highEnds
    grind
  have allLow : rsum (p + q) (lowEnds order p (p + q)) = 2 * p := by
    unfold lowEnds
    rw [rsum_add_fun, rsum_next (p + q) hN (fun i => (decide (order.getD i 0 < p)).toNat)]
    have := rsum_low order p q hperm (fun _ => 1)
    rw [rsum_const_one p _ (fun _ _ => rfl)] at this
    simp only [Nat.mul_one] at this
    omega
  have allHigh : rsum (p + q) (highEnds order p (p + q)) = 2 * q := by
    unfold highEnds
    rw [rsum_add_fun, rsum_next (p + q) hN (fun i => (decide (p ≤ order.getD i 0)).toNat)]
    have := rsum_high order p q hperm (fun _ => 1)
    rw [rsum_const_one q _ (fun _ _ => rfl)] at this
    simp only [Nat.mul_one] at this
    omega
  have he0 : e₀ = rsum (p + q) (fun e => (decide (lowEnds order p (p + q) e = 2)).toNat) := by
    simp only [e₀]
    rw [countP_eq_rsum]
    apply rsum_congr
    intro e _
    unfold lowEnds
    cases decide (order.getD e 0 < p) <;> cases decide (order.getD (nextPos (p + q) e) 0 < p) <;>
      rfl
  have he1 : e₁ = rsum (p + q) (fun e => (decide (highEnds order p (p + q) e = 2)).toNat) := by
    simp only [e₁]
    rw [countP_eq_rsum]
    apply rsum_congr
    intro e _
    unfold highEnds
    cases decide (p ≤ order.getD e 0) <;> cases decide (p ≤ order.getD (nextPos (p + q) e) 0) <;>
      rfl
  -- the pointwise balance of the ends of each edge
  have sum_ends : ∀ e, lowEnds order p (p + q) e + highEnds order p (p + q) e = 2 := by
    intro e
    unfold lowEnds highEnds
    have h1 := ends_sum (order.getD e 0) p
    have h2 := ends_sum (order.getD (nextPos (p + q) e) 0) p
    omega
  have sel_le : ∀ e, selBit sel e ≤ 1 := fun e => by unfold selBit; cases sel.getD e false <;> simp
  have key := rsum_congr (p + q)
    (fun e => lowEnds order p (p + q) e + 2 * (selBit sel e * highEnds order p (p + q) e) +
      2 * (decide (highEnds order p (p + q) e = 2)).toNat +
      4 * (selBit sel e * (decide (lowEnds order p (p + q) e = 2)).toNat))
    (fun e => highEnds order p (p + q) e + 2 * (selBit sel e * lowEnds order p (p + q) e) +
      2 * (decide (lowEnds order p (p + q) e = 2)).toNat +
      4 * (selBit sel e * (decide (highEnds order p (p + q) e = 2)).toNat))
    (fun e _ => by
      have hs := sum_ends e
      have hb := sel_le e
      generalize lowEnds order p (p + q) e = a at hs ⊢
      generalize highEnds order p (p + q) e = b at hs ⊢
      generalize selBit sel e = x at hb ⊢
      have : (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 0) := by omega
      have hx : x = 0 ∨ x = 1 := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with rfl | rfl <;> rfl)
  simp only [rsum_add_fun, rsum_mul] at key
  have hu : rsum (p + q) (fun e => selBit sel e * (decide (lowEnds order p (p + q) e = 2)).toNat) ≤
      rsum (p + q) (fun e => (decide (lowEnds order p (p + q) e = 2)).toNat) :=
    rsum_le _ _ _ (fun e _ => by have := sel_le e; cases decide (lowEnds order p (p + q) e = 2) <;>
      simp <;> omega)
  have hw : rsum (p + q) (fun e => selBit sel e * (decide (highEnds order p (p + q) e = 2)).toNat) ≤
      rsum (p + q) (fun e => (decide (highEnds order p (p + q) e = 2)).toNat) :=
    rsum_le _ _ _ (fun e _ => by have := sel_le e; cases decide (highEnds order p (p + q) e = 2) <;>
      simp <;> omega)
  rw [← inc0, ← inc1, allLow, allHigh, ← he0, ← he1] at key
  rw [← he0] at hu
  rw [← he1] at hw
  omega

/-- In the zero run the carries never return from one to zero. -/
theorem zero_run_monotone (p q : Nat) (carries : List Bool)
    (feas : CarryFeasible (twoRunBits p q) false carries) (v : Nat) (hv : v + 1 < p)
    (h : carries.getD v false = true) : carries.getD (v + 1) false = true := by
  have fe := feasible_equation _ false carries feas (v + 1)
    (by rw [twoRunBits_length]; omega)
  rw [twoRunBits_getD p q (v + 1) (by omega)] at fe
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h, Bool.toNat_true,
    show v + 1 < p from hv] at fe
  cases hc : carries.getD (v + 1) false
  · rw [hc] at fe
    simp only [Bool.toNat_false] at fe
    omega
  · rfl

/-- In the one run the carries never return from zero to one. -/
theorem one_run_monotone (p q : Nat) (carries : List Bool)
    (feas : CarryFeasible (twoRunBits p q) false carries) (v : Nat) (hpv : p ≤ v)
    (hv : v + 1 < p + q) (h : carries.getD v false = false) :
    carries.getD (v + 1) false = false := by
  have fe := feasible_equation _ false carries feas (v + 1)
    (by rw [twoRunBits_length]; omega)
  have hfeas := feas
  rw [twoRunBits_getD p q (v + 1) (by omega)] at fe
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h, Bool.toNat_false,
    show ¬ v + 1 < p by omega] at fe
  have hle := feasible_required_le _ false carries feas (v + 1)
  cases hc : carries.getD (v + 1) false
  · rfl
  · rw [hc] at fe
    simp only [Bool.toNat_true] at fe
    omega

end DegreeBalance

end OpenNotebook
