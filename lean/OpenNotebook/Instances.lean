import OpenNotebook.CrossoverBlocks
import OpenNotebook.PaddingCount

set_option autoImplicit false
set_option warningAsError true

/-!
# Instances with selection edges

An instance is a list of selection edges `(u, v)` between bit columns, each of weight
`2^u + 2^v`, and a target. Parallel edges and any graph shape are allowed. `solutionCount`
counts the selections whose weights sum to the target.

* `solutionCount_perm`: the count depends only on the multiset of edges.
* `split_gap`: a sum whose low part is below `2^{g+1}` meets a target exactly when a binary carry
  crosses the gap `g`.
* `lowTotal_le`: if every column is an endpoint of at most two edges, the endpoints below `g`
  weigh at most `2^{g+1} - 2`.

This is the infrastructure for the block insertions of Notes 09–12.
-/

namespace OpenNotebook

namespace Instances

/-! ## Counting selections -/

/-- The weight `2^u + 2^v` of a selection edge. -/
def edgeWeight (e : Nat × Nat) : Nat := 2 ^ e.1 + 2 ^ e.2

/-- The number of selections of the edges whose weights sum to `T`. -/
def solutionCount (edges : List (Nat × Nat)) (T : Nat) : Nat :=
  (allBoolLists edges.length).countP (fun x => selectedSum x (edges.map edgeWeight) == T)

/-- The number of sub-multisets of `ws` with sum `T`, by the first weight. -/
def numSubsets : List Nat → Nat → Nat
  | [], T => if T = 0 then 1 else 0
  | w :: ws, T => numSubsets ws T + if w ≤ T then numSubsets ws (T - w) else 0

theorem numSubsets_eq (ws : List Nat) (T : Nat) :
    numSubsets ws T = (allBoolLists ws.length).countP (fun x => selectedSum x ws == T) := by
  induction ws generalizing T with
  | nil =>
    simp only [numSubsets, List.length_nil, allBoolLists, List.countP_cons, List.countP_nil,
      selectedSum_nil_left]
    by_cases h : T = 0
    · subst h; rfl
    · simp [h, Ne.symm h]
  | cons w ws ih =>
    simp only [numSubsets, List.length_cons]
    rw [countP_allBoolLists_succ]
    have h0 : (allBoolLists ws.length).countP (fun l => selectedSum (false :: l) (w :: ws) == T) =
        numSubsets ws T := by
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

theorem numSubsets_swap (a b : Nat) (ws : List Nat) (T : Nat) :
    numSubsets (a :: b :: ws) T = numSubsets (b :: a :: ws) T := by
  simp only [numSubsets]
  by_cases ha : a ≤ T <;> by_cases hb : b ≤ T <;> simp only [ha, hb, ↓reduceIte]
  · by_cases hab : b ≤ T - a
    · have hba : a ≤ T - b := by omega
      simp only [hab, hba, ↓reduceIte, show T - a - b = T - b - a by omega]
      omega
    · have hba : ¬ a ≤ T - b := by omega
      simp only [hab, hba, ↓reduceIte]
      omega
  · have : ¬ b ≤ T - a := by omega
    simp only [this, ↓reduceIte]
    omega
  · have : ¬ a ≤ T - b := by omega
    simp only [this, ↓reduceIte]
    omega

/-- **The count depends only on the multiset of weights.** -/
theorem numSubsets_perm {ws ws' : List Nat} (h : ws.Perm ws') (T : Nat) :
    numSubsets ws T = numSubsets ws' T := by
  induction h generalizing T with
  | nil => rfl
  | cons x _ ih => simp only [numSubsets, ih]
  | swap x y l => exact numSubsets_swap y x l T
  | trans _ _ ih₁ ih₂ => exact (ih₁ T).trans (ih₂ T)

theorem solutionCount_eq (edges : List (Nat × Nat)) (T : Nat) :
    solutionCount edges T = numSubsets (edges.map edgeWeight) T := by
  rw [numSubsets_eq, List.length_map]
  rfl

/-- **Reordering the edges does not change the count.** -/
theorem solutionCount_perm {edges edges' : List (Nat × Nat)} (h : edges.Perm edges') (T : Nat) :
    solutionCount edges T = solutionCount edges' T := by
  rw [solutionCount_eq, solutionCount_eq]
  exact numSubsets_perm (h.map _) T

/-! ## Selected sums -/

theorem selectedSum_append (x y : List Bool) (ws vs : List Nat) (h : x.length = ws.length) :
    selectedSum (x ++ y) (ws ++ vs) = selectedSum x ws + selectedSum y vs := by
  unfold selectedSum
  rw [List.zipWith_append h, List.sum_append]

theorem selectedSum_map_add {α : Type} (x : List Bool) (es : List α) (f g : α → Nat) :
    selectedSum x (es.map (fun e => f e + g e)) =
      selectedSum x (es.map f) + selectedSum x (es.map g) := by
  induction es generalizing x with
  | nil => simp [selectedSum]
  | cons e es ih =>
    cases x with
    | nil => simp [selectedSum]
    | cons b x =>
      simp only [List.map_cons, selectedSum_cons, ih x]
      rw [Nat.mul_add]
      omega

theorem selectedSum_map_mul {α : Type} (x : List Bool) (es : List α) (k : Nat) (f : α → Nat) :
    selectedSum x (es.map (fun e => k * f e)) = k * selectedSum x (es.map f) := by
  induction es generalizing x with
  | nil => simp [selectedSum]
  | cons e es ih =>
    cases x with
    | nil => simp [selectedSum]
    | cons b x =>
      simp only [List.map_cons, selectedSum_cons, ih x]
      rw [Nat.mul_add, Nat.mul_left_comm]

theorem selectedSum_map_le {α : Type} (x : List Bool) (es : List α) (f : α → Nat) :
    selectedSum x (es.map f) ≤ (es.map f).sum := selectedSum_le x _

/-! ## Target values -/

theorem binaryValue_append (xs ys : List Bool) :
    binaryValue (xs ++ ys) = binaryValue xs + 2 ^ xs.length * binaryValue ys := by
  induction xs with
  | nil => simp [binaryValue]
  | cons a xs ih =>
    simp only [List.cons_append, binaryValue, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ xs.length)]
    omega

theorem binaryValue_lt (bits : List Bool) : binaryValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit rest ih =>
    cases bit <;> simp only [binaryValue, Bool.toNat_false, Bool.toNat_true, List.length_cons,
      Nat.pow_succ] <;> omega

/-! ## Splitting at a gap -/

theorem split_gap_aux (X L H TL TH : Nat) (hX : 0 < X) (hTL : TL < X) (hL : L < 2 * X) :
    L + X * H = TL + X * TH ↔ ∃ c : Bool, L = TL + X * c.toNat ∧ c.toNat + H = TH := by
  constructor
  · intro h
    have hmod : L % X = TL := by
      have := congrArg (· % X) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hTL] at this
      exact this
    have hdiv := Nat.div_add_mod L X
    have hq : L / X < 2 := by
      rw [Nat.div_lt_iff_lt_mul hX]; omega
    generalize L / X = q at hdiv hq
    rw [hmod] at hdiv
    have key : X * (q + H) = X * TH := by rw [Nat.mul_add]; omega
    have hqH := Nat.eq_of_mul_eq_mul_left hX key
    obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · refine ⟨false, ?_, ?_⟩
      · rw [Bool.toNat_false, Nat.mul_zero, Nat.add_zero]
        rw [Nat.mul_zero, Nat.zero_add] at hdiv
        exact hdiv.symm
      · rw [Bool.toNat_false]; exact hqH
    · refine ⟨true, ?_, ?_⟩
      · rw [Bool.toNat_true, Nat.mul_one]
        rw [Nat.mul_one] at hdiv
        omega
      · rw [Bool.toNat_true]; exact hqH
  · rintro ⟨c, h1, h2⟩
    rw [h1, ← h2, Nat.mul_add]
    omega

/-- **A binary carry crosses the gap.** If the low part of a sum is below `2^{g+1}` and the low
part of the target below `2^g`, the sum meets the target exactly when some carry `c ∈ {0, 1}`
makes the low parts agree up to `2^g c` and the high parts agree after adding `c`. -/
theorem split_gap (g L H TL TH : Nat) (hTL : TL < 2 ^ g) (hL : L < 2 ^ (g + 1)) :
    L + 2 ^ g * H = TL + 2 ^ g * TH ↔
      ∃ c : Bool, L = TL + 2 ^ g * c.toNat ∧ c.toNat + H = TH := by
  have h2 : 2 ^ (g + 1) = 2 * 2 ^ g := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2] at hL
  exact split_gap_aux _ _ _ _ _ (Nat.pow_pos (by decide)) hTL hL

/-- The carry across the gap is unique. -/
theorem gap_carry_unique (g TL L : Nat) (c c' : Bool) (h : L = TL + 2 ^ g * c.toNat)
    (h' : L = TL + 2 ^ g * c'.toNat) : c = c' := by
  have hX : 0 < 2 ^ g := Nat.pow_pos (by decide)
  cases c <;> cases c' <;> simp at h h' ⊢ <;> omega

/-! ## Endpoints below a gap -/

/-- The endpoints of the edges, each edge contributing two. -/
def endpoints (edges : List (Nat × Nat)) : List Nat := edges.flatMap (fun e => [e.1, e.2])

def lowPart (g u : Nat) : Nat := if u < g then 2 ^ u else 0

/-- The total weight of the endpoints below `g`. -/
def lowTotal (g : Nat) (edges : List (Nat × Nat)) : Nat := ((endpoints edges).map (lowPart g)).sum

theorem sum_map_zero {α : Type} (l : List α) : (l.map (fun _ => 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]

theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sum_lowPart_eq (g : Nat) (E : List Nat) :
    (E.map (lowPart g)).sum = ((List.range g).map (fun v => E.count v * 2 ^ v)).sum := by
  induction E with
  | nil => simp only [List.map_nil, List.sum_nil, List.count_nil, Nat.zero_mul, sum_map_zero]
  | cons u E ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
    rw [show ((List.range g).map (fun v => (E.count v + if (u == v) = true then 1 else 0) * 2 ^ v))
        = (List.range g).map (fun v => E.count v * 2 ^ v + (if v = u then 2 ^ v else 0)) from
      List.map_congr_left (fun v _ => by
        by_cases h : v = u
        · simp [h, Nat.add_mul]
        · simp [h, Ne.symm h])]
    rw [sum_map_add_nat]
    have : ((List.range g).map (fun v => if v = u then 2 ^ v else 0)).sum = lowPart g u := by
      unfold lowPart
      clear ih
      induction g with
      | zero => simp
      | succ g ihg =>
        rw [List.range_succ, List.map_append, List.sum_append, ihg]
        by_cases h1 : u < g
        · simp [h1, show u < g + 1 by omega, show g ≠ u by omega]
        · by_cases h2 : u = g
          · subst h2; simp
          · simp [h1, show ¬ u < g + 1 by omega, Ne.symm h2]
    omega

theorem sum_range_pow (g : Nat) : ((List.range g).map (fun v => 2 ^ v)).sum + 1 = 2 ^ g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.pow_succ]
    simp
    omega

/-- **At most two endpoints per column.** The endpoints below `g` then weigh at most
`2^{g+1} - 2`. -/
theorem lowTotal_le (g : Nat) (edges : List (Nat × Nat))
    (hdeg : ∀ v, (endpoints edges).count v ≤ 2) : lowTotal g edges + 2 ≤ 2 ^ (g + 1) := by
  unfold lowTotal
  rw [sum_lowPart_eq]
  have hle : ((List.range g).map (fun v => (endpoints edges).count v * 2 ^ v)).sum ≤
      ((List.range g).map (fun v => 2 * 2 ^ v)).sum :=
    sum_map_le _ _ _ (fun v _ => Nat.mul_le_mul_right _ (hdeg v))
  have hle' : ((List.range g).map (fun v => (endpoints edges).count v * 2 ^ v)).sum ≤
      2 * ((List.range g).map (fun v => 2 ^ v)).sum := by
    rw [mul_sum_map]; exact hle
  have h2 : ((List.range g).map (fun v => 2 ^ v)).sum + 1 = 2 ^ g := sum_range_pow g
  rw [Nat.pow_succ]
  omega

end Instances

end OpenNotebook
