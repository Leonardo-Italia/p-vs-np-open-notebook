import OpenNotebook.DualRankCount
import OpenNotebook.WitnessCapacity

set_option autoImplicit false
set_option warningAsError true

/-!
# The padded Exact-One count (Note 02, witness capacity)

A formula on `n` variables is a list of index triples; an assignment is a Boolean list of length
`n`, and a clause is satisfied when exactly one of its three variables is true. For a chosen
variable `v`, attach `m` clause pairs `(v, aᵢ, bᵢ), (aᵢ, cᵢ, dᵢ)` on four fresh variables each.
If the formula has `S₀` and `S₁` satisfying assignments with `v` false and true, the padded
formula has exactly `3^m S₀ + 2^m S₁` satisfying assignments.

Counting Boolean lists of length `n` is counting assignments `Fin n → Bool`: the two are in
bijection by indexing.
-/

namespace OpenNotebook

/-! ## Splitting assignments -/

theorem sum_flatMap_pair {α : Type} (l : List α) (g h : α → List Bool) (F : List Bool → Nat) :
    ((l.flatMap (fun x => [g x, h x])).map F).sum = (l.map (fun x => F (g x) + F (h x))).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil]
    omega

/-- Counting assignments of `n + k` variables by their first `n` values. -/
theorem countP_allBoolLists_add (n k : Nat) (P : List Bool → Bool) :
    (allBoolLists (n + k)).countP P =
      ((allBoolLists n).map (fun l₁ => (allBoolLists k).countP (fun l₂ => P (l₁ ++ l₂)))).sum := by
  induction n generalizing P with
  | zero => simp [allBoolLists]
  | succ n ih =>
    rw [Nat.succ_add, countP_allBoolLists_succ, ih, ih]
    simp only [allBoolLists]
    rw [sum_flatMap_pair, sum_map_add_nat]
    simp only [List.cons_append]

theorem sum_indicator_mul {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    (l.map (fun x => (if p x = true then 1 else 0) * c)).sum = l.countP p * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, Nat.add_mul]
    omega

theorem mul_sum_map {α : Type} (l : List α) (f : α → Nat) (k : Nat) :
    k * (l.map f).sum = (l.map (fun x => k * f x)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

/-! ## Formulas as index triples -/

/-- A clause is satisfied when exactly one of its variables is true. -/
def clauseSat (l : List Bool) (c : Nat × Nat × Nat) : Bool :=
  decide ((l.getD c.1 false).toNat + (l.getD c.2.1 false).toNat + (l.getD c.2.2 false).toNat = 1)

def formulaSat (f : List (Nat × Nat × Nat)) (l : List Bool) : Bool := f.all (clauseSat l)

/-- Satisfying assignments with the variable `v` set to `b`. -/
def valueCount (n : Nat) (f : List (Nat × Nat × Nat)) (v : Nat) (b : Bool) : Nat :=
  (allBoolLists n).countP (fun l => formulaSat f l && (l.getD v false == b))

def satCount (n : Nat) (f : List (Nat × Nat × Nat)) : Nat :=
  (allBoolLists n).countP (formulaSat f)

/-- Every index of the formula is a variable. -/
def InRange (n : Nat) (f : List (Nat × Nat × Nat)) : Prop :=
  ∀ c, c ∈ f → c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n

/-- The clause pairs `(v, aⱼ, bⱼ), (aⱼ, cⱼ, dⱼ)` on the fresh variables `n + 4j, …, n + 4j + 3`. -/
def padClauses (n v : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | j + 1 => padClauses n v j ++ [(v, n + 4 * j, n + 4 * j + 1), (n + 4 * j, n + 4 * j + 2, n + 4 * j + 3)]

/-- The local test of one pair of padding clauses. -/
def gadget (b : Bool) (l : List Bool) (o : Nat) : Bool :=
  decide (b.toNat + (l.getD o false).toNat + (l.getD (o + 1) false).toNat = 1 ∧
    (l.getD o false).toNat + (l.getD (o + 2) false).toNat + (l.getD (o + 3) false).toNat = 1)

/-- All `m` padding pairs on fresh variables `0, …, 4m - 1`. -/
def padsOn (b : Bool) (fresh : List Bool) : Nat → Bool
  | 0 => true
  | j + 1 => padsOn b fresh j && gadget b fresh (4 * j)

theorem gadget_count (b : Bool) :
    (allBoolLists 4).countP (fun l => gadget b l 0) = if b then 2 else 3 := by
  cases b <;> decide

theorem getD_append_left (l₁ l₂ : List Bool) (i : Nat) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right (l₁ l₂ : List Bool) (i : Nat) :
    (l₁ ++ l₂).getD (l₁.length + i) false = l₂.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem gadget_append_right (b : Bool) (l₁ l₂ : List Bool) (o : Nat) :
    gadget b (l₁ ++ l₂) (l₁.length + o) = gadget b l₂ o := by
  unfold gadget
  rw [getD_append_right, show l₁.length + o + 1 = l₁.length + (o + 1) by omega, getD_append_right,
    show l₁.length + o + 2 = l₁.length + (o + 2) by omega, getD_append_right,
    show l₁.length + o + 3 = l₁.length + (o + 3) by omega, getD_append_right]

theorem gadget_append_left (b : Bool) (l₁ l₂ : List Bool) (o : Nat) (h : o + 3 < l₁.length) :
    gadget b (l₁ ++ l₂) o = gadget b l₁ o := by
  unfold gadget
  rw [getD_append_left _ _ _ (by omega), getD_append_left _ _ _ (by omega),
    getD_append_left _ _ _ (by omega), getD_append_left _ _ _ (by omega)]

theorem padsOn_append (b : Bool) (l₁ l₂ : List Bool) (j : Nat) (h : 4 * j ≤ l₁.length) :
    padsOn b (l₁ ++ l₂) j = padsOn b l₁ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [padsOn]
    rw [ih (by omega), gadget_append_left _ _ _ _ (by omega)]

/-- The padding pairs are independent: `m` pairs have `g(b)^m` completions. -/
theorem padsOn_count (b : Bool) (m : Nat) :
    (allBoolLists (4 * m)).countP (fun l => padsOn b l m) = (if b then 2 else 3) ^ m := by
  induction m with
  | zero => simp [allBoolLists, padsOn]
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by omega, countP_allBoolLists_add]
    have each : ∀ l₁, l₁ ∈ allBoolLists (4 * m) →
        (allBoolLists 4).countP (fun l₂ => padsOn b (l₁ ++ l₂) (m + 1)) =
          (if padsOn b l₁ m then 1 else 0) * (if b then 2 else 3) := by
      intro l₁ hl₁
      have hlen := (mem_allBoolLists _ _).mp hl₁
      have eq : (allBoolLists 4).countP (fun l₂ => padsOn b (l₁ ++ l₂) (m + 1)) =
          (allBoolLists 4).countP (fun l₂ => padsOn b l₁ m && gadget b l₂ 0) := by
        apply List.countP_congr
        intro l₂ _
        simp only [padsOn]
        rw [padsOn_append _ _ _ _ (by omega), show 4 * m = l₁.length + 0 by omega,
          gadget_append_right]
      rw [eq]
      cases hp : padsOn b l₁ m
      · simp
      · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
        exact gadget_count b
    rw [sum_map_congr_nat _ _ _ each, sum_indicator_mul, ih, Nat.pow_succ]

theorem all_congr_mem {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x, x ∈ l → p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem formulaSat_append_left (n : Nat) (f : List (Nat × Nat × Nat)) (hf : InRange n f)
    (core fresh : List Bool) (hlen : core.length = n) :
    formulaSat f (core ++ fresh) = formulaSat f core := by
  unfold formulaSat
  apply all_congr_mem
  intro c hc
  obtain ⟨h1, h2, h3⟩ := hf c hc
  unfold clauseSat
  rw [getD_append_left _ _ _ (by omega), getD_append_left _ _ _ (by omega),
    getD_append_left _ _ _ (by omega)]

theorem padClauses_sat (n v : Nat) (hv : v < n) (core fresh : List Bool) (hlen : core.length = n)
    (m : Nat) : formulaSat (padClauses n v m) (core ++ fresh) = padsOn (core.getD v false) fresh m := by
  subst hlen
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [padClauses, padsOn, formulaSat, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true] at ih ⊢
    rw [ih]
    simp only [clauseSat, gadget, Nat.add_assoc, getD_append_right,
      getD_append_left _ _ _ hv, Bool.decide_and]

/-- **Padding count.** With `S₀` and `S₁` satisfying assignments at the two values of `v`, the
padded formula has exactly `3^m S₀ + 2^m S₁` satisfying assignments. -/
theorem padded_count (n v m : Nat) (f : List (Nat × Nat × Nat)) (hf : InRange n f) (hv : v < n) :
    satCount (n + 4 * m) (f ++ padClauses n v m) =
      3 ^ m * valueCount n f v false + 2 ^ m * valueCount n f v true := by
  unfold satCount valueCount
  rw [countP_allBoolLists_add]
  have each : ∀ core, core ∈ allBoolLists n →
      (allBoolLists (4 * m)).countP (fun fresh => formulaSat (f ++ padClauses n v m) (core ++ fresh)) =
        (if formulaSat f core = true then 1 else 0) * (if core.getD v false then 2 else 3) ^ m := by
    intro core hcore
    have hlen := (mem_allBoolLists _ _).mp hcore
    have split : ∀ fresh, formulaSat (f ++ padClauses n v m) (core ++ fresh) =
        (formulaSat f core && padsOn (core.getD v false) fresh m) := by
      intro fresh
      have : formulaSat (f ++ padClauses n v m) (core ++ fresh) =
          (formulaSat f (core ++ fresh) && formulaSat (padClauses n v m) (core ++ fresh)) := by
        simp only [formulaSat, List.all_append]
      rw [this, formulaSat_append_left n f hf core fresh hlen, padClauses_sat n v hv core fresh hlen]
    simp only [split]
    cases hs : formulaSat f core
    · simp
    · simp only [Bool.true_and, ↓reduceIte, Nat.one_mul]
      exact padsOn_count _ m
  rw [sum_map_congr_nat _ _ _ each, countP_eq_sum, countP_eq_sum, mul_sum_map, mul_sum_map,
    ← sum_map_add_nat]
  apply sum_map_congr_nat
  intro core _
  cases formulaSat f core <;> cases core.getD v false <;> simp

theorem satCount_split (n : Nat) (f : List (Nat × Nat × Nat)) (v : Nat) :
    satCount n f = valueCount n f v false + valueCount n f v true := by
  unfold satCount valueCount
  apply countP_split
  · intro l _ _
    cases l.getD v false <;> simp
  · intro l _ h
    cases l.getD v false <;> simp at h

/-- Padding preserves satisfiability. -/
theorem padded_satisfiable (n v m : Nat) (f : List (Nat × Nat × Nat)) (hf : InRange n f)
    (hv : v < n) : 0 < satCount (n + 4 * m) (f ++ padClauses n v m) ↔ 0 < satCount n f := by
  rw [padded_count n v m f hf hv, satCount_split n f v]
  have h3 : 0 < 3 ^ m := Nat.pow_pos (by omega)
  have h2 : 0 < 2 ^ m := Nat.pow_pos (by omega)
  constructor
  · intro h
    apply Nat.pos_of_ne_zero
    intro h0
    have e0 : valueCount n f v false = 0 := by omega
    have e1 : valueCount n f v true = 0 := by omega
    rw [e0, e1] at h
    simp at h
  · intro h
    rcases Nat.eq_zero_or_pos (valueCount n f v false) with h0 | h0
    · have h1 : 0 < valueCount n f v true := by omega
      exact Nat.lt_of_lt_of_le (Nat.mul_pos h2 h1) (Nat.le_add_left _ _)
    · exact Nat.lt_of_lt_of_le (Nat.mul_pos h3 h0) (Nat.le_add_right _ _)

/-- **Witness capacity of a few-run replacement.** Suppose a single-cycle instance with `r`
constant target blocks of total length `N` has as many solutions as the padded formula of a
satisfiable core. Then `r^r 2^m ≤ 2 (r + N)^r`. -/
theorem few_run_capacity (n v m : Nat) (f : List (Nat × Nat × Nat)) (hf : InRange n f) (hv : v < n)
    (hsat : 0 < satCount n f) (order : List Nat) (blocks : List (Bool × Nat))
    (hperm : order.Perm (List.range (blockBits blocks).length)) (hne : blockBits blocks ≠ [])
    (hcount : (allBoolLists order.length).countP
        (fun sel => decide (cycleSum order sel = binaryValue (blockBits blocks))) =
      satCount (n + 4 * m) (f ++ padClauses n v m)) :
    blocks.length ^ blocks.length * 2 ^ m ≤
      2 * (blocks.length + (blockBits blocks).length) ^ blocks.length := by
  apply witness_capacity order blocks hperm hne m
  rw [hcount, padded_count n v m f hf hv]
  apply padded_count_ge
  rw [← satCount_split n f v]
  exact hsat

end OpenNotebook
