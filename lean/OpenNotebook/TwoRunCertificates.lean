import OpenNotebook.DegreeBalance
import OpenNotebook.SwitchRelations
import OpenNotebook.CarryProfiles
import OpenNotebook.SeparationFamily

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite certificates for two runs (Note 06)

The section *Two runs after gluing* of Note 06 takes the target `0^p 1^q` in bit order with
carry one between the runs. A solution then has one switch in each run, at the one-based slots
`j` and `k`: the zero-run degrees are `0` before the switch, `2` at it and `1` after, and the
one-run degrees are `2`, `0` and `1`. This file builds the carry vector of every switch cell and
checks three finite certificates of the subsections in the carry model of `CarryCycles`.

* `switch_feasible`, `switch_required`: for all `p, q` and all switch slots the carry vector
  rising at the zero-run switch and falling after the one-run switch is admissible, with these
  required degrees. `switch_solution` turns a selection with these degrees into a solution.
* `hole_*`: *A hole after the closure test*, with `p = 2`, `q = 6` and `j = 1`. The cells
  `k = 1, 3, 5` pass the band, parity and closure tests, but only `k = 1` and `k = 5` have a
  selection.
* `monge_*`: *The scalar prefix cost fails the Monge test inside a closure class*, with
  `p = q = 5`: the six scalar costs of the table, the two mixed differences `-8` and `12`, and the
  row minima at the columns `1, 3, 1`.
* `gadget_*`: the partial maps of the neutral four-vertex threshold-conflict gadget.
-/

namespace OpenNotebook
namespace TwoRunCertificates

open DegreeBalance CarryProfiles

/-! ## The carry vector of a switch cell -/

/-- The required degree of the zero-run column `v` with the switch at the one-based slot `j`. -/
def zeroDeg (j v : Nat) : Nat := if v + 1 < j then 0 else if v + 1 = j then 2 else 1

/-- The required degree of the one-run column `v` with the switch at the one-based slot `k`. -/
def oneDeg (p k v : Nat) : Nat := if v + 1 < p + k then 2 else if v + 1 = p + k then 0 else 1

/-- The required degree of column `v` with the switches at the one-based slots `j` and `k`. -/
def switchDeg (p j k v : Nat) : Nat := if v < p then zeroDeg j v else oneDeg p k v

/-- The carry out of column `v`: one from the zero-run switch up to the column before the
one-run switch. -/
def switchCarry (p j k v : Nat) : Bool := decide (j ≤ v + 1 ∧ v + 1 < p + k)

/-- The carry vector `c₁, …, c_N` of the switch cell `(j, k)`. -/
def switchCarries (p q j k : Nat) : List Bool := (List.range (p + q)).map (switchCarry p j k)

theorem twoRunBits_eq (p q : Nat) :
    twoRunBits p q = (List.range (p + q)).map (fun v => decide (p ≤ v)) := by
  apply List.ext_getElem
  · simp [twoRunBits]
  · intro i h1 h2
    have hi : i < p + q := by simpa using h2
    have e := twoRunBits_getD p q i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at e
    rw [List.getElem_map, List.getElem_range]
    by_cases hv : i < p
    · have : (twoRunBits p q)[i] = false := by
        cases hb : (twoRunBits p q)[i]
        · rfl
        · rw [hb] at e; simp [hv] at e
      rw [this]
      exact (decide_eq_false (by omega)).symm
    · have : (twoRunBits p q)[i] = true := by
        cases hb : (twoRunBits p q)[i]
        · rw [hb] at e; simp [hv] at e
        · rfl
      rw [this]
      exact (decide_eq_true (by omega)).symm

theorem toNat_bit (p v : Nat) : (decide (p ≤ v)).toNat = if p ≤ v then 1 else 0 := by
  by_cases h : p ≤ v <;> simp [h]

theorem toNat_switchCarry (p j k v : Nat) :
    (switchCarry p j k v).toNat = if j ≤ v + 1 ∧ v + 1 < p + k then 1 else 0 := by
  by_cases h : j ≤ v + 1 ∧ v + 1 < p + k <;> simp [switchCarry, h]

theorem prev_switch (p j k v : Nat) :
    (if v = 0 then 0 else (switchCarry p j k (v - 1)).toNat) =
      if 1 ≤ v ∧ j ≤ v ∧ v < p + k then 1 else 0 := by
  rw [toNat_switchCarry]
  repeat' split
  all_goals omega

/-- The carry vector of a switch cell is admissible. -/
theorem switch_feasible (p q j k : Nat) (hj : 1 ≤ j ∧ j ≤ p) (hk : 1 ≤ k ∧ k ≤ q) :
    CarryFeasible (twoRunBits p q) false (switchCarries p q j k) := by
  rw [twoRunBits_eq]
  apply carryFeasible_fun
  · intro v _
    rw [prev_switch p j k v, toNat_bit, toNat_switchCarry]
    repeat' split
    all_goals omega
  · intro _
    exact decide_eq_false (by omega)

/-- Its required degrees are those of the switch cell. -/
theorem switch_required (p q j k : Nat) (hj : 1 ≤ j ∧ j ≤ p) (hk : 1 ≤ k ∧ k ≤ q) (v : Nat)
    (hv : v < p + q) : requiredAt (twoRunBits p q) (switchCarries p q j k) v = switchDeg p j k v := by
  rw [twoRunBits_eq]
  unfold switchCarries
  rw [requiredAt_fun _ _ _ v hv, prev_switch p j k v, toNat_bit, toNat_switchCarry]
  unfold switchDeg zeroDeg oneDeg
  repeat' split
  all_goals omega

theorem required_map (p q j k : Nat) (hj : 1 ≤ j ∧ j ≤ p) (hk : 1 ≤ k ∧ k ≤ q)
    (order : List Nat) (hperm : order.Perm (List.range (p + q))) :
    order.map (requiredAt (twoRunBits p q) (switchCarries p q j k)) = order.map (switchDeg p j k) := by
  apply List.map_congr_left
  intro v hv
  exact switch_required p q j k hj hk v (List.mem_range.mp (hperm.subset hv))

/-- A selection with the degrees of a switch cell solves the weighted equation, and the carry
vector of the cell is its only carry vector. -/
theorem switch_solution (p q j k : Nat) (hj : 1 ≤ j ∧ j ≤ p) (hk : 1 ≤ k ∧ k ≤ q)
    (order : List Nat) (hperm : order.Perm (List.range (p + q))) (sel : List Bool)
    (hlen : sel.length = order.length) (h : cycleDegrees sel = order.map (switchDeg p j k)) :
    cycleSum order sel = binaryValue (twoRunBits p q) ∧
      ∀ c, CarryFeasible (twoRunBits p q) false c →
        cycleDegrees sel = order.map (requiredAt (twoRunBits p q) c) → c = switchCarries p q j k := by
  have hperm' : order.Perm (List.range (twoRunBits p q).length) := by
    rw [twoRunBits_length]
    exact hperm
  have hc : CarryFeasible (twoRunBits p q) false (switchCarries p q j k) ∧
      cycleDegrees sel = order.map (requiredAt (twoRunBits p q) (switchCarries p q j k)) :=
    ⟨switch_feasible p q j k hj hk, by rw [required_map p q j k hj hk order hperm]; exact h⟩
  refine ⟨(cycleSolution_iff order _ hperm' sel hlen).mpr ⟨_, hc⟩, fun c hf hd => ?_⟩
  exact cycleSolution_carries_unique order _ hperm' sel c _ ⟨hf, hd⟩ hc

/-- The number of selections with the degrees of a switch cell. -/
theorem switch_count (D : List Nat) (hD : D ≠ []) :
    (allBoolLists D.length).countP (fun sel => decide (cycleDegrees sel = D)) = cycleCount D :=
  count_degrees D hD

/-! ## Filters -/

/-- The number `h` of selection edges internal to a run: pairs of consecutive vertices of the
traversal, the closing edge included, in the same run. -/
def internal (p : Nat) (order : List Nat) : Nat :=
  (RunTrees.pathEdges (order ++ order.take 1)).countP (fun e => decide (e.1 < p) == decide (e.2 < p))

/-- The band and parity tests: `4 - h ≤ j + k ≤ 4 + h` and `j + k ≡ 4 + h (mod 2)`. -/
def Band (h j k : Nat) : Prop := 4 ≤ j + k + h ∧ j + k ≤ 4 + h ∧ (j + k) % 2 = (4 + h) % 2

instance (h j k : Nat) : Decidable (Band h j k) := by unfold Band; infer_instance

/-- The signed degree sum `P_N = Σ (-1)^t d_t`, with traversal index `t` from one. -/
def altSum : List Nat → Int
  | [] => 0
  | d :: rest => -(d : Int) - altSum rest

/-- Closure alone: `P_N = 0` for even `N` and `P_N = -2b` for odd `N`, for some seed `b`. -/
def Closes (D : List Nat) : Prop :=
  if D.length % 2 = 0 then altSum D = 0 else altSum D = -2 ∨ altSum D = 0

instance (D : List Nat) : Decidable (Closes D) := by unfold Closes; infer_instance

/-! ## A hole after the closure test -/

/-- The traversal `(6,1,0,3,4,5,2,7)` of the columns of `0^2 1^6`. -/
def holeOrder : List Nat := [6, 1, 0, 3, 4, 5, 2, 7]

theorem hole_perm : holeOrder.Perm (List.range (2 + 6)) := by decide

/-- The degree word of the cell `(1, k)` in traversal order. -/
def holeWord (k : Nat) : List Nat := holeOrder.map (switchDeg 2 1 k)

theorem hole_required (k : Nat) (hk : 1 ≤ k ∧ k ≤ 6) :
    holeOrder.map (requiredAt (twoRunBits 2 6) (switchCarries 2 6 1 k)) = holeWord k :=
  required_map 2 6 1 k (by decide) hk holeOrder hole_perm

/-- The filters: `h = 6`, and the cells `k = 1, 3, 5` pass the band, parity and closure tests. -/
theorem hole_filters :
    internal 2 holeOrder = 6 ∧ ∀ k ∈ [1, 3, 5], Band 6 1 k ∧ Closes (holeWord k) := by
  decide

/-- At `k = 1` seed one is valid, at `k = 5` seed zero; at `k = 3` the degrees are
`(1,1,2,2,0,1,2,1)`, seed zero reaches `x₃ = 2` and seed one reaches `x₅ = -1`. -/
theorem hole_seeds :
    PathSelection (holeWord 1) 1 (some 1) ∧ ¬ PathSelection (holeWord 1) 0 (some 0) ∧
    PathSelection (holeWord 5) 0 (some 0) ∧ ¬ PathSelection (holeWord 5) 1 (some 1) ∧
    holeWord 3 = [1, 1, 2, 2, 0, 1, 2, 1] ∧
    (SwitchRelations.intOutputs (holeWord 3) 0).take 3 = [1, 0, 2] ∧
    (SwitchRelations.intOutputs (holeWord 3) 1).take 5 = [0, 1, 1, 1, -1] ∧
    cycleCount (holeWord 1) = 1 ∧ cycleCount (holeWord 3) = 0 ∧ cycleCount (holeWord 5) = 1 := by
  decide

/-- **The hole.** Among the cells `(1, k)` passing the band, parity and closure tests, exactly
`k = 1` and `k = 5` have a selection; so the feasible second-switch positions do not form an
interval. -/
theorem hole_not_interval :
    ((List.range 7).filter (fun k => decide (1 ≤ k ∧ Band 6 1 k ∧ Closes (holeWord k)))) =
        [1, 3, 5] ∧
    ((List.range 7).filter (fun k => decide (1 ≤ k ∧ 0 < cycleCount (holeWord k)))) = [1, 5] := by
  decide

/-! ## The scalar prefix cost -/

/-- The traversal `(9,0,8,4,1,5,3,2,6,7)` of the columns of `0^5 1^5`. -/
def mongeOrder : List Nat := [9, 0, 8, 4, 1, 5, 3, 2, 6, 7]

theorem monge_perm : mongeOrder.Perm (List.range (5 + 5)) := by decide

/-- The signed degree `(-1)^t d` at the traversal index `t`. -/
def signed (t d : Nat) : Int := if t % 2 = 0 then (d : Int) else -(d : Int)

/-- Prefix sums of `f t v` along a traversal, from the index `t` and the initial value `acc`. -/
def psums (f : Nat → Nat → Int) : List Nat → Nat → Int → List Int
  | [], _, _ => []
  | v :: rest, t, acc => (acc + f t v) :: psums f rest (t + 1) (acc + f t v)

theorem length_psums (f : Nat → Nat → Int) : ∀ (L : List Nat) (t : Nat) (acc : Int),
    (psums f L t acc).length = L.length
  | [], _, _ => rfl
  | _ :: rest, t, acc => by simp [psums, length_psums f rest]

/-- `U_t(j)`: the seed `b` plus the signed degree sum on the zero-run vertices among the first `t`
of the traversal. -/
def Useq (p j : Nat) (order : List Nat) (b : Int) : List Int :=
  psums (fun t v => if v < p then signed t (zeroDeg j v) else 0) order 1 b

/-- `V_t(k)`: the signed degree sum on the one-run vertices among the first `t`. -/
def Vseq (p k : Nat) (order : List Nat) : List Int :=
  psums (fun t v => if v < p then 0 else signed t (oneDeg p k v)) order 1 0

/-- `Σ_t y_t (y_t - 1)` with `y_t = U_t + V_t + (t mod 2)`, from the traversal index `t`. -/
def costOf : List Int → List Int → Nat → Int
  | u :: us, v :: vs, t =>
    (u + v + ((t % 2 : Nat) : Int)) * (u + v + ((t % 2 : Nat) : Int) - 1) + costOf us vs (t + 1)
  | _, _, _ => 0

/-- The scalar prefix cost `C_b(j,k)`. -/
def cost (p j k : Nat) (order : List Nat) (b : Int) : Int :=
  costOf (Useq p j order b) (Vseq p k order) 1

/-- `Σ_t (U'_t - U_t)(V'_t - V_t)`. -/
def crossOf : List Int → List Int → List Int → List Int → Int
  | u :: us, u' :: us', v :: vs, v' :: vs' => (u' - u) * (v' - v) + crossOf us us' vs vs'
  | _, _, _, _ => 0

theorem mixed_term (U U' V V' e : Int) :
    (U + V + e) * (U + V + e - 1) + (U' + V' + e) * (U' + V' + e - 1) -
      (U + V' + e) * (U + V' + e - 1) - (U' + V + e) * (U' + V + e - 1) =
      2 * ((U' - U) * (V' - V)) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_one]
  rw [Int.mul_comm V U, Int.mul_comm V' U, Int.mul_comm V U', Int.mul_comm V' U', Int.mul_comm e U,
    Int.mul_comm e U', Int.mul_comm e V, Int.mul_comm e V']
  omega

theorem mixed_sum : ∀ (Us Us' Vs Vs' : List Int) (t : Nat), Us.length = Vs.length →
    Us'.length = Us.length → Vs'.length = Vs.length →
    costOf Us Vs t + costOf Us' Vs' t - costOf Us Vs' t - costOf Us' Vs t =
      2 * crossOf Us Us' Vs Vs'
  | [], [], [], [], _, _, _, _ => by simp [costOf, crossOf]
  | u :: us, u' :: us', v :: vs, v' :: vs', t, h1, h2, h3 => by
    have ih := mixed_sum us us' vs vs' (t + 1) (by simpa using h1) (by simpa using h2)
      (by simpa using h3)
    simp only [costOf, crossOf]
    have := mixed_term u u' v v' ((t % 2 : Nat) : Int)
    rw [Int.mul_add]
    omega
  | [], _ :: _, _, _, _, _, h2, _ => by simp at h2
  | _ :: _, [], _, _, _, _, h2, _ => by simp at h2
  | [], [], [], _ :: _, _, _, _, h3 => by simp at h3
  | [], [], _ :: _, _, _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, h1, _, _ => by simp at h1
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h3 => by simp at h3

/-- **The mixed difference.** For any two rows and two columns, the diagonal sum of the scalar
costs minus the off-diagonal sum is `2 Σ_t (U_t(j') - U_t(j)) (V_t(k') - V_t(k))`: the linear and
single-run terms cancel. -/
theorem cost_mixed (p j j' k k' : Nat) (order : List Nat) (b : Int) :
    cost p j k order b + cost p j' k' order b - cost p j k' order b - cost p j' k order b =
      2 * crossOf (Useq p j order b) (Useq p j' order b) (Vseq p k order) (Vseq p k' order) := by
  unfold cost
  apply mixed_sum <;> simp [Useq, Vseq, length_psums]

/-- **The table.** The scalar costs at seed zero for `j = 1, 3, 5` and `k = 1, 3`. All six cells
pass closure and the band, with `h = 4`. -/
theorem monge_table :
    [1, 3, 5].map (fun j => [1, 3].map (fun k => cost 5 j k mongeOrder 0)) =
      [[0, 6], [10, 8], [4, 14]] ∧
    internal 5 mongeOrder = 4 ∧
    ∀ j ∈ [1, 3, 5], ∀ k ∈ [1, 3], Band 4 j k ∧ Closes (mongeOrder.map (switchDeg 5 j k)) := by
  decide

/-- The consecutive two-row minors have mixed differences `-8` and `12`, and the unique row
minima are at the columns `1, 3, 1`: neither orientation has monotone row minima. -/
theorem monge_minors :
    cost 5 1 1 mongeOrder 0 + cost 5 3 3 mongeOrder 0 - cost 5 1 3 mongeOrder 0 -
        cost 5 3 1 mongeOrder 0 = -8 ∧
    cost 5 3 1 mongeOrder 0 + cost 5 5 3 mongeOrder 0 - cost 5 3 3 mongeOrder 0 -
        cost 5 5 1 mongeOrder 0 = 12 ∧
    cost 5 1 1 mongeOrder 0 < cost 5 1 3 mongeOrder 0 ∧
    cost 5 3 3 mongeOrder 0 < cost 5 3 1 mongeOrder 0 ∧
    cost 5 5 1 mongeOrder 0 < cost 5 5 3 mongeOrder 0 := by
  decide

/-- Zero cost at seed zero tests binary validity from that seed: on the table only the cell
`(1, 1)` has zero cost, and it is the only cell with a selection from seed zero. -/
theorem monge_zero_cost :
    ∀ j ∈ [1, 3, 5], ∀ k ∈ [1, 3],
      (cost 5 j k mongeOrder 0 = 0 ↔ PathSelection (mongeOrder.map (switchDeg 5 j k)) 0 (some 0)) := by
  decide

/-! ## A neutral threshold-conflict gadget -/

/-- The degrees of the four-vertex gadget traversed `A, B, B, A`: both `A` degrees are `1 - u`
and both `B` degrees `1 + v`, where `u, v` record whether the switch of the run is later. -/
def gadgetWord (u v : Bool) : List Nat := [1 - u.toNat, 1 + v.toNat, 1 + v.toNat, 1 - u.toNat]

/-- The partial map of a degree word: the pairs of entering and leaving bits of its selections. -/
def partialMap (D : List Nat) : List (Nat × Nat) :=
  [(0, 0), (0, 1), (1, 0), (1, 1)].filter (fun e => decide (PathSelection D e.1 (some e.2)))

/-- The gadget degrees come from the switch positions: a run slot before the switch has degree
`0` in a zero run and `2` in a one run, and a slot after it degree `1`. -/
theorem gadget_degrees (p j k i : Nat) (hi : i < p) (hj : i + 1 ≠ j) :
    switchDeg p j k i = 1 - (decide (i + 1 < j)).toNat := by
  unfold switchDeg zeroDeg
  by_cases h : i + 1 < j <;> simp [hi, h, hj]

theorem gadget_degrees_one (p j k i : Nat) (hi : p ≤ i) (hk : i + 1 ≠ p + k) :
    switchDeg p j k i = 1 + (decide (i + 1 < p + k)).toNat := by
  unfold switchDeg oneDeg
  have : ¬ i < p := by omega
  by_cases h : i + 1 < p + k <;> simp [this, h, hk]

/-- **The transfer table.** Identity when neither switch is later, `0 ↦ 0` only when exactly one
is, and empty when both are; the alternating degree sum is zero in every case. -/
theorem gadget_table :
    partialMap (gadgetWord false false) = [(0, 0), (1, 1)] ∧
    partialMap (gadgetWord true false) = [(0, 0)] ∧
    partialMap (gadgetWord false true) = [(0, 0)] ∧
    partialMap (gadgetWord true true) = [] ∧
    ∀ u v : Bool, altSum (gadgetWord u v) = 0 := by
  decide

end TwoRunCertificates
end OpenNotebook
