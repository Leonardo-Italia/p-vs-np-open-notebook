import OpenNotebook.CarryCycles

set_option autoImplicit false
set_option warningAsError true

/-!
# Carry profiles given by formulas

Infrastructure for parametric instances of the carry model of `CarryCycles`: when the target bits
and the outgoing carries are given by functions of the column, the required degree of a column is
`t_v + 2 c_{v+1} - c_v` with `c_0 = 0` (`requiredAt_fun`), and admissibility reduces to a bound at
every column and a zero final carry (`carryFeasible_fun`).
-/

namespace OpenNotebook
namespace CarryProfiles

theorem getD_map_range (n : Nat) (f : Nat → Bool) (v : Nat) (hv : v < n) :
    ((List.range n).map f).getD v false = f v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]

theorem requiredDegrees_getD (bits : List Bool) (incoming : Bool) (carries : List Bool)
    (h : carries.length = bits.length) (v : Nat) (hv : v < bits.length) :
    (requiredDegrees bits incoming carries).getD v 0 =
      (bits.getD v false).toNat + 2 * (carries.getD v false).toNat -
        ((incoming :: carries).getD v false).toNat := by
  induction bits generalizing incoming carries v with
  | nil => exact absurd hv (Nat.not_lt_zero v)
  | cons t rest ih =>
    cases carries with
    | nil => exact absurd h (by simp)
    | cons out cs =>
      cases v with
      | zero => simp [requiredDegrees]
      | succ v =>
        simp only [requiredDegrees, List.getD_cons_succ]
        exact ih out cs (by simpa using h) v (by simpa using hv)

/-- The required degree of a column when bits and carries are given by formulas. -/
theorem requiredAt_fun (n : Nat) (t c : Nat → Bool) (v : Nat) (hv : v < n) :
    requiredAt ((List.range n).map t) ((List.range n).map c) v =
      (t v).toNat + 2 * (c v).toNat - (if v = 0 then 0 else (c (v - 1)).toNat) := by
  unfold requiredAt
  rw [requiredDegrees_getD _ _ _ (by simp) v (by simpa using hv), getD_map_range n t v hv,
    getD_map_range n c v hv]
  cases v with
  | zero => rfl
  | succ v =>
    rw [List.getD_cons_succ, getD_map_range n c v (by omega)]
    rfl

theorem carryFeasible_getD (bits : List Bool) (incoming : Bool) (carries : List Bool)
    (h : carries.length = bits.length)
    (hb : ∀ v, v < bits.length →
      ((incoming :: carries).getD v false).toNat ≤
          (bits.getD v false).toNat + 2 * (carries.getD v false).toNat ∧
        (bits.getD v false).toNat + 2 * (carries.getD v false).toNat ≤
          ((incoming :: carries).getD v false).toNat + 2)
    (hlast : (incoming :: carries).getD bits.length false = false) :
    CarryFeasible bits incoming carries := by
  induction bits generalizing incoming carries with
  | nil =>
    cases carries with
    | nil => exact hlast
    | cons _ _ => exact absurd h (by simp)
  | cons t rest ih =>
    cases carries with
    | nil => exact absurd h (by simp)
    | cons out cs =>
      have h0 := hb 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      refine ⟨h0.1, h0.2, ih out cs (by simpa using h) (fun v hv => ?_) ?_⟩
      · have := hb (v + 1) (by simpa using hv)
        simpa only [List.getD_cons_succ] using this
      · simpa only [List.length_cons, List.getD_cons_succ] using hlast

/-- Admissibility when bits and carries are given by formulas: every column satisfies
`c_v ≤ t_v + 2 c_{v+1} ≤ c_v + 2` with `c_0 = 0`, and the final carry is zero. -/
theorem carryFeasible_fun (n : Nat) (t c : Nat → Bool)
    (hb : ∀ v, v < n →
      (if v = 0 then 0 else (c (v - 1)).toNat) ≤ (t v).toNat + 2 * (c v).toNat ∧
        (t v).toNat + 2 * (c v).toNat ≤ (if v = 0 then 0 else (c (v - 1)).toNat) + 2)
    (hlast : 0 < n → c (n - 1) = false) :
    CarryFeasible ((List.range n).map t) false ((List.range n).map c) := by
  apply carryFeasible_getD _ _ _ (by simp)
  · intro v hv
    have hv' : v < n := by simpa using hv
    rw [getD_map_range n t v hv', getD_map_range n c v hv']
    cases v with
    | zero => simpa using hb 0 hv'
    | succ v =>
      rw [List.getD_cons_succ, getD_map_range n c v (by omega)]
      simpa using hb (v + 1) hv'
  · simp only [List.length_map, List.length_range]
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.getD_cons_succ, getD_map_range (n + 1) c n (by omega)]
      exact hlast (by omega)

/-! ## A selection from its degrees and closing bit -/

/-- The outgoing bits around a cycle from the bit `e` entering the first column, by
`xᵢ = dᵢ - xᵢ₋₁`. -/
def propagate : List Nat → Nat → List Bool
  | [], _ => []
  | d :: rest, e => decide (d - e = 1) :: propagate rest (d - e)

/-- A selection is recovered from its degrees and its closing bit. -/
theorem propagate_cycle (init : List Bool) (z : Bool) :
    propagate (cycleDegrees (init ++ [z])) z.toNat = init ++ [z] := by
  unfold cycleDegrees
  rw [List.map_append, List.map_cons, List.map_nil, cyclicPrev_concat]
  have general : ∀ (xs : List Bool) (e : Nat),
      propagate (List.zipWith (· + ·) (e :: xs.map Bool.toNat) (xs.map Bool.toNat ++ [z.toNat])) e =
        xs ++ [z] := by
    intro xs
    induction xs with
    | nil =>
      intro e
      cases z <;> simp [propagate]
    | cons x xs ih =>
      intro e
      simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons, propagate,
        Nat.add_sub_cancel_left]
      rw [ih x.toNat]
      cases x <;> rfl
  exact general init z.toNat

theorem eq_propagate (sel : List Bool) (hne : sel ≠ []) :
    sel = propagate (cycleDegrees sel) (sel.getLast hne).toNat := by
  have e := List.dropLast_concat_getLast hne
  have h := propagate_cycle sel.dropLast (sel.getLast hne)
  rw [e] at h
  exact h.symm

end CarryProfiles
end OpenNotebook
