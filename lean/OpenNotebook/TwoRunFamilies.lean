import OpenNotebook.TwoRunCertificates
import OpenNotebook.IdentityMatrix
import OpenNotebook.GroupedInstance

set_option autoImplicit false
set_option warningAsError true

/-!
# Families of two-run instances (Note 06)

Parametric families of the section *Two runs after gluing* of Note 06, in the carry model, with
the switch-cell carry vectors of `TwoRunCertificates`.

* `coll_*`: *Quadratic collisions after the band*. For every even `L ≥ 2`, with `p = q = L` and
  the cycle traversed in increasing bit order, `h = 2L - 2` and the width is three. The
  signatures are `A_j = 1, -2` and `B_k = -1, 2` for odd and even slots, so closure and the band
  keep exactly the `L²/2` same-parity pairs, but only the cell `(1,1)` has a selection, and that
  selection is unique.
* `anchor_*`: *Consecutive anchors and a quadratic family of solutions*. For every `m ≥ 1`, with
  two runs of length `3m` and the three displayed lists in cyclic order, `N = 6m`, `h = 4m` and
  the width is `2m + 1`. For all `1 ≤ u, v ≤ m` the switch cell `(2u - 1, 2v - 1)` passes the band,
  parity and closure tests and has exactly one selection, which solves the weighted equation;
  different cells have different selections.
* `closes_of_selection`: the degree word of any selection passes the closure test.
-/

namespace OpenNotebook
namespace TwoRunFamilies

open DegreeBalance CarryProfiles TwoRunCertificates

/-! ## Words and path selections -/

/-- A map over `0, …, n-1` that is constant before, at and after the position `a`. -/
theorem map_range_piece {α : Type} (n a m : Nat) (hn : a + 1 + m = n) (c₁ c₂ c₃ : α) (f : Nat → α)
    (hf : ∀ v, v < n → f v = if v < a then c₁ else if v = a then c₂ else c₃) :
    (List.range n).map f = List.replicate a c₁ ++ c₂ :: List.replicate m c₃ := by
  apply List.ext_getElem
  · simp
    omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, hf i h1]
    by_cases hi : i < a
    · rw [List.getElem_append_left (by simpa using hi)]
      simp [hi]
    · rw [List.getElem_append_right (by simp; omega)]
      by_cases hia : i = a
      · subst hia
        simp
      · obtain ⟨r, hr⟩ : ∃ r, i - a = r + 1 := ⟨i - a - 1, by omega⟩
        simp only [List.length_replicate, hr, List.getElem_cons_succ, List.getElem_replicate]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hi), ite_eq_right_of_eq_false _ _ (eq_false hia)]

theorem ps_cons (d : Nat) (rest : List Nat) (x : Nat) (exit : Option Nat) :
    PathSelection (d :: rest) x exit ↔ x ≤ 1 ∧ ∃ y, y ≤ 1 ∧ x + y = d ∧ PathSelection rest y exit :=
  Iff.rfl

/-- A stretch of degree-one vertices flips the bit at each vertex. -/
theorem ps_flips : ∀ (n x y : Nat),
    PathSelection (List.replicate n 1) x (some y) ↔ x ≤ 1 ∧ y = (x + n) % 2
  | 0, x, y => by
    show (x ≤ 1 ∧ ∀ b, some y = some b → x = b) ↔ _
    constructor
    · rintro ⟨hx, h⟩
      have := h y rfl
      omega
    · rintro ⟨hx, hy⟩
      exact ⟨hx, fun b hb => by cases hb; omega⟩
  | n + 1, x, y => by
    rw [List.replicate_succ, ps_cons]
    constructor
    · rintro ⟨hx, z, hz, hsum, hrest⟩
      have := (ps_flips n z y).mp hrest
      omega
    · rintro ⟨hx, hy⟩
      exact ⟨hx, 1 - x, by omega, by omega, (ps_flips n (1 - x) y).mpr ⟨by omega, by omega⟩⟩

/-- Adjacent vertices of degrees zero and two have no common edge bit. -/
theorem ps_zero_two (A B : List Nat) (x : Nat) (exit : Option Nat) :
    ¬ PathSelection (A ++ 0 :: 2 :: B) x exit := by
  rw [pathSelection_append]
  rintro ⟨y, _, hy⟩
  obtain ⟨_, z, _, h1, hz⟩ := (ps_cons _ _ _ _).mp hy
  obtain ⟨_, w, hw, h2, _⟩ := (ps_cons _ _ _ _).mp hz
  omega

theorem ps_two_zero (A B : List Nat) (x : Nat) (exit : Option Nat) :
    ¬ PathSelection (A ++ 2 :: 0 :: B) x exit := by
  rw [pathSelection_append]
  rintro ⟨y, _, hy⟩
  obtain ⟨_, z, hz, h1, hz'⟩ := (ps_cons _ _ _ _).mp hy
  obtain ⟨_, w, _, h2, _⟩ := (ps_cons _ _ _ _).mp hz'
  omega

theorem cycleCount_eq (D : List Nat) :
    cycleCount D = (if PathSelection D 0 (some 0) then 1 else 0) +
      (if PathSelection D 1 (some 1) then 1 else 0) := rfl

theorem cycleCount_of_none (D : List Nat) (h : ∀ x, ¬ PathSelection D x (some x)) :
    cycleCount D = 0 := by
  rw [cycleCount_eq, ite_eq_right_of_eq_false _ _ (eq_false (h 0)),
    ite_eq_right_of_eq_false _ _ (eq_false (h 1))]

/-! ## Signed sums -/

/-- The traversal sign at the one-based position `t`, starting with `+1`. -/
def sgn (t : Nat) : Int := if t % 2 = 1 then 1 else -1

theorem sum_sgn : ∀ (s n : Nat), ((List.range' s n).map sgn).sum = if n % 2 = 0 then 0 else sgn s
  | _, 0 => rfl
  | s, n + 1 => by
    rw [List.range'_succ, List.map_cons, List.sum_cons, sum_sgn (s + 1) n]
    unfold sgn
    repeat' split
    all_goals omega

theorem altSum_append : ∀ (A B : List Nat),
    altSum (A ++ B) = altSum A + if A.length % 2 = 0 then altSum B else -altSum B
  | [], B => by simp [altSum]
  | a :: A, B => by
    rw [List.cons_append]
    simp only [altSum, altSum_append A B, List.length_cons]
    repeat' split
    all_goals omega

theorem altSum_replicate : ∀ (n d : Nat),
    altSum (List.replicate n d) = if n % 2 = 0 then 0 else -(d : Int)
  | 0, _ => rfl
  | n + 1, d => by
    rw [List.replicate_succ]
    simp only [altSum, altSum_replicate n d]
    repeat' split
    all_goals omega

/-! ## Quadratic collisions after the band -/

/-- The traversal in increasing bit order of `0^L 1^L`. -/
def collOrder (L : Nat) : List Nat := List.range (L + L)

/-- The degree word of the switch cell `(j, k)`. -/
def collWord (L j k : Nat) : List Nat := (collOrder L).map (switchDeg L j k)

theorem collWord_eq (L j k : Nat) (hj : 1 ≤ j ∧ j ≤ L) (hk : 1 ≤ k ∧ k ≤ L) :
    collWord L j k = List.replicate (j - 1) 0 ++ 2 :: List.replicate (L - j) 1 ++
      (List.replicate (k - 1) 2 ++ 0 :: List.replicate (L - k) 1) := by
  unfold collWord collOrder
  rw [List.range_add, List.map_append, List.map_map]
  rw [map_range_piece L (j - 1) (L - j) (by omega) 0 2 1 _ (fun v hv => by
      unfold switchDeg zeroDeg
      repeat' split
      all_goals omega),
    map_range_piece L (k - 1) (L - k) (by omega) 2 0 1 _ (fun v hv => by
      simp only [Function.comp]
      unfold switchDeg oneDeg
      repeat' split
      all_goals omega)]

theorem pathEdges_range' : ∀ (s n x : Nat),
    RunTrees.pathEdges (List.range' s (n + 1) ++ [x]) =
      (List.range' s n).map (fun i => (i, i + 1)) ++ [(s + n, x)]
  | s, 0, x => by simp [RunTrees.pathEdges]
  | s, n + 1, x => by
    rw [List.range'_succ, List.cons_append, List.range'_succ]
    show (s, s + 1) :: RunTrees.pathEdges (List.range' (s + 1) (n + 1) ++ [x]) = _
    rw [pathEdges_range' (s + 1) n x]
    simp [List.range'_succ, Nat.add_assoc, Nat.add_comm 1 n]

/-- A predicate on `0, …, m-1` that fails exactly at one point holds `m - 1` times. -/
theorem countP_range_one (f : Nat → Bool) (a : Nat) : ∀ m, a < m →
    (∀ i, i < m → (f i = false ↔ i = a)) → (List.range m).countP f = m - 1
  | 0, ha, _ => absurd ha (by omega)
  | m + 1, ha, hf => by
    rw [List.range_succ, List.countP_append]
    by_cases hm : a = m
    · subst hm
      have hall : (List.range a).countP f = (List.range a).length := by
        rw [List.countP_eq_length]
        intro i hi
        have hi' := List.mem_range.mp hi
        cases h : f i
        · exact absurd ((hf i (by omega)).mp h) (by omega)
        · rfl
      rw [hall, List.length_range, List.countP_singleton, (hf a (by omega)).mpr rfl]
      simp
    · have ih := countP_range_one f a m (by omega) (fun i hi => hf i (by omega))
      have hfm : f m = true := by
        cases h : f m
        · exact absurd ((hf m (by omega)).mp h) (fun e => hm e.symm)
        · rfl
      rw [ih, List.countP_singleton, hfm]
      simp
      omega

/-- The selection edges inside a run: all but the two crossing edges, `h = 2L - 2`; the width
`N - h + 1` of the supplied order is three. -/
theorem coll_internal (L : Nat) (hL : 1 ≤ L) :
    internal L (collOrder L) = 2 * L - 2 ∧ (L + L) - internal L (collOrder L) + 1 = 3 := by
  have hint : internal L (collOrder L) = 2 * L - 2 := by
    unfold internal collOrder
    obtain ⟨n, hn⟩ : ∃ n, L + L = n + 1 := ⟨L + L - 1, by omega⟩
    have htake : (List.range (L + L)).take 1 = [0] := by
      rw [hn, List.range_succ_eq_map]
      rfl
    rw [htake, hn, List.range_eq_range', pathEdges_range', List.countP_append, List.countP_map,
      List.countP_singleton, ← List.range_eq_range']
    rw [countP_range_one _ (L - 1) n (by omega) (fun i hi => by
      simp only [Function.comp, beq_eq_false_iff_ne, ne_eq, decide_eq_decide]
      omega)]
    have : (decide (0 + n < L) == decide (0 < L)) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq, decide_eq_decide]
      omega
    rw [this]
    simp
    omega
  exact ⟨hint, by omega⟩

/-- **Only one feasible cell.** If `j > 1` the vertex before the zero-run switch has degree zero
next to the switch of degree two; if `k > 1` the vertex before the one-run switch has degree two
next to the switch of degree zero. At `(1, 1)` the two switches pin opposite bits and each chain
of `L - 1` flips changes the bit, so there is exactly one selection. -/
theorem coll_count (L j k : Nat) (hL : L % 2 = 0) (hj : 1 ≤ j ∧ j ≤ L) (hk : 1 ≤ k ∧ k ≤ L) :
    cycleCount (collWord L j k) = if j = 1 ∧ k = 1 then 1 else 0 := by
  rw [collWord_eq L j k hj hk]
  by_cases hj1 : j = 1
  · subst hj1
    by_cases hk1 : k = 1
    · subst hk1
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl⟩), cycleCount_eq]
      simp only [Nat.sub_self, List.replicate_zero, List.nil_append]
      have h0 : ¬ PathSelection (2 :: List.replicate (L - 1) 1 ++ 0 :: List.replicate (L - 1) 1) 0
          (some 0) := by
        rw [List.cons_append, ps_cons]
        rintro ⟨_, y, hy, h, _⟩
        omega
      have h1 : PathSelection (2 :: List.replicate (L - 1) 1 ++ 0 :: List.replicate (L - 1) 1) 1
          (some 1) := by
        rw [pathSelection_append]
        refine ⟨0, ?_, ?_⟩
        · rw [ps_cons]
          exact ⟨by omega, 1, by omega, rfl, (ps_flips _ _ _).mpr ⟨by omega, by omega⟩⟩
        · rw [ps_cons]
          exact ⟨by omega, 0, by omega, rfl, (ps_flips _ _ _).mpr ⟨by omega, by omega⟩⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      apply cycleCount_of_none
      intro x
      obtain ⟨r, hr⟩ : ∃ r, k - 1 = r + 1 := ⟨k - 2, by omega⟩
      have e : List.replicate (1 - 1) 0 ++ 2 :: List.replicate (L - 1) 1 ++
          (List.replicate (k - 1) 2 ++ 0 :: List.replicate (L - k) 1) =
          (2 :: List.replicate (L - 1) 1 ++ List.replicate r 2) ++
            2 :: 0 :: List.replicate (L - k) 1 := by
        rw [hr, List.replicate_succ']
        simp
      rw [e]
      exact ps_two_zero _ _ x _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    apply cycleCount_of_none
    intro x
    obtain ⟨r, hr⟩ : ∃ r, j - 1 = r + 1 := ⟨j - 2, by omega⟩
    have e : List.replicate (j - 1) 0 ++ 2 :: List.replicate (L - j) 1 ++
        (List.replicate (k - 1) 2 ++ 0 :: List.replicate (L - k) 1) =
        List.replicate r 0 ++ 0 :: 2 :: (List.replicate (L - j) 1 ++
          (List.replicate (k - 1) 2 ++ 0 :: List.replicate (L - k) 1)) := by
      rw [hr, List.replicate_succ']
      simp
    rw [e]
    exact ps_zero_two _ _ x _

/-- The signature `A_j = 2a_j + Σ_{i>j} a_i` of the zero run, with the sign `a_i` of its slot `i`
in traversal. -/
def collA (L j : Nat) : Int := 2 * sgn j + ((List.range' (j + 1) (L - j)).map sgn).sum

/-- The signature `B_k = 2 Σ_{i<k} b_i + Σ_{i>k} b_i` of the one run, whose slot `i` is at the
traversal position `L + i`. -/
def collB (L k : Nat) : Int :=
  2 * ((List.range' 1 (k - 1)).map (fun i => sgn (L + i))).sum +
    ((List.range' (k + 1) (L - k)).map (fun i => sgn (L + i))).sum

theorem sgn_shift (L i : Nat) (hL : L % 2 = 0) : sgn (L + i) = sgn i := by
  unfold sgn
  repeat' split
  all_goals omega

theorem map_sgn_shift (L s n : Nat) (hL : L % 2 = 0) :
    (List.range' s n).map (fun i => sgn (L + i)) = (List.range' s n).map sgn :=
  List.map_congr_left (fun i _ => sgn_shift L i hL)

/-- **The signatures.** `A_j = 1` for odd `j` and `-2` for even `j`; `B_k = -1` for odd `k` and
`2` for even `k`. -/
theorem coll_signatures (L j k : Nat) (hL : L % 2 = 0) (hj : 1 ≤ j ∧ j ≤ L) (hk : 1 ≤ k ∧ k ≤ L) :
    collA L j = (if j % 2 = 1 then 1 else -2) ∧ collB L k = (if k % 2 = 1 then -1 else 2) := by
  unfold collA collB
  rw [map_sgn_shift L _ _ hL, map_sgn_shift L _ _ hL, sum_sgn, sum_sgn, sum_sgn]
  unfold sgn
  constructor
  · repeat' split
    all_goals omega
  · repeat' split
    all_goals omega

/-- Closure of the degree word: its signed degree sum vanishes exactly for switches of equal
parity, that is exactly when `A_j = -B_k`. -/
theorem coll_closes (L j k : Nat) (hL : L % 2 = 0) (hj : 1 ≤ j ∧ j ≤ L) (hk : 1 ≤ k ∧ k ≤ L) :
    (Closes (collWord L j k) ↔ j % 2 = k % 2) ∧ (collA L j + collB L k = 0 ↔ j % 2 = k % 2) := by
  obtain ⟨hA, hB⟩ := coll_signatures L j k hL hj hk
  refine ⟨?_, ?_⟩
  · have hlen : (collWord L j k).length = L + L := by simp [collWord, collOrder]
    unfold Closes
    rw [hlen, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), collWord_eq L j k hj hk]
    simp only [altSum_append, altSum_replicate, altSum, List.length_append, List.length_replicate,
      List.length_cons]
    repeat' split
    all_goals omega
  · rw [hA, hB]
    repeat' split
    all_goals omega

/-- The band and parity tests with `h = 2L - 2` also keep exactly the pairs of equal parity. -/
theorem coll_band (L j k : Nat) (hL : L % 2 = 0) (hj : 1 ≤ j ∧ j ≤ L) (hk : 1 ≤ k ∧ k ≤ L) :
    Band (2 * L - 2) j k ↔ j % 2 = k % 2 := by
  unfold Band
  omega

/-- The switch cells `(j, k)` with `1 ≤ j, k ≤ L`. -/
def cells (L : Nat) : List (Nat × Nat) :=
  (List.range' 1 L).flatMap (fun j => (List.range' 1 L).map (fun k => (j, k)))

theorem countP_parity (r : Nat) : ∀ n, ((List.range' 1 (2 * n)).countP (fun k => decide (k % 2 = r % 2))) = n
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range'_1_concat, List.range'_1_concat,
      List.countP_append, List.countP_append, countP_parity r n]
    simp only [List.countP_singleton]
    repeat' split
    all_goals simp_all
    all_goals omega

/-- **Quadratic collisions.** Precisely the `L²/2` pairs of equal parity pass closure and the band,
and exactly one of them has a selection for positive even `L`. At `L = 0` the grid is empty. -/
theorem coll_collisions (L : Nat) (hL : L % 2 = 0) :
    (cells L).countP (fun c => decide (Band (2 * L - 2) c.1 c.2 ∧ Closes (collWord L c.1 c.2))) =
      L * L / 2 ∧
    (cells L).countP (fun c => decide (0 < cycleCount (collWord L c.1 c.2))) = if L = 0 then 0 else 1 := by
  obtain ⟨n, hn⟩ : ∃ n, L = 2 * n := ⟨L / 2, by omega⟩
  have inner : ∀ (P : Nat → Nat → Bool) (j : Nat),
      (List.countP (fun c : Nat × Nat => P c.1 c.2) ∘ fun j => (List.range' 1 L).map (fun k => (j, k))) j =
        (List.range' 1 L).countP (P j) := by
    intro P j
    simp only [Function.comp, List.countP_map]
    rfl
  unfold cells
  refine ⟨?_, ?_⟩
  · rw [List.countP_flatMap]
    have h : ∀ j ∈ List.range' 1 L,
        (List.countP (fun c : Nat × Nat => decide (Band (2 * L - 2) c.1 c.2 ∧ Closes (collWord L c.1 c.2))) ∘
          fun j => (List.range' 1 L).map (fun k => (j, k))) j = n := by
      intro j hj
      have hj' := List.mem_range'_1.mp hj
      rw [inner (fun j k => decide (Band (2 * L - 2) j k ∧ Closes (collWord L j k))) j]
      have hc : ∀ k ∈ List.range' 1 L, decide (Band (2 * L - 2) j k ∧ Closes (collWord L j k)) =
          decide (k % 2 = j % 2) := by
        intro k hk
        have hk' := List.mem_range'_1.mp hk
        have h1 := coll_band L j k (by omega) (by omega) (by omega)
        have h2 := (coll_closes L j k (by omega) (by omega) (by omega)).1
        apply decide_eq_decide.mpr
        rw [h1, h2]
        omega
      rw [List.countP_congr (fun k hk => by rw [hc k hk]), hn]
      exact countP_parity j n
    rw [List.map_congr_left h, List.map_const', List.sum_replicate_nat, List.length_range', hn]
    rw [Nat.mul_div_assoc (2 * n) (⟨n, rfl⟩ : 2 ∣ 2 * n), Nat.mul_div_cancel_left n (by decide)]
  · rw [List.countP_flatMap]
    have h : ∀ j ∈ List.range' 1 L,
        (List.countP (fun c : Nat × Nat => decide (0 < cycleCount (collWord L c.1 c.2))) ∘
          fun j => (List.range' 1 L).map (fun k => (j, k))) j = if j = 1 then 1 else 0 := by
      intro j hj
      have hj' := List.mem_range'_1.mp hj
      rw [inner (fun j k => decide (0 < cycleCount (collWord L j k))) j]
      have hc : ∀ k ∈ List.range' 1 L, decide (0 < cycleCount (collWord L j k)) =
          decide (j = 1 ∧ k = 1) := by
        intro k hk
        have hk' := List.mem_range'_1.mp hk
        rw [coll_count L j k (by omega) (by omega) (by omega)]
        apply decide_eq_decide.mpr
        split <;> simp_all
      rw [List.countP_congr (fun k hk => by rw [hc k hk])]
      by_cases e : j = 1
      · subst e
        rw [show L = (L - 1) + 1 by omega, List.range'_succ, List.countP_cons,
          List.countP_eq_zero.mpr (fun k hk => by
            have := List.mem_range'.mp hk
            simp
            omega)]
        simp
      · rw [List.countP_eq_zero.mpr (fun k _ => by simp [e])]
        simp [e]
    rw [List.map_congr_left h]
    by_cases hL0 : L = 0
    · subst hL0
      rfl
    · rw [show L = (L - 1) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons,
        List.map_congr_left (fun j hj => by
          have := List.mem_range'.mp hj
          exact ite_eq_right_of_eq_false _ _ (eq_false (by omega)) : ∀ j ∈ List.range' (1 + 1) (L - 1),
            (if j = 1 then 1 else 0) = 0),
        List.map_const', List.sum_replicate_nat]
      simp

/-- The unique selection of `(1,1)` solves the weighted equation. -/
theorem coll_solution (L : Nat) (hL : L % 2 = 0) (hL2 : 2 ≤ L) :
    (allBoolLists (L + L)).countP (fun sel => decide (cycleDegrees sel = collWord L 1 1)) = 1 ∧
    ∀ sel, sel.length = L + L → cycleDegrees sel = collWord L 1 1 →
      cycleSum (collOrder L) sel = binaryValue (twoRunBits L L) := by
  have hlen : (collWord L 1 1).length = L + L := by simp [collWord, collOrder]
  refine ⟨?_, fun sel hs h => ?_⟩
  · have := count_degrees (collWord L 1 1) (by intro e; rw [e] at hlen; simp at hlen; omega)
    rw [hlen] at this
    rw [this, coll_count L 1 1 hL (by omega) (by omega)]
    rfl
  · exact (switch_solution L L 1 1 (by omega) (by omega) (collOrder L) (List.Perm.refl _) sel
      (by simp [collOrder, hs]) h).1

/-! ## Consecutive anchors: a quadratic family of solutions -/

/-- The traversal of `0^{3m} 1^{3m}`: the pairs `(A_{2i}, A_{2i-1})` for `1 ≤ i ≤ m`, then
`(A_i, B_i)` for `2m < i ≤ 3m`, then `(B_{2i}, B_{2i-1})`. Slot `i` of the zero run is column
`i - 1`, and slot `i` of the one run is column `3m + i - 1`. -/
def anchorOrder (m : Nat) : List Nat :=
  (List.range m).flatMap (fun i => [2 * i + 1, 2 * i]) ++
    ((List.range m).flatMap (fun i => [2 * m + i, 5 * m + i]) ++
      (List.range m).flatMap (fun i => [3 * m + 2 * i + 1, 3 * m + 2 * i]))

theorem mem_anchorOrder (m v : Nat) : v ∈ anchorOrder m ↔ v < 6 * m := by
  unfold anchorOrder
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro (⟨i, hi, hv⟩ | ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩) <;> omega
  · intro hv
    by_cases h1 : v < 2 * m
    · exact Or.inl ⟨v / 2, by omega, by omega⟩
    · by_cases h2 : v < 3 * m
      · exact Or.inr (Or.inl ⟨v - 2 * m, by omega, by omega⟩)
      · by_cases h3 : v < 5 * m
        · exact Or.inr (Or.inr ⟨(v - 3 * m) / 2, by omega, by omega⟩)
        · exact Or.inr (Or.inl ⟨v - 5 * m, by omega, by omega⟩)

theorem anchorOrder_nodup (m : Nat) : (anchorOrder m).Nodup := by
  unfold anchorOrder
  have pair : ∀ a b : Nat, a ≠ b → [a, b].Nodup := by
    intro a b h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      not_false_eq_true]
    exact h
  have h1 : ((List.range m).flatMap (fun i => [2 * i + 1, 2 * i])).Nodup := by
    apply nodup_flatMap_of _ _ List.nodup_range
    · intro i _
      exact pair _ _ (by omega)
    · intro a b x _ _ hxa hxb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
      omega
  have h2 : ((List.range m).flatMap (fun i => [2 * m + i, 5 * m + i])).Nodup := by
    apply nodup_flatMap_of _ _ List.nodup_range
    · intro i hi
      have := List.mem_range.mp hi
      exact pair _ _ (by omega)
    · intro a b x ha hb hxa hxb
      have := List.mem_range.mp ha
      have := List.mem_range.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
      omega
  have h3 : ((List.range m).flatMap (fun i => [3 * m + 2 * i + 1, 3 * m + 2 * i])).Nodup := by
    apply nodup_flatMap_of _ _ List.nodup_range
    · intro i _
      exact pair _ _ (by omega)
    · intro a b x _ _ hxa hxb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
      omega
  rw [List.nodup_append, List.nodup_append]
  refine ⟨h1, ⟨h2, h3, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i', hi', hb⟩ := List.mem_flatMap.mp hb
    have := List.mem_range.mp hi
    have := List.mem_range.mp hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    omega
  · intro a ha b hb
    obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
    have := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i', hi', hb⟩ := List.mem_flatMap.mp hb
      have := List.mem_range.mp hi'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    · obtain ⟨i', hi', hb⟩ := List.mem_flatMap.mp hb
      have := List.mem_range.mp hi'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega

/-- The traversal is a single cycle through all `6m` columns. -/
theorem anchorOrder_perm (m : Nat) : (anchorOrder m).Perm (List.range (3 * m + 3 * m)) := by
  rw [List.perm_ext_iff_of_nodup (anchorOrder_nodup m) List.nodup_range]
  intro v
  rw [mem_anchorOrder, List.mem_range]
  omega

/-- The degree word of the switch cell `(j, k)`. -/
def anchorWord (m j k : Nat) : List Nat := (anchorOrder m).map (switchDeg (3 * m) j k)

/-- Pairs of degrees: `before` for the pairs before the `u`-th, `mid` for it, `after` later. -/
def pairs (m u : Nat) (before mid after : List Nat) : List Nat :=
  (List.range m).flatMap (fun i => if i + 1 < u then before else if i + 1 = u then mid else after)

theorem flatMap_range_const (m : Nat) (c : List Nat) :
    (List.range m).flatMap (fun _ => c) = (List.replicate m c).flatten := by
  rw [List.flatMap_def, List.map_const', List.length_range]

/-- The degree word at `j = 2u - 1`, `k = 2v - 1`: the pairs `(0,0), (1,2), (1,1)` in the first
list, `2m` flips in the middle and the pairs `(2,2), (1,0), (1,1)` in the last list. -/
theorem anchorWord_eq (m u v : Nat) (hu : 1 ≤ u ∧ u ≤ m) (hv : 1 ≤ v ∧ v ≤ m) :
    anchorWord m (2 * u - 1) (2 * v - 1) =
      pairs m u [0, 0] [1, 2] [1, 1] ++ (List.replicate (2 * m) 1 ++ pairs m v [2, 2] [1, 0] [1, 1]) := by
  unfold anchorWord anchorOrder pairs
  rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.map_flatMap]
  have e1 : ∀ i ∈ List.range m, [2 * i + 1, 2 * i].map (switchDeg (3 * m) (2 * u - 1) (2 * v - 1)) =
      (if i + 1 < u then [0, 0] else if i + 1 = u then [1, 2] else [1, 1]) := by
    intro i hi
    have := List.mem_range.mp hi
    simp only [List.map_cons, List.map_nil]
    unfold switchDeg zeroDeg
    repeat' split
    all_goals first | rfl | (exfalso; omega)
  have e2 : ∀ i ∈ List.range m, [2 * m + i, 5 * m + i].map (switchDeg (3 * m) (2 * u - 1) (2 * v - 1)) =
      [1, 1] := by
    intro i hi
    have := List.mem_range.mp hi
    simp only [List.map_cons, List.map_nil]
    unfold switchDeg zeroDeg oneDeg
    repeat' split
    all_goals first | rfl | (exfalso; omega)
  have e3 : ∀ i ∈ List.range m,
      [3 * m + 2 * i + 1, 3 * m + 2 * i].map (switchDeg (3 * m) (2 * u - 1) (2 * v - 1)) =
      (if i + 1 < v then [2, 2] else if i + 1 = v then [1, 0] else [1, 1]) := by
    intro i hi
    have := List.mem_range.mp hi
    simp only [List.map_cons, List.map_nil]
    unfold switchDeg oneDeg
    repeat' split
    all_goals first | rfl | (exfalso; omega)
  rw [IdentityMatrix.flatMap_congr' _ _ _ e1, IdentityMatrix.flatMap_congr' _ _ _ e2,
    IdentityMatrix.flatMap_congr' _ _ _ e3, flatMap_range_const]
  congr 2
  rw [show [1, 1] = List.replicate 2 1 from rfl, List.flatten_replicate_replicate, Nat.mul_comm]

/-! ### Path selections through the pairs -/

theorem pairs_eq (m u : Nat) (hu : 1 ≤ u ∧ u ≤ m) (B A Z : List Nat) :
    pairs m u B A Z = (List.replicate (u - 1) B).flatten ++ (A ++ (List.replicate (m - u) Z).flatten) := by
  unfold pairs
  rw [List.flatMap_def, map_range_piece m (u - 1) (m - u) (by omega) B A Z _ (fun i _ => by
    repeat' split
    all_goals first | rfl | (exfalso; omega))]
  simp

/-- Repeated pinned pairs pin both ends, and no pairs leave the bit unchanged. -/
theorem ps_rep_pin (B : List Nat) (π : Nat) (hπ : π ≤ 1)
    (hB : ∀ x y, PathSelection B x (some y) ↔ x = π ∧ y = π) :
    ∀ (a x y : Nat), PathSelection (List.replicate a B).flatten x (some y) ↔
      x ≤ 1 ∧ (if a = 0 then y = x else x = π ∧ y = π)
  | 0, x, y => by
    rw [List.replicate_zero, List.flatten_nil, show ([] : List Nat) = List.replicate 0 1 from rfl,
      ps_flips 0 x y]
    simp only [↓reduceIte, Nat.add_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  | a + 1, x, y => by
    rw [List.replicate_succ, List.flatten_cons, pathSelection_append]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    constructor
    · rintro ⟨z, h1, h2⟩
      obtain ⟨hx, hz⟩ := (hB x z).mp h1
      have := (ps_rep_pin B π hπ hB a z y).mp h2
      refine ⟨by omega, hx, ?_⟩
      split at this <;> omega
    · rintro ⟨_, hx, hy⟩
      refine ⟨π, (hB x π).mpr ⟨hx, rfl⟩, (ps_rep_pin B π hπ hB a π y).mpr ⟨hπ, ?_⟩⟩
      split <;> omega

theorem ps_flip_pairs (r x y : Nat) :
    PathSelection (List.replicate r [1, 1]).flatten x (some y) ↔ x ≤ 1 ∧ y = x := by
  rw [show [1, 1] = List.replicate 2 1 from rfl, List.flatten_replicate_replicate, ps_flips]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem ps_pair (a b x y : Nat) :
    PathSelection [a, b] x (some y) ↔ x ≤ 1 ∧ y ≤ 1 ∧ x + (a - x) = a ∧ a - x ≤ 1 ∧
      (a - x) + y = b := by
  show (x ≤ 1 ∧ ∃ z, z ≤ 1 ∧ x + z = a ∧ (z ≤ 1 ∧ ∃ w, w ≤ 1 ∧ z + w = b ∧
    (w ≤ 1 ∧ ∀ c, some y = some c → w = c))) ↔ _
  constructor
  · rintro ⟨hx, z, hz, h1, -, w, hw, h2, -, hlast⟩
    have := hlast y rfl
    omega
  · rintro ⟨hx, hy, h1, h2, h3⟩
    exact ⟨hx, a - x, h2, h1, h2, y, hy, h3, hy, fun c hc => by cases hc; rfl⟩

/-- The first list takes zero to one, and nothing else. -/
theorem ps_first (m u : Nat) (hu : 1 ≤ u ∧ u ≤ m) (x y : Nat) :
    PathSelection (pairs m u [0, 0] [1, 2] [1, 1]) x (some y) ↔ x = 0 ∧ y = 1 := by
  have h00 : ∀ x y, PathSelection [0, 0] x (some y) ↔ x = 0 ∧ y = 0 := by
    intro x y; rw [ps_pair]; omega
  rw [pairs_eq m u hu, pathSelection_append]
  constructor
  · rintro ⟨z, h1, h2⟩
    have hz := (ps_rep_pin [0, 0] 0 (by omega) h00 (u - 1) x z).mp h1
    rw [pathSelection_append] at h2
    obtain ⟨w, h3, h4⟩ := h2
    have hw := (ps_pair 1 2 z w).mp h3
    have := (ps_flip_pairs (m - u) w y).mp h4
    split at hz <;> omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨0, (ps_rep_pin [0, 0] 0 (by omega) h00 (u - 1) 0 0).mpr ⟨by omega, by split <;> omega⟩, ?_⟩
    rw [pathSelection_append]
    exact ⟨1, (ps_pair 1 2 0 1).mpr (by omega), (ps_flip_pairs _ 1 1).mpr ⟨by omega, rfl⟩⟩

/-- The last list takes one to zero, and nothing else. -/
theorem ps_third (m v : Nat) (hv : 1 ≤ v ∧ v ≤ m) (x y : Nat) :
    PathSelection (pairs m v [2, 2] [1, 0] [1, 1]) x (some y) ↔ x = 1 ∧ y = 0 := by
  have h22 : ∀ x y, PathSelection [2, 2] x (some y) ↔ x = 1 ∧ y = 1 := by
    intro x y; rw [ps_pair]; omega
  rw [pairs_eq m v hv, pathSelection_append]
  constructor
  · rintro ⟨z, h1, h2⟩
    have hz := (ps_rep_pin [2, 2] 1 (by omega) h22 (v - 1) x z).mp h1
    rw [pathSelection_append] at h2
    obtain ⟨w, h3, h4⟩ := h2
    have hw := (ps_pair 1 0 z w).mp h3
    have := (ps_flip_pairs (m - v) w y).mp h4
    split at hz <;> omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨1, (ps_rep_pin [2, 2] 1 (by omega) h22 (v - 1) 1 1).mpr ⟨by omega, by split <;> omega⟩, ?_⟩
    rw [pathSelection_append]
    exact ⟨0, (ps_pair 1 0 1 0).mpr (by omega), (ps_flip_pairs _ 0 0).mpr ⟨by omega, rfl⟩⟩

/-- **Every cell of the quadratic family has exactly one selection.** Starting with zero on the
closing edge, the first list changes zero to one, the middle flips it `2m` times and the last list
changes one back to zero; seed one fails at once. -/
theorem anchor_count (m u v : Nat) (hu : 1 ≤ u ∧ u ≤ m) (hv : 1 ≤ v ∧ v ≤ m) :
    cycleCount (anchorWord m (2 * u - 1) (2 * v - 1)) = 1 := by
  have key : ∀ x y, PathSelection (anchorWord m (2 * u - 1) (2 * v - 1)) x (some y) ↔
      x = 0 ∧ y = 0 := by
    intro x y
    rw [anchorWord_eq m u v hu hv, pathSelection_append]
    constructor
    · rintro ⟨z, h1, h2⟩
      have := (ps_first m u hu x z).mp h1
      rw [pathSelection_append] at h2
      obtain ⟨w, h3, h4⟩ := h2
      have := (ps_flips _ z w).mp h3
      have := (ps_third m v hv w y).mp h4
      omega
    · rintro ⟨rfl, rfl⟩
      refine ⟨1, (ps_first m u hu 0 1).mpr ⟨rfl, rfl⟩, ?_⟩
      rw [pathSelection_append]
      exact ⟨1, (ps_flips _ 1 1).mpr ⟨by omega, by omega⟩, (ps_third m v hv 1 0).mpr ⟨rfl, rfl⟩⟩
  rw [cycleCount_eq, ite_eq_left_of_eq_true _ _ (eq_true ((key 0 0).mpr ⟨rfl, rfl⟩)),
    ite_eq_right_of_eq_false _ _ (eq_false (fun h => by have := (key 1 1).mp h; omega))]

theorem switchCarries_inj (p q j k j' k' : Nat) (hj : 1 ≤ j ∧ j ≤ p) (hk : 1 ≤ k ∧ k ≤ q)
    (hj' : 1 ≤ j' ∧ j' ≤ p) (hk' : 1 ≤ k' ∧ k' ≤ q)
    (h : switchCarries p q j k = switchCarries p q j' k') : j = j' ∧ k = k' := by
  have e : ∀ v, v < p + q → (j ≤ v + 1 ∧ v + 1 < p + k ↔ j' ≤ v + 1 ∧ v + 1 < p + k') := by
    intro v hv
    have := congrArg (fun l => l.getD v false) h
    simp only [switchCarries] at this
    rw [getD_map_range _ _ _ hv, getD_map_range _ _ _ hv] at this
    exact decide_eq_decide.mp this
  constructor
  · have h1 := e (min j j' - 1) (by omega)
    omega
  · have h2 := e (p + min k k' - 1) (by omega)
    omega

/-- **Quadratically many solutions.** For every `m ≥ 1` and all `1 ≤ u, v ≤ m`, the switch cell
`(2u - 1, 2v - 1)` has exactly one selection, it solves the weighted equation, and a selection of
two cells identifies them: the unique carries distinguish the `m²` pairs. -/
theorem anchor_solutions (m u v : Nat) (hu : 1 ≤ u ∧ u ≤ m) (hv : 1 ≤ v ∧ v ≤ m) :
    (allBoolLists (6 * m)).countP
        (fun sel => decide (cycleDegrees sel = anchorWord m (2 * u - 1) (2 * v - 1))) = 1 ∧
    (∀ sel, sel.length = 6 * m → cycleDegrees sel = anchorWord m (2 * u - 1) (2 * v - 1) →
      cycleSum (anchorOrder m) sel = binaryValue (twoRunBits (3 * m) (3 * m))) ∧
    (∀ u' v' sel, 1 ≤ u' ∧ u' ≤ m → 1 ≤ v' ∧ v' ≤ m →
      cycleDegrees sel = anchorWord m (2 * u - 1) (2 * v - 1) →
      cycleDegrees sel = anchorWord m (2 * u' - 1) (2 * v' - 1) → u = u' ∧ v = v') := by
  have hlen : ∀ j k, (anchorWord m j k).length = 6 * m := by
    intro j k
    rw [anchorWord, List.length_map, (anchorOrder_perm m).length_eq, List.length_range]
    omega
  have hperm := anchorOrder_perm m
  refine ⟨?_, fun sel hs h => ?_, fun u' v' sel hu' hv' h h' => ?_⟩
  · have := count_degrees (anchorWord m (2 * u - 1) (2 * v - 1)) (by
      intro e
      have := hlen (2 * u - 1) (2 * v - 1)
      rw [e] at this
      simp at this
      omega)
    rw [hlen] at this
    rw [this, anchor_count m u v hu hv]
  · exact (switch_solution (3 * m) (3 * m) (2 * u - 1) (2 * v - 1) (by omega) (by omega)
      (anchorOrder m) hperm sel (by rw [hperm.length_eq, List.length_range]; omega) h).1
  · have hsl : sel.length = (anchorOrder m).length := by
      rw [← cycleDegrees_length, h, hlen, hperm.length_eq, List.length_range]
      omega
    have s1 := switch_solution (3 * m) (3 * m) (2 * u - 1) (2 * v - 1) (by omega) (by omega)
      (anchorOrder m) hperm sel hsl h
    have s2 := switch_solution (3 * m) (3 * m) (2 * u' - 1) (2 * v' - 1) (by omega) (by omega)
      (anchorOrder m) hperm sel hsl h'
    have hperm' : (anchorOrder m).Perm (List.range (twoRunBits (3 * m) (3 * m)).length) := by
      rw [twoRunBits_length]
      exact hperm
    have c := s1.2 (switchCarries (3 * m) (3 * m) (2 * u' - 1) (2 * v' - 1))
      (switch_feasible _ _ _ _ (by omega) (by omega))
      (by rw [required_map _ _ _ _ (by omega) (by omega) _ hperm]; exact h')
    have := switchCarries_inj _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) c.symm
    omega

/-! ## Closure is necessary, and the width of the anchor family -/

theorem altSum_zip : ∀ (I : List Nat) (a b : Nat),
    altSum (List.zipWith (· + ·) (a :: I) (I ++ [b])) =
      -(a : Int) + (if I.length % 2 = 0 then -(b : Int) else (b : Int))
  | [], a, b => by
    show -((a + b : Nat) : Int) - 0 = -(a : Int) + (if ([] : List Nat).length % 2 = 0 then -(b : Int) else (b : Int))
    simp only [List.length_nil, Nat.zero_mod, ↓reduceIte]
    omega
  | i :: I, a, b => by
    show -((a + i : Nat) : Int) - altSum (List.zipWith (· + ·) (i :: I) (I ++ [b])) = _
    rw [altSum_zip I i b]
    simp only [List.length_cons]
    repeat' split
    all_goals omega

/-- **Closure is necessary.** The degree word of any selection passes the closure test: its signed
degree sum telescopes to zero for even length and to `-2b` for odd length, with `b` the bit of the
closing edge. -/
theorem closes_of_selection (sel : List Bool) (hne : sel ≠ []) : Closes (cycleDegrees sel) := by
  have e := List.dropLast_concat_getLast hne
  unfold Closes cycleDegrees
  rw [← e, List.map_append, List.map_cons, List.map_nil, cyclicPrev_concat, altSum_zip]
  have hz : (sel.getLast hne).toNat ≤ 1 := by cases (sel.getLast hne) <;> decide
  simp only [List.length_zipWith, List.length_cons, List.length_append, List.length_map,
    List.length_nil, Nat.min_self]
  repeat' split
  all_goals omega

theorem length_pathEdges {α : Type} : ∀ L : List α, (RunTrees.pathEdges L).length = L.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: y :: l => by
    show (RunTrees.pathEdges (y :: l)).length + 1 = _
    rw [length_pathEdges (y :: l)]
    simp

/-- `h` is the number of cyclic steps minus the number of run changes along the traversal. -/
theorem internal_eq (p : Nat) (L : List Nat) :
    internal p L = (RunTrees.pathEdges (L ++ L.take 1)).length -
      RunTrees.changes ((L ++ L.take 1).map (fun v => decide (v < p))) := by
  have hsplit := List.length_eq_countP_add_countP
    (fun e : Nat × Nat => decide (e.1 < p) == decide (e.2 < p)) (l := RunTrees.pathEdges (L ++ L.take 1))
  have hcut := RunTrees.cut_path (List.range p) (L ++ L.take 1)
  have hmap : (L ++ L.take 1).map (fun x => decide (x ∈ List.range p)) =
      (L ++ L.take 1).map (fun v => decide (v < p)) :=
    List.map_congr_left (fun x _ => by simp)
  rw [hmap] at hcut
  have hc : (RunTrees.pathEdges (L ++ L.take 1)).countP
      (fun e : Nat × Nat => ¬ (decide (e.1 < p) == decide (e.2 < p)) = true) =
      RunTrees.cut (RunTrees.pathEdges (L ++ L.take 1)) (List.range p) := by
    unfold RunTrees.cut
    apply List.countP_congr
    intro e _
    simp only [RunTrees.Crosses, List.mem_range]
    cases decide (e.1 < p) <;> cases decide (e.2 < p) <;> simp
  unfold internal
  omega

theorem changes_alt (X : List Bool) : ∀ n : Nat,
    RunTrees.changes ((List.replicate (n + 1) [true, false]).flatten ++ false :: X) = 2 * n + 1 + RunTrees.changes (false :: X)
  | 0 => by
    show RunTrees.changes (true :: false :: false :: X) = _
    rw [RunTrees.changes_cons_cons, RunTrees.changes_cons_cons]
    simp
    omega
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons]
    show RunTrees.changes (true :: false :: ((List.replicate (n + 1) [true, false]).flatten ++ false :: X)) = _
    have h := changes_alt X n
    obtain ⟨L, hL⟩ : ∃ L, (List.replicate (n + 1) [true, false]).flatten ++ false :: X = true :: L :=
      ⟨_, by rw [List.replicate_succ, List.flatten_cons]; rfl⟩
    rw [hL] at h ⊢
    rw [RunTrees.changes_cons_cons, RunTrees.changes_cons_cons, h]
    simp
    omega

/-- The run indicator along the closed traversal of the anchor family. -/
theorem anchor_indicator (m : Nat) (hm : 1 ≤ m) :
    (anchorOrder m ++ (anchorOrder m).take 1).map (fun v => decide (v < 3 * m)) =
      List.replicate (2 * m) true ++
        ((List.replicate m [true, false]).flatten ++ (List.replicate (2 * m) false ++ [true])) := by
  have htake : (anchorOrder m).take 1 = [1] := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    unfold anchorOrder
    rw [List.range_succ_eq_map, List.flatMap_cons]
    rfl
  rw [htake]
  unfold anchorOrder
  simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil, List.append_assoc]
  have e1 : ∀ i ∈ List.range m, [decide (2 * i + 1 < 3 * m), decide (2 * i < 3 * m)] = [true, true] := by
    intro i hi
    have := List.mem_range.mp hi
    simp only [List.cons.injEq, decide_eq_true_eq, and_true]
    omega
  have e2 : ∀ i ∈ List.range m, [decide (2 * m + i < 3 * m), decide (5 * m + i < 3 * m)] =
      [true, false] := by
    intro i hi
    have := List.mem_range.mp hi
    simp only [List.cons.injEq, decide_eq_true_eq, decide_eq_false_iff_not, and_true]
    omega
  have e3 : ∀ i ∈ List.range m,
      [decide (3 * m + 2 * i + 1 < 3 * m), decide (3 * m + 2 * i < 3 * m)] = [false, false] := by
    intro i hi
    simp only [List.cons.injEq, decide_eq_false_iff_not, and_true]
    omega
  rw [IdentityMatrix.flatMap_congr' _ _ _ e1, IdentityMatrix.flatMap_congr' _ _ _ e2,
    IdentityMatrix.flatMap_congr' _ _ _ e3]
  have c : ∀ (c : List Bool), (List.range m).flatMap (fun _ => c) = (List.replicate m c).flatten := by
    intro c
    rw [List.flatMap_def, List.map_const', List.length_range]
  rw [c, c, c, show [true, true] = List.replicate 2 true from rfl,
    show [false, false] = List.replicate 2 false from rfl, List.flatten_replicate_replicate,
    List.flatten_replicate_replicate, Nat.mul_comm m 2, show decide (1 < 3 * m) = true by simp; omega]

/-- **The width of the anchor family.** `N = 6m`, there are `2m` crossing selection edges, so
`h = 4m` and the width `N - h + 1` is `2m + 1`; all `m²` cells pass the band and parity tests, and
their degree words pass closure. -/
theorem anchor_filters (m : Nat) (hm : 1 ≤ m) :
    internal (3 * m) (anchorOrder m) = 4 * m ∧ 6 * m - internal (3 * m) (anchorOrder m) + 1 = 2 * m + 1 ∧
    ∀ u v, 1 ≤ u ∧ u ≤ m → 1 ≤ v ∧ v ≤ m →
      Band (4 * m) (2 * u - 1) (2 * v - 1) ∧ Closes (anchorWord m (2 * u - 1) (2 * v - 1)) := by
  have hint : internal (3 * m) (anchorOrder m) = 4 * m := by
    rw [internal_eq, length_pathEdges, anchor_indicator m hm]
    have hlen : (anchorOrder m ++ (anchorOrder m).take 1).length = 6 * m + 1 := by
      rw [List.length_append, (anchorOrder_perm m).length_eq, List.length_range, List.length_take,
        (anchorOrder_perm m).length_eq, List.length_range]
      omega
    rw [hlen]
    obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hrest : List.replicate (2 * m) false ++ [true] = false :: (List.replicate n false ++ [true]) := by
      rw [hn, List.replicate_succ]
      rfl
    obtain ⟨L, hL⟩ : ∃ L, (List.replicate m [true, false]).flatten ++
        (List.replicate (2 * m) false ++ [true]) = true :: L := by
      rw [hr, List.replicate_succ, List.flatten_cons]
      exact ⟨_, rfl⟩
    have h1 := GroupedInstance.changes_replicate_append n true true L
    rw [← hn, ← hL] at h1
    rw [h1, hrest, hr, changes_alt _ r,
      show false :: (List.replicate n false ++ [true]) = List.replicate (n + 1) false ++ [true] by
        rw [List.replicate_succ]; rfl,
      GroupedInstance.changes_replicate_append n false true []]
    have hc1 : RunTrees.changes [true] = 0 := rfl
    have hc2 : (if (true != true) = true then 1 else 0) = 0 := rfl
    have hc3 : (if (false != true) = true then 1 else 0) = 1 := rfl
    omega
  refine ⟨hint, by omega, fun u v hu hv => ⟨?_, ?_⟩⟩
  · unfold Band
    omega
  · have hw : (anchorWord m (2 * u - 1) (2 * v - 1)).length = 6 * m := by
      rw [anchorWord, List.length_map, (anchorOrder_perm m).length_eq, List.length_range]
      omega
    obtain ⟨sel, hsel⟩ := (SwitchRelations.selectable_iff (anchorWord m (2 * u - 1) (2 * v - 1)) (by
      intro e
      rw [e] at hw
      simp at hw
      omega)).mpr (by rw [anchor_count m u v hu hv]; omega)
    have hl : sel.length = 6 * m := by rw [← cycleDegrees_length, hsel, hw]
    rw [← hsel]
    exact closes_of_selection sel (by
      intro e
      rw [e] at hl
      simp at hl
      omega)

end TwoRunFamilies
end OpenNotebook
