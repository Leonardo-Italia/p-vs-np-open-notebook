import OpenNotebook.CarryCounting
import OpenNotebook.CarryProfiles
import OpenNotebook.CarryPin
import OpenNotebook.PinFamily

set_option autoImplicit false
set_option warningAsError true

/-!
# The smallest interior example of a sharp numerical cut (Note 14)

The Note 14 section *A smallest interior example*: for `k = 1`, `N = 18`, the pair lists
`A = (2,4)` and `B = (3,5,1,8,7,6)` and the cut after `j = 5` whole pairs. Column `0` is the bottom
singleton, column `17` the top singleton and `(2i-1, 2i)` the pairs. The selector cycle runs up
the pairs of `A` from the bottom to the top and down those of `B`, each pair from its lower to its
higher endpoint on the way up. The target is `T₁₈ = 2(2¹⁸-1)/3`.

* `order_eq`, `target_eq`, `cut_edges`: the cycle, the target, and the two selector wires
  `(8,17)` and `(15,2)` crossing the cut between columns `10` and `11`.
* `viable_iff`: in cycle order starting up `A`, with the carry `c₁₁` last, the viable words are
  exactly `100, 010, 001`.
* `solution_total`: the instance has five solutions.
* `weights_distinct`, `weights_below`, `common_pairs`, `bipartite`, `subcubic`, `pages`: the
  promises of the family at this size; distinct weights below the target, common edges exactly
  the pairs, a proper parity coloring, at most three neighbors, and the numerical chords on two
  pages without same-page interlacing.

The minimality of the example (no smaller one up to interchange of the chains) is not
formalized.
-/

namespace OpenNotebook
namespace SmallSharpCut

open CarryProfiles

/-- The pairs traversed up the first selector path. -/
def A : List Nat := [2, 4]

/-- The pairs traversed up the second selector path. -/
def B : List Nat := [3, 5, 1, 8, 7, 6]

/-- The selector cycle: from the bottom column up the pairs of `A` to the top column, then down
the pairs of `B`. -/
def order : List Nat :=
  [0] ++ A.flatMap (fun i => [2 * i - 1, 2 * i]) ++ [17] ++
    B.reverse.flatMap (fun i => [2 * i, 2 * i - 1])

theorem order_eq : order = [0, 3, 4, 7, 8, 17, 12, 11, 14, 13, 16, 15, 2, 1, 10, 9, 6, 5] := by
  decide

/-- The target bits: ones at the odd columns. -/
def bits : List Bool := (List.range 18).map (fun i => decide (i % 2 = 1))

theorem target_eq : binaryValue bits = 2 * (2 ^ 18 - 1) / 3 := by decide

theorem order_perm : order.Perm (List.range bits.length) := by decide

/-- The selector edges leaving the position `p` of the cycle that cross the cut between columns
`10` and `11` are at the positions `4` and `11`: the wires `(8,17)` and `(15,2)`. -/
theorem cut_edges :
    (List.range 18).filter (fun p =>
      decide (order.getD p 0 < 11) != decide (order.getD ((p + 1) % 18) 0 < 11)) = [4, 11] ∧
    order.getD 4 0 = 8 ∧ order.getD 5 0 = 17 ∧ order.getD 11 0 = 15 ∧ order.getD 12 0 = 2 := by
  decide

/-- The word at the cut: the two selector wires in cycle order starting up `A`, then the numerical
carry `c₁₁` entering column `11`. -/
def word (sel carries : List Bool) : Bool × Bool × Bool :=
  (sel.getD 4 false, sel.getD 11 false, carries.getD 10 false)

/-- A word is viable when some solution uses it; the solution's carry vector is unique
(`cycleSolution_carries_unique`). -/
def Viable (w : Bool × Bool × Bool) : Prop :=
  ∃ sel carries, CarryFeasible bits false carries ∧
    cycleDegrees sel = order.map (requiredAt bits carries) ∧ word sel carries = w

/-- The three words of the note. -/
def words : List (Bool × Bool × Bool) := [(true, false, false), (false, true, false), (false, false, true)]

/-- The candidate solutions: for each admissible carry vector, the two selections propagated from
the closing bit. -/
def candidates : List (List Bool × List Bool) :=
  (carryVectors bits false).flatMap (fun c =>
    [false, true].map (fun z => (propagate (order.map (requiredAt bits c)) z.toNat, c)))

/-- The test on one candidate. -/
def good (p : List Bool × List Bool) : Bool :=
  !decide (cycleDegrees p.1 = order.map (requiredAt bits p.2)) || decide (word p.1 p.2 ∈ words)

-- Check the original list in contiguous batches to bound the memory used by each kernel reduction.
private theorem joinAll (l : List (List Bool × List Bool)) (k : Nat)
    (a : (l.take k).all good = true) (b : (l.drop k).all good = true) :
    l.all good = true := by
  have h := List.all_append (xs := l.take k) (ys := l.drop k) (f := good)
  rw [List.take_append_drop, a, b] at h
  exact h

private theorem blockAll0 : (candidates.take 2200).all good = true := by decide +kernel

private theorem blockAll1 : ((candidates.drop 2200).take 2200).all good = true := by decide +kernel

private theorem blockAll2 : (((candidates.drop 2200).drop 2200).take 2200).all good = true := by decide +kernel

private theorem blockAll3 : (((candidates.drop 2200).drop 2200).drop 2200).all good = true := by decide +kernel

theorem candidates_good : candidates.all good = true := by
  refine joinAll _ 2200 blockAll0 ?_
  refine joinAll _ 2200 blockAll1 ?_
  refine joinAll _ 2200 blockAll2 ?_
  exact blockAll3

theorem candidates_words : ∀ p ∈ candidates,
    cycleDegrees p.1 = order.map (requiredAt bits p.2) → word p.1 p.2 ∈ words := by
  intro p hp hd
  have := List.all_eq_true.mp candidates_good p hp
  simp only [good, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
  exact this.resolve_left (not_not_intro hd)

theorem solutions_words (sel carries : List Bool) (hc : CarryFeasible bits false carries)
    (hd : cycleDegrees sel = order.map (requiredAt bits carries)) : word sel carries ∈ words := by
  have hne : sel ≠ [] := by
    intro h
    have := congrArg List.length hd
    rw [h, cycleDegrees_length, List.length_map, order_eq] at this
    exact absurd this (by decide)
  have hsel := eq_propagate sel hne
  rw [hd] at hsel
  have hmem : (sel, carries) ∈ candidates := by
    apply List.mem_flatMap.mpr
    refine ⟨carries, (mem_carryVectors _ _ _).mpr hc, ?_⟩
    apply List.mem_map.mpr
    refine ⟨sel.getLast hne, by cases sel.getLast hne <;> simp, ?_⟩
    rw [← hsel]
  exact candidates_words _ hmem hd

/-- The solution with word `100`. -/
def sel100 : List Bool :=
  [true, false, false, true, true, false, false, true, true, false, false, false, false, false,
    false, false, false, true]

def carries100 : List Bool :=
  [true, false, false, false, false, false, false, false, true, false, false, false, false, false,
    true, false, false, false]

/-- The solution with word `010`. -/
def sel010 : List Bool :=
  [false, false, false, false, false, true, true, false, false, false, false, true, true, false,
    false, true, true, false]

def carries010 : List Bool :=
  [false, false, true, false, false, false, true, false, false, false, false, false, true, false,
    false, false, false, false]

/-- The solution with word `001`. -/
def sel001 : List Bool :=
  [false, true, true, false, false, false, false, false, false, true, true, false, false, true,
    true, false, false, false]

def carries001 : List Bool :=
  [false, false, false, false, true, false, false, false, false, false, true, false, false, false,
    false, false, true, false]

/-- **The viable words** are exactly `100, 010, 001`. -/
theorem viable_iff (w : Bool × Bool × Bool) : Viable w ↔ w ∈ words := by
  constructor
  · rintro ⟨sel, carries, hc, hd, rfl⟩
    exact solutions_words sel carries hc hd
  · intro hw
    simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨sel100, carries100, CarryPin.feasibleB_sound _ _ _ (by decide), by decide, by decide⟩
    · exact ⟨sel010, carries010, CarryPin.feasibleB_sound _ _ _ (by decide), by decide, by decide⟩
    · exact ⟨sel001, carries001, CarryPin.feasibleB_sound _ _ _ (by decide), by decide, by decide⟩

/-- The viable words are those of the solutions of the weighted equation. -/
theorem viable_solutions (sel : List Bool) (hlen : sel.length = 18) :
    cycleSum order sel = binaryValue bits ↔
      ∃ carries, CarryFeasible bits false carries ∧ cycleDegrees sel = order.map (requiredAt bits carries) :=
  cycleSolution_iff order bits order_perm sel (by rw [hlen, order_eq]; rfl)

private def counts : List Nat :=
  (carryVectors bits false).map (fun c => cycleCount (order.map (requiredAt bits c)))

private theorem splitCounts (l : List Nat) (k : Nat) :
    l.sum = (l.take k).sum + (l.drop k).sum := by
  rw [← List.sum_append, List.take_append_drop]

private theorem blockSum0 : (counts.take 1100).sum = 3 := by decide +kernel

private theorem blockSum1 : ((counts.drop 1100).take 1100).sum = 1 := by decide +kernel

private theorem blockSum2 : (((counts.drop 1100).drop 1100).take 1100).sum = 0 := by decide +kernel

private theorem blockSum3 : (((counts.drop 1100).drop 1100).drop 1100).sum = 1 := by decide +kernel

/-- The instance has five solutions. -/
theorem solution_total :
    (allBoolLists 18).countP (fun sel => decide (cycleSum order sel = binaryValue bits)) = 5 := by
  have h := solution_count order bits order_perm (by decide)
  have hl : order.length = 18 := by rw [order_eq]; rfl
  rw [hl] at h
  rw [h]
  change counts.sum = 5
  rw [splitCounts counts 1100, blockSum0]
  rw [splitCounts (counts.drop 1100) 1100, blockSum1]
  rw [splitCounts ((counts.drop 1100).drop 1100) 1100, blockSum2]
  rw [blockSum3]

/-! ## The promises at this size -/

theorem weights_distinct : (cyclicWeights order).Nodup :=
  cyclicWeights_nodup order (by decide) (by decide)

theorem weights_below : ∀ w ∈ cyclicWeights order, w < binaryValue bits := by decide

/-- The cycle edges between numerically consecutive columns are exactly the pairs `(2i-1, 2i)`. -/
theorem common_pairs : ∀ i ∈ List.range 17,
    ([i, i + 1] ∈ cyclicEdges order ∨ [i + 1, i] ∈ cyclicEdges order) ↔ i % 2 = 1 := by
  decide

/-- The parity coloring is proper on the cycle. -/
theorem bipartite : ∀ e ∈ cyclicEdges order, e.getD 0 0 % 2 ≠ e.getD 1 0 % 2 := by decide

/-- Adjacency in the simple union of the cycle with the numerical path. -/
def Adjacent (u v : Nat) : Prop :=
  [u, v] ∈ cyclicEdges order ∨ [v, u] ∈ cyclicEdges order ∨ v = u + 1 ∨ u = v + 1

instance (u v : Nat) : Decidable (Adjacent u v) := by unfold Adjacent; infer_instance

/-- Every column has at most three neighbors in the simple union. -/
theorem subcubic : ∀ v ∈ List.range 18,
    ((List.range 18).filter (fun u => decide (Adjacent v u))).length ≤ 3 := by
  decide

/-- The page of the numerical chord `(2i, 2i+1)`. -/
def page : List Nat := [0, 0, 1, 1, 1, 1, 0, 1, 0]

/-- The numerical chords `(2i, 2i+1)` are not cycle edges, and two chords on the same page never
interlace along the cycle. -/
theorem pages :
    (∀ i ∈ List.range 9, [2 * i, 2 * i + 1] ∉ cyclicEdges order ∧ [2 * i + 1, 2 * i] ∉ cyclicEdges order) ∧
    ∀ i ∈ List.range 9, ∀ j ∈ List.range 9, i ≠ j → page.getD i 0 = page.getD j 0 →
      ¬ PinFamily.Crosses (order.idxOf (2 * i)) (order.idxOf (2 * i + 1))
        (order.idxOf (2 * j)) (order.idxOf (2 * j + 1)) := by
  decide

end SmallSharpCut
end OpenNotebook
