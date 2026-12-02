import OpenNotebook.BlockTables
import OpenNotebook.CarryProof

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

private def lowerPosition : Nat → Option Nat
  | 0 => none
  | p + 1 => some p

/-- Convert selected endpoint positions into the actual selected count of
each column, with the supplied target bits in least-significant-first order. -/
def columnsOfPositions : List Bool → List Nat → List Column
  | [], _ => []
  | bit :: rest, positions =>
    ⟨positions.count 0, bit⟩ :: columnsOfPositions rest (positions.filterMap lowerPosition)

def binaryValue : List Bool → Nat
  | [] => 0
  | bit :: rest => bit.toNat + 2 * binaryValue rest

theorem columnsOfPositions_length (bits : List Bool) (positions : List Nat) :
    (columnsOfPositions bits positions).length = bits.length := by
  induction bits generalizing positions with
  | nil => rfl
  | cons bit rest ih => simp [columnsOfPositions, ih]

private theorem lowerPositions_count (positions : List Nat) (p : Nat) :
    (positions.filterMap lowerPosition).count p = positions.count (p + 1) := by
  induction positions with
  | nil => rfl
  | cons position rest ih =>
    cases position with
    | zero => simp [List.filterMap_cons, lowerPosition, ih]
    | succ old =>
      by_cases equal : old = p
      · subst old
        simp [lowerPosition, ih]
      · have different : old + 1 ≠ p + 1 := by omega
        simp [lowerPosition, List.count_cons_of_ne equal,
          List.count_cons_of_ne different, ih]

/-- Reading a column returns the multiplicity of that endpoint and the
original bit at the same position. -/
theorem columnsOfPositions_getElem (bits : List Bool) (positions : List Nat) (i : Nat)
    (bound : i < bits.length) :
    (columnsOfPositions bits positions)[i]'(by rwa [columnsOfPositions_length]) =
      ⟨positions.count i, bits[i]⟩ := by
  induction bits generalizing positions i with
  | nil => simp at bound
  | cons bit rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have tail : i < rest.length := by simpa using bound
      exact (ih (positions.filterMap lowerPosition) i tail).trans (by rw [lowerPositions_count]; rfl)

theorem columnsOfPositions_bounded_of_counts (bits : List Bool) (positions : List Nat)
    (counts : ∀ p < bits.length, positions.count p ≤ 2) :
    ∀ column ∈ columnsOfPositions bits positions, column.selected ≤ 2 := by
  induction bits generalizing positions with
  | nil => simp [columnsOfPositions]
  | cons bit rest ih =>
    intro column member
    change column ∈ ⟨positions.count 0, bit⟩ :: columnsOfPositions rest (positions.filterMap lowerPosition) at member
    rcases List.mem_cons.mp member with head | tail
    · subst column
      exact counts 0 (by simp)
    · apply ih (positions.filterMap lowerPosition) _ column tail
      intro index bound
      rw [lowerPositions_count]
      exact counts (index + 1) (by simpa using bound)

theorem targetValue_columnsOfPositions (bits : List Bool) (positions : List Nat) :
    targetValue (columnsOfPositions bits positions) = binaryValue bits := by
  induction bits generalizing positions with
  | nil => rfl
  | cons bit rest ih => simp [columnsOfPositions, targetValue, binaryValue, ih]

private theorem positionWeight_split (positions : List Nat) :
    positionWeight positions = positions.count 0 + 2 * positionWeight (positions.filterMap lowerPosition) := by
  induction positions with
  | nil => rfl
  | cons position rest ih =>
    cases position <;>
      simp [positionWeight, List.filterMap_cons, lowerPosition, Nat.pow_succ] at ih ⊢ <;> omega

theorem selectedValue_columnsOfPositions (bits : List Bool) (positions : List Nat)
    (inBounds : ∀ p ∈ positions, p < bits.length) :
    selectedValue (columnsOfPositions bits positions) = positionWeight positions := by
  induction bits generalizing positions with
  | nil =>
    cases positions with
    | nil => rfl
    | cons p rest =>
      have impossible := inBounds p List.mem_cons_self
      simp at impossible
  | cons bit rest ih =>
    have lowerBounds : ∀ p ∈ positions.filterMap lowerPosition, p < rest.length := by
      intro p member
      obtain ⟨old, oldMember, lowered⟩ := List.mem_filterMap.mp member
      have bound := inBounds old oldMember
      simp only [List.length_cons] at bound
      cases old with
      | zero => simp [lowerPosition] at lowered
      | succ old =>
        simp [lowerPosition] at lowered
        omega
    change positions.count 0 + 2 * selectedValue
      (columnsOfPositions rest (positions.filterMap lowerPosition)) = positionWeight positions
    rw [ih _ lowerBounds, ← positionWeight_split]

private theorem columnsOfPositions_bounded_sublist (bits : List Bool) {chosen available : List Nat}
    (selection : chosen.Sublist available)
    (bounded : ∀ col ∈ columnsOfPositions bits available, col.selected ≤ 2) :
    ∀ col ∈ columnsOfPositions bits chosen, col.selected ≤ 2 := by
  induction bits generalizing chosen available with
  | nil => simp [columnsOfPositions]
  | cons bit rest ih =>
    intro col member
    change col ∈ ⟨chosen.count 0, bit⟩ :: columnsOfPositions rest (chosen.filterMap lowerPosition) at member
    rcases List.mem_cons.mp member with atHead | atTail
    · subst col
      have headBound : (⟨available.count 0, bit⟩ : Column).selected ≤ 2 :=
        bounded _ (by simp [columnsOfPositions])
      exact Nat.le_trans (selection.count_le 0) headBound
    · exact ih (selection.filterMap lowerPosition)
        (fun c h => bounded c (by simpa only [columnsOfPositions] using List.mem_cons_of_mem _ h))
        col atTail

private theorem selectedPositions_sublist {available chosen : List (List Nat)}
    (selection : BlockSelection available chosen) : chosen.flatten.Sublist available.flatten := by
  induction selection with
  | nil => exact List.Sublist.slnil
  | skip edge _ ih => exact ih.trans (List.sublist_append_right edge _)
  | take edge _ ih => exact ih.append_left edge

/-- A local block keeps its concrete endpoint positions, including any
one-position contributions from terminal edges. -/
structure CarryLayout where
  bits : List Bool
  edges : List (List Nat)

def CarryLayout.columns (layout : CarryLayout) (chosen : List (List Nat)) : List Column :=
  columnsOfPositions layout.bits chosen.flatten

structure CarryLayout.Fits (layout : CarryLayout) : Prop where
  inBounds : ∀ p ∈ layout.edges.flatten, p < layout.bits.length
  bounded : ∀ col ∈ layout.columns layout.edges, col.selected ≤ 2

theorem CarryLayout.fits_of_checks (layout : CarryLayout)
    (inBounds : layout.edges.flatten.all (fun p => decide (p < layout.bits.length)) = true)
    (bounded : (layout.columns layout.edges).all (fun c => decide (c.selected ≤ 2)) = true) :
    layout.Fits := by
  exact ⟨by simpa only [List.all_eq_true, decide_eq_true_eq] using inBounds,
    by simpa only [List.all_eq_true, decide_eq_true_eq] using bounded⟩

def CarryLayout.solutions (layout : CarryLayout) (incoming final : Bool) : List (List (List Nat)) :=
  (allBlockSelections layout.edges).filter (fun chosen =>
    decide (positionWeight chosen.flatten + incoming.toNat =
      binaryValue layout.bits + (2 ^ layout.bits.length) * final.toNat))

/-- The positional table exactly enumerates admissible edge selections whose
actual column counts admit a carry chain with the stated endpoints. -/
theorem CarryLayout.mem_solutions_iff (layout : CarryLayout) (fits : layout.Fits)
    (chosen : List (List Nat)) (incoming final : Bool) :
    chosen ∈ layout.solutions incoming final ↔
      BlockSelection layout.edges chosen ∧ HasCarrySegment (layout.columns chosen) incoming final := by
  simp only [CarryLayout.solutions, List.mem_filter, mem_allBlockSelections, decide_eq_true_eq]
  have compare (chosenValid : BlockSelection layout.edges chosen) :
      HasCarrySegment (layout.columns chosen) incoming final ↔
        positionWeight chosen.flatten + incoming.toNat =
          binaryValue layout.bits + (2 ^ layout.bits.length) * final.toNat := by
    have sublist := selectedPositions_sublist chosenValid
    rw [CarryLayout.columns]
    rw [hasCarrySegment_iff _ _ _
        (columnsOfPositions_bounded_sublist layout.bits sublist fits.bounded)]
    rw [selectedValue_columnsOfPositions _ _
      (fun p mem => fits.inBounds p (sublist.subset mem)),
      targetValue_columnsOfPositions, columnsOfPositions_length]
  exact ⟨fun ⟨chosenValid, balance⟩ => ⟨chosenValid, (compare chosenValid).mpr balance⟩,
    fun ⟨chosenValid, segment⟩ => ⟨chosenValid, (compare chosenValid).mp segment⟩⟩

end OpenNotebook
