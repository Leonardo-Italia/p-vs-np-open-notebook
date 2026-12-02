import OpenNotebook.CycleLayout
import OpenNotebook.TargetAlignment

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

/-- The order inside each identity path is graph order. Its positions are
allocated consecutively in bit order. -/
def identityPath (start : Bool) : List Nat :=
  if start then [0, 1, 3, 4, 5, 6, 2] else [0, 4, 3, 1, 2]

theorem identityPath_edges (start : Bool) :
    pathBlockEdges (identityPath start) = (identityLayout start).edges := by
  cases start <;> rfl

private theorem identityPath_perm (start : Bool) :
    (identityPath start).Perm (List.range (identityPath start).length) := by
  cases start <;> decide

structure AlignedPlacement where
  original : List Nat
  identities : List (List Nat)
  width : Nat

/-- Place the original positions and the inserted identity paths using the
same gap rule as `alignColumns`. The offset is the first free position. -/
def placeAligned (previous : Bool) (offset : Nat) : List Bool → AlignedPlacement
  | [] => ⟨[], [], 0⟩
  | bit :: rest =>
    if bit = previous then
      let path := identityPath (!previous)
      let p := placeAligned bit (offset + path.length + 1) rest
      ⟨(offset + path.length) :: p.original, path.map (offset + ·) :: p.identities,
        path.length + 1 + p.width⟩
    else
      let p := placeAligned bit (offset + 1) rest
      ⟨offset :: p.original, p.identities, 1 + p.width⟩

theorem placeAligned_partition (previous : Bool) (offset : Nat) (bits : List Bool) :
    let p := placeAligned previous offset bits
    (p.original ++ p.identities.flatten).Perm (List.range' offset p.width) := by
  induction bits generalizing previous offset with
  | nil => rfl
  | cons bit rest ih =>
    by_cases same : bit = previous
    · let path := identityPath (!previous)
      let p := placeAligned bit (offset + path.length + 1) rest
      have copied : (path.map (offset + ·)).Perm (List.range' offset path.length) := by
        rw [List.range'_eq_map_range]
        exact (identityPath_perm (!previous)).map _
      have tail : (p.original ++ p.identities.flatten).Perm
          (List.range' (offset + path.length + 1) p.width) := ih bit _
      have step : ((offset + path.length) :: p.original ++ (path.map (offset + ·) ++ p.identities.flatten)).Perm
          (path.map (offset + ·) ++ ((offset + path.length) :: (p.original ++ p.identities.flatten))) := by
        change ((offset + path.length) :: (p.original ++ (path.map (offset + ·) ++ p.identities.flatten))).Perm _
        have move := (List.perm_append_comm (l₁ := p.original) (l₂ := path.map (offset + ·))).append_right p.identities.flatten
        exact (show ((offset + path.length) :: (p.original ++ (path.map (offset + ·) ++ p.identities.flatten))).Perm
            ((offset + path.length) :: (path.map (offset + ·) ++ (p.original ++ p.identities.flatten))) by
              simpa only [List.append_assoc] using move.cons (offset + path.length)).trans List.perm_middle.symm
      have separated := step.trans (copied.append (tail.cons (offset + path.length)))
      have consecutive : (offset + path.length) :: List.range' (offset + path.length + 1) p.width =
          List.range' (offset + path.length) (1 + p.width) := by
        rw [Nat.add_comm 1 p.width]
        rfl
      rw [consecutive, List.range'_append_1] at separated
      simpa only [placeAligned, same, ite_true, List.flatten_cons, p, path, Nat.add_assoc] using separated
    · let p := placeAligned bit (offset + 1) rest
      have tail : (p.original ++ p.identities.flatten).Perm (List.range' (offset + 1) p.width) := ih bit _
      have consecutive : offset :: List.range' (offset + 1) p.width = List.range' offset (1 + p.width) := by
        rw [Nat.add_comm 1 p.width]
        rfl
      have result := tail.cons offset
      rw [consecutive] at result
      simpa only [placeAligned, same, ite_false, List.cons_append, p] using result

theorem placeAligned_original_length (previous : Bool) (offset : Nat) (bits : List Bool) :
    (placeAligned previous offset bits).original.length = bits.length := by
  induction bits generalizing previous offset with
  | nil => rfl
  | cons bit rest ih =>
    by_cases same : bit = previous <;> simp [placeAligned, same, ih]

theorem placeAligned_size (previous : Bool) (offset : Nat) (bits : List Bool) :
    let p := placeAligned previous offset bits
    p.width ≤ 8 * bits.length ∧ p.identities.length ≤ bits.length := by
  induction bits generalizing previous offset with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons bit rest ih =>
    cases previous <;> cases bit
    · have bounds := ih false (offset + 7 + 1)
      simp [placeAligned, identityPath]
      exact ⟨by omega, by omega⟩
    · have bounds := ih true (offset + 1)
      simp [placeAligned]
      exact ⟨by omega, Nat.le_succ_of_le bounds.2⟩
    · have bounds := ih false (offset + 1)
      simp [placeAligned]
      exact ⟨by omega, Nat.le_succ_of_le bounds.2⟩
    · have bounds := ih true (offset + 5 + 1)
      simp [placeAligned, identityPath]
      exact ⟨by omega, by omega⟩

theorem placeAligned_width_eq (previous : Bool) (offset : Nat) (columns : List Column) :
    (placeAligned previous offset (columns.map Column.target)).width =
      (alignmentTargets (alignColumns previous columns)).length := by
  induction columns generalizing previous offset with
  | nil => rfl
  | cons column rest ih =>
    cases previous <;> cases target : column.target <;>
      simp [placeAligned, alignColumns, alignmentTargets, identityPath, identityLayout, alternatingBits, target, ih] <;> omega

/-- Placement changes the parity of the width precisely when the last
original bit differs from the bit before the sequence. -/
theorem placeAligned_parity (previous : Bool) (offset : Nat) (bits : List Bool) :
    (placeAligned previous offset bits).width % 2 =
      (if bits.getLast?.getD previous = previous then 0 else 1) := by
  induction bits generalizing previous offset with
  | nil => simp [placeAligned]
  | cons bit rest ih =>
    have last : (bit :: rest).getLast?.getD previous = rest.getLast?.getD bit := by
      cases rest <;> rfl
    rw [last]
    cases previous <;> cases bit <;>
      simp only [placeAligned, Bool.not_false, Bool.not_true, identityPath, ite_true, ite_false,
        List.length_cons, List.length_nil, Nat.zero_add, Bool.false_eq_true, Bool.true_eq_false]
    · change (8 + (placeAligned false (offset + 7 + 1) rest).width) % 2 = _
      have parity := ih false (offset + 7 + 1)
      omega
    · have parity := ih true (offset + 1)
      cases h : rest.getLast?.getD true <;> simp only [h, Bool.false_eq_true, Bool.true_eq_false,
        ite_true, ite_false] at parity ⊢ <;> omega
    · have parity := ih false (offset + 1)
      cases h : rest.getLast?.getD false <;> simp only [h, Bool.false_eq_true, Bool.true_eq_false,
        ite_true, ite_false] at parity ⊢ <;> omega
    · change (6 + (placeAligned true (offset + 5 + 1) rest).width) % 2 = _
      have parity := ih true (offset + 5 + 1)
      omega

end OpenNotebook
