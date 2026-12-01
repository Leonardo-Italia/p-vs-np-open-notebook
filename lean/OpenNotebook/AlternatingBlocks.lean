import OpenNotebook.BlockLayout
import OpenNotebook.CarryComposition

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

def alternatingBits : Nat → Bool → List Bool
  | 0, _ => []
  | length + 1, bit => bit :: alternatingBits length (!bit)

def identityLayout (startsWithOne : Bool) : CarryLayout :=
  if startsWithOne then
    ⟨alternatingBits 7 true, pathBlockEdges [0, 1, 3, 4, 5, 6, 2]⟩
  else
    ⟨alternatingBits 5 false, pathBlockEdges [0, 4, 3, 1, 2]⟩

def identitySelection (startsWithOne incoming : Bool) : List (List Nat) :=
  match startsWithOne, incoming with
  | false, false => [[3, 1]]
  | false, true => [[0, 4], [4, 3]]
  | true, false => [[0, 1], [1, 3], [3, 4], [4, 5]]
  | true, true => [[4, 5], [5, 6], [6, 2]]

def connectorLayout (closing : Bool) : CarryLayout :=
  if closing then
    ⟨alternatingBits 7 true, connectorBlockEdges [0, 2, 3, 1, 5, 4, 6]⟩
  else
    ⟨alternatingBits 6 true, connectorBlockEdges [0, 3, 2, 5, 1, 4]⟩

def connectorSelection (closing : Bool) : List (List Nat) :=
  if closing then [[0, 2], [4, 6]] else [[0, 3], [3, 2]]

theorem identityLayout_fits (startsWithOne : Bool) : (identityLayout startsWithOne).Fits := by
  cases startsWithOne <;> apply CarryLayout.fits_of_checks <;> decide

theorem connectorLayout_fits (closing : Bool) : (connectorLayout closing).Fits := by
  cases closing <;> apply CarryLayout.fits_of_checks <;> decide

set_option maxRecDepth 4096 in
private theorem identityLayout_solutions (startsWithOne incoming final : Bool) :
    (identityLayout startsWithOne).solutions incoming final =
      if incoming = final then [identitySelection startsWithOne incoming] else [] := by
  cases startsWithOne <;> cases incoming <;> cases final <;> decide

set_option maxRecDepth 4096 in
private theorem connectorLayout_solutions (closing incoming final : Bool) :
    (connectorLayout closing).solutions incoming final =
      if incoming = false ∧ final = false then [connectorSelection closing] else [] := by
  cases closing <;> cases incoming <;> cases final <;> decide

/-- In the actual columns of either identity path, a carry passes through
unchanged and fixes the selected edges uniquely. -/
theorem identityLayout_carry_iff (startsWithOne incoming final : Bool) (chosen : List (List Nat)) :
    BlockSelection (identityLayout startsWithOne).edges chosen ∧
      HasCarrySegment ((identityLayout startsWithOne).columns chosen) incoming final ↔
    incoming = final ∧ chosen = identitySelection startsWithOne incoming := by
  rw [← CarryLayout.mem_solutions_iff _ (identityLayout_fits startsWithOne),
    identityLayout_solutions]
  by_cases same : incoming = final <;> simp [same]

/-- Both connector paths force zero at their boundaries. Their prescribed
selections consist only of internal edges, so both terminal edges are absent. -/
theorem connectorLayout_carry_iff (closing incoming final : Bool) (chosen : List (List Nat)) :
    BlockSelection (connectorLayout closing).edges chosen ∧
      HasCarrySegment ((connectorLayout closing).columns chosen) incoming final ↔
    incoming = false ∧ final = false ∧ chosen = connectorSelection closing := by
  rw [← CarryLayout.mem_solutions_iff _ (connectorLayout_fits closing),
    connectorLayout_solutions]
  by_cases pinned : incoming = false ∧ final = false
  · simp [pinned.1, pinned.2]
  · simp only [pinned, ite_false, List.not_mem_nil, false_iff]
    rintro ⟨entry, exit, _⟩
    exact pinned ⟨entry, exit⟩

theorem connectorLayout_excludes_terminalEdges
    (closing incoming final : Bool) (chosen : List (List Nat))
    (selection : BlockSelection (connectorLayout closing).edges chosen)
    (valid : HasCarrySegment ((connectorLayout closing).columns chosen) incoming final) :
    ∀ edge ∈ chosen, edge.length = 2 := by
  have chosenEq := ((connectorLayout_carry_iff closing incoming final chosen).mp ⟨selection, valid⟩).2.2
  rw [chosenEq]
  cases closing <;> simp [connectorSelection]

private theorem identityLayout_inContext_iff (left right : List Column)
    (startsWithOne incoming final : Bool) (chosen : List (List Nat)) :
    BlockSelection (identityLayout startsWithOne).edges chosen ∧
      HasCarrySegment ((left ++ (identityLayout startsWithOne).columns chosen) ++ right) incoming final ↔
    ∃ middle, chosen = identitySelection startsWithOne middle ∧
      HasCarrySegment left incoming middle ∧ HasCarrySegment right middle final := by
  constructor
  · rintro ⟨chosenValid, valid⟩
    obtain ⟨b, prefixValid, rightValid⟩ :=
      (hasCarrySegment_append_iff _ right incoming final).mp valid
    obtain ⟨a, leftValid, blockValid⟩ :=
      (hasCarrySegment_append_iff left _ incoming b).mp prefixValid
    obtain ⟨same, chosenEq⟩ :=
      (identityLayout_carry_iff startsWithOne a b chosen).mp ⟨chosenValid, blockValid⟩
    subst b
    exact ⟨a, chosenEq, leftValid, rightValid⟩
  · rintro ⟨middle, chosenEq, leftValid, rightValid⟩
    obtain ⟨chosenValid, blockValid⟩ :=
      (identityLayout_carry_iff startsWithOne middle middle chosen).mpr ⟨rfl, chosenEq⟩
    exact ⟨chosenValid, (hasCarrySegment_append_iff _ right incoming final).mpr
      ⟨middle, (hasCarrySegment_append_iff left _ incoming middle).mpr
        ⟨middle, leftValid, blockValid⟩, rightValid⟩⟩

/-- Inserting either identity between two fixed column segments preserves
feasibility and adds exactly one choice of internal edges. -/
theorem insertAlternatingIdentity_iff (left right : List Column)
    (startsWithOne incoming final : Bool) :
    HasCarrySegment (left ++ right) incoming final ↔
    ∃ chosen, BlockSelection (identityLayout startsWithOne).edges chosen ∧
      HasCarrySegment ((left ++ (identityLayout startsWithOne).columns chosen) ++ right) incoming final ∧
      ∀ other, BlockSelection (identityLayout startsWithOne).edges other →
        HasCarrySegment ((left ++ (identityLayout startsWithOne).columns other) ++ right) incoming final →
        other = chosen := by
  constructor
  · intro valid
    obtain ⟨middle, leftValid, rightValid⟩ :=
      (hasCarrySegment_append_iff left right incoming final).mp valid
    let chosen := identitySelection startsWithOne middle
    have chosenValid := (identityLayout_inContext_iff left right startsWithOne incoming final chosen).mpr
      ⟨middle, rfl, leftValid, rightValid⟩
    refine ⟨chosen, chosenValid.1, chosenValid.2, ?_⟩
    intro other allowed validOther
    obtain ⟨otherMiddle, otherEq, otherLeft, _⟩ :=
      (identityLayout_inContext_iff left right startsWithOne incoming final other).mp ⟨allowed, validOther⟩
    have same := hasCarrySegment_final_unique left incoming otherMiddle middle otherLeft leftValid
    simpa [same, chosen] using otherEq
  · rintro ⟨chosen, allowed, valid, _⟩
    obtain ⟨middle, _, leftValid, rightValid⟩ :=
      (identityLayout_inContext_iff left right startsWithOne incoming final chosen).mp ⟨allowed, valid⟩
    exact (hasCarrySegment_append_iff left right incoming final).mpr ⟨middle, leftValid, rightValid⟩

/-- Appending either connector is feasible exactly for a prefix ending with
zero carry. The connector ends with zero and has just its prescribed selection. -/
theorem appendAlternatingConnector_iff (left : List Column)
    (closing incoming final : Bool) (chosen : List (List Nat)) :
    BlockSelection (connectorLayout closing).edges chosen ∧
      HasCarrySegment (left ++ (connectorLayout closing).columns chosen) incoming final ↔
    final = false ∧ chosen = connectorSelection closing ∧ HasCarrySegment left incoming false := by
  constructor
  · rintro ⟨allowed, valid⟩
    obtain ⟨middle, leftValid, blockValid⟩ :=
      (hasCarrySegment_append_iff left _ incoming final).mp valid
    obtain ⟨entry, exit, chosenEq⟩ :=
      (connectorLayout_carry_iff closing middle final chosen).mp ⟨allowed, blockValid⟩
    subst middle
    exact ⟨exit, chosenEq, leftValid⟩
  · rintro ⟨rfl, chosenEq, leftValid⟩
    obtain ⟨allowed, blockValid⟩ :=
      (connectorLayout_carry_iff closing false false chosen).mpr ⟨rfl, rfl, chosenEq⟩
    exact ⟨allowed, (hasCarrySegment_append_iff left _ incoming false).mpr ⟨false, leftValid, blockValid⟩⟩

end OpenNotebook
