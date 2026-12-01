import OpenNotebook.AlternatingBlocks

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

inductive AlignmentPiece where
  | original (column : Column)
  | identity (startsWithOne : Bool)

def originalColumns : List AlignmentPiece → List Column
  | [] => []
  | .original column :: rest => column :: originalColumns rest
  | .identity _ :: rest => originalColumns rest

def alignmentTargets : List AlignmentPiece → List Bool
  | [] => []
  | .original column :: rest => column.target :: alignmentTargets rest
  | .identity start :: rest => (identityLayout start).bits ++ alignmentTargets rest

/-- Treat the preceding bit as a boundary. Insert an identity only if the
next original target bit would repeat it. -/
def alignColumns (previous : Bool) : List Column → List AlignmentPiece
  | [] => []
  | column :: rest =>
    let remaining := .original column :: alignColumns column.target rest
    if previous = column.target then .identity (!previous) :: remaining else remaining

theorem originalColumns_align (previous : Bool) (columns : List Column) :
    originalColumns (alignColumns previous columns) = columns := by
  induction columns generalizing previous with
  | nil => rfl
  | cons column rest ih =>
    by_cases same : previous = column.target <;> simp [alignColumns, same, originalColumns, ih]

theorem alignmentTargets_alternate (previous : Bool) (columns : List Column) :
    let bits := alignmentTargets (alignColumns previous columns)
    bits = alternatingBits bits.length (!previous) := by
  induction columns generalizing previous with
  | nil => rfl
  | cons column rest ih =>
    cases previous <;> cases target : column.target
    · simpa [alignColumns, alignmentTargets, target, identityLayout, alternatingBits] using
        congrArg (fun tail => [true, false, true, false, true, false, true, false] ++ tail) (ih false)
    · simpa [alignColumns, alignmentTargets, target, alternatingBits] using
        congrArg (List.cons true) (ih true)
    · simpa [alignColumns, alignmentTargets, target, alternatingBits] using
        congrArg (List.cons false) (ih false)
    · simpa [alignColumns, alignmentTargets, target, identityLayout, alternatingBits] using
        congrArg (fun tail => [false, true, false, true, false, true] ++ tail) (ih true)

/-- One row per inserted identity, in bit order. Original columns keep their
selected counts. Each inserted row chooses actual edges of that block. -/
inductive MaterializedAlignment :
    List AlignmentPiece → List (List (List Nat)) → List Column → Prop
  | nil : MaterializedAlignment [] [] []
  | keep (column : Column) {pieces : List AlignmentPiece} {choices : List (List (List Nat))}
      {columns : List Column} (tail : MaterializedAlignment pieces choices columns) :
      MaterializedAlignment (.original column :: pieces) choices (column :: columns)
  | insert (start : Bool) (chosen : List (List Nat)) {pieces : List AlignmentPiece}
      {choices : List (List (List Nat))} {columns : List Column}
      (allowed : BlockSelection (identityLayout start).edges chosen)
      (tail : MaterializedAlignment pieces choices columns) :
      MaterializedAlignment (.identity start :: pieces) (chosen :: choices)
        ((identityLayout start).columns chosen ++ columns)

private theorem targets_columnsOfPositions (bits : List Bool) (positions : List Nat) :
    (columnsOfPositions bits positions).map Column.target = bits := by
  induction bits generalizing positions with
  | nil => rfl
  | cons bit rest ih => simp [columnsOfPositions, ih]

theorem materializedAlignment_targets {pieces : List AlignmentPiece}
    {choices : List (List (List Nat))} {columns : List Column}
    (materialized : MaterializedAlignment pieces choices columns) :
    columns.map Column.target = alignmentTargets pieces := by
  induction materialized with
  | nil => rfl
  | keep column _ ih => simp [alignmentTargets, ih]
  | insert start chosen _ _ ih =>
    simp [alignmentTargets, CarryLayout.columns, targets_columnsOfPositions, ih]

theorem materializedAlignment_erases {pieces : List AlignmentPiece}
    {choices : List (List (List Nat))} {columns : List Column}
    (materialized : MaterializedAlignment pieces choices columns)
    (incoming final : Bool) (valid : HasCarrySegment columns incoming final) :
    HasCarrySegment (originalColumns pieces) incoming final := by
  induction materialized generalizing incoming with
  | nil => exact valid
  | @keep column pieces choices columns tail ih =>
    obtain ⟨middle, headValid, tailValid⟩ :=
      (hasCarrySegment_append_iff [column] columns incoming final).mp valid
    exact (hasCarrySegment_append_iff [column] (originalColumns pieces) incoming final).mpr
      ⟨middle, headValid, ih middle tailValid⟩
  | @insert start chosen pieces choices columns allowed tail ih =>
    obtain ⟨middle, headValid, tailValid⟩ :=
      (hasCarrySegment_append_iff ((identityLayout start).columns chosen) columns incoming final).mp valid
    have same := ((identityLayout_carry_iff start incoming middle chosen).mp ⟨allowed, headValid⟩).1
    subst middle
    exact ih incoming tailValid

theorem materializedAlignment_exists (pieces : List AlignmentPiece) (incoming final : Bool)
    (valid : HasCarrySegment (originalColumns pieces) incoming final) :
    ∃ choices columns, MaterializedAlignment pieces choices columns ∧ HasCarrySegment columns incoming final := by
  induction pieces generalizing incoming with
  | nil => exact ⟨[], [], .nil, valid⟩
  | cons piece rest ih =>
    cases piece with
    | original column =>
      obtain ⟨middle, headValid, tailValid⟩ :=
        (hasCarrySegment_append_iff [column] (originalColumns rest) incoming final).mp valid
      obtain ⟨choices, columns, tail, expandedValid⟩ := ih middle tailValid
      exact ⟨choices, column :: columns, .keep column tail,
        (hasCarrySegment_append_iff [column] columns incoming final).mpr
          ⟨middle, headValid, expandedValid⟩⟩
    | identity start =>
      obtain ⟨choices, columns, tail, expandedValid⟩ := ih incoming valid
      let chosen := identitySelection start incoming
      have head := (identityLayout_carry_iff start incoming incoming chosen).mpr ⟨rfl, rfl⟩
      exact ⟨chosen :: choices, (identityLayout start).columns chosen ++ columns,
        .insert start chosen head.1 tail,
        (hasCarrySegment_append_iff ((identityLayout start).columns chosen) columns incoming final).mpr
          ⟨incoming, head.2, expandedValid⟩⟩

theorem materializedAlignment_unique {pieces : List AlignmentPiece}
    {leftChoices rightChoices : List (List (List Nat))} {left right : List Column}
    (a : MaterializedAlignment pieces leftChoices left)
    (b : MaterializedAlignment pieces rightChoices right)
    (incoming final : Bool)
    (ha : HasCarrySegment left incoming final) (hb : HasCarrySegment right incoming final) :
    leftChoices = rightChoices ∧ left = right := by
  induction a generalizing rightChoices right incoming with
  | nil => cases b; exact ⟨rfl, rfl⟩
  | @keep column pieces choices columns tail ih =>
    cases b
    rename_i choicesB columnsB tailB
    next =>
      obtain ⟨aMiddle, aHead, aTail⟩ :=
        (hasCarrySegment_append_iff [column] columns incoming final).mp ha
      obtain ⟨bMiddle, bHead, bTail⟩ :=
        (hasCarrySegment_append_iff [column] columnsB incoming final).mp hb
      have same := hasCarrySegment_final_unique [column] incoming aMiddle bMiddle aHead bHead
      subst bMiddle
      obtain ⟨rows, cols⟩ := ih tailB aMiddle aTail bTail
      exact ⟨rows, congrArg (List.cons column) cols⟩
  | @insert start chosen pieces choices columns allowed tail ih =>
    cases b
    rename_i chosenB choicesB columnsB allowedB tailB
    next =>
      obtain ⟨aMiddle, aHead, aTail⟩ :=
        (hasCarrySegment_append_iff ((identityLayout start).columns chosen) columns incoming final).mp ha
      obtain ⟨bMiddle, bHead, bTail⟩ :=
        (hasCarrySegment_append_iff ((identityLayout start).columns chosenB) columnsB incoming final).mp hb
      obtain ⟨aSame, aEq⟩ := (identityLayout_carry_iff start incoming aMiddle chosen).mp ⟨allowed, aHead⟩
      obtain ⟨bSame, bEq⟩ := (identityLayout_carry_iff start incoming bMiddle chosenB).mp ⟨allowedB, bHead⟩
      subst aMiddle
      subst bMiddle
      obtain ⟨rows, cols⟩ := ih tailB incoming aTail bTail
      have headEq := aEq.trans bEq.symm
      exact ⟨by rw [← headEq, rows], by rw [← headEq, cols]⟩

/-- Simultaneous alignment of all gaps preserves feasibility and gives exactly
one extension of the old edge selection for each prescribed boundary pair. -/
theorem alignColumns_unique_extension (previous incoming final : Bool) (original : List Column) :
    HasCarrySegment original incoming final ↔
      ∃ choices columns, MaterializedAlignment (alignColumns previous original) choices columns ∧
        HasCarrySegment columns incoming final ∧
        ∀ otherChoices otherColumns,
          MaterializedAlignment (alignColumns previous original) otherChoices otherColumns →
          HasCarrySegment otherColumns incoming final →
          otherChoices = choices ∧ otherColumns = columns := by
  constructor
  · intro valid
    obtain ⟨choices, columns, expanded, expandedValid⟩ := materializedAlignment_exists
      (alignColumns previous original) incoming final (by simpa only [originalColumns_align] using valid)
    exact ⟨choices, columns, expanded, expandedValid,
      fun _ _ other validOther =>
        materializedAlignment_unique other expanded incoming final validOther expandedValid⟩
  · rintro ⟨_, _, expanded, valid, _⟩
    simpa only [originalColumns_align] using materializedAlignment_erases expanded incoming final valid

end OpenNotebook
