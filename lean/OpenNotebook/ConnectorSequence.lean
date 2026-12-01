import OpenNotebook.TargetAlignment

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

def completionConnectors (bridges : Nat) : List Bool :=
  List.replicate bridges false ++ [true]

def connectorTargets (tags : List Bool) : List Bool :=
  tags.flatMap (fun tag => (connectorLayout tag).bits)

private theorem alternatingBits_append_even (pairs length : Nat) (bit : Bool) :
    alternatingBits (2 * pairs + length) bit =
      alternatingBits (2 * pairs) bit ++ alternatingBits length bit := by
  induction pairs with
  | zero => simp [alternatingBits]
  | succ pairs ih =>
    have width : 2 * (pairs + 1) = (2 * pairs + 1) + 1 := by omega
    rw [width]
    have total : (2 * pairs + 1 + 1) + length = (2 * pairs + length + 1) + 1 := by omega
    rw [total]
    cases bit <;> simp only [alternatingBits, Bool.not_false, Bool.not_true, List.cons_append, ih]

theorem completionConnectors_targets (bridges : Nat) :
    connectorTargets (completionConnectors bridges) = alternatingBits (6 * bridges + 7) true := by
  induction bridges with
  | zero => rfl
  | succ bridges ih =>
    have width : 6 * (bridges + 1) + 7 = 2 * 3 + (6 * bridges + 7) := by omega
    rw [width, alternatingBits_append_even]
    change (connectorLayout false).bits ++ connectorTargets (completionConnectors bridges) =
      alternatingBits 6 true ++ alternatingBits (6 * bridges + 7) true
    rw [ih]
    rfl

/-- Every odd alternating prefix ending with zero receives an alternating
suffix from the bridges and closing connector, with an even total width. -/
theorem completedAlternatingTargets (pairs bridges : Nat) :
    alternatingBits (2 * pairs + 1) false ++ connectorTargets (completionConnectors bridges) =
      alternatingBits (2 * (pairs + 3 * bridges + 4)) false := by
  rw [completionConnectors_targets]
  have width : 2 * (pairs + 3 * bridges + 4) = 2 * pairs + (6 * bridges + 7 + 1) := by omega
  rw [width, alternatingBits_append_even pairs (6 * bridges + 7 + 1) false,
    alternatingBits_append_even pairs 1 false, List.append_assoc]
  rfl

inductive MaterializedConnectors :
    List Bool → List (List (List Nat)) → List Column → Prop
  | nil : MaterializedConnectors [] [] []
  | cons (tag : Bool) (chosen : List (List Nat)) {tags : List Bool}
      {rows : List (List (List Nat))} {columns : List Column}
      (allowed : BlockSelection (connectorLayout tag).edges chosen)
      (tail : MaterializedConnectors tags rows columns) :
      MaterializedConnectors (tag :: tags) (chosen :: rows)
        ((connectorLayout tag).columns chosen ++ columns)

def canonicalConnectorColumns (tags : List Bool) : List Column :=
  tags.flatMap (fun tag => (connectorLayout tag).columns (connectorSelection tag))

theorem canonicalConnectors_valid (tags : List Bool) :
    MaterializedConnectors tags (tags.map connectorSelection) (canonicalConnectorColumns tags) ∧
      HasCarrySegment (canonicalConnectorColumns tags) false false := by
  induction tags with
  | nil => exact ⟨.nil, ⟨[], rfl⟩⟩
  | cons tag rest ih =>
    have block := (connectorLayout_carry_iff tag false false (connectorSelection tag)).mpr
      ⟨rfl, rfl, rfl⟩
    exact ⟨.cons tag (connectorSelection tag) block.1 ih.1,
      (hasCarrySegment_append_iff _ _ false false).mpr ⟨false, block.2, ih.2⟩⟩

private theorem emptyCarrySegment (incoming final : Bool) :
    HasCarrySegment [] incoming final ↔ incoming = final := by
  constructor
  · intro ⟨carries, valid⟩
    cases carries with
    | nil => exact valid
    | cons _ _ => exact False.elim valid
  · intro same
    exact ⟨[], same⟩

/-- In a nonempty stack every connector is forced to its unique internal
selection and every boundary carry is zero. -/
theorem materializedConnectors_forced {tags : List Bool} {rows : List (List (List Nat))}
    {columns : List Column} (materialized : MaterializedConnectors tags rows columns)
    (incoming final : Bool) (valid : HasCarrySegment columns incoming final) :
    rows = tags.map connectorSelection ∧ (if tags.isEmpty then incoming = final else incoming = false ∧ final = false) := by
  induction materialized generalizing incoming with
  | nil =>
    exact ⟨rfl, (emptyCarrySegment incoming final).mp valid⟩
  | @cons tag chosen tags rows columns allowed tail ih =>
    obtain ⟨middle, blockValid, tailValid⟩ :=
      (hasCarrySegment_append_iff ((connectorLayout tag).columns chosen) columns incoming final).mp valid
    obtain ⟨entry, exit, chosenEq⟩ := (connectorLayout_carry_iff tag incoming middle chosen).mp
      ⟨allowed, blockValid⟩
    subst middle
    obtain ⟨tailEq, ends⟩ := ih false tailValid
    have last : final = false := by
      cases tags <;> simpa [eq_comm] using ends
    exact ⟨by simp [chosenEq, tailEq], entry, last⟩

theorem materializedConnectors_prefix {tags : List Bool} {rows : List (List (List Nat))}
    {columns : List Column} (materialized : MaterializedConnectors tags rows columns)
    (nonempty : tags ≠ []) (left : List Column) (incoming final : Bool)
    (valid : HasCarrySegment (left ++ columns) incoming final) :
    HasCarrySegment left incoming false ∧ rows = tags.map connectorSelection ∧ final = false := by
  obtain ⟨middle, leftValid, connectorValid⟩ :=
    (hasCarrySegment_append_iff left columns incoming final).mp valid
  obtain ⟨rowsEq, ends⟩ := materializedConnectors_forced materialized middle final connectorValid
  have pins : middle = false ∧ final = false := by
    cases tags with
    | nil => exact False.elim (nonempty rfl)
    | cons _ _ => exact ends
  rw [pins.1] at leftValid
  exact ⟨leftValid, rowsEq, pins.2⟩

structure CompletionSelection where
  identities : List (List (List Nat))
  connectors : List (List (List Nat))

def ValidCompletionSelection (original : List Column) (previous : Bool) (bridges : Nat)
    (selection : CompletionSelection) : Prop :=
  ∃ aligned suffix,
    MaterializedAlignment (alignColumns previous original) selection.identities aligned ∧
    MaterializedConnectors (completionConnectors bridges) selection.connectors suffix ∧
    HasCarrySegment (aligned ++ suffix) false false

theorem validCompletionSelection_erases {original : List Column} {previous : Bool} {bridges : Nat}
    {selection : CompletionSelection} (valid : ValidCompletionSelection original previous bridges selection) :
    HasCarrySegment original false false := by
  obtain ⟨aligned, suffix, expanded, connectors, carries⟩ := valid
  have nonempty : completionConnectors bridges ≠ [] := by simp [completionConnectors]
  have alignedValid := (materializedConnectors_prefix connectors nonempty aligned false false carries).1
  simpa only [originalColumns_align] using materializedAlignment_erases expanded false false alignedValid

/-- In the assembled column model, all identity and connector choices
are uniquely determined by the old selected column counts. -/
theorem carryCompletion_unique_extension (original : List Column) (previous : Bool) (bridges : Nat) :
    HasCarrySegment original false false ↔
      ∃ selection, ValidCompletionSelection original previous bridges selection ∧
        ∀ other, ValidCompletionSelection original previous bridges other → other = selection := by
  have nonempty : completionConnectors bridges ≠ [] := by simp [completionConnectors]
  constructor
  · intro valid
    obtain ⟨rows, aligned, materialized, alignedValid, unique⟩ :=
      (alignColumns_unique_extension previous false false original).mp valid
    obtain ⟨canonical, canonicalValid⟩ := canonicalConnectors_valid (completionConnectors bridges)
    refine ⟨⟨rows, (completionConnectors bridges).map connectorSelection⟩,
      ⟨aligned, canonicalConnectorColumns _, materialized, canonical,
        (hasCarrySegment_append_iff _ _ false false).mpr ⟨false, alignedValid, canonicalValid⟩⟩, ?_⟩
    intro other ⟨otherAligned, otherSuffix, otherMaterialized, otherConnectors, otherValid⟩
    obtain ⟨otherAlignedValid, connectorsEq, _⟩ :=
      materializedConnectors_prefix otherConnectors nonempty otherAligned false false otherValid
    have identitiesEq := (unique _ _ otherMaterialized otherAlignedValid).1
    cases other
    simp_all
  · intro ⟨_, valid, _⟩
    exact validCompletionSelection_erases valid

end OpenNotebook
