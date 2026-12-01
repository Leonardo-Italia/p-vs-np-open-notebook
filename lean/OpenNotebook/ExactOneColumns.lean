import OpenNotebook.ExactOneWires
import OpenNotebook.ConnectorSequence

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

private theorem boolBound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

private theorem eq_of_bit_value {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all [Bool.toNat]

private theorem singletonCarry_iff (column : Column) (incoming final : Bool) :
    HasCarrySegment [column] incoming final ↔
      column.selected + incoming.toNat = column.target.toNat + 2 * final.toNat := by
  constructor
  · intro ⟨carries, valid⟩
    cases carries with
    | nil => exact False.elim valid
    | cons next rest =>
      cases rest with
      | nil =>
        have same : next = final := valid.2
        rw [← same]
        exact valid.1
      | cons _ _ => exact False.elim valid.2
  · intro balance
    exact ⟨[final], balance, rfl⟩

def zeroSeparator : Column := ⟨0, false⟩

theorem zeroSeparator_pins (incoming final : Bool) :
    HasCarrySegment [zeroSeparator] incoming final ↔ incoming = false ∧ final = false := by
  rw [singletonCarry_iff]
  cases incoming <;> cases final <;> decide

def separatedColumns (blocks : List (List Column)) : List Column :=
  blocks.flatMap (fun block => block ++ [zeroSeparator])

/-- Every separator resets the carry. A complete concatenation is feasible
exactly when each individual block is feasible with both carries zero. -/
theorem separatedColumns_carry_iff (blocks : List (List Column)) :
    HasCarrySegment (separatedColumns blocks) false false ↔
      ∀ block ∈ blocks, HasCarrySegment block false false := by
  induction blocks with
  | nil => simp [separatedColumns]; exact ⟨[], rfl⟩
  | cons block rest ih =>
    change HasCarrySegment ((block ++ [zeroSeparator]) ++ separatedColumns rest) false false ↔ _
    constructor
    · intro valid b member
      obtain ⟨rightCarry, prefixValid, tailValid⟩ :=
        (hasCarrySegment_append_iff _ _ false false).mp valid
      obtain ⟨leftCarry, blockValid, separatorValid⟩ :=
        (hasCarrySegment_append_iff block [zeroSeparator] false rightCarry).mp prefixValid
      have pins := (zeroSeparator_pins leftCarry rightCarry).mp separatorValid
      rw [pins.1] at blockValid
      rw [pins.2] at tailValid
      exact (List.mem_cons.mp member).elim (fun eq => eq.symm ▸ blockValid) ((ih.mp tailValid) b)
    · intro valid
      have blockValid := valid block List.mem_cons_self
      have tailValid := ih.mpr (fun b mem => valid b (List.mem_cons_of_mem _ mem))
      have separatorValid := (zeroSeparator_pins false false).mpr ⟨rfl, rfl⟩
      have prefixValid := (hasCarrySegment_append_iff block [zeroSeparator] false false).mpr
        ⟨false, blockValid, separatorValid⟩
      exact (hasCarrySegment_append_iff _ _ false false).mpr ⟨false, prefixValid, tailValid⟩

def relayColumns (bits : List Bool) : List Column :=
  bits.map (fun b => ⟨b.toNat, false⟩)

theorem relayColumns_carry_iff (bits : List Bool) (incoming final : Bool) :
    HasCarrySegment (relayColumns bits) incoming final ↔
      CarryRelay (bits.map Bool.toNat) incoming.toNat final.toNat := by
  induction bits generalizing incoming final with
  | nil =>
    constructor
    · intro ⟨carries, valid⟩
      cases carries with
      | nil =>
        change incoming = final at valid
        subst final
        exact .nil _ (boolBound _)
      | cons _ _ => exact False.elim valid
    · intro relay
      have same := (carryRelay_iff _ _ _).mp relay
      exact ⟨[], (eq_of_bit_value same.2.1).symm⟩
  | cons b rest ih =>
    constructor
    · intro valid
      obtain ⟨middle, head, tail⟩ :=
        (hasCarrySegment_append_iff [⟨b.toNat, false⟩] (relayColumns rest) incoming final).mp valid
      have sum : b.toNat + incoming.toNat = 2 * middle.toNat := by
        simpa [Bool.toNat] using (singletonCarry_iff _ _ _).mp head
      exact .cons (boolBound _) (boolBound _) (boolBound _) sum ((ih middle final).mp tail)
    · intro relay
      change CarryRelay (b.toNat :: rest.map Bool.toNat) incoming.toNat final.toNat at relay
      obtain ⟨bound, ends, allAgree⟩ := (carryRelay_iff _ _ _).mp relay
      have same := allAgree _ List.mem_cons_self
      have tailRelay := (carryRelay_iff _ _ _).mpr
        ⟨bound, ends, fun v h => allAgree v (List.mem_cons_of_mem _ h)⟩
      have headValid : HasCarrySegment [⟨b.toNat, false⟩] incoming incoming := by
        apply (singletonCarry_iff _ _ _).mpr
        simp only [Bool.toNat_false, Nat.zero_add]
        omega
      exact (hasCarrySegment_append_iff [⟨b.toNat, false⟩] (relayColumns rest) incoming final).mpr
        ⟨incoming, headValid, (ih incoming final).mpr tailRelay⟩

def variableColumns (first internal closing : Bool) (tail : List Bool) : List Column :=
  [⟨first.toNat + internal.toNat, false⟩] ++
    (relayColumns tail ++ ([⟨closing.toNat, true⟩] ++
      [⟨internal.toNat + closing.toNat, true⟩]))

theorem variableColumns_carry_iff (first internal closing : Bool) (tail : List Bool) :
    HasCarrySegment (variableColumns first internal closing tail) false false ↔
      ∃ a b : Nat, VariableBlock first.toNat internal.toNat closing.toNat a b (tail.map Bool.toNat) := by
  unfold variableColumns
  simp only [hasCarrySegment_append_iff, singletonCarry_iff, Bool.toNat_false, Bool.toNat_true,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero]
  constructor
  · rintro ⟨afterFirst, firstEq, beforeLast, relay, afterClosing, closingEq, lastEq⟩
    have aBound := boolBound afterFirst
    have cBound := boolBound closing
    have bBound := boolBound beforeLast
    have pinned : afterClosing.toNat = 0 := by omega
    exact ⟨afterFirst.toNat, beforeLast.toNat, boolBound _, boolBound _, cBound, aBound, firstEq,
      (relayColumns_carry_iff tail afterFirst beforeLast).mp relay, by omega, by omega⟩
  · rintro ⟨a, b, block⟩
    obtain ⟨firstBound, sameInternal, _, _, closeEq, agree⟩ :=
      (variableBlock_iff _ _ _ _ _ _).mp block
    refine ⟨first, by omega, first, ?_, false, ?_, ?_⟩
    · apply (relayColumns_carry_iff tail first first).mpr
      exact (carryRelay_iff _ _ _).mpr ⟨firstBound, rfl, agree⟩
    · simpa only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] using closeEq
    · simp only [Bool.toNat_false, Nat.add_zero]
      omega

def clauseColumns (x y z wire : Bool) : List Column :=
  [⟨x.toNat + wire.toNat, false⟩, ⟨y.toNat + z.toNat, true⟩]

def capColumns (wire five six : Bool) : List Column :=
  [⟨wire.toNat + five.toNat, false⟩, ⟨six.toNat, true⟩, ⟨five.toNat + six.toNat, true⟩]

theorem clauseAndCap_carry_iff (x y z wire five six : Bool) :
    HasCarrySegment (clauseColumns x y z wire) false false ∧
      HasCarrySegment (capColumns wire five six) false false ↔ ValidClause x y z wire five six := by
  have fits : ∀ col ∈ capColumns wire five six, col.selected ≤ 2 := by
    intro col member
    have w := boolBound wire
    have f := boolBound five
    have s := boolBound six
    simp only [capColumns, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with head | middle | tail <;> subst col <;> simp <;> omega
  change HasCarrySegment ([⟨x.toNat + wire.toNat, false⟩] ++ [⟨y.toNat + z.toNat, true⟩]) false false ∧
    HasCarrySegment (capColumns wire five six) false false ↔ _
  rw [hasCarrySegment_append_iff, hasCarrySegment_iff _ _ _ fits]
  simp only [singletonCarry_iff, capColumns, selectedValue, targetValue, Bool.toNat_false, Bool.toNat_true,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  constructor
  · rintro ⟨⟨carry, head, tail⟩, cap⟩
    exact ⟨carry, head, tail, by omega⟩
  · rintro ⟨carry, head, tail, cap⟩
    exact ⟨⟨carry, head, tail⟩, by omega⟩

def variableColumnsFor {variables : Nat} (formula : ExactOneFormula variables)
    (headPort : Fin variables → Occurrence formula.length)
    (selection : CoreSelection variables formula.length) (v : Fin variables) : List Column :=
  variableColumns (selection.occurrence (headPort v)) (selection.internal v) (selection.closing v)
    ((otherOccurrences formula headPort v).map selection.occurrence)

def clauseColumnsFor {variables clauses : Nat} (selection : CoreSelection variables clauses)
    (i : Fin clauses) : List Column :=
  clauseColumns (selection.occurrence (i, .first)) (selection.occurrence (i, .second))
    (selection.occurrence (i, .third)) (selection.auxiliary i)

def capColumnsFor {variables clauses : Nat} (selection : CoreSelection variables clauses)
    (i : Fin clauses) : List Column :=
  capColumns (selection.auxiliary i) (selection.capFive i) (selection.capSix i)

def coreSelectedColumns {variables : Nat} (formula : ExactOneFormula variables)
    (headPort : Fin variables → Occurrence formula.length)
    (selection : CoreSelection variables formula.length) : List Column :=
  separatedColumns ((List.finRange variables).map (variableColumnsFor formula headPort selection) ++
    (List.finRange formula.length).flatMap (fun i => [clauseColumnsFor selection i, capColumnsFor selection i]))

/-- The literal column concatenation has exactly the shared-wire semantics.
The order is all variable blocks, then each clause and its cap. -/
theorem coreSelectedColumns_carry_iff {variables : Nat} (formula : ExactOneFormula variables)
    (headPort : Fin variables → Occurrence formula.length)
    (selection : CoreSelection variables formula.length) :
    HasCarrySegment (coreSelectedColumns formula headPort selection) false false ↔
      ValidCoreSelection formula headPort selection := by
  rw [coreSelectedColumns, separatedColumns_carry_iff]
  constructor
  · intro checked
    constructor
    · intro v
      have mem : variableColumnsFor formula headPort selection v ∈
          (List.finRange variables).map (variableColumnsFor formula headPort selection) :=
        List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
      have valid := checked _ (List.mem_append.mpr (Or.inl mem))
      unfold variableColumnsFor at valid
      simpa only [List.map_map, Function.comp_def] using (variableColumns_carry_iff _ _ _ _).mp valid
    · intro i
      apply (clauseAndCap_carry_iff _ _ _ _ _ _).mp
      constructor
      · exact checked _ (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨i, List.mem_finRange i, by simp [clauseColumnsFor]⟩)))
      · exact checked _ (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨i, List.mem_finRange i, by simp [capColumnsFor]⟩)))
  · intro valid block member
    rcases List.mem_append.mp member with varMem | clauseMem
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp varMem
      unfold variableColumnsFor
      apply (variableColumns_carry_iff _ _ _ _).mpr
      simpa only [List.map_map, Function.comp_def] using valid.1 v
    · obtain ⟨i, _, inPair⟩ := List.mem_flatMap.mp clauseMem
      have both := (clauseAndCap_carry_iff _ _ _ _ _ _).mpr (valid.2 i)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inPair
      exact inPair.elim (fun eq => eq.symm ▸ both.1) (fun eq => eq.symm ▸ both.2)

/-- In the assembled column model, each satisfying assignment has exactly
one joint selection of original, identity, and connector edges. -/
theorem exactOne_iff_unique_columnCompletion {variables : Nat} (formula : ExactOneFormula variables)
    (headPort : Fin variables → Occurrence formula.length)
    (headSound : ∀ v, occurrenceVariable formula (headPort v) = v)
    (assignment : Fin variables → Bool) (bridges : Nat) :
    ExactOneSatisfied formula assignment ↔
      ∃ (core : CoreSelection variables formula.length) (completion : CompletionSelection),
        core.internal = assignment ∧
        ValidCompletionSelection (coreSelectedColumns formula headPort core) true bridges completion ∧
        ∀ (other : CoreSelection variables formula.length) (otherCompletion : CompletionSelection),
          other.internal = assignment →
          ValidCompletionSelection (coreSelectedColumns formula headPort other) true bridges otherCompletion →
          other = core ∧ otherCompletion = completion := by
  constructor
  · intro sat
    obtain ⟨core, valid, same, unique⟩ := (exactOne_iff_unique_coreSelection formula headPort headSound assignment).mp sat
    have carries := (coreSelectedColumns_carry_iff formula headPort core).mpr valid
    obtain ⟨completion, finished, finishUnique⟩ :=
      (carryCompletion_unique_extension (coreSelectedColumns formula headPort core) true bridges).mp carries
    refine ⟨core, completion, same, finished, ?_⟩
    intro other otherCompletion otherAssignment otherFinished
    have otherCarries := validCompletionSelection_erases otherFinished
    have otherValid := (coreSelectedColumns_carry_iff formula headPort other).mp otherCarries
    have sameCore := unique other otherValid otherAssignment
    subst other
    exact ⟨rfl, finishUnique otherCompletion otherFinished⟩
  · rintro ⟨core, _, same, finished, _⟩
    have carries := validCompletionSelection_erases finished
    have valid := (coreSelectedColumns_carry_iff formula headPort core).mp carries
    exact same ▸ (validCoreSelection_extracts formula headPort core valid).1

end OpenNotebook
