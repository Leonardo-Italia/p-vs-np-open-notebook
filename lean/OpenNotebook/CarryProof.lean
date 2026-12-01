import OpenNotebook.CarryStatement
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

private theorem bitBound (bit : Bool) : bit.toNat ≤ 1 := by
  cases bit <;> decide

private theorem bitOfEqualValues {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all [Bool.toNat]

theorem targetValueWithCarry_eq (columns : List Column) (final : Bool) :
    targetValueWithCarry columns final =
      targetValue columns + (2 ^ columns.length) * final.toNat := by
  induction columns with
  | nil => simp [targetValueWithCarry, targetValue]
  | cons column rest ih =>
    cases final <;> simp [targetValueWithCarry, targetValue, Bool.toNat, ih, Nat.pow_succ] <;> omega

private theorem segmentImpliesTarget (columns : List Column) (incoming final : Bool)
    (carries : List Bool) (valid : CarrySegment columns incoming final carries) :
    selectedValue columns + incoming.toNat = targetValueWithCarry columns final := by
  induction columns generalizing incoming carries with
  | nil =>
      cases carries with
      | nil =>
          change incoming = final at valid
          subst incoming
          simp [selectedValue, targetValueWithCarry]
      | cons _ _ =>
          exact False.elim valid
  | cons column rest ih =>
      cases carries with
      | nil =>
          exact False.elim valid
      | cons outgoing carries =>
          have step := valid.1
          have tail := ih outgoing carries valid.2
          change column.selected + 2 * selectedValue rest + incoming.toNat =
            column.target.toNat + 2 * targetValueWithCarry rest final
          omega

private theorem targetImpliesSegment (columns : List Column) (incoming final : Bool)
    (bounded : ∀ column ∈ columns, column.selected ≤ 2)
    (sum : selectedValue columns + incoming.toNat = targetValueWithCarry columns final) :
    ∃ carries : List Bool, CarrySegment columns incoming final carries := by
  induction columns generalizing incoming with
  | nil =>
      exact ⟨[], bitOfEqualValues (by simpa [selectedValue, targetValueWithCarry] using sum)⟩
  | cons column rest ih =>
      have headBound : column.selected ≤ 2 := bounded column (by simp)
      have tailBound : ∀ c ∈ rest, c.selected ≤ 2 :=
        fun c member => bounded c (List.mem_cons_of_mem _ member)
      have inBound := bitBound incoming
      have targetBound := bitBound column.target
      change column.selected + 2 * selectedValue rest + incoming.toNat =
        column.target.toNat + 2 * targetValueWithCarry rest final at sum
      by_cases unchanged : column.selected + incoming.toNat = column.target.toNat
      · have tailSum : selectedValue rest + false.toNat = targetValueWithCarry rest final := by
          change selectedValue rest + 0 = targetValueWithCarry rest final
          omega
        obtain ⟨carries, valid⟩ := ih false tailBound tailSum
        exact ⟨false :: carries, ⟨unchanged, valid⟩⟩
      · have step : column.selected + incoming.toNat = column.target.toNat + 2 := by
          omega
        have tailSum : selectedValue rest + true.toNat = targetValueWithCarry rest final := by
          change selectedValue rest + 1 = targetValueWithCarry rest final
          omega
        obtain ⟨carries, valid⟩ := ih true tailBound tailSum
        exact ⟨true :: carries, ⟨step, valid⟩⟩

theorem carrySegment_unique (columns : List Column) (incoming final : Bool) (a b : List Bool)
    (ha : CarrySegment columns incoming final a) (hb : CarrySegment columns incoming final b) :
    a = b := by
  induction columns generalizing incoming a b with
  | nil =>
      cases a with
      | nil =>
          cases b with
          | nil => rfl
          | cons _ _ => exact False.elim hb
      | cons _ _ => exact False.elim ha
  | cons _ _ ih =>
      cases a with
      | nil => exact False.elim ha
      | cons nextA restA =>
          cases b with
          | nil => exact False.elim hb
          | cons nextB restB =>
              have stepA := ha.1
              have stepB := hb.1
              have equalValues : nextA.toNat = nextB.toNat := by omega
              have equalBits : nextA = nextB := bitOfEqualValues equalValues
              subst nextB
              have sameTail := ih nextA restA restB ha.2 hb.2
              rw [sameTail]

theorem weightedCarrySegment_iff (columns : List Column) (incoming final : Bool)
    (bounded : ∀ column ∈ columns, column.selected ≤ 2) :
    selectedValue columns + incoming.toNat =
        targetValue columns + (2 ^ columns.length) * final.toNat ↔
      ∃ carries : List Bool, CarrySegment columns incoming final carries ∧
        ∀ other : List Bool, CarrySegment columns incoming final other → other = carries := by
  rw [← targetValueWithCarry_eq]
  constructor
  · intro sum
    obtain ⟨carries, valid⟩ := targetImpliesSegment columns incoming final bounded sum
    exact ⟨carries, valid, fun other h => carrySegment_unique columns incoming final other carries h valid⟩
  · intro ⟨carries, valid, _⟩
    exact segmentImpliesTarget columns incoming final carries valid

theorem hasCarrySegment_iff (columns : List Column) (incoming final : Bool)
    (bounded : ∀ column ∈ columns, column.selected ≤ 2) :
    HasCarrySegment columns incoming final ↔ selectedValue columns + incoming.toNat =
      targetValue columns + (2 ^ columns.length) * final.toNat := by
  rw [← targetValueWithCarry_eq]
  exact ⟨fun ⟨carries, valid⟩ => segmentImpliesTarget columns incoming final carries valid,
    targetImpliesSegment columns incoming final bounded⟩

/-- The starting carry and column counts determine the ending carry whenever
a segment has a carry chain. -/
theorem hasCarrySegment_final_unique (columns : List Column) (incoming first second : Bool)
    (left : HasCarrySegment columns incoming first)
    (right : HasCarrySegment columns incoming second) : first = second := by
  obtain ⟨firstCarries, firstChain⟩ := left
  obtain ⟨secondCarries, secondChain⟩ := right
  have firstBalance := segmentImpliesTarget columns incoming first firstCarries firstChain
  have secondBalance := segmentImpliesTarget columns incoming second secondCarries secondChain
  have scale : 0 < (2 : Nat) ^ columns.length := Nat.pow_pos_iff.mpr (Or.inl (by decide))
  cases first <;> cases second <;>
    simp [targetValueWithCarry_eq, Bool.toNat] at firstBalance secondBalance ⊢ <;> omega

theorem carryEquivalence : CarryEquivalence := by
  intro columns bounded
  simpa [CarryChain, Bool.toNat] using weightedCarrySegment_iff columns false false bounded

end OpenNotebook
