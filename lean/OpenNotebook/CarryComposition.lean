import OpenNotebook.CarryProof

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

/-- Splitting a column list also splits the outgoing carries at the unique
boundary position. This is the witness-level version of composition. -/
theorem carrySegment_append_iff (left right : List Column) (incoming final : Bool)
    (carries : List Bool) :
    CarrySegment (left ++ right) incoming final carries ↔
      ∃ (middle : Bool) (leftCarries rightCarries : List Bool),
        carries = leftCarries ++ rightCarries ∧
          CarrySegment left incoming middle leftCarries ∧
          CarrySegment right middle final rightCarries := by
  induction left generalizing incoming carries with
  | nil =>
    constructor
    · intro valid
      exact ⟨incoming, [], carries, rfl, rfl, valid⟩
    · rintro ⟨middle, leftCarries, rightCarries, rfl, validLeft, validRight⟩
      cases leftCarries with
      | nil =>
        change incoming = middle at validLeft
        subst middle
        exact validRight
      | cons head tail => exact False.elim validLeft
  | cons column rest ih =>
    constructor
    · intro valid
      cases carries with
      | nil => exact False.elim valid
      | cons next tail =>
        obtain ⟨middle, leftCarries, rightCarries, eq, validLeft, validRight⟩ :=
          (ih next tail).mp valid.2
        exact ⟨middle, next :: leftCarries, rightCarries,
          congrArg (List.cons next) eq, ⟨valid.1, validLeft⟩, validRight⟩
    · rintro ⟨middle, leftCarries, rightCarries, rfl, validLeft, validRight⟩
      cases leftCarries with
      | nil => exact False.elim validLeft
      | cons next tail =>
        exact ⟨validLeft.1, (ih next (tail ++ rightCarries)).mpr
          ⟨middle, tail, rightCarries, rfl, validLeft.2, validRight⟩⟩

theorem hasCarrySegment_append_iff (left right : List Column) (incoming final : Bool) :
    HasCarrySegment (left ++ right) incoming final ↔
      ∃ middle, HasCarrySegment left incoming middle ∧ HasCarrySegment right middle final := by
  constructor
  · intro ⟨carries, valid⟩
    obtain ⟨middle, leftCarries, rightCarries, _, validLeft, validRight⟩ :=
      (carrySegment_append_iff left right incoming final carries).mp valid
    exact ⟨middle, ⟨leftCarries, validLeft⟩, ⟨rightCarries, validRight⟩⟩
  · rintro ⟨middle, ⟨leftCarries, validLeft⟩, ⟨rightCarries, validRight⟩⟩
    exact ⟨leftCarries ++ rightCarries,
      (carrySegment_append_iff left right incoming final _).mpr
        ⟨middle, leftCarries, rightCarries, rfl, validLeft, validRight⟩⟩

/-- Inserting a block that realizes the identity relation on carries preserves
feasibility in any fixed left and right column context. -/
theorem insertCarryIdentity_iff (left right : List Column) (incoming final : Bool)
    (admissible : List Column → Prop)
    (identity : ∀ a b, (∃ block, admissible block ∧ HasCarrySegment block a b) ↔ a = b) :
    (∃ block, admissible block ∧ HasCarrySegment ((left ++ block) ++ right) incoming final) ↔
      HasCarrySegment (left ++ right) incoming final := by
  constructor
  · rintro ⟨block, allowed, valid⟩
    obtain ⟨b, prefixValid, rightValid⟩ :=
      (hasCarrySegment_append_iff (left ++ block) right incoming final).mp valid
    obtain ⟨a, leftValid, blockValid⟩ :=
      (hasCarrySegment_append_iff left block incoming b).mp prefixValid
    have same := (identity a b).mp ⟨block, allowed, blockValid⟩
    subst b
    exact (hasCarrySegment_append_iff left right incoming final).mpr ⟨a, leftValid, rightValid⟩
  · intro valid
    obtain ⟨a, leftValid, rightValid⟩ :=
      (hasCarrySegment_append_iff left right incoming final).mp valid
    obtain ⟨block, allowed, blockValid⟩ := (identity a a).mpr rfl
    exact ⟨block, allowed,
      (hasCarrySegment_append_iff (left ++ block) right incoming final).mpr
        ⟨a, (hasCarrySegment_append_iff left block incoming a).mpr ⟨a, leftValid, blockValid⟩,
          rightValid⟩⟩

end OpenNotebook
