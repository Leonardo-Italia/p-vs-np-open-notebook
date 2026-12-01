set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

/-- The selected summands contribute this many ones to a target column. -/
structure Column where
  selected : Nat
  target : Bool

/-- Value of the selected contributions, starting with the least significant column. -/
def selectedValue : List Column → Nat
  | [] => 0
  | column :: rest => column.selected + 2 * selectedValue rest

/-- Value of the target bits, starting with the least significant column. -/
def targetValue : List Column → Nat
  | [] => 0
  | column :: rest => column.target.toNat + 2 * targetValue rest

/-- The target value when the segment also sends a carry to the next position. -/
def targetValueWithCarry : List Column → Bool → Nat
  | [], final => final.toNat
  | column :: rest, final => column.target.toNat + 2 * targetValueWithCarry rest final

/-- One binary outgoing carry per column with prescribed boundary carries. -/
def CarrySegment : List Column → Bool → Bool → List Bool → Prop
  | [], incoming, final, [] => incoming = final
  | column :: rest, incoming, final, outgoing :: carries =>
      column.selected + incoming.toNat = column.target.toNat + 2 * outgoing.toNat ∧
      CarrySegment rest outgoing final carries
  | _, _, _, _ => False

/-- One binary outgoing carry per column, with final carry zero. -/
def CarryChain (columns : List Column) (incoming : Bool) (carries : List Bool) : Prop :=
  CarrySegment columns incoming false carries

def HasCarrySegment (columns : List Column) (incoming final : Bool) : Prop :=
  ∃ carries, CarrySegment columns incoming final carries

/-- A valid weighted sum has exactly one binary carry chain with both ends zero. -/
def CarryEquivalence : Prop :=
  ∀ (columns : List Column), (∀ column ∈ columns, column.selected ≤ 2) →
    (selectedValue columns = targetValue columns ↔
      ∃ carries : List Bool, CarryChain columns false carries ∧
        ∀ other : List Bool, CarryChain columns false other → other = carries)

end OpenNotebook
