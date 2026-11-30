import Lean

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

/-- A zero target column with one occurrence transmits its incoming bit. -/
theorem relayColumn_bit (x before after : Nat)
    (hx : x ≤ 1) (hb : before ≤ 1) (ha : after ≤ 1) (sum : x + before = 2 * after) :
    x = before ∧ after = before := by
  omega

/-- A chain of zero target columns with one occurrence in each. -/
inductive CarryRelay : List Nat → Nat → Nat → Prop
  | nil (v : Nat) (hv : v ≤ 1) : CarryRelay [] v v
  | cons {x before next after : Nat} {rest : List Nat}
      (hx : x ≤ 1) (hb : before ≤ 1) (hn : next ≤ 1)
      (sum : x + before = 2 * next) (tail : CarryRelay rest next after) :
      CarryRelay (x :: rest) before after

theorem carryRelay_iff (occurrences : List Nat) (before after : Nat) :
    CarryRelay occurrences before after ↔
      before ≤ 1 ∧ after = before ∧ ∀ x, x ∈ occurrences → x = before := by
  constructor
  · intro relay
    induction relay with
    | nil v hv => simp [hv]
    | @cons x before next after rest hx hb hn sum _ ih =>
      obtain ⟨headEq, carryEq⟩ := relayColumn_bit x before next hx hb hn sum
      exact ⟨hb, ih.2.1.trans carryEq, fun w h =>
        (List.mem_cons.mp h).elim (fun he => he.trans headEq) (fun hm => (ih.2.2 w hm).trans carryEq)⟩
  · rintro ⟨bit, equal, agree⟩
    subst after
    induction occurrences with
    | nil => exact CarryRelay.nil before bit
    | cons x rest ih =>
      have headEq : x = before := agree x List.mem_cons_self
      have tailEq : ∀ w, w ∈ rest → w = before :=
        fun w h => agree w (List.mem_cons_of_mem _ h)
      refine CarryRelay.cons (next := before) (by omega) bit bit (by omega) (ih tailEq)

/-- A variable block, with the initial and final carries pinned to zero. -/
def VariableBlock (first internal closing afterFirst beforeLast : Nat) (rest : List Nat) : Prop :=
  first ≤ 1 ∧ internal ≤ 1 ∧ closing ≤ 1 ∧ afterFirst ≤ 1 ∧
    first + internal = 2 * afterFirst ∧ CarryRelay rest afterFirst beforeLast ∧
    closing + beforeLast = 1 ∧ internal + closing = 1

/-- All occurrences copy the first bit, and that bit uniquely fixes the two
internal wires and the two intermediate boundary carries. -/
theorem variableBlock_iff (first internal closing afterFirst beforeLast : Nat) (rest : List Nat) :
    VariableBlock first internal closing afterFirst beforeLast rest ↔
      first ≤ 1 ∧ internal = first ∧ afterFirst = first ∧ beforeLast = first ∧
        closing + first = 1 ∧ ∀ x, x ∈ rest → x = first := by
  unfold VariableBlock
  rw [carryRelay_iff]
  constructor
  · rintro ⟨firstBit, internalBit, _, afterBit, firstEq, ⟨_, lastEq, agree⟩, closingEq, _⟩
    have internEq : internal = first := by omega
    have afterEq : afterFirst = first := by omega
    exact ⟨firstBit, internEq, afterEq, lastEq.trans afterEq, by omega,
      fun x h => (agree x h).trans afterEq⟩
  · rintro ⟨firstBit, rfl, rfl, rfl, closingEq, agree⟩
    exact ⟨firstBit, firstBit, by omega, firstBit, by omega,
      ⟨firstBit, rfl, agree⟩, closingEq, by omega⟩

/-- The two columns of the clause force exact-one and have one extension
of the auxiliary wire and outgoing carry of the first column. -/
theorem clauseBlock_iff (x y z wire carry : Nat) :
    (x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ wire ≤ 1 ∧ carry ≤ 1 ∧
      x + wire = 2 * carry ∧ y + z + carry = 1) ↔
    (x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ wire = x ∧ carry = x ∧ x + y + z = 1) := by
  omega

theorem freeEndBlock_iff (wire selectedFive selectedSix : Nat) :
    (wire ≤ 1 ∧ selectedFive ≤ 1 ∧ selectedSix ≤ 1 ∧
      wire + 5 * selectedFive + 6 * selectedSix = 6) ↔
    (wire ≤ 1 ∧ selectedFive = wire ∧ selectedSix + wire = 1) := by
  omega

theorem ternaryParityColumn_iff (x y z parity quotient : Nat) (bit : parity ≤ 1) :
    x + y + z = parity + 2 * quotient ↔
      (x + y + z) % 2 = parity ∧ (x + y + z) / 2 = quotient := by
  omega

end OpenNotebook
