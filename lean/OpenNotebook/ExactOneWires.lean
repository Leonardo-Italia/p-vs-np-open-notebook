import OpenNotebook.LocalGadgets

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

inductive ClauseSlot where
  | first
  | second
  | third
  deriving DecidableEq

abbrev ExactOneFormula (variables : Nat) := List (Fin variables × Fin variables × Fin variables)
abbrev Occurrence (clauses : Nat) := Fin clauses × ClauseSlot

def occurrenceVariable {variables : Nat} (formula : ExactOneFormula variables)
    (port : Occurrence formula.length) : Fin variables :=
  let clause := formula.get port.1
  match port.2 with
  | .first => clause.1
  | .second => clause.2.1
  | .third => clause.2.2

def occurrences (clauses : Nat) : List (Occurrence clauses) :=
  (List.finRange clauses).flatMap (fun i => [(i, .first), (i, .second), (i, .third)])

theorem mem_occurrences {clauses : Nat} (port : Occurrence clauses) : port ∈ occurrences clauses := by
  rcases port with ⟨index, slot⟩
  refine List.mem_flatMap.mpr ⟨index, List.mem_finRange index, ?_⟩
  cases slot <;> simp

private theorem findHeadPort_isSome {variables : Nat} (formula : ExactOneFormula variables)
    (v : Fin variables) (used : ∃ port, occurrenceVariable formula port = v) :
    ((occurrences formula.length).find? (fun port => decide (occurrenceVariable formula port = v))).isSome := by
  obtain ⟨port, same⟩ := used
  exact List.find?_isSome.mpr ⟨port, mem_occurrences port, by simp [same]⟩

/-- Choose the first occurrence of every variable occurring in the input. -/
def firstOccurrence {variables : Nat} (formula : ExactOneFormula variables)
    (used : ∀ v, ∃ port, occurrenceVariable formula port = v) (v : Fin variables) :
    Occurrence formula.length :=
  ((occurrences formula.length).find? (fun port => decide (occurrenceVariable formula port = v))).get
    (findHeadPort_isSome formula v (used v))

theorem firstOccurrence_sound {variables : Nat} (formula : ExactOneFormula variables)
    (used : ∀ v, ∃ port, occurrenceVariable formula port = v) (v : Fin variables) :
    occurrenceVariable formula (firstOccurrence formula used v) = v := by
  let candidates := occurrences formula.length
  let test := fun port => decide (occurrenceVariable formula port = v)
  have found : (candidates.find? test).isSome := findHeadPort_isSome formula v (used v)
  cases atPort : candidates.find? test with
  | none => simp [atPort] at found
  | some port =>
    have chosen : firstOccurrence formula used v = port := Option.get_of_eq_some found atPort
    have agrees := List.find?_some atPort
    simpa [chosen, test] using agrees

def otherOccurrences {variables : Nat} (formula : ExactOneFormula variables)
    (headPort : Fin variables → Occurrence formula.length) (v : Fin variables) :
    List (Occurrence formula.length) :=
  (occurrences formula.length).filter (fun port =>
    decide (occurrenceVariable formula port = v ∧ port ≠ headPort v))

def ExactOneSatisfied {variables : Nat} (formula : ExactOneFormula variables)
    (assignment : Fin variables → Bool) : Prop :=
  ∀ i : Fin formula.length,
    (assignment (occurrenceVariable formula (i, .first))).toNat +
      (assignment (occurrenceVariable formula (i, .second))).toNat +
      (assignment (occurrenceVariable formula (i, .third))).toNat = 1

/-- Every field is an actual edge choice in the initial gadget network.
Occurrence wires are shared between the variable block and the clause block. -/
structure CoreSelection (variables clauses : Nat) where
  occurrence : Occurrence clauses → Bool
  internal : Fin variables → Bool
  closing : Fin variables → Bool
  auxiliary : Fin clauses → Bool
  capFive : Fin clauses → Bool
  capSix : Fin clauses → Bool

def ValidClause (x y z wire five six : Bool) : Prop :=
  ∃ carry : Bool, x.toNat + wire.toNat = 2 * carry.toNat ∧
    y.toNat + z.toNat + carry.toNat = 1 ∧ wire.toNat + 5 * five.toNat + 6 * six.toNat = 6

def ValidCoreSelection {variables : Nat} (formula : ExactOneFormula variables)
    (headPort : Fin variables → Occurrence formula.length)
    (selection : CoreSelection variables formula.length) : Prop :=
  (∀ v, ∃ afterFirst beforeLast : Nat,
    VariableBlock (selection.occurrence (headPort v)).toNat (selection.internal v).toNat
      (selection.closing v).toNat afterFirst beforeLast
      ((otherOccurrences formula headPort v).map (fun p => (selection.occurrence p).toNat))) ∧
  (∀ i, ValidClause (selection.occurrence (i, .first)) (selection.occurrence (i, .second))
    (selection.occurrence (i, .third)) (selection.auxiliary i) (selection.capFive i) (selection.capSix i))

def extendCoreSelection {variables : Nat} (formula : ExactOneFormula variables)
    (assignment : Fin variables → Bool) : CoreSelection variables formula.length where
  occurrence := fun p => assignment (occurrenceVariable formula p)
  internal := assignment
  closing := fun v => !(assignment v)
  auxiliary := fun i => assignment (occurrenceVariable formula (i, .first))
  capFive := fun i => assignment (occurrenceVariable formula (i, .first))
  capSix := fun i => !(assignment (occurrenceVariable formula (i, .first)))

private theorem bit_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

private theorem equal_bits_of_toNat {a b : Bool} (eq : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all [Bool.toNat]

private theorem opposite_bits_of_sum {a b : Bool} (eq : a.toNat + b.toNat = 1) : a = !b := by
  cases a <;> cases b <;> simp_all [Bool.toNat]

private theorem bool_sum_not (b : Bool) : (!b).toNat + b.toNat = 1 := by
  cases b <;> decide

private theorem validClause_iff (x y z wire five six : Bool) :
    ValidClause x y z wire five six ↔
      x.toNat + y.toNat + z.toNat = 1 ∧ wire = x ∧ five = x ∧ six = !x := by
  constructor
  · intro ⟨carry, firstEq, secondEq, capEq⟩
    obtain ⟨_, _, _, wireEq, _, one⟩ := (clauseBlock_iff _ _ _ _ _).mp
      ⟨bit_le_one x, bit_le_one y, bit_le_one z, bit_le_one wire, bit_le_one carry, firstEq, secondEq⟩
    obtain ⟨_, fiveEq, sixEq⟩ := (freeEndBlock_iff _ _ _).mp
      ⟨bit_le_one wire, bit_le_one five, bit_le_one six, capEq⟩
    exact ⟨one, equal_bits_of_toNat wireEq, equal_bits_of_toNat (fiveEq.trans wireEq),
      opposite_bits_of_sum (by omega)⟩
  · intro ⟨one, wireEq, fiveEq, sixEq⟩
    rw [wireEq, fiveEq, sixEq]
    obtain ⟨_, _, _, _, _, firstEq, secondEq⟩ := (clauseBlock_iff _ _ _ _ _).mpr
      ⟨bit_le_one x, bit_le_one y, bit_le_one z, rfl, rfl, one⟩
    have cap := (freeEndBlock_iff x.toNat x.toNat (!x).toNat).mpr ⟨bit_le_one x, rfl, bool_sum_not x⟩
    exact ⟨x, firstEq, secondEq, cap.2.2.2⟩

theorem validCoreSelection_extends {variables : Nat} (formula : ExactOneFormula variables)
    (headPort : Fin variables → Occurrence formula.length)
    (headSound : ∀ v, occurrenceVariable formula (headPort v) = v)
    (assignment : Fin variables → Bool) (sat : ExactOneSatisfied formula assignment) :
    ValidCoreSelection formula headPort (extendCoreSelection formula assignment) := by
  constructor
  · intro v
    refine ⟨(assignment v).toNat, (assignment v).toNat, (variableBlock_iff _ _ _ _ _ _).mpr ?_⟩
    simp only [extendCoreSelection, headSound]
    refine ⟨bit_le_one _, True.intro, True.intro, True.intro, bool_sum_not _, ?_⟩
    intro x member
    obtain ⟨p, pMem, rfl⟩ := List.mem_map.mp member
    have pVar := ((List.mem_filter.mp pMem).2 |> of_decide_eq_true).1
    rw [pVar]
  · intro i
    exact (validClause_iff _ _ _ _ _ _).mpr ⟨sat i, rfl, rfl, rfl⟩

private theorem core_occurrence_eq {variables : Nat} (formula : ExactOneFormula variables)
    (headPort : Fin variables → Occurrence formula.length)
    (selection : CoreSelection variables formula.length)
    (valid : ValidCoreSelection formula headPort selection) (p : Occurrence formula.length) :
    selection.occurrence p = selection.internal (occurrenceVariable formula p) := by
  let v := occurrenceVariable formula p
  obtain ⟨a, b, block⟩ := valid.1 v
  obtain ⟨_, representativeBit, _, _, _, agree⟩ := (variableBlock_iff _ _ _ _ _ _).mp block
  apply equal_bits_of_toNat
  change (selection.occurrence p).toNat = (selection.internal v).toNat
  rw [representativeBit]
  by_cases representative : p = headPort v
  · rw [representative]
  · have member : p ∈ otherOccurrences formula headPort v :=
      List.mem_filter.mpr ⟨mem_occurrences p, decide_eq_true ⟨rfl, representative⟩⟩
    exact agree _ (List.mem_map.mpr ⟨p, member, rfl⟩)

theorem validCoreSelection_extracts {variables : Nat} (formula : ExactOneFormula variables)
    (headPort : Fin variables → Occurrence formula.length)
    (selection : CoreSelection variables formula.length)
    (valid : ValidCoreSelection formula headPort selection) :
    ExactOneSatisfied formula selection.internal ∧ selection = extendCoreSelection formula selection.internal := by
  have occurrenceEq := core_occurrence_eq formula headPort selection valid
  have closeEq (v : Fin variables) : selection.closing v = !(selection.internal v) := by
    obtain ⟨a, b, block⟩ := valid.1 v
    obtain ⟨_, representativeBit, _, _, closes, _⟩ := (variableBlock_iff _ _ _ _ _ _).mp block
    exact opposite_bits_of_sum (by omega)
  have clauseEq (i : Fin formula.length) := (validClause_iff _ _ _ _ _ _).mp (valid.2 i)
  constructor
  · intro i
    simpa only [occurrenceEq] using (clauseEq i).1
  · have occurrenceFun := funext occurrenceEq
    have closingFun := funext closeEq
    have auxiliaryFun := funext (fun i => (clauseEq i).2.1.trans (occurrenceEq (i, .first)))
    have fiveFun := funext (fun i => (clauseEq i).2.2.1.trans (occurrenceEq (i, .first)))
    have sixFun := funext (fun i => (clauseEq i).2.2.2.trans (congrArg Bool.not (occurrenceEq (i, .first))))
    cases selection
    simp_all [extendCoreSelection]

/-- A solution of the formula has exactly one edge selection in the initial
network. The inverse map reads the internal edge of each variable block. -/
theorem exactOne_iff_unique_coreSelection {variables : Nat} (formula : ExactOneFormula variables)
    (headPort : Fin variables → Occurrence formula.length)
    (headSound : ∀ v, occurrenceVariable formula (headPort v) = v)
    (assignment : Fin variables → Bool) :
    ExactOneSatisfied formula assignment ↔
      ∃ selection, ValidCoreSelection formula headPort selection ∧ selection.internal = assignment ∧
        ∀ other, ValidCoreSelection formula headPort other → other.internal = assignment → other = selection := by
  constructor
  · intro sat
    refine ⟨extendCoreSelection formula assignment,
      validCoreSelection_extends formula headPort headSound assignment sat, rfl, ?_⟩
    intro other valid same
    have reconstructed := (validCoreSelection_extracts formula headPort other valid).2
    simpa only [same] using reconstructed
  · rintro ⟨selection, valid, same, _⟩
    exact same ▸ (validCoreSelection_extracts formula headPort selection valid).1

end OpenNotebook
