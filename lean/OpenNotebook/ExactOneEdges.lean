import OpenNotebook.ExactOneForest

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

inductive CoreWire (n m : Nat) where
  | occurrence (p : Occurrence m)
  | internal (v : Fin n)
  | closing (v : Fin n)
  | auxiliary (i : Fin m)
  | capFive (i : Fin m)
  | capSix (i : Fin m)
  deriving DecidableEq

def CoreWire.endpoints {n m : Nat} (headPort : Fin n → Occurrence m) :
    CoreWire n m → CoreVertex n m × CoreVertex n m
  | .occurrence p => (.port p, if p.2 = .first then .clauseLow p.1 else .clauseHigh p.1)
  | .internal v => (.variableHigh v, .port (headPort v))
  | .closing v => (.variableLow v, .variableHigh v)
  | .auxiliary i => (.clauseLow i, .capLow i)
  | .capFive i => (.capLow i, .capHigh i)
  | .capSix i => (.capHigh i, .capMiddle i)

/-- The order flag lets the same wire be traversed in either direction. -/
def directedWire {n m : Nat} (headPort : Fin n → Occurrence m)
    (step : CoreWire n m × Bool) : CoreVertex n m × CoreVertex n m :=
  let endpoints := step.1.endpoints headPort
  if step.2 then endpoints else endpoints.swap

def adjacentPairs {α : Type} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: adjacentPairs (b :: rest)
  | _ => []

def armWires {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (p : Occurrence formula.length) :
    List (CoreWire n formula.length × Bool) :=
  let v := occurrenceVariable formula p
  if headPort v = p then [(.closing v, true), (.internal v, true)] else []

def clausePathWires {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (i : Fin formula.length) :
    List (CoreWire n formula.length × Bool) :=
  let arm := armWires formula headPort
  arm (i, .first) ++
    [(.occurrence (i, .first), true), (.auxiliary i, true), (.capFive i, true), (.capSix i, true)] ++
    arm (i, .second) ++
    [(.occurrence (i, .second), true), (.occurrence (i, .third), false)] ++
    ((arm (i, .third)).reverse.map (fun entry => (entry.1, !entry.2)))

def corePathWires {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) : List (CoreWire n formula.length × Bool) :=
  (List.finRange formula.length).flatMap (clausePathWires formula headPort)

private theorem clausePathWires_adjacent {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (i : Fin formula.length) :
    (clausePaths formula headPort i).flatMap adjacentPairs =
      (clausePathWires formula headPort i).map (directedWire headPort) := by
  by_cases first : headPort (occurrenceVariable formula (i, .first)) = (i, .first) <;>
    by_cases second : headPort (occurrenceVariable formula (i, .second)) = (i, .second) <;>
    by_cases third : headPort (occurrenceVariable formula (i, .third)) = (i, .third) <;>
    simp [clausePaths, clausePathWires, adjacentPairs, occurrenceArm, armWires,
      directedWire, CoreWire.endpoints, first, second, third]

/-- Every actual adjacency in the core paths is exactly the named wire in
its prescribed direction, including the reversed third arm of each clause. -/
theorem corePathWires_adjacent {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) :
    (corePaths formula headPort).flatMap adjacentPairs =
      (corePathWires formula headPort).map (directedWire headPort) := by
  simp only [corePaths, corePathWires, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_map, List.map_flatMap]
  have empty (vs : List (Fin n)) :
      (vs.flatMap (fun v => adjacentPairs [(@CoreVertex.variableSeparator n formula.length) v])) = [] := by
    induction vs with
    | nil => rfl
    | cons v rest ih => simpa only [List.flatMap_cons, adjacentPairs, List.nil_append] using ih
  rw [empty, List.append_nil]
  exact congrArg (fun f => (List.finRange formula.length).flatMap f)
    (funext (clausePathWires_adjacent formula headPort))

private theorem mem_armWires {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (p : Occurrence formula.length) (w : CoreWire n formula.length) :
    w ∈ (armWires formula headPort p).map Prod.fst ↔
      headPort (occurrenceVariable formula p) = p ∧
        (w = .closing (occurrenceVariable formula p) ∨ w = .internal (occurrenceVariable formula p)) := by
  by_cases head : headPort (occurrenceVariable formula p) = p <;> simp [armWires, head]

theorem corePathWires_covers {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v)
    (w : CoreWire n formula.length) : w ∈ (corePathWires formula headPort).map Prod.fst := by
  rw [corePathWires, List.map_flatMap]
  have fromClause (i : Fin formula.length) (inside : w ∈ (clausePathWires formula headPort i).map Prod.fst) :
      w ∈ (List.finRange formula.length).flatMap (fun i => (clausePathWires formula headPort i).map Prod.fst) :=
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i, inside⟩
  cases w with
  | occurrence p =>
    rcases p with ⟨i, slot⟩
    apply fromClause i
    cases slot <;> simp [clausePathWires]
  | auxiliary i | capFive i | capSix i =>
    exact fromClause i (by simp [clausePathWires])
  | internal v | closing v =>
    let p := headPort v
    apply fromClause p.1
    have fromArm (edge : CoreWire n formula.length)
        (inside : edge ∈ (armWires formula headPort p).map Prod.fst) :
        edge ∈ (clausePathWires formula headPort p.1).map Prod.fst := by
      rcases pEq : headPort v with ⟨i, slot⟩
      have occurrenceEq : p = (i, slot) := pEq
      rw [occurrenceEq] at inside ⊢
      cases slot <;> simp [clausePathWires, List.map_map, Function.comp_def, inside]
    apply fromArm
    rw [mem_armWires]
    simp [p, sound]

end OpenNotebook
