import OpenNotebook.ExactOneColumns

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

/-- A vertex has a name before its bit position is assigned. Occurrences
remain distinct even when a clause uses the same variable more than once. -/
inductive CoreVertex (variables clauses : Nat) where
  | port (p : Occurrence clauses)
  | variableLow (v : Fin variables)
  | variableHigh (v : Fin variables)
  | variableSeparator (v : Fin variables)
  | clauseLow (i : Fin clauses)
  | clauseHigh (i : Fin clauses)
  | clauseSeparator (i : Fin clauses)
  | capLow (i : Fin clauses)
  | capHigh (i : Fin clauses)
  | capMiddle (i : Fin clauses)
  | capSeparator (i : Fin clauses)
  deriving DecidableEq

/-- Bit order for one variable: its distinguished occurrence, the other
occurrences, the two one-columns, and its separator. -/
def variableVertices {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (v : Fin n) :
    List (CoreVertex n formula.length) :=
  .port (headPort v) :: (otherOccurrences formula headPort v).map .port ++
    [.variableLow v, .variableHigh v, .variableSeparator v]

def clauseVertices {n m : Nat} (i : Fin m) : List (CoreVertex n m) :=
  [.clauseLow i, .clauseHigh i, .clauseSeparator i, .capLow i, .capMiddle i, .capHigh i, .capSeparator i]

def coreVertices {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) : List (CoreVertex n formula.length) :=
  (List.finRange n).flatMap (variableVertices formula headPort) ++
    (List.finRange formula.length).flatMap clauseVertices

/-- The head occurrence has a two-edge arm. All others start at the
occurrence column itself. In both cases the clause connection is last. -/
def occurrenceArm {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (p : Occurrence formula.length) :
    List (CoreVertex n formula.length) :=
  let v := occurrenceVariable formula p
  if headPort v = p then [.variableLow v, .variableHigh v, .port p] else [.port p]

def clausePaths {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (i : Fin formula.length) :
    List (List (CoreVertex n formula.length)) :=
  let arm := occurrenceArm formula headPort
  [arm (i, .first) ++ [.clauseLow i, .capLow i, .capHigh i, .capMiddle i],
   arm (i, .second) ++ [.clauseHigh i] ++ (arm (i, .third)).reverse,
   [.clauseSeparator i], [.capSeparator i]]

def corePaths {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) : List (List (CoreVertex n formula.length)) :=
  (List.finRange formula.length).flatMap (clausePaths formula headPort) ++
    (List.finRange n).map (fun v => [.variableSeparator v])

/-- The numbers of clauses and occurring variables determine the number of
components, including the isolated separator columns. -/
theorem corePaths_count {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) :
    (corePaths formula headPort).length = 4 * formula.length + n := by
  have count (indices : List (Fin formula.length)) :
      (indices.flatMap (clausePaths formula headPort)).length = 4 * indices.length := by
    induction indices with
    | nil => rfl
    | cons i rest ih => simp [clausePaths, ih]; omega
  simp [corePaths, count]

theorem corePaths_nonempty {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (path : List (CoreVertex n formula.length))
    (member : path ∈ corePaths formula headPort) : path ≠ [] := by
  rcases List.mem_append.mp member with clause | single
  · obtain ⟨i, _, inClause⟩ := List.mem_flatMap.mp clause
    simp only [clausePaths, List.mem_cons, List.not_mem_nil, or_false] at inClause
    rcases inClause with rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp single
    simp

private theorem nodup_chunks {α β κ : Type} (indices : List α) (chunk : α → List β)
    (key : β → κ) (owner : α → κ) (distinct : indices.Pairwise (fun i j => owner i ≠ owner j))
    (localNodup : ∀ i, (chunk i).Nodup) (localKey : ∀ i a, a ∈ chunk i → key a = owner i) :
    (indices.flatMap chunk).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => localNodup i, distinct.imp ?_⟩
  intro i j different a ha b hb same
  subst b
  exact different ((localKey i a ha).symm.trans (localKey j a hb))

private theorem occurrences_nodup (m : Nat) : (occurrences m).Nodup := by
  apply nodup_chunks (List.finRange m) _ Prod.fst id (List.nodup_finRange m)
  · intro i
    simp [List.nodup_cons]
  · intro i p member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> rfl

private def variableOwner {n : Nat} (formula : ExactOneFormula n) : CoreVertex n formula.length →
    Option (Fin n)
  | .port p => some (occurrenceVariable formula p)
  | .variableLow v | .variableHigh v | .variableSeparator v => some v
  | _ => none

private theorem variableVertices_owner {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length)
    (sound : ∀ v, occurrenceVariable formula (headPort v) = v) (v : Fin n)
    (a : CoreVertex n formula.length) (member : a ∈ variableVertices formula headPort v) :
    variableOwner formula a = some v := by
  rcases List.mem_cons.mp member with rfl | h
  · simp [variableOwner, sound]
  · rcases List.mem_append.mp h with ports | final
    · obtain ⟨p, selected, rfl⟩ := List.mem_map.mp ports
      have named := (List.mem_filter.mp selected).2
      simp only [decide_eq_true_eq] at named
      simp [variableOwner, named.1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at final
      rcases final with rfl | rfl | rfl <;> rfl

private theorem variableVertices_nodup {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (v : Fin n) :
    (variableVertices formula headPort v).Nodup := by
  have other := (occurrences_nodup formula.length).sublist
    (List.filter_sublist (p := fun p => decide (occurrenceVariable formula p = v ∧ p ≠ headPort v)))
  have ports : ((otherOccurrences formula headPort v).map (@CoreVertex.port n formula.length)).Nodup := by
    apply List.pairwise_map.mpr
    exact other.imp (fun ne eq => ne (CoreVertex.port.inj eq))
  have head : CoreVertex.port (headPort v) ∉ (otherOccurrences formula headPort v).map (@CoreVertex.port n formula.length) := by
    simp [otherOccurrences]
  simp [variableVertices, List.nodup_cons, List.nodup_append, head, ports, List.mem_map]
  rintro _ p slot _ rfl
  simp

private def clauseOwner {n m : Nat} : CoreVertex n m → Option (Fin m)
  | .clauseLow i | .clauseHigh i | .clauseSeparator i | .capLow i | .capHigh i | .capMiddle i
  | .capSeparator i => some i
  | _ => none

private theorem clauseVertices_owner {n m : Nat} (i : Fin m) (a : CoreVertex n m)
    (member : a ∈ clauseVertices i) : clauseOwner a = some i := by
  simp only [clauseVertices, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem coreVertices_nodup {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length)
    (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    (coreVertices formula headPort).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply nodup_chunks (List.finRange n) _ (variableOwner formula) some
    · exact (List.nodup_finRange n).imp (fun ne eq => ne (Option.some.inj eq))
    · exact variableVertices_nodup formula headPort
    · exact variableVertices_owner formula headPort sound
  · apply nodup_chunks (List.finRange formula.length) _ clauseOwner some
    · exact (List.nodup_finRange formula.length).imp (fun ne eq => ne (Option.some.inj eq))
    · intro i
      simp [clauseVertices, List.nodup_cons]
    · exact clauseVertices_owner
  · intro a inVariables b inClauses same
    subst b
    obtain ⟨v, _, memV⟩ := List.mem_flatMap.mp inVariables
    obtain ⟨i, _, memC⟩ := List.mem_flatMap.mp inClauses
    have classified := variableVertices_owner formula headPort sound v a memV
    simp only [clauseVertices, List.mem_cons, List.not_mem_nil, or_false] at memC
    rcases memC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private theorem coreVertices_mem {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (a : CoreVertex n formula.length) :
    a ∈ coreVertices formula headPort := by
  have fromVariables (v : Fin n) (mem : a ∈ variableVertices formula headPort v) :
      a ∈ coreVertices formula headPort :=
    List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, mem⟩))
  have fromClauses (i : Fin formula.length) (mem : a ∈ clauseVertices i) :
      a ∈ coreVertices formula headPort :=
    List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, mem⟩))
  cases a with
  | port p =>
    let v := occurrenceVariable formula p
    by_cases same : headPort v = p
    · exact fromVariables v (by simp [variableVertices, same])
    · apply fromVariables v
      apply List.mem_cons_of_mem
      apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨mem_occurrences p, by simp [v, Ne.symm same]⟩, rfl⟩
  | variableLow v | variableHigh v | variableSeparator v =>
    exact fromVariables v (by simp [variableVertices])
  | clauseLow i | clauseHigh i | clauseSeparator i | capLow i | capHigh i | capMiddle i | capSeparator i =>
    exact fromClauses i (by simp [clauseVertices])

private def armOwner {n : Nat} {formula : ExactOneFormula n}
    (headPort : Fin n → Occurrence formula.length) :
    CoreVertex n formula.length → Option (Occurrence formula.length)
  | .port p => some p
  | .variableLow v | .variableHigh v => some (headPort v)
  | _ => none

private theorem occurrenceArm_owner {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (p : Occurrence formula.length)
    (a : CoreVertex n formula.length) (mem : a ∈ occurrenceArm formula headPort p) :
    armOwner headPort a = some p := by
  by_cases chosen : headPort (occurrenceVariable formula p) = p
  · simp only [occurrenceArm, chosen, ite_true, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [armOwner, chosen]
  · simp only [occurrenceArm, chosen, ite_false, List.mem_singleton] at mem
    subst a
    rfl

private theorem occurrenceArm_nodup {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (p : Occurrence formula.length) :
    (occurrenceArm formula headPort p).Nodup := by
  by_cases chosen : headPort (occurrenceVariable formula p) = p <;>
    simp [occurrenceArm, chosen, List.nodup_cons]

private theorem gather_arms {α : Type} (a b c x y z : List α) :
    (a ++ x ++ (b ++ y ++ c) ++ z).Perm ((a ++ b ++ c) ++ (x ++ y ++ z)) := by
  have moveX := (List.perm_append_comm (l₁ := x) (l₂ := b)).append_left a
  have moveRest := (List.perm_append_comm (l₁ := x ++ y) (l₂ := c)).append_left (a ++ b)
  have first : (a ++ x ++ (b ++ y ++ c) ++ z).Perm (a ++ b ++ (x ++ y) ++ c ++ z) := by
    simpa only [List.append_assoc] using moveX.append_right (y ++ c ++ z)
  exact first.trans (by simpa only [List.append_assoc] using moveRest.append_right z)

private theorem clausePaths_grouped {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (i : Fin formula.length) :
    let arm := occurrenceArm formula headPort
    (clausePaths formula headPort i).flatten.Perm
      ((arm (i, .first) ++ arm (i, .second) ++ (arm (i, .third)).reverse) ++ clauseVertices i) := by
  intro arm
  let x : List (CoreVertex n formula.length) := [.clauseLow i, .capLow i, .capHigh i, .capMiddle i]
  let y : List (CoreVertex n formula.length) := [.clauseHigh i]
  let z : List (CoreVertex n formula.length) := [.clauseSeparator i, .capSeparator i]
  have extras : (x ++ y ++ z).Perm (clauseVertices i) := by
    apply (List.perm_ext_iff_of_nodup (by simp [x, y, z, List.nodup_cons])
      (by simp [clauseVertices, List.nodup_cons])).mpr
    intro a
    cases a <;> simp [x, y, z, clauseVertices]
  have gathered := gather_arms (arm (i, .first)) (arm (i, .second)) (arm (i, .third)).reverse x y z
  have main := gathered.trans (extras.append_left (arm (i, .first) ++ arm (i, .second) ++ (arm (i, .third)).reverse))
  simpa only [clausePaths, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, x, y, z, arm] using main

private theorem clausePaths_mem {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (i : Fin formula.length) (a : CoreVertex n formula.length) :
    a ∈ (clausePaths formula headPort i).flatten ↔
      (∃ slot, a ∈ occurrenceArm formula headPort (i, slot)) ∨ a ∈ clauseVertices i := by
  rw [(clausePaths_grouped formula headPort i).mem_iff]
  simp only [List.mem_append, List.mem_reverse, or_assoc]
  constructor
  · rintro (first | second | third | extra)
    · exact Or.inl ⟨.first, first⟩
    · exact Or.inl ⟨.second, second⟩
    · exact Or.inl ⟨.third, third⟩
    · exact Or.inr extra
  · rintro (⟨slot, inside⟩ | extra)
    · cases slot with
      | first => exact Or.inl inside
      | second => exact Or.inr (Or.inl inside)
      | third => exact Or.inr (Or.inr (Or.inl inside))
    · exact Or.inr (Or.inr (Or.inr extra))

private theorem clausePaths_nodup {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (i : Fin formula.length) :
    (clausePaths formula headPort i).flatten.Nodup := by
  rw [(clausePaths_grouped formula headPort i).nodup_iff]
  let arm := occurrenceArm formula headPort
  have pairDisjoint (j k : ClauseSlot) (different : j ≠ k) (a : CoreVertex n formula.length)
      (ha : a ∈ arm (i, j)) (b : CoreVertex n formula.length) (hb : b ∈ arm (i, k)) : a ≠ b := by
    intro same
    subst b
    have h := (occurrenceArm_owner formula headPort (i, j) a ha).symm.trans
      (occurrenceArm_owner formula headPort (i, k) a hb)
    exact different (congrArg Prod.snd (Option.some.inj h))
  apply List.nodup_append.mpr
  refine ⟨?_, by simp [clauseVertices, List.nodup_cons], ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨occurrenceArm_nodup formula headPort _, occurrenceArm_nodup formula headPort _,
      pairDisjoint .first .second (by decide)⟩, ?_, ?_⟩
    · exact (List.reverse_perm _).symm.nodup (occurrenceArm_nodup formula headPort _)
    · intro a ha b hb
      rcases List.mem_append.mp ha with first | second
      · exact pairDisjoint .first .third (by decide) a first b (List.mem_reverse.mp hb)
      · exact pairDisjoint .second .third (by decide) a second b (List.mem_reverse.mp hb)
  · intro a ha b hb same
    subst b
    simp only [List.mem_append, List.mem_reverse] at ha
    obtain ⟨p, own⟩ : ∃ p, armOwner headPort a = some p := by
      rcases ha with (first | second) | third
      · exact ⟨_, occurrenceArm_owner formula headPort _ a first⟩
      · exact ⟨_, occurrenceArm_owner formula headPort _ a second⟩
      · exact ⟨_, occurrenceArm_owner formula headPort _ a third⟩
    simp only [clauseVertices, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private def pathOwner {n : Nat} {formula : ExactOneFormula n}
    (headPort : Fin n → Occurrence formula.length) : CoreVertex n formula.length → Option (Fin formula.length)
  | .port p => some p.1
  | .variableLow v | .variableHigh v => some (headPort v).1
  | .variableSeparator _ => none
  | a => clauseOwner a

private theorem clausePaths_owner {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (i : Fin formula.length)
    (a : CoreVertex n formula.length) (mem : a ∈ (clausePaths formula headPort i).flatten) :
    pathOwner headPort a = some i := by
  rcases (clausePaths_mem formula headPort i a).mp mem with ⟨slot, arm⟩ | extra
  · have owner := occurrenceArm_owner formula headPort (i, slot) a arm
    cases a <;> simp_all [armOwner, pathOwner]
  · simp only [clauseVertices, List.mem_cons, List.not_mem_nil, or_false] at extra
    rcases extra with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem corePaths_flatten {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) :
    (corePaths formula headPort).flatten =
      (List.finRange formula.length).flatMap (fun i => (clausePaths formula headPort i).flatten) ++
      (List.finRange n).map CoreVertex.variableSeparator := by
  have single (vs : List (Fin n)) : (vs.map (fun v => [(@CoreVertex.variableSeparator n formula.length) v])).flatten =
      vs.map CoreVertex.variableSeparator := by
    induction vs with
    | nil => rfl
    | cons v rest ih => simp [ih]
  simp [corePaths, List.flatMap_def, List.flatten_flatten, Function.comp_def, single]

private theorem corePaths_nodup {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) : (corePaths formula headPort).flatten.Nodup := by
  rw [corePaths_flatten]
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply nodup_chunks (List.finRange formula.length) _ (pathOwner headPort) some
    · exact (List.nodup_finRange formula.length).imp (fun ne eq => ne (Option.some.inj eq))
    · exact clausePaths_nodup formula headPort
    · exact clausePaths_owner formula headPort
  · apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun ne eq => ne (CoreVertex.variableSeparator.inj eq))
  · intro a ha b hb same
    subst b
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    obtain ⟨i, _, inPath⟩ := List.mem_flatMap.mp ha
    have owner := clausePaths_owner formula headPort i (.variableSeparator v) inPath
    contradiction

private theorem corePaths_mem {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length)
    (sound : ∀ v, occurrenceVariable formula (headPort v) = v) (a : CoreVertex n formula.length) :
    a ∈ (corePaths formula headPort).flatten := by
  rw [corePaths_flatten]
  have fromClause (i : Fin formula.length)
      (mem : (∃ slot, a ∈ occurrenceArm formula headPort (i, slot)) ∨ a ∈ clauseVertices i) :
      a ∈ ((List.finRange formula.length).flatMap (fun i => (clausePaths formula headPort i).flatten) ++
        (List.finRange n).map CoreVertex.variableSeparator) :=
    List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, (clausePaths_mem formula headPort i a).mpr mem⟩))
  cases a with
  | port p =>
    rcases p with ⟨i, slot⟩
    apply fromClause i
    left
    refine ⟨slot, ?_⟩
    by_cases chosen : headPort (occurrenceVariable formula (i, slot)) = (i, slot) <;>
      simp [occurrenceArm, chosen]
  | variableLow v | variableHigh v =>
    apply fromClause (headPort v).1
    left
    refine ⟨(headPort v).2, ?_⟩
    have portEq : ((headPort v).1, (headPort v).2) = headPort v := rfl
    simp only [portEq, occurrenceArm, sound v, ite_true]
    simp
  | variableSeparator v => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
  | clauseLow i | clauseHigh i | clauseSeparator i | capLow i | capHigh i | capMiddle i | capSeparator i =>
    exact fromClause i (Or.inr (by simp [clauseVertices]))

/-- The concrete path components cover precisely the gadget vertices, with no
repetitions, including when variables repeat inside a clause. -/
theorem corePaths_partition {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length)
    (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    (corePaths formula headPort).flatten.Perm (coreVertices formula headPort) :=
  (List.perm_ext_iff_of_nodup (corePaths_nodup formula headPort)
    (coreVertices_nodup formula headPort sound)).mpr
    (fun a => ⟨fun _ => coreVertices_mem formula headPort a, fun _ => corePaths_mem formula headPort sound a⟩)

/-- The selected incidences and target bit at each named gadget vertex. -/
def CoreVertex.column {n : Nat} {formula : ExactOneFormula n}
    (headPort : Fin n → Occurrence formula.length) (chosen : CoreSelection n formula.length) :
    CoreVertex n formula.length → Column
  | .port p =>
    let v := occurrenceVariable formula p
    ⟨(chosen.occurrence p).toNat + (if headPort v = p then (chosen.internal v).toNat else 0), false⟩
  | .variableLow v => ⟨(chosen.closing v).toNat, true⟩
  | .variableHigh v => ⟨(chosen.internal v).toNat + (chosen.closing v).toNat, true⟩
  | .clauseLow i => ⟨(chosen.occurrence (i, .first)).toNat + (chosen.auxiliary i).toNat, false⟩
  | .clauseHigh i => ⟨(chosen.occurrence (i, .second)).toNat + (chosen.occurrence (i, .third)).toNat, true⟩
  | .capLow i => ⟨(chosen.auxiliary i).toNat + (chosen.capFive i).toNat, false⟩
  | .capMiddle i => ⟨(chosen.capSix i).toNat, true⟩
  | .capHigh i => ⟨(chosen.capFive i).toNat + (chosen.capSix i).toNat, true⟩
  | .variableSeparator _ | .clauseSeparator _ | .capSeparator _ => zeroSeparator

def CoreVertex.target {n m : Nat} : CoreVertex n m → Bool
  | .variableLow _ | .variableHigh _ | .clauseHigh _ | .capMiddle _ | .capHigh _ => true
  | _ => false

theorem CoreVertex.column_target {n : Nat} {formula : ExactOneFormula n}
    (headPort : Fin n → Occurrence formula.length) (chosen : CoreSelection n formula.length)
    (vertex : CoreVertex n formula.length) :
    (vertex.column headPort chosen).target = vertex.target := by
  cases vertex <;> rfl

private theorem variableVertices_columns {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v)
    (chosen : CoreSelection n formula.length) (v : Fin n) :
    (variableVertices formula headPort v).map (CoreVertex.column headPort chosen) =
      variableColumnsFor formula headPort chosen v ++ [zeroSeparator] := by
  have mapped : (otherOccurrences formula headPort v).map
      (fun p => (CoreVertex.port p).column headPort chosen) =
      (otherOccurrences formula headPort v).map (fun p => ⟨(chosen.occurrence p).toNat, false⟩) := by
    apply List.map_congr_left
    intro p member
    have test := (List.mem_filter.mp member).2
    simp only [decide_eq_true_eq] at test
    simp [CoreVertex.column, test.1, Ne.symm test.2]
  simp only [variableVertices, List.map_cons, List.map_append, List.map_map, Function.comp_def, mapped]
  simp [variableColumnsFor, variableColumns, CoreVertex.column, sound, relayColumns, Function.comp_def, List.append_assoc]

/-- The named graph uses the very same columns as the carry proof, with
separators included. Its target bits are independent of any selection. -/
theorem coreVertices_columns {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v)
    (chosen : CoreSelection n formula.length) :
    (coreVertices formula headPort).map (CoreVertex.column headPort chosen) =
      coreSelectedColumns formula headPort chosen := by
  simp only [coreVertices, List.map_append, List.map_flatMap, coreSelectedColumns, separatedColumns,
    List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
  congr 1
  · exact congrArg (fun f => (List.finRange n).flatMap f) (funext (variableVertices_columns formula headPort sound chosen))

private theorem occurrenceArm_length {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (p : Occurrence formula.length) :
    (occurrenceArm formula headPort p).length ≤ 3 := by
  by_cases chosen : headPort (occurrenceVariable formula p) = p <;> simp [occurrenceArm, chosen]

/-- Even the coarse bound of three vertices per occurrence arm is linear
in the formula size. Each clause also contributes its seven local vertices. -/
theorem coreVertices_length_le {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    (coreVertices formula headPort).length ≤ 16 * formula.length + n := by
  rw [← (corePaths_partition formula headPort sound).length_eq, corePaths_flatten, List.length_append, List.length_map,
    List.length_finRange]
  have within (i : Fin formula.length) : (clausePaths formula headPort i).flatten.length ≤ 16 := by
    rw [(clausePaths_grouped formula headPort i).length_eq]
    have first := occurrenceArm_length formula headPort (i, .first)
    have second := occurrenceArm_length formula headPort (i, .second)
    have third := occurrenceArm_length formula headPort (i, .third)
    simp [clauseVertices]
    omega
  have sumBound (indices : List (Fin formula.length)) :
      (indices.flatMap (fun i => (clausePaths formula headPort i).flatten)).length ≤ 16 * indices.length := by
    induction indices with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have block := within i
      omega
  have bound := sumBound (List.finRange formula.length)
  simp only [List.length_finRange] at bound
  omega

theorem usedVariables_le_occurrences {n : Nat} (formula : ExactOneFormula n)
    (headPort : Fin n → Occurrence formula.length) (sound : ∀ v, occurrenceVariable formula (headPort v) = v) :
    n ≤ 3 * formula.length := by
  have distinct : ((List.finRange n).map headPort).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun ne eq => ne (by simpa only [sound] using congrArg (occurrenceVariable formula) eq))
  have subset : (List.finRange n).map headPort ⊆ occurrences formula.length :=
    fun port _ => mem_occurrences port
  have bound := distinct.length_le_of_subset subset
  have count (cs : List (Fin formula.length)) :
      (cs.flatMap (fun i => [(i, ClauseSlot.first), (i, .second), (i, .third)])).length = 3 * cs.length := by
    induction cs with
    | nil => rfl
    | cons i rest ih => simp [ih]; omega
  simpa [occurrences, count] using bound

/-- The final cap contributes a zero separator in the highest original bit. -/
theorem coreVertices_lastTarget {n : Nat} (formula : ExactOneFormula n)
    (nonempty : formula ≠ []) (headPort : Fin n → Occurrence formula.length) :
    ((coreVertices formula headPort).map CoreVertex.target).getLast? = some false := by
  have clauseList (indices : List (Fin formula.length)) (notNil : indices ≠ []) :
      ((indices.flatMap (@clauseVertices n formula.length)).map CoreVertex.target).getLast? = some false := by
    induction indices with
    | nil => contradiction
    | cons i rest ih =>
      cases rest with
      | nil => rfl
      | cons j rest =>
        change ((clauseVertices i ++ ((j :: rest).flatMap clauseVertices)).map
          (@CoreVertex.target n formula.length)).getLast? = some false
        rw [List.map_append, List.getLast?_append, ih (by simp)]
        rfl
  have usedClauses : List.finRange formula.length ≠ [] := by
    intro empty
    have size := congrArg List.length empty
    simp only [List.length_finRange, List.length_nil] at size
    exact nonempty (List.length_eq_zero_iff.mp size)
  simp only [coreVertices, List.map_append, List.getLast?_append, clauseList _ usedClauses]
  rfl

end OpenNotebook
