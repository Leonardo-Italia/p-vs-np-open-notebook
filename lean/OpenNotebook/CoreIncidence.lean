import OpenNotebook.CyclePathEmbedding

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

def incidentWires {n : Nat} {f : ExactOneFormula n}
    (port : Fin n → Occurrence f.length) : CoreVertex n f.length → List (CoreWire n f.length)
  | .port p => .occurrence p :: (if port (occurrenceVariable f p) = p then [.internal (occurrenceVariable f p)] else [])
  | .variableLow v => [.closing v]
  | .variableHigh v => [.internal v, .closing v]
  | .clauseLow i => [.occurrence (i,.first), .auxiliary i]
  | .clauseHigh i => [.occurrence (i,.second), .occurrence (i,.third)]
  | .capLow i => [.auxiliary i, .capFive i]
  | .capMiddle i => [.capSix i]
  | .capHigh i => [.capFive i, .capSix i]
  | _ => []

private theorem incident_mem {n : Nat} (f : ExactOneFormula n)
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (x : CoreVertex n f.length) (w : CoreWire n f.length) :
    w ∈ incidentWires port x ↔ x = (w.endpoints port).1 ∨ x = (w.endpoints port).2 := by
  cases w with
  | occurrence p =>
    rcases p with ⟨i,d⟩
    cases d <;> cases x <;> simp [incidentWires, CoreWire.endpoints, List.mem_ite_nil_right, eq_comm]
  | internal v =>
    cases x <;> simp [incidentWires, CoreWire.endpoints, List.mem_ite_nil_right]
    rename_i p
    constructor
    · rintro ⟨h,rfl⟩
      exact h.symm
    · rintro rfl
      simp [sound]
    exact eq_comm
  | closing _ | auxiliary _ | capFive _ | capSix _ =>
    cases x <;> simp [incidentWires, CoreWire.endpoints, List.mem_ite_nil_right, eq_comm]

private theorem incident_column {n : Nat} (f : ExactOneFormula n)
    (port : Fin n → Occurrence f.length) (s : CoreSelection n f.length) (x : CoreVertex n f.length) :
    (incidentWires port x).countP (CoreWire.chosen s) = (x.column port s).selected := by
  have cons {α : Type} (q : α → Bool) (y : α) (ys : List α) :
      (y :: ys).countP q = (q y).toNat + ys.countP q := by
    cases h : q y <;> simp [h,Nat.add_comm]
  cases x <;> simp [incidentWires,CoreVertex.column,zeroSeparator,cons,CoreWire.chosen]
  split <;> simp [cons,CoreWire.chosen]

theorem placedCorePosition_inj {n : Nat} (f : ExactOneFormula n)
    (port : Fin n → Occurrence f.length) (x y : CoreVertex n f.length) :
    placedCorePosition f port x = placedCorePosition f port y ↔ x = y := by
  let vs := coreVertices f port
  let p := placeAligned true 0 (vs.map CoreVertex.target)
  have len : p.original.length = vs.length := by simp [p,placeAligned_original_length]
  have bounds (v : CoreVertex n f.length) : vs.idxOf v < vs.length :=
    List.idxOf_lt_length_of_mem (coreVertices_mem f port v)
  have distinct : p.original.Nodup := (List.nodup_append.mp
    ((placeAligned_partition true 0 (vs.map CoreVertex.target)).symm.nodup (List.nodup_range' 1))).1
  constructor
  · intro eq
    change p.original[vs.idxOf x]?.getD 0 = p.original[vs.idxOf y]?.getD 0 at eq
    simp only [List.getElem?_eq_getElem (len ▸ bounds x), List.getElem?_eq_getElem (len ▸ bounds y),
      Option.getD_some] at eq
    have idx := distinct.getElem_inj.mp eq
    calc
      x = vs[vs.idxOf x]'(bounds x) := (List.getElem_idxOf _).symm
      _ = vs[vs.idxOf y]'(bounds y) := by simp [idx]
      _ = y := List.getElem_idxOf _
  · rintro rfl
    rfl

private theorem edge_count {n : Nat} (f : ExactOneFormula n)
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (x : CoreVertex n f.length) (t : CoreWire n f.length × Bool) :
    (placedWireEdge f port t).count (placedCorePosition f port x) =
      (decide (t.1 ∈ incidentWires port x)).toNat := by
  rcases t with ⟨w,d⟩
  let e := w.endpoints port
  have diff : e.1 ≠ e.2 := by
    cases w <;> simp [e, CoreWire.endpoints] <;> split <;> simp
  let pos := placedCorePosition f port
  have one (a b : CoreVertex n f.length) (ne : a ≠ b) :
      [pos a,pos b].count (pos x) = (decide (x = a ∨ x = b)).toNat := by
    by_cases ha : a = x <;> by_cases hb : b = x <;>
      simp_all [pos,placedCorePosition_inj] <;> grind
  simp only [incident_mem f port sound]
  cases d with
  | true => exact one _ _ diff
  | false =>
    change [pos e.2,pos e.1].count (pos x) = (decide (x = e.1 ∨ x = e.2)).toNat
    rw [one _ _ diff.symm]
    simp only [or_comm]

theorem coreSelectedColumns_incidence {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (s : CoreSelection n f.length) (x : CoreVertex n f.length) :
    let wires := (corePathWires f port).filter (fun t => t.1.chosen s)
    (coreSelectedColumns f port s)[(coreVertices f port).idxOf x]? =
      some ⟨(wires.map (placedWireEdge f port)).flatten.count (placedCorePosition f port x), x.target⟩ := by
  let localW := incidentWires port x
  let tags := (corePathWires f port).map Prod.fst
  have unique := placedWireKeys_nodup f hne port sound
  have nd : tags.Nodup := by
    apply List.pairwise_map.mpr
    exact (List.pairwise_map.mp unique).imp (fun ne eq => ne (by simp [eq]))
  have locNd : localW.Nodup := by
    cases x <;> simp [localW,incidentWires,List.nodup_cons,List.mem_ite_nil_right] <;> split <;> simp
  have perm : (tags.filter (fun w => decide (w ∈ localW))).Perm localW := by
    apply (List.perm_ext_iff_of_nodup (nd.sublist List.filter_sublist) locNd).mpr
    intro w
    simp [tags,corePathWires_covers f port sound w]
  have count (ts : List (CoreWire n f.length × Bool)) :
      (((ts.filter (fun t => t.1.chosen s)).map (placedWireEdge f port)).flatten.count (placedCorePosition f port x)) =
      (((ts.map Prod.fst).filter (fun w => decide (w ∈ localW))).countP (CoreWire.chosen s)) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      by_cases chosen : t.1.chosen s = true <;> by_cases incident : t.1 ∈ localW <;>
        simp [chosen, incident, List.count_append,edge_count f port sound, ← ih,localW,Nat.add_comm] at *
  have mult := (count (corePathWires f port)).trans ((perm.countP_eq _).trans (incident_column f port s x))
  dsimp only
  rw [← coreVertices_columns f port sound s, List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (coreVertices_mem f port x)), List.getElem_idxOf,
    Option.map_some, mult, ← CoreVertex.column_target port s x]

end OpenNotebook
