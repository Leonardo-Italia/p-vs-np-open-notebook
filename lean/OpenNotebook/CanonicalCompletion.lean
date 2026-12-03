import OpenNotebook.CoreIncidence

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

private theorem path_join (xs ys : List Nat) :
    (pathBlockEdges xs ++ pathBlockEdges ys).Sublist (pathBlockEdges (xs ++ ys)) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact .slnil
      | cons b bs => exact (List.Sublist.refl _).cons [a,b]
    | cons b bs => exact ih.cons_cons [a,b]

def liftedRow (off : Nat) (row : List (List Nat)) := row.map (List.map (off + ·))

theorem lifted_sum (off : Nat) (row : List (List Nat)) :
    ((liftedRow off row).map positionWeight).sum = 2^off * (row.map positionWeight).sum := by
  have edge (e : List Nat) : positionWeight (e.map (off + ·)) = 2^off * positionWeight e := by
    induction e with
    | nil => simp [positionWeight]
    | cons a es ih =>
      change 2^(off+a) + positionWeight (es.map (off + ·)) = 2^off * (2^a + positionWeight es)
      rw [Nat.pow_add,Nat.mul_add,ih]
  induction row with
  | nil => simp [liftedRow]
  | cons e es ih =>
    change positionWeight (e.map (off + ·)) + _ = 2^off * (positionWeight e + _)
    rw [edge,Nat.mul_add]
    exact congrArg (_ + ·) ih

private theorem binary_append (xs ys : List Bool) :
    binaryValue (xs ++ ys) = binaryValue xs + 2^xs.length * binaryValue ys := by
  induction xs with
  | nil => simp [binaryValue]
  | cons a xs ih =>
    simp only [List.cons_append, binaryValue, ih, List.length_cons,Nat.pow_succ]
    simp [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.add_assoc]

private theorem bridge_lift (off : Nat) (tag : Bool) :
    (liftedRow off (connectorSelection tag)).Sublist
      (pathBlockEdges ((if tag then closingPath else bridgePath).map (off + ·))) := by
  cases tag
  · exact ((List.nil_sublist _).cons_cons _).cons_cons _
  · exact ((((((List.nil_sublist _).cons_cons _).cons _).cons _).cons _).cons _).cons_cons _

private theorem low_lift_connector (cut off : Nat) (h : cut ≤ off) (tag : Bool) :
    lowEdges cut (liftedRow off (connectorSelection tag)) = [] := by
  cases tag <;> simp [lowEdges,liftedRow,connectorSelection,show ¬ off < cut by omega,
    show ¬ off+3 < cut by omega,show ¬ off+4 < cut by omega]

private theorem complete_suffix (off : Nat) (ps : List (List Nat)) (rows : List (List (List Nat)))
    (hr : SelectedRows rows (ps.map pathBlockEdges)) :
    ∃ es : List (List Nat), es.Sublist (pathBlockEdges (interleaveBridges off ps ++ closingPath.map (closingOffset off ps + ·))) ∧
      (es.map positionWeight).sum = (rows.flatten.map positionWeight).sum +
        2^off * binaryValue (connectorTargets (completionConnectors ps.length)) ∧
      ∀ cut ≤ off, lowEdges cut es = lowEdges cut rows.flatten := by
  induction ps generalizing off rows with
  | nil =>
    cases hr
    exact ⟨_,bridge_lift off true,by rw [lifted_sum]; simp [connectorTargets,completionConnectors,
      connectorLayout,connectorSelection,alternatingBits,binaryValue,positionWeight], fun cut h => low_lift_connector cut off h true⟩
  | cons p ps ih =>
    cases hr with
    | cons keep tail =>
      rename_i r rs
      obtain ⟨es,hsub,hsum,retain⟩ := ih (off+6) rs tail
      let br := bridgePath.map (off + ·)
      let rest := interleaveBridges (off+6) ps ++ closingPath.map (closingOffset (off+6) ps + ·)
      have sub := (((bridge_lift off false).append keep).append hsub).trans
        ((((path_join br p).append (List.Sublist.refl (pathBlockEdges rest)))).trans (path_join (br ++ p) rest))
      have shift : closingOffset off (p :: ps) = closingOffset (off+6) ps := by simp [closingOffset]; omega
      refine ⟨_,by simpa only [interleaveBridges,shift,List.append_assoc,br,rest] using sub,?_,?_⟩
      · have bits : connectorTargets (completionConnectors (p :: ps).length) =
            (connectorLayout false).bits ++ connectorTargets (completionConnectors ps.length) := rfl
        rw [bits,binary_append]
        simp only [List.map_append,List.sum_append,List.flatten_cons,lifted_sum,hsum,Nat.pow_add,Nat.mul_add,
          Nat.mul_assoc]
        have val : ((connectorSelection false).map positionWeight).sum = binaryValue (connectorLayout false).bits := by decide
        have len : (connectorLayout false).bits.length = 6 := rfl
        rw [val,len]
        omega
      · intro cut h
        have high := low_lift_connector cut off h false
        have tailEq := retain cut (by omega)
        simp only [lowEdges,List.filter_append,List.flatten_cons] at high tailEq ⊢
        rw [high, List.nil_append, tailEq]

/-- Extend a low forest solution by the two canonical physical edges per
connector. The order of the resulting list is the compiler's cycle order. -/
theorem exactOneCycle_complete_low {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (low : List (List Nat))
    (sel : BlockSelection ((exactOnePlacement f port).paths.flatMap pathBlockEdges) low)
    (hit : (low.map positionWeight).sum =
      binaryValue (alternatingBits (exactOnePlacement f port).low.width false)) :
    ∃ es, BlockSelection (exactOneCycle f port).edges es ∧
      (es.map positionWeight).sum = binaryValue (exactOneCycle f port).bits ∧
      lowEdges (exactOnePlacement f port).low.width es = lowEdges (exactOnePlacement f port).low.width low := by
  let p := exactOnePlacement f port
  let w := p.low.width
  have valid := selection_sublist.mp sel
  change low.Sublist (p.paths.flatMap pathBlockEdges) at valid
  have ne := exactOnePlacement_first_nonempty f hne port
  change p.paths.headD [] ≠ [] at ne
  cases hp : p.paths with
  | nil => simp [hp] at ne
  | cons first ps =>
    rw [hp,List.flatMap_cons] at valid
    obtain ⟨r,rs,eq,hr,hrs⟩ := List.sublist_append_iff.mp valid
    obtain ⟨rows, hrows, rfl⟩ := (select_rows (ps.map pathBlockEdges) rs).mp (by simpa [List.flatMap_def] using hrs)
    obtain ⟨suffix,hs,weight,retain⟩ := complete_suffix w ps rows hrows
    have sub := (hr.append hs).trans (path_join first _)
    refine ⟨r ++ suffix,selection_sublist.mpr ?_,?_,?_⟩
    · apply sub.trans
      change (pathBlockEdges (first ++ _)).Sublist
        (cyclicEdges (completedCycleOrder w (p.paths.headD []) p.paths.tail))
      rw [hp]
      apply pathBlockEdges_sublist_cycle
      exact ⟨[],[],by simp [completedCycleOrder,List.append_assoc]⟩
    · change _ = binaryValue (alternatingBits (closingOffset w p.paths.tail + 7) false)
      have odd := exactOnePlacement_odd_width f hne port
      change w % 2 = 1 at odd
      have width : w = 2*(w/2)+1 := by omega
      have bits := completedAlternatingTargets (w/2) ps.length
      rw [← width] at bits
      have total : closingOffset w ps + 7 = 2*(w/2 + 3*ps.length + 4) := by unfold closingOffset; omega
      rw [hp,List.tail_cons,total,← bits,binary_append,alternatingBits_length,List.map_append,List.sum_append,weight]
      rw [eq,List.map_append,List.sum_append] at hit
      change _ = binaryValue (alternatingBits w false) at hit
      omega

    · have tailEq := retain w (Nat.le_refl w)
      simp only [eq,lowEdges,List.filter_append] at tailEq ⊢
      rw [tailEq]

def placedValue (positions : List Nat) (cols : List Column) : Nat :=
  (positions.zipWith (fun i c => 2^i*c.selected) cols).sum

private theorem lift_identity (start inc : Bool) (off : Nat) :
    (liftedRow off (identitySelection start inc)).Sublist
      (pathBlockEdges ((identityPath start).map (off + ·))) := by
  have sub := (selection_sublist.mp ((identityLayout_carry_iff start inc inc _).mpr ⟨rfl,rfl⟩).1).map
    (List.map (off + ·))
  cases start <;> exact sub

private theorem identity_balance (start inc : Bool) :
    ((identitySelection start inc).map positionWeight).sum + inc.toNat =
      binaryValue (identityLayout start).bits + 2^(identityPath start).length * inc.toNat := by
  cases start <;> cases inc <;> decide

private theorem aligned_low_value (cols : List Column) (prev inc : Bool) (off : Nat)
    (valid : HasCarrySegment cols inc false) :
    let p := placeAligned prev off (cols.map Column.target)
    ∃ rows, SelectedRows rows (p.identities.map pathBlockEdges) ∧
      placedValue p.original cols + (rows.flatten.map positionWeight).sum + 2^off*inc.toNat =
        2^off * binaryValue (alignmentTargets (alignColumns prev cols)) := by
  induction cols generalizing prev inc off with
  | nil =>
    obtain ⟨cs,h⟩ := valid
    cases cs with
    | nil => cases h; exact ⟨[],.nil,by simp [placedValue,alignColumns,alignmentTargets,binaryValue]⟩
    | cons => contradiction
  | cons c cs ih =>
    obtain ⟨carries,hc⟩ := valid
    cases carries with
    | nil => contradiction
    | cons next tail =>
      obtain ⟨step,rest⟩ := hc
      by_cases same : c.target = prev
      · let start := !prev
        let k := (identityPath start).length
        let r := liftedRow off (identitySelection start inc)
        obtain ⟨rs,hr,total⟩ := ih c.target next (off+k+1) ⟨tail,rest⟩
        refine ⟨r :: rs,?_,?_⟩
        · simpa only [List.map_cons,placeAligned,same,ite_true,List.map_cons] using
            (SelectedRows.cons (lift_identity start inc off) hr)
        · let p := placeAligned prev (off+k+1) (cs.map Column.target)
          rw [same] at total
          change placedValue _ (c :: cs) + _ + _ = _
          simp only [List.map_cons,placeAligned, same,ite_true, List.flatten_cons,List.map_append,List.sum_append]
          change 2^(off+k)*c.selected + placedValue p.original cs + ((r.map positionWeight).sum +
            (rs.flatten.map positionWeight).sum) + 2^off*inc.toNat = _
          have bitLen : (identityLayout start).bits.length = k := by cases prev <;> rfl
          have idEq := congrArg (2^off * ·) (identity_balance start inc)
          have cEq := congrArg (2^(off+k) * ·) step
          rw [same] at cEq
          change placedValue p.original cs + _ + _ = _ at total
          rw [show (r.map positionWeight).sum = _ from lifted_sum off (identitySelection start inc)]
          simp only [alignColumns,same,ite_true,alignmentTargets,binary_append,binaryValue]
          change _ = 2^off * (binaryValue (identityLayout start).bits +
            2^(identityLayout start).bits.length * (prev.toNat + 2*binaryValue (alignmentTargets (alignColumns prev cs))))
          rw [bitLen]
          change 2^off * (_ + _) = 2^off * (_ + 2^k * _) at idEq
          simp only [Nat.pow_add,Nat.pow_one,Nat.mul_add,← Nat.mul_assoc] at total idEq cEq ⊢
          omega
      · obtain ⟨rs,hr,total⟩ := ih c.target next (off+1) ⟨tail,rest⟩
        refine ⟨rs,by simpa only [List.map_cons,placeAligned,same,ite_false] using hr,?_⟩
        simp only [List.map_cons,placeAligned,same,ite_false]
        change 2^off*c.selected + placedValue _ cs + _ + _ = _
        have cEq := congrArg (2^off * ·) step
        have diff := Ne.symm same
        simp only [alignColumns,diff,ite_false,alignmentTargets,binaryValue]
        simp only [Nat.pow_add,Nat.pow_one,Nat.mul_add,← Nat.mul_assoc] at total cEq ⊢
        omega

private theorem group_count (keys : List Nat) (mult : Nat → Nat) (nd : keys.Nodup) (i : Nat) :
    (keys.flatMap (fun k => List.replicate (mult k) k)).count i = if i ∈ keys then mult i else 0 := by
  induction keys with
  | nil => simp
  | cons a ks ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    by_cases eq : a = i
    · subst a
      simp [ih ht,ha]
    · simp [List.count_replicate,eq,Ne.symm eq,ih ht]

theorem wire_value {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (s : CoreSelection n f.length) :
    let es := ((corePathWires f port).filter (fun t => t.1.chosen s)).map (placedWireEdge f port)
    (es.map positionWeight).sum = placedValue (exactOnePlacement f port).low.original (coreSelectedColumns f port s) := by
  intro es
  let vs := coreVertices f port
  let pos := placedCorePosition f port
  let col := CoreVertex.column port s
  let mult := fun i => es.flatten.count i
  have counts (x : CoreVertex n f.length) : mult (pos x) = (col x).selected := by
    have h := coreSelectedColumns_incidence f hne port sound s x
    rw [← coreVertices_columns f port sound s,List.getElem?_map,
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (coreVertices_mem f port x)),List.getElem_idxOf] at h
    exact (congrArg Column.selected (Option.some.inj h)).symm
  have nd : (vs.map pos).Nodup := List.pairwise_map.mpr ((coreVertices_nodup f port sound).imp
    (fun ne eq => ne ((placedCorePosition_inj f port _ _).mp eq)))
  have covers (i : Nat) (hi : i ∈ es.flatten) : i ∈ vs.map pos := by
    obtain ⟨e,he,hp⟩ := List.mem_flatten.mp hi
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
    rcases List.mem_cons.mp hp with rfl | h
    · exact List.mem_map.mpr ⟨_,coreVertices_mem f port _,rfl⟩
    · have eq := List.mem_singleton.mp h
      exact List.mem_map.mpr ⟨_,coreVertices_mem f port _,eq.symm⟩
  have perm : es.flatten.Perm ((vs.map pos).flatMap (fun k => List.replicate (mult k) k)) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [group_count _ _ nd]
    split
    · rfl
    · exact List.count_eq_zero.mpr (fun hi => by exact (by assumption : i ∉ vs.map pos) (covers i hi))
  rw [← positionWeight_flatten,← exactOnePlacement_original f port sound,← coreVertices_columns f port sound s]
  apply Eq.trans (List.Perm.sum_nat (perm.map (fun i => 2^i)))
  change positionWeight ((vs.map pos).flatMap (fun k => List.replicate (mult k) k)) =
    placedValue (vs.map pos) (vs.map col)
  clear perm covers nd
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.flatMap_cons,positionWeight,List.map_append,List.sum_append,
      List.map_replicate,List.sum_replicate_nat]
    change mult (pos x) * 2^pos x + _ = 2^pos x * (col x).selected + placedValue _ _
    rw [counts,Nat.mul_comm]
    congr 1

/-- Realize the given valid Boolean fields as internal edges of the required
low weight, with an admissible physical row for every inserted identity. -/
theorem exactOneCycle_valid_low {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (s : CoreSelection n f.length) (valid : ValidCoreSelection f port s) :
    let p := exactOnePlacement f port
    let wires := ((corePathWires f port).filter (fun t => t.1.chosen s)).map (placedWireEdge f port)
    ∃ rows, SelectedRows rows (p.low.identities.map pathBlockEdges) ∧
      ((wires ++ rows.flatten).map positionWeight).sum = binaryValue (alternatingBits p.low.width false) := by
  intro p wires
  let cols := coreSelectedColumns f port s
  have bits : cols.map Column.target = (coreVertices f port).map CoreVertex.target := by
    simp only [cols,← coreVertices_columns f port sound,List.map_map,Function.comp_def,CoreVertex.column_target]
  obtain ⟨rows,hr,hval⟩ := aligned_low_value cols true false 0 ((coreSelectedColumns_carry_iff f port s).mpr valid)
  have width := placeAligned_width_eq true 0 cols
  rw [bits] at hr hval width
  have alt := alignmentTargets_alternate true cols
  dsimp only at alt
  rw [← width] at alt
  refine ⟨rows,hr,?_⟩
  rw [List.map_append,List.sum_append,wire_value f hne port sound s]
  simpa only [Nat.pow_zero,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,Nat.one_mul,alt,Bool.not_true,p,exactOnePlacement,cols] using hval

theorem compileExactOne_reaches_target {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (used : ∀ v, ∃ p, occurrenceVariable f p = v) (a : Fin n → Bool) (sat : ExactOneSatisfied f a) :
    ∃ weights, BlockSelection ((compileExactOne f used).edges.map positionWeight) weights ∧
      weights.sum = binaryValue (compileExactOne f used).bits := by
  let port := firstOccurrence f used
  have sound := firstOccurrence_sound f used
  obtain ⟨s,valid,_,_⟩ := (exactOne_iff_unique_coreSelection f port sound a).mp sat
  obtain ⟨rows,hr,hit⟩ := exactOneCycle_valid_low f hne port sound s valid
  have sel := (placed_selection_iff f port _).mpr ⟨(corePathWires f port).filter (fun t => t.1.chosen s),rows,selection_sublist.mpr List.filter_sublist,hr,rfl⟩
  obtain ⟨es,he,eq,_⟩ := exactOneCycle_complete_low f hne port _ sel hit
  exact ⟨_,selection_sublist.mpr ((selection_sublist.mp he).map positionWeight),eq⟩

/-- The Boolean source selection recorded by a selected physical wire list
is unique, including when a clause repeats the same variable. -/
theorem placed_wire_fields_inj {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (a b : CoreSelection n f.length)
    (eq : (((corePathWires f port).filter (fun t => t.1.chosen a)).map (placedWireEdge f port)) =
      (((corePathWires f port).filter (fun t => t.1.chosen b)).map (placedWireEdge f port))) : a = b := by
  let ts := corePathWires f port
  let key := fun (w : CoreWire n f.length) => positionWeight (placedWireEdge f port (w,true))
  have same (t : CoreWire n f.length × Bool) : positionWeight (placedWireEdge f port t) = key t.1 := by
    rcases t with ⟨w,d⟩
    cases d <;> simp [key,placedWireEdge,directedWire,positionWeight,Nat.add_comm]
  have nd := placedWireKeys_nodup f hne port sound
  have inj (x y : CoreWire n f.length × Bool) (hx : x ∈ ts) (hy : y ∈ ts)
      (he : placedWireEdge f port x = placedWireEdge f port y) : x = y := by
    have h := congrArg positionWeight he
    simp only [same] at h
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hy
    let ks := ts.map (fun t => key t.1)
    have hi' : i < ks.length := by simpa [ks] using hi
    have hj' : j < ks.length := by simpa [ks] using hj
    have ij := nd.eq_of_getElem_eq hi' hj' (by simpa [ks,ts] using h)
    subst j
    rfl
  have flags (w : CoreWire n f.length) : w.chosen a = w.chosen b := by
    obtain ⟨t,ht,tag⟩ := List.mem_map.mp (corePathWires_covers f port sound w)
    have read (s : CoreSelection n f.length) :
        placedWireEdge f port t ∈ ((ts.filter (fun u => u.1.chosen s)).map (placedWireEdge f port)) ↔
          w.chosen s = true := by
      constructor
      · intro present
        obtain ⟨u, hu, sameEdge⟩ := List.mem_map.mp present
        obtain ⟨hu, flag⟩ := List.mem_filter.mp hu
        have equal := inj u t hu ht sameEdge
        simpa [equal,tag] using flag
      · intro flag
        exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,tag ▸ flag⟩,rfl⟩
    apply Bool.eq_iff_iff.mpr
    rw [← read a,← read b]
    change _ ↔ placedWireEdge f port t ∈ (((corePathWires f port).filter _).map _)
    exact eq ▸ Iff.rfl
  cases a
  cases b
  congr 1
  all_goals funext v
  all_goals first | exact flags (.occurrence v) | exact flags (.internal v) | exact flags (.closing v)
                  | exact flags (.auxiliary v) | exact flags (.capFive v) | exact flags (.capSix v)

/-- Encoding a valid core admits a solution whose physical low projection
is exactly the requested Boolean wire selection and its identity rows. -/
theorem exactOneCycle_encode_core {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (s : CoreSelection n f.length) (valid : ValidCoreSelection f port s) :
    let p := exactOnePlacement f port
    let wires := ((corePathWires f port).filter (fun t => t.1.chosen s)).map (placedWireEdge f port)
    ∃ es rows, BlockSelection (exactOneCycle f port).edges es ∧ SelectedRows rows (p.low.identities.map pathBlockEdges) ∧
      (es.map positionWeight).sum = binaryValue (exactOneCycle f port).bits ∧
      lowEdges p.low.width es = wires ++ rows.flatten := by
  intro p wires
  obtain ⟨rows,hr,hit⟩ := exactOneCycle_valid_low f hne port sound s valid
  have sel := (placed_selection_iff f port _).mpr
    ⟨(corePathWires f port).filter (fun t => t.1.chosen s),rows,selection_sublist.mpr List.filter_sublist,hr,rfl⟩
  obtain ⟨es,he,eq,keep⟩ := exactOneCycle_complete_low f hne port _ sel hit
  refine ⟨es,rows,he,hr,eq,keep.trans ?_⟩
  have sub := selection_sublist.mp sel
  rw [← exactOneCycle_low_edges f hne port sound] at sub
  exact List.filter_eq_self.mpr (fun _ h => (List.mem_filter.mp (sub.subset h)).2)

/-- Every admissible decomposition of the same physical low list decodes
the same Boolean fields. Combined with encoding, this is the core round trip. -/
theorem exactOneCycle_low_core_unique {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (s t : CoreSelection n f.length) (rs rt : List (List (List Nat)))
    (hs : SelectedRows rs ((exactOnePlacement f port).low.identities.map pathBlockEdges))
    (ht : SelectedRows rt ((exactOnePlacement f port).low.identities.map pathBlockEdges))
    (same : (((corePathWires f port).filter (fun u => u.1.chosen s)).map (placedWireEdge f port)) ++ rs.flatten =
      (((corePathWires f port).filter (fun u => u.1.chosen t)).map (placedWireEdge f port)) ++ rt.flatten) :
    s = t := by
  let ws := (corePathWires f port).map (placedWireEdge f port)
  let ids := (exactOnePlacement f port).low.identities.flatMap pathBlockEdges
  have sub : (ws ++ ids).Sublist (exactOneCycle f port).edges := by
    rw [show ws ++ ids = _ from (placed_internal_edges f port).symm,← exactOneCycle_low_edges f hne port sound]
    exact List.filter_sublist
  have nd := (sub.map positionWeight).nodup (exactOneCycle_distinctWeights f port sound)
  have nd' : (ws ++ ids).Nodup := by
    apply List.Pairwise.imp _ (List.pairwise_map.mp nd)
    intro x y h eq
    exact h (congrArg positionWeight eq)
  have disj := (List.nodup_append.mp nd').2.2
  have splitRows (a : CoreSelection n f.length) (rows : List (List (List Nat)))
      (hr : SelectedRows rows ((exactOnePlacement f port).low.identities.map pathBlockEdges)) :
      let xs := ((corePathWires f port).filter (fun u => u.1.chosen a)).map (placedWireEdge f port)
      (xs ++ rows.flatten).filter ws.contains = xs := by
    intro xs
    have inside : xs.Sublist ws := List.filter_sublist.map _
    have rest : rows.flatten.Sublist ids := by
      simpa [ids,List.flatMap_def] using (select_rows _ _).mpr ⟨rows, hr,rfl⟩
    rw [List.filter_append,List.filter_eq_self.mpr (fun x hx => List.contains_iff_mem.mpr (inside.subset hx))]
    have empty : rows.flatten.filter ws.contains = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      simpa only [List.contains_iff_mem] using fun h => disj e h e (rest.subset he) rfl
    rw [empty,List.append_nil]
  apply placed_wire_fields_inj f hne port sound
  exact (splitRows s rs hs).symm.trans ((congrArg (List.filter ws.contains) same).trans (splitRows t rt ht))

end OpenNotebook
