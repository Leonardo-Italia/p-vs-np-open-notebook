import OpenNotebook.CanonicalCompletion

set_option autoImplicit false
set_option warningAsError true
namespace OpenNotebook

private theorem prefix_before_connector (layout : CarryLayout) (es : List (List Nat)) (w : Nat) (tag : Bool)
    (valid : HasCarrySegment (layout.columns es) false false)
    (fits : w + (connectorLayout tag).bits.length ≤ layout.bits.length)
    (bits : (layout.bits.drop w).take (connectorLayout tag).bits.length = (connectorLayout tag).bits)
    (forced : projectEdges w (connectorLayout tag).bits.length es = connectorSelection tag) :
    HasCarrySegment ((layout.columns es).take w) false false := by
  let cs := layout.columns es
  let k := (connectorLayout tag).bits.length
  have split : cs.take w ++ ((cs.drop w).take k ++ (cs.drop w).drop k) = cs := by
    rw [List.take_append_drop,List.take_append_drop]
  obtain ⟨mid, pre, suf⟩ := (hasCarrySegment_append_iff _ _ _ _).mp ((by rw [split]; exact valid) :
    HasCarrySegment (cs.take w ++ ((cs.drop w).take k ++ (cs.drop w).drop k)) false false)
  obtain ⟨last, window, _⟩ := (hasCarrySegment_append_iff _ _ _ _).mp suf
  change HasCarrySegment (((columnsOfPositions layout.bits es.flatten).drop w).take k) mid last at window
  rw [← projectEdges_columns _ _ _ _ fits,bits,forced] at window
  have allowed := ((connectorLayout_carry_iff tag false false _).mpr ⟨rfl,rfl,rfl⟩).1
  have zero := ((connectorLayout_carry_iff tag mid last _).mp ⟨allowed,window⟩).1
  exact zero ▸ pre

theorem exactOneCycle_low_carry {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (es : List (List Nat)) (allowed : BlockSelection (exactOneCycle f port).edges es)
    (hit : (es.map positionWeight).sum = binaryValue (exactOneCycle f port).bits) :
    HasCarrySegment (((exactOneCycle f port).columns es).take (exactOnePlacement f port).low.width) false false := by
  let p := exactOnePlacement f port
  let w := p.low.width
  let m := p.paths.tail.length
  have part : (p.paths.headD [] ++ p.paths.tail.flatten).Perm (List.range w) := by
    rw [flatten_headD_tail]; exact exactOnePlacement_partition f port sound
  have carry := (completedCycleLayout_weighted_iff w _ _ part es allowed).mp hit
  have forced := exactOneCycle_connectors_forced f hne port sound es allowed hit
  have odd := exactOnePlacement_odd_width f hne port
  change w % 2 = 1 at odd
  have fit (k : Nat) (hk : k ≤ 7) : w+k ≤ (exactOneCycle f port).bits.length := by
    change _ ≤ (alternatingBits (w+6*m+7) false).length
    rw [alternatingBits_length]; omega
  have window (k : Nat) (hk : k ≤ 7) :
      (((exactOneCycle f port).bits.drop w).take k) = alternatingBits k true :=
    alternatingBits_odd_window _ w k (by change _ ≤ w+6*m+7; omega) odd
  by_cases empty : m = 0
  · apply prefix_before_connector _ _ w true carry (fit 7 (by decide)) (window 7 (by decide))
    have h := forced.2
    change projectEdges (w+6*m) 7 es = _ at h
    change projectEdges w 7 es = _
    simpa [empty] using h
  · apply prefix_before_connector _ _ w false carry (fit 6 (by decide)) (window 6 (by decide))
    change projectEdges w 6 es = _
    simpa [w,p] using forced.1 0 (show 0 < m by omega)

theorem exactOneCycle_low_target {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (es : List (List Nat)) (allowed : BlockSelection (exactOneCycle f port).edges es)
    (hit : (es.map positionWeight).sum = binaryValue (exactOneCycle f port).bits) :
    let w := (exactOnePlacement f port).low.width
    ((lowEdges w es).map positionWeight).sum = binaryValue (alternatingBits w false) := by
  intro w
  let layout := exactOneCycle f port
  let bits := alternatingBits w false
  let low := lowEdges w es
  have width : bits.length = w := alternatingBits_length _ _
  have prefixBits : layout.bits.take w = bits := by
    change (alternatingBits (w + 6 * _ + 7) false).take w = _
    rw [Nat.add_assoc,alternatingBits_split,List.take_left' width]
  have whole (i : Nat) (hi : i < w) : i < layout.bits.length := by
    change i < (alternatingBits (w + 6 * _ + 7) false).length
    rw [alternatingBits_length]; omega
  have count (i : Nat) (hi : i < w) : es.flatten.count i = low.flatten.count i := by
    apply low_count_of_pair_side _ _ hi
    intro e he
    obtain ⟨a,b,rfl⟩ := cycle_edge_pair _ e ((selection_sublist.mp allowed).subset he)
    exact ⟨_,_,rfl,exactOneCycle_pair_side f hne port sound es allowed hit a b he⟩
  have equal : (layout.columns es).take w = columnsOfPositions bits low.flatten := by
    apply List.ext_getElem
    · simp only [List.length_take,CarryLayout.columns,columnsOfPositions_length,width]
      have len := congrArg List.length prefixBits
      simp only [List.length_take,width] at len
      exact len
    · intro i hl hr
      have hi : i < w := by simpa only [columnsOfPositions_length,width] using hr
      rw [List.getElem_take]
      change (columnsOfPositions layout.bits es.flatten)[i]'(by rw [columnsOfPositions_length]; exact whole i hi) = _
      rw [columnsOfPositions_getElem,columnsOfPositions_getElem,count i hi]
      congr 1
      have eq := congrArg (fun l : List Bool => l[i]?) prefixBits
      simpa [List.getElem?_take, hi, List.getElem?_eq_getElem (whole i hi),
        List.getElem?_eq_getElem (width ▸ hi)] using eq
  have carry := exactOneCycle_low_carry f hne port sound es allowed hit
  change HasCarrySegment ((layout.columns es).take w) false false at carry
  rw [equal] at carry
  have bounded := columnsOfPositions_bounded_sublist layout.bits (selectedPositions_sublist allowed)
    (exactOneCycle_fits f port sound).bounded
  have bound (c : Column) (hc : c ∈ columnsOfPositions bits low.flatten) : c.selected ≤ 2 :=
    bounded c (List.mem_of_mem_take (equal ▸ hc))
  have balance := (hasCarrySegment_iff _ _ _ bound).mp carry
  have fit (i : Nat) (hi : i ∈ low.flatten) : i < bits.length := by
    obtain ⟨e,he,mem⟩ := List.mem_flatten.mp hi
    exact width ▸ (of_decide_eq_true ((List.all_eq_true.mp (List.mem_filter.mp he).2) i mem))
  simpa only [selectedValue_columnsOfPositions _ _ fit, targetValue_columnsOfPositions,positionWeight_flatten,
    Bool.toNat_false,Nat.mul_zero,Nat.add_zero] using balance

/-- Return relative identity rows to the bit coordinates of an alignment. -/
def placeIdentityRows : Nat → List AlignmentPiece → List (List (List Nat)) → List (List (List Nat))
  | off, .original _ :: rest, rows => placeIdentityRows (off+1) rest rows
  | off, .identity start :: rest, row :: rows =>
    liftedRow off row :: placeIdentityRows (off+(identityPath start).length) rest rows
  | _, _, _ => []

private theorem selected_append (a b : List Column) :
    selectedValue (a ++ b) = selectedValue a + 2^a.length * selectedValue b := by
  induction a with
  | nil => simp [selectedValue]
  | cons c a ih =>
    simp [selectedValue,ih,Nat.pow_succ,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.add_assoc]

/-- Any admissible physical identity selection has a local materialization.
The weighted invariant also accounts for all original columns. -/
theorem rebase_selected_rows (cs : List Column) (prev : Bool) (off : Nat) (rs : List (List (List Nat)))
    (allowed : SelectedRows rs ((placeAligned prev off (cs.map Column.target)).identities.map pathBlockEdges)) :
    let p := placeAligned prev off (cs.map Column.target)
    ∃ localRows cols, MaterializedAlignment (alignColumns prev cs) localRows cols ∧
      placeIdentityRows off (alignColumns prev cs) localRows = rs ∧
      placedValue p.original cs + (rs.flatten.map positionWeight).sum = 2^off * selectedValue cols := by
  induction cs generalizing prev off rs with
  | nil => cases allowed; exact ⟨[],[],.nil,rfl,by simp [selectedValue,placedValue]⟩
  | cons c cs ih =>
    by_cases same : c.target = prev
    · let start := !prev
      let k := (identityPath start).length
      simp only [List.map_cons,placeAligned,same,ite_true] at allowed
      cases allowed with
      | cons hr ht =>
        rename_i row rows
        obtain ⟨lr,cols,mat,loc,total⟩ := ih prev (off+k+1) rows ht
        have shifted : row.Sublist (((identityLayout start).edges).map (List.map (off + ·))) := by
          cases prev <;> exact hr
        obtain ⟨r,sub,rfl⟩ := List.sublist_map_iff.mp shifted
        let idCols := (identityLayout start).columns r
        have iv : selectedValue idCols = (r.map positionWeight).sum := by
          apply Eq.trans (selectedValue_columnsOfPositions _ _ (fun x hx =>
            (identityLayout_fits start).inBounds x ((selectedPositions_sublist (selection_sublist.mpr sub)).subset hx)))
          exact positionWeight_flatten r
        have len : idCols.length = k := by
          change (columnsOfPositions _ _).length = _
          rw [columnsOfPositions_length]
          cases prev <;> rfl
        simp only [alignColumns,same,ite_true]
        refine ⟨r :: lr,idCols ++ c :: cols,.insert _ _ (selection_sublist.mpr sub) (.keep c mat),?_,?_⟩
        · exact congrArg (List.cons (liftedRow off r)) loc
        · simp only [List.map_cons,placeAligned,same,ite_true,List.flatten_cons,List.map_append,List.sum_append,
            selected_append,len,selectedValue]
          change 2^(off+k)*c.selected + placedValue _ cs + (((liftedRow off r).map positionWeight).sum +
            (rows.flatten.map positionWeight).sum) = _
          rw [lifted_sum,iv]
          change placedValue (placeAligned prev (off+k+1) (cs.map Column.target)).original cs + _ = 2^(off+k+1)*selectedValue cols at total
          simp only [Nat.pow_add,Nat.pow_one,Nat.mul_add,← Nat.mul_assoc] at total ⊢
          rw [← total]
          ac_rfl
    · simp only [List.map_cons,placeAligned,same,ite_false] at allowed
      obtain ⟨lr,cols,mat,loc,total⟩ := ih c.target (off+1) rs allowed
      simp only [alignColumns,Ne.symm same,ite_false]
      refine ⟨lr,c :: cols,.keep c mat,loc,?_⟩
      simp only [List.map_cons,placeAligned,same,ite_false]
      change 2^off*c.selected + placedValue _ cs + _ = 2^off*(c.selected + 2*selectedValue cols)
      simp only [Nat.pow_add,Nat.pow_one,Nat.mul_add,← Nat.mul_assoc] at total ⊢
      omega

private theorem materialized_bounded {pieces : List AlignmentPiece} {rs : List (List (List Nat))}
    {cs : List Column} (m : MaterializedAlignment pieces rs cs)
    (bound : ∀ c ∈ originalColumns pieces, c.selected ≤ 2) : ∀ c ∈ cs, c.selected ≤ 2 := by
  induction m with
  | nil => simp
  | keep c _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact bound _ List.mem_cons_self
    · exact ih (fun y hy => bound y (List.mem_cons_of_mem _ hy)) x h
  | insert start r allowed _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with left | right
    · exact columnsOfPositions_bounded_sublist _ (selectedPositions_sublist allowed)
        (identityLayout_fits start).bounded x left
    · exact ih bound x right

private theorem target_binary (cs : List Column) : targetValue cs = binaryValue (cs.map Column.target) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [targetValue,binaryValue,ih]

def physicalWires {n : Nat} (f : ExactOneFormula n) (port : Fin n → Occurrence f.length)
    (s : CoreSelection n f.length) :=
  ((corePathWires f port).filter (fun t => t.1.chosen s)).map (placedWireEdge f port)

/-- Starting with any admissible decomposition of a numerical solution, recover
its actual relative identity selections and a zero-boundary global low carry. -/
theorem exactOneCycle_materialize {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (es : List (List Nat)) (allowed : BlockSelection (exactOneCycle f port).edges es)
    (hit : (es.map positionWeight).sum = binaryValue (exactOneCycle f port).bits)
    (s : CoreSelection n f.length) (rs : List (List (List Nat)))
    (rows : SelectedRows rs ((exactOnePlacement f port).low.identities.map pathBlockEdges))
    (read : lowEdges (exactOnePlacement f port).low.width es = physicalWires f port s ++ rs.flatten) :
    let pieces := alignColumns true (coreSelectedColumns f port s)
    ∃ lr cols, MaterializedAlignment pieces lr cols ∧ placeIdentityRows 0 pieces lr = rs ∧
      HasCarrySegment cols false false := by
  intro pieces
  let orig := coreSelectedColumns f port s
  have bits : orig.map Column.target = (coreVertices f port).map CoreVertex.target := by
    simp only [orig,← coreVertices_columns f port sound,List.map_map,Function.comp_def,CoreVertex.column_target]
  obtain ⟨lr,cs,m,loc,total⟩ := rebase_selected_rows orig true 0 rs (by rw [bits]; exact rows)
  refine ⟨lr,cs,m,loc,?_⟩
  have cap : ∀ c ∈ originalColumns (alignColumns true orig), c.selected ≤ 2 := by
    rw [originalColumns_align]
    intro c hc
    rw [show orig = _ from (coreVertices_columns f port sound s).symm] at hc
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    have bound (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
    have pair (a b : Bool) : a.toNat + b.toNat ≤ 2 := Nat.add_le_add (bound a) (bound b)
    cases x <;> simp only [CoreVertex.column,zeroSeparator] <;>
      first | exact pair _ _ | exact Nat.le_trans (bound _) (by decide) | decide |
        (split <;> first | exact pair _ _ | simpa using Nat.le_trans (bound _) (by decide : 1 ≤ 2))
  apply (hasCarrySegment_iff _ _ _ (materialized_bounded m cap)).mpr
  have width := placeAligned_width_eq true 0 orig
  have alt := alignmentTargets_alternate true orig
  dsimp only at alt
  rw [← width,bits] at alt
  rw [bits] at total
  have low := exactOneCycle_low_target f hne port sound es allowed hit
  dsimp only at low
  rw [read,List.map_append,List.sum_append] at low
  change ((physicalWires f port s).map positionWeight).sum + _ = _ at low
  rw [show ((physicalWires f port s).map positionWeight).sum = _ from wire_value f hne port sound s] at low
  rw [target_binary,materializedAlignment_targets m,alt]
  simp only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.one_mul] at total ⊢
  exact total.symm.trans low

theorem exactOneCycle_decode_valid {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (es : List (List Nat)) (allowed : BlockSelection (exactOneCycle f port).edges es)
    (hit : (es.map positionWeight).sum = binaryValue (exactOneCycle f port).bits) :
    ∃ s rs, ValidCoreSelection f port s ∧ SelectedRows rs ((exactOnePlacement f port).low.identities.map pathBlockEdges) ∧
      lowEdges (exactOnePlacement f port).low.width es = physicalWires f port s ++ rs.flatten := by
  obtain ⟨ws,rs,hw,hr,eq,_⟩ := exactOneCycle_read_low f hne port sound es allowed hit
  obtain ⟨s,hs⟩ := exactOneCycle_wire_readback f hne port sound ws hw
  have read : lowEdges (exactOnePlacement f port).low.width es = physicalWires f port s ++ rs.flatten := by simpa only [physicalWires,hs] using eq
  obtain ⟨_,_,m,_,carry⟩ := exactOneCycle_materialize f hne port sound es allowed hit s rs hr read
  have erased := materializedAlignment_erases m false false carry
  rw [originalColumns_align] at erased
  exact ⟨s,rs,(coreSelectedColumns_carry_iff f port s).mp erased,hr,read⟩

private theorem project_pair_inj (off k a b c d i j : Nat)
    (h : projectEdge off k [a,b] = some [i,j]) (h' : projectEdge off k [c,d] = some [i,j]) :
    [a,b] = [c,d] := by
  have restore (x y : Nat) (hx : projectEdge off k [x,y] = some [i,j]) :
      x = off+i ∧ y = off+j := by
    by_cases first : off ≤ x ∧ x < off+k <;> by_cases second : off ≤ y ∧ y < off+k <;>
      simp [projectEdge,rebasedEndpoint,first,second] at hx
    omega
  obtain ⟨ha,hb⟩ := restore a b h
  obtain ⟨hc,hd⟩ := restore c d h'
  simp [ha,hb,hc,hd]

theorem exactOneCycle_solution_eq_of_low {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (port : Fin n → Occurrence f.length) (sound : ∀ v, occurrenceVariable f (port v) = v)
    (xs ys : List (List Nat)) (hx : BlockSelection (exactOneCycle f port).edges xs)
    (hy : BlockSelection (exactOneCycle f port).edges ys)
    (vx : (xs.map positionWeight).sum = binaryValue (exactOneCycle f port).bits)
    (vy : (ys.map positionWeight).sum = binaryValue (exactOneCycle f port).bits)
    (low : lowEdges (exactOnePlacement f port).low.width xs = lowEdges (exactOnePlacement f port).low.width ys) :
    xs = ys := by
  let p := exactOnePlacement f port
  let w := p.low.width
  let m := p.paths.tail.length
  have transfer (xs ys : List (List Nat)) (hx : BlockSelection (exactOneCycle f port).edges xs)
      (hy : BlockSelection (exactOneCycle f port).edges ys)
      (vx : (xs.map positionWeight).sum = binaryValue (exactOneCycle f port).bits)
      (vy : (ys.map positionWeight).sum = binaryValue (exactOneCycle f port).bits)
      (low : lowEdges w xs = lowEdges w ys) : xs ⊆ ys := by
    intro e he
    have member := (selection_sublist.mp hx).subset he
    obtain ⟨a,b,rfl⟩ := cycle_edge_pair _ e member
    by_cases lo : a < w
    · have lb := (exactOneCycle_pair_side f hne port sound xs hx vx a b he).mp lo
      have h : [a,b] ∈ lowEdges w xs := List.mem_filter.mpr ⟨he,by simp [lo,lb,w,p] at *⟩
      rw [low] at h
      exact (List.mem_filter.mp h).1
    · have bound := (exactOneCycle_fits f port sound).inBounds a
          (List.mem_flatten.mpr ⟨_,member,List.mem_cons_self⟩)
      change a < (alternatingBits (w+6*m+7) false).length at bound
      rw [alternatingBits_length] at bound
      have fx := exactOneCycle_connectors_forced f hne port sound xs hx vx
      have fy := exactOneCycle_connectors_forced f hne port sound ys hy vy
      obtain ⟨off,k,tag,ina,xx,yy⟩ : ∃ off k tag, (off ≤ a ∧ a < off+k) ∧
          projectEdges off k xs = connectorSelection tag ∧ projectEdges off k ys = connectorSelection tag := by
        by_cases early : a < w+6*m
        · let j := (a-w)/6
          have hj : j < m := by dsimp [j]; omega
          exact ⟨w+6*j,6,false,by dsimp [j]; omega,fx.1 j hj,fy.1 j hj⟩
        · exact ⟨w+6*m,7,true,by omega,fx.2,fy.2⟩
      have inside : off ≤ b ∧ b < off+k := by
        by_cases h : off ≤ b ∧ b < off+k
        · exact h
        · have bad : [a-off] ∈ projectEdges off k xs := List.mem_filterMap.mpr
                ⟨_,he,by simp [projectEdge,rebasedEndpoint,ina,h]⟩
          rw [xx] at bad
          cases tag <;> simp [connectorSelection] at bad
      have here : projectEdge off k [a,b] = some [a-off,b-off] := by simp [projectEdge,rebasedEndpoint,ina,inside]
      have seen : [a-off,b-off] ∈ projectEdges off k xs := List.mem_filterMap.mpr ⟨_,he,here⟩
      rw [xx,← yy] at seen
      obtain ⟨other,ho,eq⟩ := List.mem_filterMap.mp seen
      obtain ⟨c,d,rfl⟩ := cycle_edge_pair _ other ((selection_sublist.mp hy).subset ho)
      exact (project_pair_inj _ _ _ _ _ _ _ _ here eq) ▸ ho
  have xy := transfer xs ys hx hy vx vy low
  have yx := transfer ys xs hy hx vy vx low.symm
  have nd := exactOneCycle_distinctWeights f port sound
  rw [← recover_filter positionWeight hx nd,← recover_filter positionWeight hy nd]
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  exact ⟨fun h => List.map_subset _ xy h,fun h => List.map_subset _ yx h⟩

abbrev SatisfyingAssignments {n : Nat} (f : ExactOneFormula n) :=
  {a : Fin n → Bool // ExactOneSatisfied f a}

abbrev NumericalSolutions (layout : CarryLayout) :=
  {ws : List Nat // BlockSelection (layout.edges.map positionWeight) ws ∧ ws.sum = binaryValue layout.bits}

/-- The given weights select exactly these original wire fields and physical
identity rows. Weight lists use the order of the emitted distinct weights. -/
def AssignmentRealized {n : Nat} (f : ExactOneFormula n) (port : Fin n → Occurrence f.length)
    (a : Fin n → Bool) (ws : List Nat) : Prop :=
  ∃ es rs, BlockSelection (exactOneCycle f port).edges es ∧ es.map positionWeight = ws ∧
    SelectedRows rs ((exactOnePlacement f port).low.identities.map pathBlockEdges) ∧
    lowEdges (exactOnePlacement f port).low.width es =
      physicalWires f port (extendCoreSelection f a) ++ rs.flatten

theorem compileExactOne_parsimonious {n : Nat} (f : ExactOneFormula n) (hne : f ≠ [])
    (used : ∀ v, ∃ p, occurrenceVariable f p = v) :
    ∃ (encode : SatisfyingAssignments f → NumericalSolutions (compileExactOne f used))
      (decode : NumericalSolutions (compileExactOne f used) → SatisfyingAssignments f),
      (∀ a, AssignmentRealized f (firstOccurrence f used) a.val (encode a).val) ∧
      (∀ a, decode (encode a) = a) ∧ (∀ ws, encode (decode ws) = ws) := by
  let port := firstOccurrence f used
  have sound := firstOccurrence_sound f used
  let A := SatisfyingAssignments f
  let W := NumericalSolutions (compileExactOne f used)
  let R := fun (a : A) (ws : W) => AssignmentRealized f port a.val ws.val
  have forward (a : A) : ∃ ws : W, R a ws := by
    obtain ⟨es,rs,he,hr,hit,low⟩ := exactOneCycle_encode_core f hne port sound _
      (validCoreSelection_extends f port sound a.val a.property)
    exact ⟨⟨es.map positionWeight, selection_sublist.mpr ((selection_sublist.mp he).map _),hit⟩,
      es,rs,he,rfl,hr,low⟩
  have backward (ws : W) : ∃ a : A, R a ws := by
    obtain ⟨es,sub,eq⟩ := List.sublist_map_iff.mp (selection_sublist.mp ws.property.1)
    have allowed := selection_sublist.mpr sub
    have hit := eq ▸ ws.property.2
    obtain ⟨s,rs,valid,hr,low⟩ := exactOneCycle_decode_valid f hne port sound es allowed hit
    obtain ⟨sat,ext⟩ := validCoreSelection_extracts f port s valid
    exact ⟨⟨s.internal,sat⟩,es,rs,allowed,eq.symm,hr,by rw [← ext]; exact low⟩
  have uniqueA (ws : W) (a b : A) (ha : R a ws) (hb : R b ws) : a = b := by
    obtain ⟨xs,rs,hx,wx,hr,lx⟩ := ha
    obtain ⟨ys,rt,hy,wy,ht,ly⟩ := hb
    have nd := exactOneCycle_distinctWeights f port sound
    have eq : xs = ys := (recover_filter positionWeight hx nd).symm.trans (by
      rw [wx,← wy]; exact recover_filter positionWeight hy nd)
    subst ys
    have same := exactOneCycle_low_core_unique f hne port sound _ _ rs rt hr ht (lx.symm.trans ly)
    exact Subtype.ext (congrArg CoreSelection.internal same)
  have uniqueW (a : A) (wx wy : W) (hx : R a wx) (hy : R a wy) : wx = wy := by
    obtain ⟨xs,rs,ax,ex,rx,lx⟩ := hx
    obtain ⟨ys,rt,ay,ey,ry,ly⟩ := hy
    have vx := ex ▸ wx.property.2
    have vy := ey ▸ wy.property.2
    obtain ⟨lr,_,mx,px,cx⟩ := exactOneCycle_materialize f hne port sound xs ax vx _ rs rx lx
    obtain ⟨lt,_,my,py,cy⟩ := exactOneCycle_materialize f hne port sound ys ay vy _ rt ry ly
    have localEq := (materializedAlignment_unique mx my false false cx cy).1
    have rowEq : rs = rt := px.symm.trans (localEq ▸ py)
    have eq := exactOneCycle_solution_eq_of_low f hne port sound xs ys ax ay vx vy
      (lx.trans (rowEq ▸ ly.symm))
    exact Subtype.ext (ex.symm.trans ((congrArg (List.map positionWeight) eq).trans ey))
  let encode := fun a => Classical.choose (forward a)
  let decode := fun ws => Classical.choose (backward ws)
  have en (a : A) : R a (encode a) := Classical.choose_spec (forward a)
  have de (ws : W) : R (decode ws) ws := Classical.choose_spec (backward ws)
  exact ⟨encode,decode,en,fun a => uniqueA _ _ _ (de _) (en a),fun ws => uniqueW _ _ _ (en _) (de ws)⟩

end OpenNotebook
