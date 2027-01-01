import OpenNotebook.InsertionChains

set_option autoImplicit false
set_option warningAsError true

/-!
# Carries at the other gaps through an insertion

The constructions of Notes 09–11 start from an instance with prescribed binary carries at some
numerical gaps, realize each prescription by a pin, and route selection edges through crossings.
To compose them, the carries at the other gaps must survive each insertion.

* `insert_carry`: on every solution of the inserted instance, the carry across an old gap `h`
  equals the carry across its image `shiftGap g n h`. The two terminal bits agree.
* `insert_constrained`: the insertion theorem with prescribed carries at any list of gaps.
* `constrainedCount_perm`: reordering the edges changes no count with prescribed carries.
* `CarryChain` and `carryChain_count`: any sequence of transparent insertions and pins, each at
  any edge and any gap, turns the count with prescribed carries into the plain count of the
  final instance. Each pin realizes one prescription.
-/

namespace OpenNotebook

namespace Instances

/-! ## Gaps after an insertion -/

/-- The old gap `h` after inserting `n` columns at the gap `g`. The gap `g` itself stays below
the block. -/
def shiftGap (g n h : Nat) : Nat := if h ≤ g then h else h + n

/-- The part of `2^u` between the gaps `g` and `h`, in units of `2^g`. -/
def midPart (g h u : Nat) : Nat := if g ≤ u ∧ u < h then 2 ^ (u - g) else 0

def midWeight (g h : Nat) (e : Nat × Nat) : Nat := midPart g h e.1 + midPart g h e.2

theorem lowPart_split (g h u : Nat) (hgh : g ≤ h) :
    lowPart h u = lowPart g u + 2 ^ g * midPart g h u := by
  unfold lowPart midPart
  by_cases h1 : u < g
  · rw [ite_eq_right (show ¬ (g ≤ u ∧ u < h) by omega)]
    simp only [h1, show u < h by omega, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
  · by_cases h2 : u < h
    · rw [ite_eq_left (show g ≤ u ∧ u < h from ⟨by omega, h2⟩)]
      simp only [h1, h2, ↓reduceIte, Nat.zero_add]
      rw [← Nat.pow_add]
      congr 1
      omega
    · rw [ite_eq_right (show ¬ (g ≤ u ∧ u < h) by omega)]
      simp only [h1, h2, ↓reduceIte, Nat.mul_zero, Nat.add_zero]

theorem lowPart_shift_high (g n h u : Nat) (hgh : g ≤ h) :
    lowPart (h + n) (shiftCol g n u) = lowPart g u + 2 ^ (g + n) * midPart g h u := by
  unfold lowPart shiftCol midPart
  by_cases h1 : u < g
  · rw [ite_eq_right (show ¬ (g ≤ u ∧ u < h) by omega)]
    simp only [h1, ↓reduceIte, show u < h + n by omega, Nat.mul_zero, Nat.add_zero]
  · by_cases h2 : u < h
    · rw [ite_eq_left (show g ≤ u ∧ u < h from ⟨by omega, h2⟩)]
      simp only [h1, ↓reduceIte, show u + n < h + n by omega, Nat.zero_add]
      rw [← Nat.pow_add]
      congr 1
      omega
    · rw [ite_eq_right (show ¬ (g ≤ u ∧ u < h) by omega)]
      simp only [h1, ↓reduceIte, show ¬ u + n < h + n by omega, Nat.mul_zero, Nat.add_zero]

theorem lowPart_shift_low (g n h u : Nat) (hhg : h ≤ g) :
    lowPart h (shiftCol g n u) = lowPart h u := by
  unfold lowPart shiftCol
  by_cases h1 : u < g
  · simp only [h1, ↓reduceIte]
  · have h2 : ¬ u + n < h := by omega
    have h3 : ¬ u < h := by omega
    simp only [h1, h2, h3, ↓reduceIte]

theorem lowPart_block_low (g h j : Nat) (hhg : h ≤ g) : lowPart h (g + j) = 0 := by
  unfold lowPart
  have : ¬ g + j < h := by omega
  simp only [this, ↓reduceIte]

theorem lowPart_block_high (g n h j : Nat) (hgh : g ≤ h) (hj : j < n) :
    lowPart (h + n) (g + j) = 2 ^ g * 2 ^ j := by
  unfold lowPart
  have : g + j < h + n := by omega
  simp only [this, ↓reduceIte, Nat.pow_add]

/-! ## Low sums of the inserted instance -/

theorem selectedSum_zero {α : Type} (x : List Bool) (l : List α) :
    selectedSum x (l.map (fun _ => 0)) = 0 := by
  induction l generalizing x with
  | nil => simp [selectedSum]
  | cons e l ih =>
    cases x with
    | nil => simp [selectedSum]
    | cons b x => rw [List.map_cons, selectedSum_cons, ih x, Nat.mul_zero]

theorem internal_low_zero (g h : Nat) (p : List Nat) (hhg : h ≤ g) :
    (internalEdges g p).map (lowWeight h) = (internalEdges g p).map (fun _ => 0) := by
  rw [internalEdges_eq, List.map_map, List.map_map]
  apply List.map_congr_left
  intro e _
  show lowWeight h (g + e.1, g + e.2) = 0
  unfold lowWeight
  rw [lowPart_block_low g h _ hhg, lowPart_block_low g h _ hhg]

theorem internal_low_high (g n h : Nat) (p : List Nat) (hgh : g ≤ h) (hp : ∀ v ∈ p, v < n) :
    (internalEdges g p).map (lowWeight (h + n)) = (internalEdges g p).map edgeWeight := by
  rw [internalEdges_eq, List.map_map, List.map_map]
  apply List.map_congr_left
  intro ⟨u, v⟩ he
  have hz : internalPairs p = p.zip p.tail := rfl
  rw [hz] at he
  obtain ⟨hu, hv⟩ := List.of_mem_zip he
  show lowWeight (h + n) (g + u, g + v) = edgeWeight (g + u, g + v)
  unfold lowWeight edgeWeight
  rw [lowPart_block_high g n h u hgh (hp u hu),
    lowPart_block_high g n h v hgh (hp v (List.mem_of_mem_tail hv)), Nat.pow_add, Nat.pow_add]

/-- Below an old gap at or under the block, the inserted instance has the old low sum. -/
theorem insert_low_le (g h p₀ : Nat) (prest : List Nat) (a b : Nat) (rest : List (Nat × Nat))
    (q₀ qₙ : Bool) (xr y : List Bool) (hhg : h ≤ g) (hxr : xr.length = rest.length) :
    selectedSum (q₀ :: qₙ :: (xr ++ y))
        ((insertEdges g (p₀ :: prest) a b rest).map (lowWeight h)) =
      selectedSum xr (rest.map (lowWeight h)) + q₀.toNat * lowPart h a +
        qₙ.toNat * lowPart h b := by
  unfold insertEdges
  simp only [List.map_cons, List.map_append, selectedSum_cons]
  rw [selectedSum_append xr y _ _ (by simp [hxr]), internal_low_zero g h _ hhg,
    selectedSum_zero]
  have hs : (rest.map (shiftEdge g (p₀ :: prest).length)).map (lowWeight h) =
      rest.map (lowWeight h) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e _
    show lowWeight h (shiftEdge _ _ e) = _
    unfold lowWeight shiftEdge
    rw [lowPart_shift_low g _ h _ hhg, lowPart_shift_low g _ h _ hhg]
  rw [hs]
  have t1 : lowWeight h (shiftCol g (p₀ :: prest).length a, g + (p₀ :: prest).headD 0) =
      lowPart h a := by
    unfold lowWeight
    rw [lowPart_shift_low g _ h _ hhg, lowPart_block_low g h _ hhg, Nat.add_zero]
  have t2 : lowWeight h (g + (p₀ :: prest).getLastD 0, shiftCol g (p₀ :: prest).length b) =
      lowPart h b := by
    unfold lowWeight
    rw [lowPart_shift_low g _ h _ hhg, lowPart_block_low g h _ hhg, Nat.zero_add]
  rw [t1, t2]
  omega

/-- Below the image of an old gap above the block, the inserted low sum is the old low sum with
the block's internal sum inserted. -/
theorem insert_low_high (g h p₀ : Nat) (prest : List Nat) (a b : Nat) (rest : List (Nat × Nat))
    (q₀ qₙ : Bool) (xr y : List Bool) (hgh : g ≤ h)
    (hpb : ∀ v ∈ p₀ :: prest, v < prest.length + 1)
    (hxr : xr.length = rest.length) (hy : y.length = prest.length) :
    selectedSum (q₀ :: qₙ :: (xr ++ y))
        ((insertEdges g (p₀ :: prest) a b rest).map (lowWeight (h + (prest.length + 1)))) =
      (selectedSum xr (rest.map (lowWeight g)) + q₀.toNat * lowPart g a +
          qₙ.toNat * lowPart g b) +
        2 ^ g * (portSum (p₀ :: prest) (q₀ :: (y ++ [qₙ])) +
          2 ^ (prest.length + 1) * (selectedSum xr (rest.map (midWeight g h)) +
            q₀.toNat * midPart g h a + qₙ.toNat * midPart g h b)) := by
  unfold insertEdges
  simp only [List.map_cons, List.map_append, selectedSum_cons, List.length_cons]
  rw [selectedSum_append xr y _ _ (by simp [hxr]), portSum_eq p₀ prest y q₀ qₙ hy,
    internal_low_high g (prest.length + 1) h _ hgh hpb, internal_weights, selectedSum_mul_const]
  have hs : (rest.map (shiftEdge g (prest.length + 1))).map
        (lowWeight (h + (prest.length + 1))) =
      rest.map (fun e => lowWeight g e + 2 ^ (g + (prest.length + 1)) * midWeight g h e) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e _
    show lowWeight _ (shiftEdge _ _ e) = _
    unfold lowWeight shiftEdge midWeight
    rw [lowPart_shift_high g _ h _ hgh, lowPart_shift_high g _ h _ hgh, Nat.mul_add]
    omega
  rw [hs, selectedSum_map_add, selectedSum_map_mul]
  have hlast : (p₀ :: prest).getLastD 0 < prest.length + 1 := by
    rw [List.getLastD_cons]
    exact hpb _ List.getLastD_mem_cons
  have t1 : lowWeight (h + (prest.length + 1))
      (shiftCol g (prest.length + 1) a, g + (p₀ :: prest).headD 0) =
      lowPart g a + 2 ^ (g + (prest.length + 1)) * midPart g h a + 2 ^ g * 2 ^ p₀ := by
    show lowPart _ (shiftCol g _ a) + lowPart _ (g + p₀) = _
    rw [lowPart_shift_high g _ h _ hgh,
      lowPart_block_high g _ h _ hgh (hpb p₀ List.mem_cons_self)]
  have t2 : lowWeight (h + (prest.length + 1))
      (g + (p₀ :: prest).getLastD 0, shiftCol g (prest.length + 1) b) =
      2 ^ g * 2 ^ (p₀ :: prest).getLastD 0 + (lowPart g b +
        2 ^ (g + (prest.length + 1)) * midPart g h b) := by
    show lowPart _ (g + (p₀ :: prest).getLastD 0) + lowPart _ (shiftCol g _ b) = _
    rw [lowPart_shift_high g _ h _ hgh, lowPart_block_high g _ h _ hgh hlast]
  rw [t1, t2]
  simp only [Nat.pow_add]
  generalize selectedSum xr (rest.map (lowWeight g)) = Lr
  generalize selectedSum xr (rest.map (midWeight g h)) = Mr
  generalize selectedSum y (pathWeights (p₀ :: prest)) = Y
  generalize 2 ^ g = X
  generalize 2 ^ prest.length = Z
  grind

/-- The old low sum below a gap `h ≥ g`. -/
theorem old_low_high (g h a b : Nat) (rest : List (Nat × Nat)) (xe : Bool) (xr : List Bool)
    (hgh : g ≤ h) :
    selectedSum (xe :: xr) (((a, b) :: rest).map (lowWeight h)) =
      (selectedSum xr (rest.map (lowWeight g)) + xe.toNat * lowPart g a +
          xe.toNat * lowPart g b) +
        2 ^ g * (selectedSum xr (rest.map (midWeight g h)) + xe.toNat * midPart g h a +
          xe.toNat * midPart g h b) := by
  rw [List.map_cons, selectedSum_cons]
  have hs : rest.map (lowWeight h) =
      rest.map (fun e => lowWeight g e + 2 ^ g * midWeight g h e) :=
    List.map_congr_left (fun e _ => by
      unfold lowWeight midWeight
      rw [lowPart_split g h _ hgh, lowPart_split g h _ hgh, Nat.mul_add]
      omega)
  rw [hs, selectedSum_map_add, selectedSum_map_mul]
  have t : lowWeight h (a, b) =
      lowPart g a + lowPart g b + 2 ^ g * (midPart g h a + midPart g h b) := by
    show lowPart h a + lowPart h b = _
    rw [lowPart_split g h a hgh, lowPart_split g h b hgh, Nat.mul_add]
    omega
  rw [t]
  generalize selectedSum xr (rest.map (lowWeight g)) = Lr
  generalize selectedSum xr (rest.map (midWeight g h)) = Mr
  generalize 2 ^ g = X
  grind

/-! ## The carry survives -/

theorem carry_compare (X R K m : Nat) (hR : R < X) : X * m ≤ R + X * K ↔ m ≤ K := by
  constructor
  · intro h
    rcases Nat.lt_or_ge K m with hlt | hge
    · exfalso
      have := Nat.mul_le_mul_left X hlt
      rw [Nat.mul_succ] at this
      omega
    · exact hge
  · intro h
    have := Nat.mul_le_mul_left X h
    omega

theorem solution_split (g n A B TL TH U P : Nat) (hA : A < 2 ^ (g + 1)) (hTL : TL < 2 ^ g)
    (hU : U < 2 ^ n) (hP : P + 1 < 2 ^ (n + 1))
    (h : A + 2 ^ g * (P + 2 ^ n * B) = TL + 2 ^ g * (U + 2 ^ n * TH)) :
    ∃ c d : Bool, A = TL + 2 ^ g * c.toNat ∧ c.toNat + P = U + 2 ^ n * d.toNat ∧
      d.toNat + B = TH := by
  obtain ⟨c, h1, h2⟩ := (split_gap g A (P + 2 ^ n * B) TL (U + 2 ^ n * TH) hTL hA).mp h
  have h2' : (c.toNat + P) + 2 ^ n * B = U + 2 ^ n * TH := by omega
  have hc : c.toNat + P < 2 ^ (n + 1) := by
    cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  obtain ⟨d, h3, h4⟩ := (split_gap n (c.toNat + P) B U TH hU hc).mp h2'
  exact ⟨c, d, h1, h3, h4⟩

/-- **The carries survive an insertion.** On a solution of the inserted instance the two
terminal bits agree, and the carry across the image of any old gap is the old carry. -/
theorem insert_carry (g p₀ : Nat) (prest : List Nat) (U : Nat) (allow : Bool → Bool)
    (a b : Nat) (rest : List (Nat × Nat)) (T : Nat)
    (hp : (p₀ :: prest).Perm (List.range (prest.length + 1)))
    (hU : U < 2 ^ (prest.length + 1)) (hlow : lowTotal g ((a, b) :: rest) < 2 ^ (g + 1))
    (hblock : ∀ c d l r : Bool,
      blockCount (p₀ :: prest) U c d l r = if d = c ∧ r = l ∧ allow c = true then 1 else 0)
    (h : Nat) (q₀ qₙ : Bool) (xr y : List Bool) (hxr : xr.length = rest.length)
    (hy : y.length = prest.length)
    (hsol : selectedSum (q₀ :: qₙ :: (xr ++ y))
        ((insertEdges g (p₀ :: prest) a b rest).map edgeWeight) =
      insertTarget g (prest.length + 1) U T) :
    qₙ = q₀ ∧ gapCarry (shiftGap g (prest.length + 1) h) (insertEdges g (p₀ :: prest) a b rest)
        (q₀ :: qₙ :: (xr ++ y)) = gapCarry h ((a, b) :: rest) (q₀ :: xr) := by
  have hX : 0 < 2 ^ g := Nat.pow_pos (by decide)
  have hTL : T % 2 ^ g < 2 ^ g := Nat.mod_lt _ hX
  rw [lowTotal_cons, lowTotal_eq] at hlow
  rw [insert_sum g p₀ prest a b rest q₀ qₙ xr y hxr hy] at hsol
  unfold insertTarget at hsol
  have hA : selectedSum xr (rest.map (lowWeight g)) + q₀.toNat * lowPart g a +
      qₙ.toNat * lowPart g b < 2 ^ (g + 1) := by
    have h1 := selectedSum_le xr (rest.map (lowWeight g))
    have h2 : q₀.toNat * lowPart g a ≤ lowPart g a := by cases q₀ <;> simp
    have h3 : qₙ.toNat * lowPart g b ≤ lowPart g b := by cases qₙ <;> simp
    simp only [lowWeight] at hlow
    omega
  have hP := portSum_lt (p₀ :: prest) hp (q₀ :: (y ++ [qₙ]))
  obtain ⟨c, d, h1, h2, h3⟩ := solution_split g (prest.length + 1) _ _ _ _ U _ hA hTL hU hP hsol
  have hacc : 0 < blockCount (p₀ :: prest) U c d q₀ qₙ := by
    unfold blockCount
    apply List.countP_pos_iff.mpr
    refine ⟨y, (mem_allBoolLists _ _).mpr (by simp [hy]), ?_⟩
    unfold blockAccepts
    simp only [beq_iff_eq]
    exact h2
  rw [hblock] at hacc
  have hdc : d = c ∧ qₙ = q₀ := by
    split at hacc
    · rename_i hh
      exact ⟨hh.1, hh.2.1⟩
    · exact absurd hacc (by decide)
  obtain ⟨rfl, rfl⟩ := hdc
  refine ⟨rfl, ?_⟩
  unfold shiftGap gapCarry
  by_cases hh : h ≤ g
  · simp only [hh, ↓reduceIte]
    rw [insert_low_le g h p₀ prest a b rest qₙ qₙ xr y hh hxr, old_low h a b rest qₙ xr]
  · simp only [hh, ↓reduceIte]
    have hpb : ∀ v ∈ p₀ :: prest, v < prest.length + 1 :=
      fun v hv => List.mem_range.mp (hp.subset hv)
    rw [insert_low_high g h p₀ prest a b rest qₙ qₙ xr y (by omega) hpb hxr hy,
      old_low_high g h a b rest qₙ xr (by omega)]
    generalize selectedSum xr (rest.map (lowWeight g)) + qₙ.toNat * lowPart g a +
      qₙ.toNat * lowPart g b = A at h1 ⊢
    generalize selectedSum xr (rest.map (midWeight g h)) + qₙ.toNat * midPart g h a +
      qₙ.toNat * midPart g h b = M
    generalize portSum (p₀ :: prest) (qₙ :: (y ++ [qₙ])) = P at h2
    have e1 : 2 ^ (h + (prest.length + 1)) =
        (2 ^ g * 2 ^ (prest.length + 1)) * 2 ^ (h - g) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    have e2 : 2 ^ h = 2 ^ g * 2 ^ (h - g) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hR : T % 2 ^ g + 2 ^ g * U < 2 ^ g * 2 ^ (prest.length + 1) := by
      have := Nat.mul_le_mul_left (2 ^ g) hU
      rw [Nat.mul_succ] at this
      omega
    have hnew : A + 2 ^ g * (P + 2 ^ (prest.length + 1) * M) =
        (T % 2 ^ g + 2 ^ g * U) + (2 ^ g * 2 ^ (prest.length + 1)) * (d.toNat + M) := by
      rw [h1]
      generalize T % 2 ^ g = TL at h2 ⊢
      generalize 2 ^ g = X
      generalize 2 ^ (prest.length + 1) = Z at h2 ⊢
      grind
    have hold : A + 2 ^ g * M = T % 2 ^ g + 2 ^ g * (d.toNat + M) := by
      rw [h1, Nat.mul_add]
      omega
    rw [hnew, hold, e1, e2, decide_eq_decide]
    exact (carry_compare _ _ _ _ hR).trans (carry_compare _ _ _ _ hTL).symm

/-! ## Counts with prescribed carries -/

/-- The selection meets every prescribed carry. -/
def carriesOK (E : List (Nat × Nat)) (cs : List (Nat × Bool)) (x : List Bool) : Bool :=
  cs.all (fun hb => gapCarry hb.1 E x == hb.2)

/-- The number of solutions with the prescribed carries. -/
def constrainedCount (E : List (Nat × Nat)) (T : Nat) (cs : List (Nat × Bool)) : Nat :=
  (allBoolLists E.length).countP
    (fun x => selectedSum x (E.map edgeWeight) == T && carriesOK E cs x)

/-- The prescriptions after inserting `n` columns at the gap `g`. -/
def shiftConstraints (g n : Nat) (cs : List (Nat × Bool)) : List (Nat × Bool) :=
  cs.map (fun hb => (shiftGap g n hb.1, hb.2))

/-- **Insertion with prescribed carries.** -/
theorem insert_constrained (g : Nat) (p : List Nat) (U : Nat) (allow : Bool → Bool) (a b : Nat)
    (rest : List (Nat × Nat)) (T : Nat) (cs : List (Nat × Bool))
    (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
    (hU : U < 2 ^ p.length) (hlow : lowTotal g ((a, b) :: rest) < 2 ^ (g + 1))
    (hblock : ∀ c d l r : Bool,
      blockCount p U c d l r = if d = c ∧ r = l ∧ allow c = true then 1 else 0) :
    constrainedCount (insertEdges g p a b rest) (insertTarget g p.length U T)
        (shiftConstraints g p.length cs) =
      (allBoolLists (rest.length + 1)).countP (fun x =>
        selectedSum x (((a, b) :: rest).map edgeWeight) == T &&
          allow (gapCarry g ((a, b) :: rest) x) && carriesOK ((a, b) :: rest) cs x) := by
  obtain ⟨p₀, prest, rfl⟩ : ∃ p₀ prest, p = p₀ :: prest := by
    cases p with
    | nil => exact absurd rfl hne
    | cons p₀ prest => exact ⟨p₀, prest, rfl⟩
  unfold constrainedCount
  rw [length_insertEdges, show (p₀ :: prest).length = prest.length + 1 from rfl]
  apply collapse
  intro q₀ qₙ xr hxr
  rw [mem_allBoolLists] at hxr
  have hcong : (allBoolLists prest.length).countP (fun y =>
      selectedSum (q₀ :: qₙ :: (xr ++ y))
          ((insertEdges g (p₀ :: prest) a b rest).map edgeWeight) ==
        insertTarget g (prest.length + 1) U T &&
      carriesOK (insertEdges g (p₀ :: prest) a b rest) (shiftConstraints g (prest.length + 1) cs)
        (q₀ :: qₙ :: (xr ++ y))) =
      (allBoolLists prest.length).countP (fun y =>
        selectedSum (q₀ :: qₙ :: (xr ++ y))
            ((insertEdges g (p₀ :: prest) a b rest).map edgeWeight) ==
          insertTarget g (prest.length + 1) U T &&
        carriesOK ((a, b) :: rest) cs (q₀ :: xr)) := by
    apply List.countP_congr
    intro y hy
    rw [mem_allBoolLists] at hy
    by_cases hs : selectedSum (q₀ :: qₙ :: (xr ++ y))
        ((insertEdges g (p₀ :: prest) a b rest).map edgeWeight) =
      insertTarget g (prest.length + 1) U T
    · have hc : carriesOK (insertEdges g (p₀ :: prest) a b rest)
          (shiftConstraints g (prest.length + 1) cs) (q₀ :: qₙ :: (xr ++ y)) =
          carriesOK ((a, b) :: rest) cs (q₀ :: xr) := by
        unfold carriesOK shiftConstraints
        rw [List.all_map]
        apply all_congr_mem
        intro hb _
        show (gapCarry (shiftGap g (prest.length + 1) hb.1) _ _ == hb.2) = _
        rw [(insert_carry g p₀ prest U allow a b rest T hp hU hlow hblock hb.1 q₀ qₙ xr y hxr hy
          hs).2]
      rw [hc]
    · simp [hs]
  rw [hcong]
  by_cases hC : carriesOK ((a, b) :: rest) cs (q₀ :: xr) = true
  · simp only [hC, Bool.and_true]
    exact insert_point g p₀ prest U allow a b rest T hp hU hlow q₀ qₙ
      (fun c d r => hblock c d q₀ r) xr hxr
  · simp [hC]

/-! ## Reordering the edges -/

/-- The selected edges. -/
def pick {α : Type} : List Bool → List α → List α
  | b :: x, e :: E => if b then e :: pick x E else pick x E
  | _, _ => []

theorem selectedSum_pick {α : Type} (x : List Bool) (E : List α) (w : α → Nat) :
    selectedSum x (E.map w) = ((pick x E).map w).sum := by
  induction E generalizing x with
  | nil => cases x <;> simp [selectedSum, pick]
  | cons e E ih =>
    cases x with
    | nil => simp [selectedSum, pick]
    | cons b x =>
      rw [List.map_cons, selectedSum_cons, ih x]
      cases b <;> simp [pick]

/-- **Counts of reordered selections.** A count that depends on the selected edges only up to
their order does not change when the edges are reordered. -/
theorem countP_pick_perm {α : Type} {E E' : List α} (h : E.Perm E') (Q : List α → Bool)
    (hQ : ∀ l l' : List α, l.Perm l' → Q l = Q l') :
    (allBoolLists E.length).countP (fun x => Q (pick x E)) =
      (allBoolLists E'.length).countP (fun x => Q (pick x E')) := by
  induction h generalizing Q with
  | nil => rfl
  | cons e _ ih =>
    rw [List.length_cons, List.length_cons, countP_allBoolLists_succ, countP_allBoolLists_succ]
    simp only [pick, Bool.false_eq_true, ↓reduceIte]
    rw [ih Q hQ, ih (fun l => Q (e :: l)) (fun l l' hl => hQ _ _ (hl.cons e))]
  | swap x y l =>
    rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons,
      countP_allBoolLists_succ (l.length + 1), countP_allBoolLists_succ (l.length + 1),
      countP_allBoolLists_succ l.length, countP_allBoolLists_succ l.length,
      countP_allBoolLists_succ l.length, countP_allBoolLists_succ l.length]
    simp only [pick, Bool.false_eq_true, ↓reduceIte]
    have hsw : (allBoolLists l.length).countP (fun z => Q (y :: x :: pick z l)) =
        (allBoolLists l.length).countP (fun z => Q (x :: y :: pick z l)) :=
      List.countP_congr (fun z _ => by rw [hQ _ _ (List.Perm.swap x y _)])
    rw [hsw]
    omega
  | trans _ _ ih₁ ih₂ => exact (ih₁ Q hQ).trans (ih₂ Q hQ)

theorem constrainedCount_eq_pick (E : List (Nat × Nat)) (T : Nat) (cs : List (Nat × Bool)) :
    constrainedCount E T cs = (allBoolLists E.length).countP (fun x =>
      ((pick x E).map edgeWeight).sum == T &&
        cs.all (fun hb => decide (2 ^ hb.1 ≤ ((pick x E).map (lowWeight hb.1)).sum) == hb.2)) := by
  unfold constrainedCount carriesOK gapCarry
  apply List.countP_congr
  intro x _
  simp only [selectedSum_pick]

/-- **Reordering the edges changes no count with prescribed carries.** -/
theorem constrainedCount_perm {E E' : List (Nat × Nat)} (h : E.Perm E') (T : Nat)
    (cs : List (Nat × Bool)) : constrainedCount E T cs = constrainedCount E' T cs := by
  rw [constrainedCount_eq_pick, constrainedCount_eq_pick]
  apply countP_pick_perm h (fun l => (l.map edgeWeight).sum == T &&
    cs.all (fun hb => decide (2 ^ hb.1 ≤ (l.map (lowWeight hb.1)).sum) == hb.2))
  intro l l' hl
  simp only [(hl.map edgeWeight).sum_nat]
  congr 1
  apply all_congr_mem
  intro hb _
  rw [(hl.map (lowWeight hb.1)).sum_nat]

theorem constrainedCount_nil (E : List (Nat × Nat)) (T : Nat) :
    constrainedCount E T [] = solutionCount E T := by
  unfold constrainedCount carriesOK solutionCount
  apply List.countP_congr
  intro x _
  simp

/-! ## Chains of insertions with prescribed carries -/

/-- A sequence of insertions that realizes prescribed carries. A transparent step routes an edge
through a transparent block or a crossing; a pin step does the same with a pin and discharges
the prescription of its carry at its gap. -/
inductive CarryChain :
    List (Nat × Nat) → Nat → List (Nat × Bool) → List (Nat × Nat) → Nat → Prop
  | refl (E : List (Nat × Nat)) (T : Nat) : CarryChain E T [] E T
  | transparent (E : List (Nat × Nat)) (T : Nat) (cs : List (Nat × Bool)) (g : Nat)
      (p : List Nat) (s : Bool) (a b : Nat) (rest : List (Nat × Nat))
      (E' : List (Nat × Nat)) (T' : Nat)
      (hE : E.Perm ((a, b) :: rest)) (hT : Transparent p)
      (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
      (tail : CarryChain (insertEdges g p a b rest)
        (insertTarget g p.length (alternatingTarget s p.length) T)
        (shiftConstraints g p.length cs) E' T') :
      CarryChain E T cs E' T'
  | pin (E : List (Nat × Nat)) (T : Nat) (cs : List (Nat × Bool)) (g : Nat)
      (p : List Nat) (k s : Bool) (a b : Nat) (rest : List (Nat × Nat))
      (E' : List (Nat × Nat)) (T' : Nat)
      (hE : E.Perm ((a, b) :: rest)) (hP : Pin p k)
      (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
      (tail : CarryChain (insertEdges g p a b rest)
        (insertTarget g p.length (alternatingTarget s p.length) T)
        (shiftConstraints g p.length cs) E' T') :
      CarryChain E T ((g, k ^^ s) :: cs) E' T'

/-- **Chains of insertions.** The count with the prescribed carries equals the plain count of the
final instance, and the final instance keeps degrees at most two. -/
theorem carryChain_count {E : List (Nat × Nat)} {T : Nat} {cs : List (Nat × Bool)}
    {E' : List (Nat × Nat)} {T' : Nat} (h : CarryChain E T cs E' T')
    (hdeg : ∀ v, (endpoints E).count v ≤ 2) :
    constrainedCount E T cs = solutionCount E' T' ∧ ∀ v, (endpoints E').count v ≤ 2 := by
  revert hdeg
  induction h with
  | refl E T => exact fun hdeg => ⟨constrainedCount_nil E T, hdeg⟩
  | transparent E T cs g p s a b rest E' T' hE hT hp hne _ ih =>
    intro hdeg
    have hdeg' : ∀ v, (endpoints ((a, b) :: rest)).count v ≤ 2 := fun v => by
      rw [← endpoints_perm hE v]
      exact hdeg v
    obtain ⟨h1, h2⟩ := ih (insert_degree g p a b rest hp hne hdeg')
    refine ⟨?_, h2⟩
    rw [← h1, insert_constrained g p _ (fun _ => true) a b rest T cs hp hne
      (alternatingTarget_lt s _) (lowTotal_lt g _ hdeg') (fun c d l r => by
        rw [hT s c d l r]
        simp), constrainedCount_perm hE]
    unfold constrainedCount
    apply List.countP_congr
    intro x _
    simp
  | pin E T cs g p k s a b rest E' T' hE hP hp hne _ ih =>
    intro hdeg
    have hdeg' : ∀ v, (endpoints ((a, b) :: rest)).count v ≤ 2 := fun v => by
      rw [← endpoints_perm hE v]
      exact hdeg v
    obtain ⟨h1, h2⟩ := ih (insert_degree g p a b rest hp hne hdeg')
    refine ⟨?_, h2⟩
    rw [← h1, insert_constrained g p _ (fun c => c == (k ^^ s)) a b rest T cs hp hne
      (alternatingTarget_lt s _) (lowTotal_lt g _ hdeg') (fun c d l r => by
        rw [hP s c d l r]
        simp), constrainedCount_perm hE]
    unfold constrainedCount carriesOK
    apply List.countP_congr
    intro x _
    simp only [List.all_cons, Bool.and_assoc]

/-! ## A concrete chain -/

theorem triangle_degree : ∀ v, (endpoints [(0, 1), (1, 2), (2, 0)]).count v ≤ 2 := by
  intro v
  match v with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | n + 3 => simp [endpoints]

/-- One pin step on a triangle: the count with the carry across the gap `1` prescribed to be
zero equals the plain count after inserting the odd aligned pin there. Both sides are also
evaluated directly. -/
theorem triangle_pin_chain :
    constrainedCount [(0, 1), (1, 2), (2, 0)] 5 [(1, false)] =
        solutionCount (insertEdges 1 oddAlignedPin 0 1 [(1, 2), (2, 0)])
          (insertTarget 1 oddAlignedPin.length (alternatingTarget false oddAlignedPin.length) 5) ∧
      constrainedCount [(0, 1), (1, 2), (2, 0)] 5 [(1, false)] = 1 ∧
      constrainedCount [(0, 1), (1, 2), (2, 0)] 5 [(1, true)] = 0 := by
  refine ⟨(carryChain_count (CarryChain.pin _ _ [] 1 oddAlignedPin false false 0 1
    [(1, 2), (2, 0)] _ _ (List.Perm.refl _) oddAlignedPin_table templates_perm.2.2.2.2.1
    (by decide) (CarryChain.refl _ _)) triangle_degree).1, ?_, ?_⟩ <;> decide +kernel

end Instances

end OpenNotebook
