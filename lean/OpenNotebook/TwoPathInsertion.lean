import OpenNotebook.ColumnReplacement

set_option autoImplicit false
set_option warningAsError true

/-!
# Inserting a block with two selection paths (Note 10)

The swap of Note 10 is a block at one numerical gap whose columns carry two selection paths
`P` and `Q`. It cuts two selection edges `(a, a')` and `(b, b')` and routes them as `P` from
`a` to `b'` and `Q` from `b` to `a'`. Its table equates the bit at `a` with the bit at `a'` and
the bit at `b` with the bit at `b'`, so the old selection is recovered from the new one.

* `two_count`: if the block accepts exactly the boundary settings with `d = c`, `r_Q = l_P`,
  `r_P = l_Q` and an allowed carry `c`, each with one completion, the inserted instance has as
  many solutions as the old instance has solutions with an allowed carry across the gap.
* `two_carry` and `two_constrained`: the carries at the other gaps survive the insertion, so
  the theorem holds with prescribed carries.
* `two_degree`: degrees stay at most two.
* `swap_twoCount`: the swap of Note 10 has this table, with the carry forced to zero.
-/

namespace OpenNotebook

namespace Instances

/-! ## The two-path block -/

/-- The selected weight inside a block with two paths: the terminal bits `lP, rP` of `P` and
`lQ, rQ` of `Q`, and the internal word `w`, first along `P`, then along `Q`. -/
def twoSum (P Q : List Nat) (lP rP lQ rQ : Bool) (w : List Bool) : Nat :=
  portSum P (lP :: (w.take (P.length - 1) ++ [rP])) +
    portSum Q (lQ :: (w.drop (P.length - 1) ++ [rQ]))

/-- The number of internal words accepted with the given boundary setting. -/
def twoCount (P Q : List Nat) (U : Nat) (c d lP rP lQ rQ : Bool) : Nat :=
  (allBoolLists (P.length - 1 + (Q.length - 1))).countP (fun w =>
    c.toNat + twoSum P Q lP rP lQ rQ w == U + 2 ^ (P.length + Q.length) * d.toNat)

/-- Cut the edges `(a, a')` and `(b, b')` and route them through a two-path block at the gap
`g`: the path `P` from `a` to `b'`, the path `Q` from `b` to `a'`. -/
def twoEdges (g : Nat) (P Q : List Nat) (a a' b b' : Nat) (rest : List (Nat × Nat)) :
    List (Nat × Nat) :=
  (shiftCol g (P.length + Q.length) a, g + P.headD 0) ::
    (g + Q.getLastD 0, shiftCol g (P.length + Q.length) a') ::
    (shiftCol g (P.length + Q.length) b, g + Q.headD 0) ::
    (g + P.getLastD 0, shiftCol g (P.length + Q.length) b') ::
    (rest.map (shiftEdge g (P.length + Q.length)) ++ (internalEdges g P ++ internalEdges g Q))

theorem selectedSum_take_drop (w : List Bool) (ws vs : List Nat) :
    selectedSum w (ws ++ vs) =
      selectedSum (w.take ws.length) ws + selectedSum (w.drop ws.length) vs := by
  induction ws generalizing w with
  | nil => simp [selectedSum]
  | cons v ws ih =>
    cases w with
    | nil => simp [selectedSum]
    | cons b w =>
      rw [List.cons_append, selectedSum_cons, ih w, List.length_cons, List.take_succ_cons,
        List.drop_succ_cons, selectedSum_cons]
      omega

theorem length_twoEdges (g p₀ : Nat) (ps : List Nat) (r₀ : Nat) (rs : List Nat)
    (a a' b b' : Nat) (rest : List (Nat × Nat)) :
    (twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest).length =
      rest.length + (ps.length + rs.length) + 1 + 1 + 1 + 1 := by
  simp only [twoEdges, List.length_cons, List.length_append, List.length_map,
    length_internalEdges]
  omega

/-- The selected weight of the inserted instance, split at both ends of the block. -/
theorem two_sum (g p₀ : Nat) (ps : List Nat) (r₀ : Nat) (rs : List Nat) (a a' b b' : Nat)
    (rest : List (Nat × Nat)) (q₁ q₂ q₃ q₄ : Bool) (xr w : List Bool)
    (hxr : xr.length = rest.length) (hw : w.length = ps.length + rs.length) :
    selectedSum (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))
        ((twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest).map edgeWeight) =
      (selectedSum xr (rest.map (lowWeight g)) + q₁.toNat * lowPart g a +
          q₂.toNat * lowPart g a' + q₃.toNat * lowPart g b + q₄.toNat * lowPart g b') +
        2 ^ g * (twoSum (p₀ :: ps) (r₀ :: rs) q₁ q₄ q₃ q₂ w +
          2 ^ (ps.length + 1 + (rs.length + 1)) * (selectedSum xr (rest.map (highWeight g)) +
            q₁.toNat * highPart g a + q₂.toNat * highPart g a' + q₃.toNat * highPart g b +
            q₄.toNat * highPart g b')) := by
  have hy : (w.take ps.length).length = ps.length := by
    rw [List.length_take]
    omega
  have hz : (w.drop ps.length).length = rs.length := by
    rw [List.length_drop]
    omega
  have hlen : ((internalEdges g (p₀ :: ps)).map edgeWeight).length = ps.length := by
    rw [List.length_map, length_internalEdges]
    rfl
  unfold twoEdges twoSum
  simp only [List.map_cons, List.map_append, selectedSum_cons, List.length_cons,
    List.headD_cons, Nat.add_sub_cancel]
  rw [selectedSum_append xr w _ _ (by simp [hxr]), selectedSum_take_drop w, hlen,
    portSum_eq p₀ ps _ q₁ q₄ hy, portSum_eq r₀ rs _ q₃ q₂ hz, internal_weights,
    internal_weights, selectedSum_mul_const, selectedSum_mul_const, selectedSum_shift]
  simp only [edgeWeight, pow_shift, Nat.pow_add]
  generalize selectedSum xr (rest.map (lowWeight g)) = Lr
  generalize selectedSum xr (rest.map (highWeight g)) = Hr
  generalize selectedSum (w.take ps.length) (pathWeights (p₀ :: ps)) = Y
  generalize selectedSum (w.drop ps.length) (pathWeights (r₀ :: rs)) = Z
  generalize 2 ^ g = X
  generalize 2 ^ ps.length = Z₁
  generalize 2 ^ rs.length = Z₂
  grind

/-- The selected weight of the old instance, split at the gap. -/
theorem old_two_sum (g a a' b b' : Nat) (rest : List (Nat × Nat)) (x₁ x₂ : Bool)
    (xr : List Bool) :
    selectedSum (x₁ :: x₂ :: xr) (((a, a') :: (b, b') :: rest).map edgeWeight) =
      (selectedSum xr (rest.map (lowWeight g)) + x₁.toNat * lowPart g a +
          x₁.toNat * lowPart g a' + x₂.toNat * lowPart g b + x₂.toNat * lowPart g b') +
        2 ^ g * (selectedSum xr (rest.map (highWeight g)) + x₁.toNat * highPart g a +
          x₁.toNat * highPart g a' + x₂.toNat * highPart g b + x₂.toNat * highPart g b') := by
  rw [old_sum g a a' ((b, b') :: rest) x₁ (x₂ :: xr)]
  simp only [List.map_cons, selectedSum_cons, lowWeight, highWeight]
  generalize selectedSum xr (rest.map (lowWeight g)) = Lr
  generalize selectedSum xr (rest.map (highWeight g)) = Hr
  generalize 2 ^ g = X
  grind

theorem old_two_low (g a a' b b' : Nat) (rest : List (Nat × Nat)) (x₁ x₂ : Bool)
    (xr : List Bool) :
    selectedSum (x₁ :: x₂ :: xr) (((a, a') :: (b, b') :: rest).map (lowWeight g)) =
      selectedSum xr (rest.map (lowWeight g)) + x₁.toNat * lowPart g a +
        x₁.toNat * lowPart g a' + x₂.toNat * lowPart g b + x₂.toNat * lowPart g b' := by
  simp only [List.map_cons, selectedSum_cons, lowWeight, Nat.mul_add]
  omega

/-- The selected weight inside the block, with an incoming carry, is below `2^{n+1}`. -/
theorem twoSum_lt (P Q : List Nat) (hp : (P ++ Q).Perm (List.range (P.length + Q.length)))
    (lP rP lQ rQ : Bool) (w : List Bool) :
    twoSum P Q lP rP lQ rQ w + 1 < 2 ^ (P.length + Q.length + 1) := by
  unfold twoSum
  have h1 := portSum_le P (lP :: (w.take (P.length - 1) ++ [rP]))
  have h2 := portSum_le Q (lQ :: (w.drop (P.length - 1) ++ [rQ]))
  have h3 : ((P ++ Q).map (fun v => 2 ^ v)).sum =
      ((List.range (P.length + Q.length)).map (fun v => 2 ^ v)).sum := (hp.map _).sum_nat
  have h4 := sum_range_pow (P.length + Q.length)
  rw [List.map_append, List.sum_append] at h3
  rw [Nat.pow_succ]
  omega

/-! ## The count -/

/-- Summing the outer selections: four terminal bits, two equations among them. -/
theorem collapse4 (m k : Nat) (F G : List Bool → Bool)
    (h : ∀ q₁ q₂ q₃ q₄ : Bool, ∀ xr ∈ allBoolLists m,
      (allBoolLists k).countP (fun w => F (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))) =
        if (q₂ = q₁ ∧ q₄ = q₃) ∧ G (q₁ :: q₃ :: xr) = true then 1 else 0) :
    (allBoolLists (m + k + 1 + 1 + 1 + 1)).countP F = (allBoolLists (m + 1 + 1)).countP G := by
  have hnew : ∀ q₁ q₂ q₃ q₄ : Bool,
      (allBoolLists (m + k)).countP (fun x => F (q₁ :: q₂ :: q₃ :: q₄ :: x)) =
        if q₂ = q₁ ∧ q₄ = q₃ then (allBoolLists m).countP (fun xr => G (q₁ :: q₃ :: xr))
        else 0 := by
    intro q₁ q₂ q₃ q₄
    rw [countP_allBoolLists_add, List.map_congr_left (h q₁ q₂ q₃ q₄)]
    by_cases hq : q₂ = q₁ ∧ q₄ = q₃
    · obtain ⟨rfl, rfl⟩ := hq
      simp only [and_self, true_and, ↓reduceIte]
      exact sum_ite_eq_countP _ _
    · simp only [hq, false_and, ↓reduceIte]
      exact sum_map_zero _
  simp only [countP_allBoolLists_succ, hnew]
  simp

/-- **One outer selection.** -/
theorem two_point (g p₀ : Nat) (ps : List Nat) (r₀ : Nat) (rs : List Nat) (U : Nat)
    (allow : Bool → Bool) (a a' b b' : Nat) (rest : List (Nat × Nat)) (T : Nat)
    (hp : ((p₀ :: ps) ++ (r₀ :: rs)).Perm (List.range (ps.length + 1 + (rs.length + 1))))
    (hU : U < 2 ^ (ps.length + 1 + (rs.length + 1)))
    (hlow : lowTotal g ((a, a') :: (b, b') :: rest) < 2 ^ (g + 1))
    (q₁ q₂ q₃ q₄ : Bool)
    (hblock : ∀ c d : Bool, twoCount (p₀ :: ps) (r₀ :: rs) U c d q₁ q₄ q₃ q₂ =
      if d = c ∧ (q₂ = q₁ ∧ q₄ = q₃) ∧ allow c = true then 1 else 0)
    (xr : List Bool) (hxr : xr.length = rest.length) :
    (allBoolLists (ps.length + rs.length)).countP (fun w =>
      selectedSum (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))
          ((twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest).map edgeWeight) ==
        insertTarget g (ps.length + 1 + (rs.length + 1)) U T) =
      if (q₂ = q₁ ∧ q₄ = q₃) ∧
          (selectedSum (q₁ :: q₃ :: xr) (((a, a') :: (b, b') :: rest).map edgeWeight) == T &&
            allow (gapCarry g ((a, a') :: (b, b') :: rest) (q₁ :: q₃ :: xr))) = true
      then 1 else 0 := by
  have hTL : T % 2 ^ g < 2 ^ g := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hT := Nat.mod_add_div T (2 ^ g)
  rw [lowTotal_cons, lowTotal_cons, lowTotal_eq] at hlow
  have hcongr : (allBoolLists (ps.length + rs.length)).countP (fun w =>
      selectedSum (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))
          ((twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest).map edgeWeight) ==
        insertTarget g (ps.length + 1 + (rs.length + 1)) U T) =
      (allBoolLists (ps.length + rs.length)).countP (fun w =>
        (selectedSum xr (rest.map (lowWeight g)) + q₁.toNat * lowPart g a +
            q₂.toNat * lowPart g a' + q₃.toNat * lowPart g b + q₄.toNat * lowPart g b') +
          2 ^ g * (twoSum (p₀ :: ps) (r₀ :: rs) q₁ q₄ q₃ q₂ w +
            2 ^ (ps.length + 1 + (rs.length + 1)) * (selectedSum xr (rest.map (highWeight g)) +
              q₁.toNat * highPart g a + q₂.toNat * highPart g a' +
              q₃.toNat * highPart g b + q₄.toNat * highPart g b')) ==
        T % 2 ^ g + 2 ^ g * (U + 2 ^ (ps.length + 1 + (rs.length + 1)) * (T / 2 ^ g))) := by
    apply List.countP_congr
    intro w hw
    rw [mem_allBoolLists] at hw
    rw [two_sum g p₀ ps r₀ rs a a' b b' rest q₁ q₂ q₃ q₄ xr w hxr hw]
    rfl
  have hA : selectedSum xr (rest.map (lowWeight g)) + q₁.toNat * lowPart g a +
      q₂.toNat * lowPart g a' + q₃.toNat * lowPart g b + q₄.toNat * lowPart g b' <
        2 ^ (g + 1) := by
    have h1 := selectedSum_le xr (rest.map (lowWeight g))
    have h2 : q₁.toNat * lowPart g a ≤ lowPart g a := by cases q₁ <;> simp
    have h3 : q₂.toNat * lowPart g a' ≤ lowPart g a' := by cases q₂ <;> simp
    have h4 : q₃.toNat * lowPart g b ≤ lowPart g b := by cases q₃ <;> simp
    have h5 : q₄.toNat * lowPart g b' ≤ lowPart g b' := by cases q₄ <;> simp
    simp only [lowWeight] at hlow
    omega
  have hP : ∀ w ∈ allBoolLists (ps.length + rs.length),
      twoSum (p₀ :: ps) (r₀ :: rs) q₁ q₄ q₃ q₂ w + 1 <
        2 ^ (ps.length + 1 + (rs.length + 1) + 1) :=
    fun w _ => twoSum_lt (p₀ :: ps) (r₀ :: rs) hp _ _ _ _ w
  have hblock' : ∀ c d : Bool, (allBoolLists (ps.length + rs.length)).countP (fun w =>
      c.toNat + twoSum (p₀ :: ps) (r₀ :: rs) q₁ q₄ q₃ q₂ w ==
        U + 2 ^ (ps.length + 1 + (rs.length + 1)) * d.toNat) =
      if d = c ∧ (q₂ = q₁ ∧ q₄ = q₃) ∧ allow c = true then 1 else 0 := by
    intro c d
    have := hblock c d
    unfold twoCount at this
    simp only [List.length_cons, Nat.add_sub_cancel] at this
    exact this
  rw [hcongr, core_count g (ps.length + 1 + (rs.length + 1)) _ _ _ _ U (q₂ = q₁ ∧ q₄ = q₃)
    allow _ _ hA hTL hU hP hblock']
  apply ite_cond_congr
  apply propext
  constructor
  · rintro ⟨⟨h12, h34⟩, h1, h2⟩
    subst h12 h34
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq, old_two_sum g, gapCarry, old_two_low]
    refine ⟨?_, h2⟩
    omega
  · rintro ⟨⟨h12, h34⟩, h⟩
    subst h12 h34
    rw [Bool.and_eq_true, beq_iff_eq, old_two_sum g, gapCarry, old_two_low] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨⟨rfl, rfl⟩, ?_, h2⟩
    omega

/-- **Inserting a two-path block.** -/
theorem two_count (g : Nat) (P Q : List Nat) (U : Nat) (allow : Bool → Bool)
    (a a' b b' : Nat) (rest : List (Nat × Nat)) (T : Nat)
    (hp : (P ++ Q).Perm (List.range (P.length + Q.length))) (hP : P ≠ []) (hQ : Q ≠ [])
    (hU : U < 2 ^ (P.length + Q.length))
    (hlow : lowTotal g ((a, a') :: (b, b') :: rest) < 2 ^ (g + 1))
    (hblock : ∀ c d lP rP lQ rQ : Bool, twoCount P Q U c d lP rP lQ rQ =
      if d = c ∧ (rQ = lP ∧ rP = lQ) ∧ allow c = true then 1 else 0) :
    solutionCount (twoEdges g P Q a a' b b' rest) (insertTarget g (P.length + Q.length) U T) =
      carryCount ((a, a') :: (b, b') :: rest) T g allow := by
  obtain ⟨p₀, ps, rfl⟩ : ∃ p₀ ps, P = p₀ :: ps := by
    cases P with
    | nil => exact absurd rfl hP
    | cons p₀ ps => exact ⟨p₀, ps, rfl⟩
  obtain ⟨r₀, rs, rfl⟩ : ∃ r₀ rs, Q = r₀ :: rs := by
    cases Q with
    | nil => exact absurd rfl hQ
    | cons r₀ rs => exact ⟨r₀, rs, rfl⟩
  unfold solutionCount carryCount
  rw [length_twoEdges, show ((a, a') :: (b, b') :: rest).length = rest.length + 1 + 1 from rfl,
    show (p₀ :: ps).length + (r₀ :: rs).length = ps.length + 1 + (rs.length + 1) from rfl]
  exact collapse4 rest.length (ps.length + rs.length) _ _ (fun q₁ q₂ q₃ q₄ xr hxr =>
    two_point g p₀ ps r₀ rs U allow a a' b b' rest T hp hU hlow q₁ q₂ q₃ q₄
      (fun c d => hblock c d q₁ q₄ q₃ q₂) xr ((mem_allBoolLists _ _).mp hxr))

/-! ## Carries at the other gaps -/

/-- Below an old gap at or under the block, the inserted instance has the old low sum. -/
theorem two_low_le (g h p₀ : Nat) (ps : List Nat) (r₀ : Nat) (rs : List Nat)
    (a a' b b' : Nat) (rest : List (Nat × Nat)) (q₁ q₂ q₃ q₄ : Bool) (xr w : List Bool)
    (hhg : h ≤ g) (hxr : xr.length = rest.length) :
    selectedSum (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))
        ((twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest).map (lowWeight h)) =
      selectedSum xr (rest.map (lowWeight h)) + q₁.toNat * lowPart h a +
        q₂.toNat * lowPart h a' + q₃.toNat * lowPart h b + q₄.toNat * lowPart h b' := by
  have tl : ∀ n u j : Nat, lowWeight h (shiftCol g n u, g + j) = lowPart h u := by
    intro n u j
    unfold lowWeight
    rw [lowPart_shift_low g _ h _ hhg, lowPart_block_low g h _ hhg, Nat.add_zero]
  have tr : ∀ n u j : Nat, lowWeight h (g + j, shiftCol g n u) = lowPart h u := by
    intro n u j
    unfold lowWeight
    rw [lowPart_shift_low g _ h _ hhg, lowPart_block_low g h _ hhg, Nat.zero_add]
  have hs : ∀ n : Nat, (rest.map (shiftEdge g n)).map (lowWeight h) =
      rest.map (lowWeight h) := by
    intro n
    rw [List.map_map]
    apply List.map_congr_left
    intro e _
    show lowWeight h (shiftEdge _ _ e) = _
    unfold lowWeight shiftEdge
    rw [lowPart_shift_low g _ h _ hhg, lowPart_shift_low g _ h _ hhg]
  unfold twoEdges
  simp only [List.map_cons, List.map_append, selectedSum_cons, tl, tr, hs]
  rw [selectedSum_append xr w _ _ (by simp [hxr]), internal_low_zero g h _ hhg,
    internal_low_zero g h _ hhg, ← List.map_append, selectedSum_zero]
  omega

/-- Below the image of an old gap above the block, the inserted low sum is the old low sum with
the block's internal sum inserted. -/
theorem two_low_high (g h p₀ : Nat) (ps : List Nat) (r₀ : Nat) (rs : List Nat)
    (a a' b b' : Nat) (rest : List (Nat × Nat)) (q₁ q₂ q₃ q₄ : Bool) (xr w : List Bool)
    (hgh : g ≤ h)
    (hpb : ∀ v ∈ (p₀ :: ps) ++ (r₀ :: rs), v < ps.length + 1 + (rs.length + 1))
    (hxr : xr.length = rest.length) (hw : w.length = ps.length + rs.length) :
    selectedSum (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))
        ((twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest).map
          (lowWeight (h + (ps.length + 1 + (rs.length + 1))))) =
      (selectedSum xr (rest.map (lowWeight g)) + q₁.toNat * lowPart g a +
          q₂.toNat * lowPart g a' + q₃.toNat * lowPart g b + q₄.toNat * lowPart g b') +
        2 ^ g * (twoSum (p₀ :: ps) (r₀ :: rs) q₁ q₄ q₃ q₂ w +
          2 ^ (ps.length + 1 + (rs.length + 1)) * (selectedSum xr (rest.map (midWeight g h)) +
            q₁.toNat * midPart g h a + q₂.toNat * midPart g h a' +
            q₃.toNat * midPart g h b + q₄.toNat * midPart g h b')) := by
  have hy : (w.take ps.length).length = ps.length := by
    rw [List.length_take]
    omega
  have hz : (w.drop ps.length).length = rs.length := by
    rw [List.length_drop]
    omega
  have hP : ∀ v ∈ p₀ :: ps, v < ps.length + 1 + (rs.length + 1) :=
    fun v hv => hpb v (List.mem_append_left _ hv)
  have hQ : ∀ v ∈ r₀ :: rs, v < ps.length + 1 + (rs.length + 1) :=
    fun v hv => hpb v (List.mem_append_right _ hv)
  have hlen : ((internalEdges g (p₀ :: ps)).map
      (lowWeight (h + (ps.length + 1 + (rs.length + 1))))).length = ps.length := by
    rw [List.length_map, length_internalEdges]
    rfl
  have hs : (rest.map (shiftEdge g (ps.length + 1 + (rs.length + 1)))).map
        (lowWeight (h + (ps.length + 1 + (rs.length + 1)))) =
      rest.map (fun e => lowWeight g e +
        2 ^ (g + (ps.length + 1 + (rs.length + 1))) * midWeight g h e) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e _
    show lowWeight _ (shiftEdge _ _ e) = _
    unfold lowWeight shiftEdge midWeight
    rw [lowPart_shift_high g _ h _ hgh, lowPart_shift_high g _ h _ hgh, Nat.mul_add]
    omega
  have tl : ∀ u j : Nat, j < ps.length + 1 + (rs.length + 1) →
      lowWeight (h + (ps.length + 1 + (rs.length + 1)))
        (shiftCol g (ps.length + 1 + (rs.length + 1)) u, g + j) =
      lowPart g u + 2 ^ (g + (ps.length + 1 + (rs.length + 1))) * midPart g h u +
        2 ^ g * 2 ^ j := by
    intro u j hj
    show lowPart _ (shiftCol g _ u) + lowPart _ (g + j) = _
    rw [lowPart_shift_high g _ h _ hgh, lowPart_block_high g _ h _ hgh hj]
  have tr : ∀ u j : Nat, j < ps.length + 1 + (rs.length + 1) →
      lowWeight (h + (ps.length + 1 + (rs.length + 1)))
        (g + j, shiftCol g (ps.length + 1 + (rs.length + 1)) u) =
      2 ^ g * 2 ^ j + (lowPart g u +
        2 ^ (g + (ps.length + 1 + (rs.length + 1))) * midPart g h u) := by
    intro u j hj
    show lowPart _ (g + j) + lowPart _ (shiftCol g _ u) = _
    rw [lowPart_shift_high g _ h _ hgh, lowPart_block_high g _ h _ hgh hj]
  have hPl : (p₀ :: ps).getLastD 0 < ps.length + 1 + (rs.length + 1) := by
    rw [List.getLastD_cons]
    exact hP _ List.getLastD_mem_cons
  have hQl : (r₀ :: rs).getLastD 0 < ps.length + 1 + (rs.length + 1) := by
    rw [List.getLastD_cons]
    exact hQ _ List.getLastD_mem_cons
  unfold twoEdges twoSum
  simp only [List.map_cons, List.map_append, selectedSum_cons, List.length_cons,
    List.headD_cons, Nat.add_sub_cancel]
  rw [tl a p₀ (hP p₀ List.mem_cons_self), tr a' _ hQl, tl b r₀ (hQ r₀ List.mem_cons_self),
    tr b' _ hPl, hs, selectedSum_append xr w _ _ (by simp [hxr]), selectedSum_take_drop w, hlen,
    internal_low_high g _ h _ hgh hP, internal_low_high g _ h _ hgh hQ,
    portSum_eq p₀ ps _ q₁ q₄ hy, portSum_eq r₀ rs _ q₃ q₂ hz, internal_weights,
    internal_weights, selectedSum_mul_const, selectedSum_mul_const, selectedSum_map_add,
    selectedSum_map_mul]
  simp only [Nat.pow_add]
  generalize selectedSum xr (rest.map (lowWeight g)) = Lr
  generalize selectedSum xr (rest.map (midWeight g h)) = Mr
  generalize selectedSum (w.take ps.length) (pathWeights (p₀ :: ps)) = Y
  generalize selectedSum (w.drop ps.length) (pathWeights (r₀ :: rs)) = Z
  generalize 2 ^ g = X
  generalize 2 ^ ps.length = Z₁
  generalize 2 ^ rs.length = Z₂
  grind

/-- The old low sum below a gap `h ≥ g`. -/
theorem old_two_low_high (g h a a' b b' : Nat) (rest : List (Nat × Nat)) (x₁ x₂ : Bool)
    (xr : List Bool) (hgh : g ≤ h) :
    selectedSum (x₁ :: x₂ :: xr) (((a, a') :: (b, b') :: rest).map (lowWeight h)) =
      (selectedSum xr (rest.map (lowWeight g)) + x₁.toNat * lowPart g a +
          x₁.toNat * lowPart g a' + x₂.toNat * lowPart g b + x₂.toNat * lowPart g b') +
        2 ^ g * (selectedSum xr (rest.map (midWeight g h)) + x₁.toNat * midPart g h a +
          x₁.toNat * midPart g h a' + x₂.toNat * midPart g h b + x₂.toNat * midPart g h b') := by
  rw [old_low_high g h a a' ((b, b') :: rest) x₁ (x₂ :: xr) hgh]
  simp only [List.map_cons, selectedSum_cons, lowWeight, midWeight]
  generalize selectedSum xr (rest.map (lowWeight g)) = Lr
  generalize selectedSum xr (rest.map (midWeight g h)) = Mr
  generalize 2 ^ g = X
  grind

/-- **The carries survive a two-path insertion.** On a solution of the inserted instance the
terminal bits satisfy the two equations of the table, and the carry across the image of any old
gap is the old carry. -/
theorem two_carry (g p₀ : Nat) (ps : List Nat) (r₀ : Nat) (rs : List Nat) (U : Nat)
    (allow : Bool → Bool) (a a' b b' : Nat) (rest : List (Nat × Nat)) (T : Nat)
    (hp : ((p₀ :: ps) ++ (r₀ :: rs)).Perm (List.range (ps.length + 1 + (rs.length + 1))))
    (hU : U < 2 ^ (ps.length + 1 + (rs.length + 1)))
    (hlow : lowTotal g ((a, a') :: (b, b') :: rest) < 2 ^ (g + 1))
    (hblock : ∀ c d lP rP lQ rQ : Bool, twoCount (p₀ :: ps) (r₀ :: rs) U c d lP rP lQ rQ =
      if d = c ∧ (rQ = lP ∧ rP = lQ) ∧ allow c = true then 1 else 0)
    (h : Nat) (q₁ q₂ q₃ q₄ : Bool) (xr w : List Bool) (hxr : xr.length = rest.length)
    (hw : w.length = ps.length + rs.length)
    (hsol : selectedSum (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))
        ((twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest).map edgeWeight) =
      insertTarget g (ps.length + 1 + (rs.length + 1)) U T) :
    (q₂ = q₁ ∧ q₄ = q₃) ∧
      gapCarry (shiftGap g (ps.length + 1 + (rs.length + 1)) h)
          (twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest) (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w)) =
        gapCarry h ((a, a') :: (b, b') :: rest) (q₁ :: q₃ :: xr) := by
  have hX : 0 < 2 ^ g := Nat.pow_pos (by decide)
  have hTL : T % 2 ^ g < 2 ^ g := Nat.mod_lt _ hX
  rw [lowTotal_cons, lowTotal_cons, lowTotal_eq] at hlow
  rw [two_sum g p₀ ps r₀ rs a a' b b' rest q₁ q₂ q₃ q₄ xr w hxr hw] at hsol
  unfold insertTarget at hsol
  have hA : selectedSum xr (rest.map (lowWeight g)) + q₁.toNat * lowPart g a +
      q₂.toNat * lowPart g a' + q₃.toNat * lowPart g b + q₄.toNat * lowPart g b' <
        2 ^ (g + 1) := by
    have h1 := selectedSum_le xr (rest.map (lowWeight g))
    have h2 : q₁.toNat * lowPart g a ≤ lowPart g a := by cases q₁ <;> simp
    have h3 : q₂.toNat * lowPart g a' ≤ lowPart g a' := by cases q₂ <;> simp
    have h4 : q₃.toNat * lowPart g b ≤ lowPart g b := by cases q₃ <;> simp
    have h5 : q₄.toNat * lowPart g b' ≤ lowPart g b' := by cases q₄ <;> simp
    simp only [lowWeight] at hlow
    omega
  have hP := twoSum_lt (p₀ :: ps) (r₀ :: rs) hp q₁ q₄ q₃ q₂ w
  obtain ⟨c, d, h1, h2, h3⟩ :=
    solution_split g (ps.length + 1 + (rs.length + 1)) _ _ _ _ U _ hA hTL hU hP hsol
  have hacc : 0 < twoCount (p₀ :: ps) (r₀ :: rs) U c d q₁ q₄ q₃ q₂ := by
    unfold twoCount
    apply List.countP_pos_iff.mpr
    refine ⟨w, (mem_allBoolLists _ _).mpr (by simp [hw]), ?_⟩
    simp only [beq_iff_eq]
    exact h2
  rw [hblock] at hacc
  have hdc : d = c ∧ q₂ = q₁ ∧ q₄ = q₃ := by
    split at hacc
    · rename_i hh
      exact ⟨hh.1, hh.2.1.1, hh.2.1.2⟩
    · exact absurd hacc (by decide)
  obtain ⟨rfl, rfl, rfl⟩ := hdc
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  unfold shiftGap gapCarry
  by_cases hh : h ≤ g
  · simp only [hh, ↓reduceIte]
    rw [two_low_le g h p₀ ps r₀ rs a a' b b' rest q₂ q₂ q₄ q₄ xr w hh hxr,
      old_two_low h a a' b b' rest q₂ q₄ xr]
  · simp only [hh, ↓reduceIte]
    have hpb : ∀ v ∈ (p₀ :: ps) ++ (r₀ :: rs), v < ps.length + 1 + (rs.length + 1) :=
      fun v hv => List.mem_range.mp (hp.subset hv)
    rw [two_low_high g h p₀ ps r₀ rs a a' b b' rest q₂ q₂ q₄ q₄ xr w (by omega) hpb hxr hw,
      old_two_low_high g h a a' b b' rest q₂ q₄ xr (by omega)]
    generalize selectedSum xr (rest.map (lowWeight g)) + q₂.toNat * lowPart g a +
      q₂.toNat * lowPart g a' + q₄.toNat * lowPart g b + q₄.toNat * lowPart g b' = A at h1 ⊢
    generalize selectedSum xr (rest.map (midWeight g h)) + q₂.toNat * midPart g h a +
      q₂.toNat * midPart g h a' + q₄.toNat * midPart g h b + q₄.toNat * midPart g h b' = M
    generalize twoSum (p₀ :: ps) (r₀ :: rs) q₂ q₄ q₄ q₂ w = P at h2
    have e1 : 2 ^ (h + (ps.length + 1 + (rs.length + 1))) =
        (2 ^ g * 2 ^ (ps.length + 1 + (rs.length + 1))) * 2 ^ (h - g) := by
      rw [← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    have e2 : 2 ^ h = 2 ^ g * 2 ^ (h - g) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hR : T % 2 ^ g + 2 ^ g * U < 2 ^ g * 2 ^ (ps.length + 1 + (rs.length + 1)) := by
      have := Nat.mul_le_mul_left (2 ^ g) hU
      rw [Nat.mul_succ] at this
      omega
    have hnew : A + 2 ^ g * (P + 2 ^ (ps.length + 1 + (rs.length + 1)) * M) =
        (T % 2 ^ g + 2 ^ g * U) +
          (2 ^ g * 2 ^ (ps.length + 1 + (rs.length + 1))) * (d.toNat + M) := by
      rw [h1]
      generalize T % 2 ^ g = TL at h2 ⊢
      generalize 2 ^ g = X
      generalize 2 ^ (ps.length + 1 + (rs.length + 1)) = Z at h2 ⊢
      grind
    have hold : A + 2 ^ g * M = T % 2 ^ g + 2 ^ g * (d.toNat + M) := by
      rw [h1, Nat.mul_add]
      omega
    rw [hnew, hold, e1, e2, decide_eq_decide]
    exact (carry_compare _ _ _ _ hR).trans (carry_compare _ _ _ _ hTL).symm

/-- **Two-path insertion with prescribed carries.** -/
theorem two_constrained (g : Nat) (P Q : List Nat) (U : Nat) (allow : Bool → Bool)
    (a a' b b' : Nat) (rest : List (Nat × Nat)) (T : Nat) (cs : List (Nat × Bool))
    (hp : (P ++ Q).Perm (List.range (P.length + Q.length))) (hP : P ≠ []) (hQ : Q ≠ [])
    (hU : U < 2 ^ (P.length + Q.length))
    (hlow : lowTotal g ((a, a') :: (b, b') :: rest) < 2 ^ (g + 1))
    (hblock : ∀ c d lP rP lQ rQ : Bool, twoCount P Q U c d lP rP lQ rQ =
      if d = c ∧ (rQ = lP ∧ rP = lQ) ∧ allow c = true then 1 else 0) :
    constrainedCount (twoEdges g P Q a a' b b' rest) (insertTarget g (P.length + Q.length) U T)
        (shiftConstraints g (P.length + Q.length) cs) =
      (allBoolLists (rest.length + 1 + 1)).countP (fun x =>
        selectedSum x (((a, a') :: (b, b') :: rest).map edgeWeight) == T &&
          allow (gapCarry g ((a, a') :: (b, b') :: rest) x) &&
          carriesOK ((a, a') :: (b, b') :: rest) cs x) := by
  obtain ⟨p₀, ps, rfl⟩ : ∃ p₀ ps, P = p₀ :: ps := by
    cases P with
    | nil => exact absurd rfl hP
    | cons p₀ ps => exact ⟨p₀, ps, rfl⟩
  obtain ⟨r₀, rs, rfl⟩ : ∃ r₀ rs, Q = r₀ :: rs := by
    cases Q with
    | nil => exact absurd rfl hQ
    | cons r₀ rs => exact ⟨r₀, rs, rfl⟩
  unfold constrainedCount
  rw [length_twoEdges,
    show (p₀ :: ps).length + (r₀ :: rs).length = ps.length + 1 + (rs.length + 1) from rfl]
  apply collapse4
  intro q₁ q₂ q₃ q₄ xr hxr
  rw [mem_allBoolLists] at hxr
  have hcong : (allBoolLists (ps.length + rs.length)).countP (fun w =>
      selectedSum (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))
          ((twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest).map edgeWeight) ==
        insertTarget g (ps.length + 1 + (rs.length + 1)) U T &&
      carriesOK (twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest)
        (shiftConstraints g (ps.length + 1 + (rs.length + 1)) cs)
        (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))) =
      (allBoolLists (ps.length + rs.length)).countP (fun w =>
        selectedSum (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))
            ((twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest).map edgeWeight) ==
          insertTarget g (ps.length + 1 + (rs.length + 1)) U T &&
        carriesOK ((a, a') :: (b, b') :: rest) cs (q₁ :: q₃ :: xr)) := by
    apply List.countP_congr
    intro w hw
    rw [mem_allBoolLists] at hw
    by_cases hs : selectedSum (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w))
        ((twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest).map edgeWeight) =
      insertTarget g (ps.length + 1 + (rs.length + 1)) U T
    · have hc : carriesOK (twoEdges g (p₀ :: ps) (r₀ :: rs) a a' b b' rest)
          (shiftConstraints g (ps.length + 1 + (rs.length + 1)) cs)
          (q₁ :: q₂ :: q₃ :: q₄ :: (xr ++ w)) =
          carriesOK ((a, a') :: (b, b') :: rest) cs (q₁ :: q₃ :: xr) := by
        unfold carriesOK shiftConstraints
        rw [List.all_map]
        apply all_congr_mem
        intro hb _
        show (gapCarry (shiftGap g (ps.length + 1 + (rs.length + 1)) hb.1) _ _ == hb.2) = _
        rw [(two_carry g p₀ ps r₀ rs U allow a a' b b' rest T hp hU hlow hblock hb.1
          q₁ q₂ q₃ q₄ xr w hxr hw hs).2]
      rw [hc]
    · simp [hs]
  rw [hcong]
  by_cases hC : carriesOK ((a, a') :: (b, b') :: rest) cs (q₁ :: q₃ :: xr) = true
  · simp only [hC, Bool.and_true]
    exact two_point g p₀ ps r₀ rs U allow a a' b b' rest T hp hU hlow q₁ q₂ q₃ q₄
      (fun c d => hblock c d q₁ q₄ q₃ q₂) xr hxr
  · simp [hC]

/-! ## Degrees -/

/-- **The two-path insertion keeps degrees at most two.** -/
theorem two_degree (g : Nat) (P Q : List Nat) (a a' b b' : Nat) (rest : List (Nat × Nat))
    (hp : (P ++ Q).Perm (List.range (P.length + Q.length))) (hP : P ≠ []) (hQ : Q ≠ [])
    (hdeg : ∀ v, (endpoints ((a, a') :: (b, b') :: rest)).count v ≤ 2) :
    ∀ v, (endpoints (twoEdges g P Q a a' b b' rest)).count v ≤ 2 := by
  intro v
  have hsplit : (endpoints (twoEdges g P Q a a' b b' rest)).count v =
      ((endpoints ((a, a') :: (b, b') :: rest)).map (shiftCol g (P.length + Q.length))).count v +
        ((P.headD 0 :: P.getLastD 0 :: endpoints (internalPairs P)).map (g + ·)).count v +
        ((Q.headD 0 :: Q.getLastD 0 :: endpoints (internalPairs Q)).map (g + ·)).count v := by
    have h1 : rest.map (shiftEdge g (P.length + Q.length)) =
        rest.map (fun e => (shiftCol g (P.length + Q.length) e.1,
          shiftCol g (P.length + Q.length) e.2)) := rfl
    have h2 : endpoints (twoEdges g P Q a a' b b' rest) =
        [shiftCol g (P.length + Q.length) a, g + P.headD 0, g + Q.getLastD 0,
          shiftCol g (P.length + Q.length) a', shiftCol g (P.length + Q.length) b,
          g + Q.headD 0, g + P.getLastD 0, shiftCol g (P.length + Q.length) b'] ++
          (endpoints (rest.map (shiftEdge g (P.length + Q.length))) ++
            (endpoints (internalEdges g P) ++ endpoints (internalEdges g Q))) := by
      simp only [twoEdges, endpoints, List.flatMap_cons, List.flatMap_append]
      rfl
    have h3 : endpoints ((a, a') :: (b, b') :: rest) = a :: a' :: b :: b' :: endpoints rest := by
      simp only [endpoints, List.flatMap_cons]
      rfl
    rw [h2, h1, internalEdges_eq, internalEdges_eq,
      endpoints_map (shiftCol g (P.length + Q.length)) rest,
      endpoints_map (fun x => g + x) (internalPairs P),
      endpoints_map (fun x => g + x) (internalPairs Q), h3]
    simp only [List.map_cons, List.count_append, List.count_cons, List.count_nil]
    omega
  rw [hsplit]
  have hmem : ∀ j, P.count j + Q.count j = if j < P.length + Q.length then 1 else 0 :=
    fun j => by rw [← List.count_append, hp.count_eq j, List.count_range]
  have hblock : ∀ j, (P.headD 0 :: P.getLastD 0 :: endpoints (internalPairs P)).count j +
      (Q.headD 0 :: Q.getLastD 0 :: endpoints (internalPairs Q)).count j =
        2 * (if j < P.length + Q.length then 1 else 0) := fun j => by
    rw [path_ends_count P hP j, path_ends_count Q hQ j, ← hmem j]
    omega
  by_cases h1 : v < g
  · rw [count_map_of_iff _ _ v v (fun x => by unfold shiftCol; split <;> omega),
      count_map_of_ne _ _ v (fun x => by omega), count_map_of_ne _ _ v (fun x => by omega)]
    exact hdeg v
  · by_cases h2 : v < g + (P.length + Q.length)
    · rw [count_map_of_ne _ _ v (fun x => by unfold shiftCol; split <;> omega),
        count_map_of_iff _ _ v (v - g) (fun x => by omega),
        count_map_of_iff _ _ v (v - g) (fun x => by omega)]
      have := hblock (v - g)
      split at this <;> omega
    · rw [count_map_of_iff _ _ v (v - (P.length + Q.length))
          (fun x => by unfold shiftCol; split <;> omega),
        count_map_of_iff _ _ v (v - g) (fun x => by omega),
        count_map_of_iff _ _ v (v - g) (fun x => by omega)]
      have := hdeg (v - (P.length + Q.length))
      have := hblock (v - g)
      split at this <;> omega

/-! ## The swap of Note 10 -/

/-- A two-path block that exchanges its terminal bits as the swap does and forces its carry to
`k` in phase zero and to `¬k` in phase one. -/
def Swap (P Q : List Nat) (k : Bool) : Prop :=
  ∀ s c d lP rP lQ rQ : Bool,
    twoCount P Q (alternatingTarget s (P.length + Q.length)) c d lP rP lQ rQ =
      if d = c ∧ (rQ = lP ∧ rP = lQ) ∧ c = (k ^^ s) then 1 else 0

/-- **The swap of Note 10**, in both phases: the carry is zero in phase zero. -/
theorem swap_twoCount : Swap swapP swapQ false := by
  unfold Swap
  decide +kernel

theorem swap_perm : (swapP ++ swapQ).Perm (List.range (swapP.length + swapQ.length)) := by
  decide

/-- A sequence of insertions that realizes prescribed carries: transparent blocks and pins on
one edge, swaps on two edges. -/
inductive SwapChain :
    List (Nat × Nat) → Nat → List (Nat × Bool) → List (Nat × Nat) → Nat → Prop
  | refl (E : List (Nat × Nat)) (T : Nat) : SwapChain E T [] E T
  | transparent (E : List (Nat × Nat)) (T : Nat) (cs : List (Nat × Bool)) (g : Nat)
      (p : List Nat) (s : Bool) (a b : Nat) (rest : List (Nat × Nat))
      (E' : List (Nat × Nat)) (T' : Nat)
      (hE : E.Perm ((a, b) :: rest)) (hT : Transparent p)
      (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
      (tail : SwapChain (insertEdges g p a b rest)
        (insertTarget g p.length (alternatingTarget s p.length) T)
        (shiftConstraints g p.length cs) E' T') :
      SwapChain E T cs E' T'
  | pin (E : List (Nat × Nat)) (T : Nat) (cs : List (Nat × Bool)) (g : Nat)
      (p : List Nat) (k s : Bool) (a b : Nat) (rest : List (Nat × Nat))
      (E' : List (Nat × Nat)) (T' : Nat)
      (hE : E.Perm ((a, b) :: rest)) (hP : Pin p k)
      (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
      (tail : SwapChain (insertEdges g p a b rest)
        (insertTarget g p.length (alternatingTarget s p.length) T)
        (shiftConstraints g p.length cs) E' T') :
      SwapChain E T ((g, k ^^ s) :: cs) E' T'
  | swap (E : List (Nat × Nat)) (T : Nat) (cs : List (Nat × Bool)) (g : Nat)
      (P Q : List Nat) (k s : Bool) (a a' b b' : Nat) (rest : List (Nat × Nat))
      (E' : List (Nat × Nat)) (T' : Nat)
      (hE : E.Perm ((a, a') :: (b, b') :: rest)) (hS : Swap P Q k)
      (hp : (P ++ Q).Perm (List.range (P.length + Q.length))) (hP : P ≠ []) (hQ : Q ≠ [])
      (tail : SwapChain (twoEdges g P Q a a' b b' rest)
        (insertTarget g (P.length + Q.length) (alternatingTarget s (P.length + Q.length)) T)
        (shiftConstraints g (P.length + Q.length) cs) E' T') :
      SwapChain E T ((g, k ^^ s) :: cs) E' T'

/-- **Chains of pins and swaps.** The count with the prescribed carries equals the plain count
of the final instance, and the final instance keeps degrees at most two. -/
theorem swapChain_count {E : List (Nat × Nat)} {T : Nat} {cs : List (Nat × Bool)}
    {E' : List (Nat × Nat)} {T' : Nat} (h : SwapChain E T cs E' T')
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
  | swap E T cs g P Q k s a a' b b' rest E' T' hE hS hp hP hQ _ ih =>
    intro hdeg
    have hdeg' : ∀ v, (endpoints ((a, a') :: (b, b') :: rest)).count v ≤ 2 := fun v => by
      rw [← endpoints_perm hE v]
      exact hdeg v
    obtain ⟨h1, h2⟩ := ih (two_degree g P Q a a' b b' rest hp hP hQ hdeg')
    refine ⟨?_, h2⟩
    rw [← h1, two_constrained g P Q _ (fun c => c == (k ^^ s)) a a' b b' rest T cs hp hP hQ
      (alternatingTarget_lt s _) (lowTotal_lt g _ hdeg') (fun c d lP rP lQ rQ => by
        rw [hS s c d lP rP lQ rQ]
        simp), constrainedCount_perm hE]
    unfold constrainedCount carriesOK
    apply List.countP_congr
    intro x _
    simp only [List.all_cons, Bool.and_assoc]

/-! ## Blocks appended above every column -/

/-- **No carry leaves the top.** If every column is below `g` and the target is below `2^g`,
the prescription of a zero carry across `g` is void. -/
theorem top_carry_free (E : List (Nat × Nat)) (T g : Nat) (cs : List (Nat × Bool))
    (hE : ∀ e ∈ E, e.1 < g ∧ e.2 < g) (hT : T < 2 ^ g) :
    constrainedCount E T ((g, false) :: cs) = constrainedCount E T cs := by
  have hw : E.map (lowWeight g) = E.map edgeWeight := by
    apply List.map_congr_left
    intro e he
    obtain ⟨h1, h2⟩ := hE e he
    unfold lowWeight lowPart edgeWeight
    simp only [h1, h2, ↓reduceIte]
  unfold constrainedCount carriesOK
  apply List.countP_congr
  intro x _
  by_cases hs : selectedSum x (E.map edgeWeight) = T
  · have hc : gapCarry g E x = false := by
      unfold gapCarry
      rw [hw, hs]
      simp only [decide_eq_false_iff_not, Nat.not_le]
      exact hT
    simp [hs, hc]
  · simp [hs]

/-- **Merging two cycles with a swap appended above every column preserves the count.** -/
theorem note10_swap_top (N : Nat) (a a' b b' : Nat) (rest : List (Nat × Nat)) (T : Nat)
    (hcols : ∀ e ∈ (a, a') :: (b, b') :: rest, e.1 < N ∧ e.2 < N) (hT : T < 2 ^ N)
    (hdeg : ∀ v, (endpoints ((a, a') :: (b, b') :: rest)).count v ≤ 2) :
    solutionCount (twoEdges N swapP swapQ a a' b b' rest)
        (insertTarget N 12 (alternatingTarget false 12) T) =
      solutionCount ((a, a') :: (b, b') :: rest) T := by
  have h := (swapChain_count (SwapChain.swap _ T [] N swapP swapQ false false a a' b b' rest _ _
    (List.Perm.refl _) swap_twoCount swap_perm (by decide) (by decide)
    (SwapChain.refl _ _)) hdeg).1
  rw [show (false ^^ false) = false from rfl, top_carry_free _ T N [] hcols hT,
    constrainedCount_nil] at h
  exact h.symm

/-- Two triangles merged by the swap: the count `1` of the target `45` survives. -/
theorem two_triangles_swap :
    solutionCount (twoEdges 6 swapP swapQ 0 1 3 4 [(1, 2), (2, 0), (4, 5), (5, 3)])
        (insertTarget 6 12 (alternatingTarget false 12) 45) = 1 := by
  rw [note10_swap_top 6 0 1 3 4 _ 45 (by decide) (by decide) (fun v => by
    match v with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | n + 6 => simp [endpoints])]
  decide

/-! ## The pipeline of Note 10 on a small instance -/

/-- **The pin of Note 10** in both phases: the carry is zero in phase zero. -/
theorem pinPath_pin : Pin pinPath false := by
  intro s c d l r
  rw [blockCount_eq_fast _ (by decide)]
  revert s c d l r
  decide +kernel

/-- The two triangles after the pin at the gap `3`. -/
def pinnedTriangles : List (Nat × Nat) :=
  insertEdges 3 pinPath 0 1 [(1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]

/-- The remaining edges when the swap cuts `(1, 2)` and `(15, 16)`. -/
def pinnedRest : List (Nat × Nat) := (pinnedTriangles.erase (1, 2)).erase (15, 16)

/-- **Pin, then swap.** Two triangles with the target `45`: the pin of Note 10 at the gap `3`
prescribes a zero carry there, the swap appended above every column merges the two cycles. The
final count equals the count with both carries prescribed, which is `1`. -/
theorem two_triangles_chain :
    solutionCount (twoEdges 18 swapP swapQ 1 2 15 16 pinnedRest)
        (insertTarget 18 12 (alternatingTarget false 12)
          (insertTarget 3 12 (alternatingTarget false 12) 45)) =
      constrainedCount [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)] 45
        [(3, false), (6, false)] ∧
    constrainedCount [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)] 45
        [(3, false), (6, false)] = 1 := by
  have hdeg : ∀ v, (endpoints [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]).count v ≤ 2 :=
    fun v => by
      match v with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | 4 => decide
      | 5 => decide
      | n + 6 => simp [endpoints]
  have hperm : pinnedTriangles.Perm ((1, 2) :: (15, 16) :: pinnedRest) := by decide
  refine ⟨(swapChain_count (SwapChain.pin _ 45 [(6, false)] 3 pinPath false false 0 1
    [(1, 2), (2, 0), (3, 4), (4, 5), (5, 3)] _ _ (List.Perm.refl _) pinPath_pin (by decide)
    (by decide) (SwapChain.swap pinnedTriangles _ [] 18 swapP swapQ false false 1 2 15 16
      pinnedRest _ _ hperm swap_twoCount swap_perm (by decide) (by decide)
      (SwapChain.refl _ _))) hdeg).1.symm, ?_⟩
  decide

end Instances

end OpenNotebook
