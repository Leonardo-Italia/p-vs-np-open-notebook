import OpenNotebook.CarryTracking
import OpenNotebook.SubcubicBlock

set_option autoImplicit false
set_option warningAsError true

/-!
# Replacing a column by a block (Note 12)

Note 12 replaces a column `u` with target bit `t`, met by exactly two selection edges `(u, v)`
and `(u, w)`, by a block of `m` consecutive columns with a selection path `p`. The edge to `w`
attaches at the first column of the path, the edge to `v` at the last. The old columns above `u`
move up by `m - 1`, and the bit `t` of the target is replaced by the block target `U`.

`substitute_count`: if the block has the signature of the old column, that is, it accepts the
boundary setting `(c, l, d, r)` exactly when `c + l + r = t + 2d`, with one completion each, then
the replacement preserves the number of solutions. `seven_substitute` applies this to the
seven-column block, whose signature is `sevenBlock_blockCount`. `substitute_degree` keeps degrees
at most two. `replaceChain_count` composes replacements, endpoint reversals and transparent
insertions. `OrderedReplacement` constructs a chain in the numerical order of Note 12.
-/

namespace OpenNotebook

namespace Instances

/-! ## The replaced instance -/

/-- Replace the column `u`, met by the edges `(u, v)` and `(u, w)`, by the block `p`. -/
def substEdges (u : Nat) (p : List Nat) (v w : Nat) (rest : List (Nat × Nat)) :
    List (Nat × Nat) :=
  (u + p.getLastD 0, shiftCol (u + 1) (p.length - 1) v) ::
    (u + p.headD 0, shiftCol (u + 1) (p.length - 1) w) ::
      (rest.map (shiftEdge (u + 1) (p.length - 1)) ++ internalEdges u p)

/-- The target with the bit at `u` replaced by the `m` bits of `U`. -/
def substTarget (u m U T : Nat) : Nat := T % 2 ^ u + 2 ^ u * (U + 2 ^ m * (T / 2 ^ (u + 1)))

theorem pow_off (u x : Nat) (hx : x ≠ u) :
    2 ^ x = lowPart u x + 2 ^ (u + 1) * highPart (u + 1) x := by
  unfold lowPart highPart
  by_cases h : x < u
  · simp only [h, show x < u + 1 by omega, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
  · simp only [h, show ¬ x < u + 1 by omega, ↓reduceIte, Nat.zero_add]
    rw [← Nat.pow_add]
    congr 1
    omega

theorem pow_off_shift (u k x : Nat) (hx : x ≠ u) :
    2 ^ shiftCol (u + 1) k x = lowPart u x + 2 ^ (u + 1 + k) * highPart (u + 1) x := by
  unfold shiftCol lowPart highPart
  by_cases h : x < u
  · simp only [h, show x < u + 1 by omega, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
  · simp only [h, show ¬ x < u + 1 by omega, ↓reduceIte, Nat.zero_add]
    rw [← Nat.pow_add]
    congr 1
    omega

theorem subst_sum (u p₀ : Nat) (prest : List Nat) (v w : Nat) (rest : List (Nat × Nat))
    (hv : v ≠ u) (hw : w ≠ u) (hrest : ∀ e ∈ rest, e.1 ≠ u ∧ e.2 ≠ u)
    (r l : Bool) (xr W : List Bool) (hxr : xr.length = rest.length)
    (hW : W.length = prest.length) :
    selectedSum (r :: l :: (xr ++ W)) ((substEdges u (p₀ :: prest) v w rest).map edgeWeight) =
      (selectedSum xr (rest.map (lowWeight u)) + r.toNat * lowPart u v +
          l.toNat * lowPart u w) +
        2 ^ u * (portSum (p₀ :: prest) (l :: (W ++ [r])) +
          2 ^ (prest.length + 1) * (selectedSum xr (rest.map (highWeight (u + 1))) +
            r.toNat * highPart (u + 1) v + l.toNat * highPart (u + 1) w)) := by
  unfold substEdges
  simp only [List.map_cons, List.map_append, selectedSum_cons, List.length_cons,
    Nat.add_sub_cancel, List.headD_cons]
  rw [selectedSum_append xr W _ _ (by simp [hxr]), portSum_eq p₀ prest W l r hW,
    internal_weights, selectedSum_mul_const]
  have hs : (rest.map (shiftEdge (u + 1) prest.length)).map edgeWeight =
      rest.map (fun e => lowWeight u e + 2 ^ (u + 1 + prest.length) * highWeight (u + 1) e) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    show edgeWeight (shiftEdge _ _ e) = _
    unfold edgeWeight shiftEdge lowWeight highWeight
    rw [pow_off_shift u _ _ (hrest e he).1, pow_off_shift u _ _ (hrest e he).2, Nat.mul_add]
    omega
  rw [hs, selectedSum_map_add, selectedSum_map_mul]
  simp only [edgeWeight, pow_off_shift u _ v hv, pow_off_shift u _ w hw, Nat.pow_add]
  generalize selectedSum xr (rest.map (lowWeight u)) = Lr
  generalize selectedSum xr (rest.map (highWeight (u + 1))) = Hr
  generalize selectedSum W (pathWeights (p₀ :: prest)) = Y
  generalize 2 ^ u = X
  generalize 2 ^ prest.length = Z
  grind

theorem subst_old_sum (u v w : Nat) (rest : List (Nat × Nat)) (hv : v ≠ u) (hw : w ≠ u)
    (hrest : ∀ e ∈ rest, e.1 ≠ u ∧ e.2 ≠ u) (r l : Bool) (xr : List Bool) :
    selectedSum (r :: l :: xr) (((u, v) :: (u, w) :: rest).map edgeWeight) =
      (selectedSum xr (rest.map (lowWeight u)) + r.toNat * lowPart u v +
          l.toNat * lowPart u w) +
        2 ^ u * ((r.toNat + l.toNat) + 2 * (selectedSum xr (rest.map (highWeight (u + 1))) +
            r.toNat * highPart (u + 1) v + l.toNat * highPart (u + 1) w)) := by
  simp only [List.map_cons, selectedSum_cons]
  have hs : rest.map edgeWeight =
      rest.map (fun e => lowWeight u e + 2 ^ (u + 1) * highWeight (u + 1) e) := by
    apply List.map_congr_left
    intro e he
    unfold edgeWeight lowWeight highWeight
    rw [pow_off u _ (hrest e he).1, pow_off u _ (hrest e he).2, Nat.mul_add]
    omega
  rw [hs, selectedSum_map_add, selectedSum_map_mul]
  simp only [edgeWeight, pow_off u v hv, pow_off u w hw, Nat.pow_succ]
  generalize selectedSum xr (rest.map (lowWeight u)) = Lr
  generalize selectedSum xr (rest.map (highWeight (u + 1))) = Hr
  generalize 2 ^ u = X
  grind

/-! ## One outer selection -/

theorem count_split_some (g n A B TL TH U : Nat) (ys : List (List Bool)) (P₀ : List Bool → Nat)
    (hA : A < 2 ^ (g + 1)) (hTL : TL < 2 ^ g) (hU : U < 2 ^ n)
    (hP : ∀ y ∈ ys, P₀ y + 1 < 2 ^ (n + 1)) (c d : Bool) (hc : A = TL + 2 ^ g * c.toNat)
    (hd : d.toNat + B = TH) :
    ys.countP (fun y => A + 2 ^ g * (P₀ y + 2 ^ n * B) == TL + 2 ^ g * (U + 2 ^ n * TH)) =
      ys.countP (fun y => c.toNat + P₀ y == U + 2 ^ n * d.toNat) := by
  apply List.countP_congr
  intro y hy
  simp only [beq_iff_eq]
  constructor
  · intro h
    obtain ⟨c', d', h1, h2, h3⟩ := solution_split g n A B TL TH U (P₀ y) hA hTL hU (hP y hy) h
    have e1 : c' = c := gap_carry_unique g TL A c' c h1 hc
    have e2 : d' = d := by
      cases d' <;> cases d <;> simp only [Bool.toNat_false, Bool.toNat_true] at h3 hd <;>
        first | rfl | omega
    subst e1 e2
    exact h2
  · intro h
    rw [hc, ← hd]
    have : 2 ^ g * (c.toNat + P₀ y) + 2 ^ g * (2 ^ n * B) =
        2 ^ g * (U + 2 ^ n * d.toNat) + 2 ^ g * (2 ^ n * B) := by rw [h]
    simp only [Nat.mul_add] at this ⊢
    omega

theorem count_split_none (g n A B TL TH U : Nat) (ys : List (List Bool)) (P₀ : List Bool → Nat)
    (hA : A < 2 ^ (g + 1)) (hTL : TL < 2 ^ g) (hU : U < 2 ^ n)
    (hP : ∀ y ∈ ys, P₀ y + 1 < 2 ^ (n + 1))
    (hno : ¬ ∃ c d : Bool, A = TL + 2 ^ g * c.toNat ∧ d.toNat + B = TH) :
    ys.countP (fun y => A + 2 ^ g * (P₀ y + 2 ^ n * B) == TL + 2 ^ g * (U + 2 ^ n * TH)) = 0 := by
  rw [List.countP_eq_zero]
  intro y hy h
  simp only [beq_iff_eq] at h
  obtain ⟨c, d, h1, _, h3⟩ := solution_split g n A B TL TH U (P₀ y) hA hTL hU (hP y hy) h
  exact hno ⟨c, d, h1, h3⟩

theorem target_bit (u T : Nat) (t : Bool) (ht : (T / 2 ^ u) % 2 = t.toNat) :
    T = T % 2 ^ u + 2 ^ u * (t.toNat + 2 * (T / 2 ^ (u + 1))) := by
  have h1 := Nat.mod_add_div T (2 ^ u)
  have h2 := Nat.mod_add_div (T / 2 ^ u) 2
  have h3 : T / 2 ^ u / 2 = T / 2 ^ (u + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  rw [h3, ht] at h2
  rw [← h2] at h1
  omega

/-- **One outer selection.** -/
theorem subst_point (u p₀ : Nat) (prest : List Nat) (v w : Nat) (rest : List (Nat × Nat))
    (T U : Nat) (t : Bool) (hv : v ≠ u) (hw : w ≠ u) (hrest : ∀ e ∈ rest, e.1 ≠ u ∧ e.2 ≠ u)
    (hp : (p₀ :: prest).Perm (List.range (prest.length + 1)))
    (hU : U < 2 ^ (prest.length + 1)) (ht : (T / 2 ^ u) % 2 = t.toNat)
    (hlow : lowTotal u ((u, v) :: (u, w) :: rest) < 2 ^ (u + 1))
    (hblock : ∀ c d l r : Bool, blockCount (p₀ :: prest) U c d l r =
      if c.toNat + l.toNat + r.toNat = t.toNat + 2 * d.toNat then 1 else 0)
    (r l : Bool) (xr : List Bool) (hxr : xr.length = rest.length) :
    (allBoolLists prest.length).countP (fun W =>
      selectedSum (r :: l :: (xr ++ W)) ((substEdges u (p₀ :: prest) v w rest).map edgeWeight) ==
        substTarget u (prest.length + 1) U T) =
      if (selectedSum (r :: l :: xr) (((u, v) :: (u, w) :: rest).map edgeWeight) == T) = true
      then 1 else 0 := by
  have hX : 0 < 2 ^ u := Nat.pow_pos (by decide)
  have hTL : T % 2 ^ u < 2 ^ u := Nat.mod_lt _ hX
  have hT := target_bit u T t ht
  rw [lowTotal_cons, lowTotal_cons, lowTotal_eq] at hlow
  have hlu : lowPart u u = 0 := by unfold lowPart; simp
  simp only [lowWeight, hlu, Nat.zero_add] at hlow
  generalize hA : selectedSum xr (rest.map (lowWeight u)) + r.toNat * lowPart u v +
    l.toNat * lowPart u w = A
  generalize hB : selectedSum xr (rest.map (highWeight (u + 1))) +
    r.toNat * highPart (u + 1) v + l.toNat * highPart (u + 1) w = B
  have hAlt : A < 2 ^ (u + 1) := by
    have h1 := selectedSum_le xr (rest.map (lowWeight u))
    have h2 : r.toNat * lowPart u v ≤ lowPart u v := by cases r <;> simp
    have h3 : l.toNat * lowPart u w ≤ lowPart u w := by cases l <;> simp
    omega
  have hcongr : (allBoolLists prest.length).countP (fun W =>
      selectedSum (r :: l :: (xr ++ W)) ((substEdges u (p₀ :: prest) v w rest).map edgeWeight) ==
        substTarget u (prest.length + 1) U T) =
      (allBoolLists prest.length).countP (fun W =>
        A + 2 ^ u * (portSum (p₀ :: prest) (l :: (W ++ [r])) + 2 ^ (prest.length + 1) * B) ==
          T % 2 ^ u + 2 ^ u * (U + 2 ^ (prest.length + 1) * (T / 2 ^ (u + 1)))) := by
    apply List.countP_congr
    intro W hW
    rw [mem_allBoolLists] at hW
    rw [subst_sum u p₀ prest v w rest hv hw hrest r l xr W hxr hW, hA, hB]
    rfl
  have hold : selectedSum (r :: l :: xr) (((u, v) :: (u, w) :: rest).map edgeWeight) =
      A + 2 ^ u * ((r.toNat + l.toNat) + 2 * B) := by
    rw [subst_old_sum u v w rest hv hw hrest r l xr, hA, hB]
  have hP : ∀ W ∈ allBoolLists prest.length,
      portSum (p₀ :: prest) (l :: (W ++ [r])) + 1 < 2 ^ (prest.length + 1 + 1) :=
    fun W _ => portSum_lt (p₀ :: prest) hp _
  rw [hcongr, hold]
  by_cases hcd : ∃ c d : Bool, A = T % 2 ^ u + 2 ^ u * c.toNat ∧ d.toNat + B = T / 2 ^ (u + 1)
  · obtain ⟨c, d, hc, hd⟩ := hcd
    rw [count_split_some u (prest.length + 1) A B _ _ U _ _ hAlt hTL hU hP c d hc hd]
    have hb := hblock c d l r
    unfold blockCount blockAccepts at hb
    simp only [List.length_cons, Nat.add_sub_cancel] at hb
    rw [hb]
    apply ite_cond_congr
    apply propext
    rw [beq_iff_eq]
    constructor
    · intro h
      conv => rhs; rw [hT]
      rw [hc, ← hd]
      have : 2 ^ u * (c.toNat + ((r.toNat + l.toNat) + 2 * B)) =
          2 ^ u * (t.toNat + 2 * (d.toNat + B)) := by
        congr 1
        omega
      rw [Nat.mul_add] at this
      omega
    · intro h
      rw [hc] at h
      conv at h => rhs; rw [hT]
      rw [← hd] at h
      have h' : 2 ^ u * (c.toNat + ((r.toNat + l.toNat) + 2 * B)) =
          2 ^ u * (t.toNat + 2 * (d.toNat + B)) := by
        rw [Nat.mul_add]
        omega
      have := Nat.eq_of_mul_eq_mul_left hX h'
      omega
  · rw [count_split_none u (prest.length + 1) A B _ _ U _ _ hAlt hTL hU hP hcd]
    have hne : ¬ (A + 2 ^ u * ((r.toNat + l.toNat) + 2 * B) == T) = true := by
      rw [beq_iff_eq]
      intro h
      conv at h => rhs; rw [hT]
      obtain ⟨c, h1, h2⟩ := (split_gap u A _ _ _ hTL hAlt).mp h
      have hK : (c.toNat + (r.toNat + l.toNat)) < 2 ^ (1 + 1) := by
        cases c <;> cases r <;> cases l <;> decide
      have hK' : (c.toNat + (r.toNat + l.toNat)) + 2 ^ 1 * B =
          t.toNat + 2 ^ 1 * (T / 2 ^ (u + 1)) := by
        simp only [Nat.pow_one]
        omega
      have ht1 : t.toNat < 2 ^ 1 := by cases t <;> decide
      obtain ⟨d, _, h4⟩ := (split_gap 1 _ B _ _ ht1 hK).mp hK'
      exact hcd ⟨c, d, h1, h4⟩
    simp only [hne, Bool.false_eq_true, ↓reduceIte]

/-! ## The replacement theorem -/

theorem collapse_two (m k : Nat) (F G : List Bool → Bool)
    (h : ∀ r l : Bool, ∀ xr ∈ allBoolLists m,
      (allBoolLists k).countP (fun W => F (r :: l :: (xr ++ W))) =
        if G (r :: l :: xr) = true then 1 else 0) :
    (allBoolLists (m + k + 1 + 1)).countP F = (allBoolLists (m + 1 + 1)).countP G := by
  have hstep : ∀ r l : Bool, (allBoolLists (m + k)).countP (fun x => F (r :: l :: x)) =
      (allBoolLists m).countP (fun xr => G (r :: l :: xr)) := by
    intro r l
    rw [countP_allBoolLists_add, List.map_congr_left (h r l)]
    exact sum_ite_eq_countP _ _
  rw [countP_allBoolLists_succ (m + k + 1), countP_allBoolLists_succ (m + k),
    countP_allBoolLists_succ (m + k), countP_allBoolLists_succ (m + 1),
    countP_allBoolLists_succ m, countP_allBoolLists_succ m, hstep, hstep, hstep, hstep]

theorem length_substEdges (u p₀ : Nat) (prest : List Nat) (v w : Nat)
    (rest : List (Nat × Nat)) :
    (substEdges u (p₀ :: prest) v w rest).length = rest.length + prest.length + 1 + 1 := by
  simp only [substEdges, List.length_cons, List.length_append, List.length_map,
    length_internalEdges]
  omega

/-- **Replacing a column by a block with its signature preserves the count.** -/
theorem substitute_count (u v w : Nat) (rest : List (Nat × Nat)) (T : Nat) (p : List Nat)
    (U : Nat) (t : Bool) (hv : v ≠ u) (hw : w ≠ u) (hrest : ∀ e ∈ rest, e.1 ≠ u ∧ e.2 ≠ u)
    (hp : p.Perm (List.range p.length)) (hne : p ≠ []) (hU : U < 2 ^ p.length)
    (ht : (T / 2 ^ u) % 2 = t.toNat)
    (hlow : lowTotal u ((u, v) :: (u, w) :: rest) < 2 ^ (u + 1))
    (hblock : ∀ c d l r : Bool, blockCount p U c d l r =
      if c.toNat + l.toNat + r.toNat = t.toNat + 2 * d.toNat then 1 else 0) :
    solutionCount (substEdges u p v w rest) (substTarget u p.length U T) =
      solutionCount ((u, v) :: (u, w) :: rest) T := by
  obtain ⟨p₀, prest, rfl⟩ : ∃ p₀ prest, p = p₀ :: prest := by
    cases p with
    | nil => exact absurd rfl hne
    | cons p₀ prest => exact ⟨p₀, prest, rfl⟩
  unfold solutionCount
  rw [length_substEdges, show ((u, v) :: (u, w) :: rest).length = rest.length + 1 + 1 from rfl,
    show (p₀ :: prest).length = prest.length + 1 from rfl]
  exact collapse_two rest.length prest.length _ _ (fun r l xr hxr =>
    subst_point u p₀ prest v w rest T U t hv hw hrest hp hU ht hlow hblock r l xr
      ((mem_allBoolLists _ _).mp hxr))

/-- **The seven-column replacement of Note 12 preserves the count.** -/
theorem seven_substitute (u v w : Nat) (rest : List (Nat × Nat)) (T : Nat) (t : Bool)
    (hv : v ≠ u) (hw : w ≠ u) (hrest : ∀ e ∈ rest, e.1 ≠ u ∧ e.2 ≠ u)
    (ht : (T / 2 ^ u) % 2 = t.toNat)
    (hlow : lowTotal u ((u, v) :: (u, w) :: rest) < 2 ^ (u + 1)) :
    solutionCount (substEdges u (List.range 7) v w rest) (substTarget u 7 (alternatingTarget t 7) T) =
      solutionCount ((u, v) :: (u, w) :: rest) T :=
  substitute_count u v w rest T (List.range 7) _ t hv hw hrest (by decide) (by decide)
    (alternatingTarget_lt t 7) ht hlow (sevenBlock_blockCount t)

/-! ## Degrees -/

theorem count_map_of_iff_mem (f : Nat → Nat) (l : List Nat) (z y : Nat)
    (h : ∀ x ∈ l, f x = z ↔ x = y) : (l.map f).count z = l.count y := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons,
      ih (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))]
    by_cases hx : x = y
    · subst hx
      have hf : f x = z := (h x List.mem_cons_self).mpr rfl
      simp [hf]
    · have hf : f x ≠ z := fun e => hx ((h x List.mem_cons_self).mp e)
      simp [hx, hf]

theorem count_map_of_ne_mem (f : Nat → Nat) (l : List Nat) (z : Nat) (h : ∀ x ∈ l, f x ≠ z) :
    (l.map f).count z = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.count_cons, ih (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))]
    simp [h x List.mem_cons_self]

theorem count_le_of_not (l : List Nat) (u y : Nat) (hy : y ≠ u) :
    (u :: l).count y = l.count y := by
  rw [List.count_cons]
  simp [Ne.symm hy]

/-- **The replacement keeps degrees at most two.** -/
theorem substitute_degree (u v w : Nat) (rest : List (Nat × Nat)) (p : List Nat)
    (hv : v ≠ u) (hw : w ≠ u) (hrest : ∀ e ∈ rest, e.1 ≠ u ∧ e.2 ≠ u)
    (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
    (hdeg : ∀ z, (endpoints ((u, v) :: (u, w) :: rest)).count z ≤ 2) :
    ∀ z, (endpoints (substEdges u p v w rest)).count z ≤ 2 := by
  intro z
  have hmemR : ∀ x ∈ endpoints rest, x ≠ u := by
    intro x hx
    unfold endpoints at hx
    rw [List.mem_flatMap] at hx
    obtain ⟨e, he, hx⟩ := hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hrest e he).1
    · exact (hrest e he).2
  have hmem : ∀ x ∈ v :: w :: endpoints rest, x ≠ u := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hv
    · exact hw
    · exact hmemR x hx
  have hsplit : (endpoints (substEdges u p v w rest)).count z =
      ((v :: w :: endpoints rest).map (shiftCol (u + 1) (p.length - 1))).count z +
        ((p.headD 0 :: p.getLastD 0 :: endpoints (internalPairs p)).map (u + ·)).count z := by
    have h1 : rest.map (shiftEdge (u + 1) (p.length - 1)) =
        rest.map (fun e => (shiftCol (u + 1) (p.length - 1) e.1,
          shiftCol (u + 1) (p.length - 1) e.2)) := rfl
    have h2 : endpoints (substEdges u p v w rest) =
        [u + p.getLastD 0, shiftCol (u + 1) (p.length - 1) v, u + p.headD 0,
          shiftCol (u + 1) (p.length - 1) w] ++
          (endpoints (rest.map (shiftEdge (u + 1) (p.length - 1))) ++
            endpoints (internalEdges u p)) := by
      simp only [substEdges, endpoints, List.flatMap_cons, List.flatMap_append]
      rfl
    rw [h2, h1, internalEdges_eq, endpoints_map (shiftCol (u + 1) (p.length - 1)) rest,
      endpoints_map (fun x => u + x) (internalPairs p)]
    simp only [List.map_cons, List.count_append, List.count_cons, List.count_nil]
    omega
  have hold : ∀ z', (endpoints ((u, v) :: (u, w) :: rest)).count z' =
      (u :: v :: u :: w :: endpoints rest).count z' := fun z' => by
    simp only [endpoints, List.flatMap_cons, List.cons_append, List.nil_append]
  have hblock : ∀ j, (p.headD 0 :: p.getLastD 0 :: endpoints (internalPairs p)).count j =
      2 * (if j < p.length then 1 else 0) := fun j => by
    rw [path_ends_count p hne j, hp.count_eq j, List.count_range]
  have hlen : 1 ≤ p.length := by
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  rw [hsplit]
  by_cases h1 : z < u
  · rw [count_map_of_iff_mem _ _ z z (fun x hx => by
        have := hmem x hx
        unfold shiftCol
        split <;> omega),
      count_map_of_ne _ _ z (fun x => by omega)]
    have := hdeg z
    rw [hold] at this
    simp only [List.count_cons] at this ⊢
    omega
  · by_cases h2 : z < u + p.length
    · rw [count_map_of_ne_mem _ _ z (fun x hx => by
          have := hmem x hx
          unfold shiftCol
          split <;> omega),
        count_map_of_iff _ _ z (z - u) (fun x => by omega), hblock]
      split <;> omega
    · rw [count_map_of_iff_mem _ _ z (z - (p.length - 1)) (fun x hx => by
          have := hmem x hx
          unfold shiftCol
          split <;> omega),
        count_map_of_iff _ _ z (z - u) (fun x => by omega), hblock]
      have := hdeg (z - (p.length - 1))
      rw [hold] at this
      have hj : (if z - u < p.length then 1 else 0) = 0 := ite_eq_right (by omega)
      rw [hj]
      simp only [List.count_cons] at this ⊢
      omega

/-! ## Chains of replacements -/

/-- Write each edge incident to `u` with `u` first. The edge positions stay fixed. -/
def faceAt (u : Nat) (E : List (Nat × Nat)) : List (Nat × Nat) :=
  E.map fun e => if e.2 = u then e.swap else e

/-- Reversing the endpoint order leaves the weights unchanged, even for parallel edges. -/
theorem faceAt_count (u : Nat) (E : List (Nat × Nat)) (T : Nat) :
    solutionCount (faceAt u E) T = solutionCount E T := by
  rw [solutionCount_eq, solutionCount_eq, faceAt, List.map_map]
  apply congrArg (fun ws => numSubsets ws T)
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply]
  split
  · exact Nat.add_comm _ _
  · rfl

theorem faceAt_endpoints (u : Nat) (E : List (Nat × Nat)) :
    (endpoints (faceAt u E)).Perm (endpoints E) := by
  induction E with
  | nil => exact List.Perm.refl _
  | cons e E ih =>
    change (endpoints ((if e.2 = u then e.swap else e) :: faceAt u E)).Perm _
    split
    · exact (List.Perm.swap _ _ _).trans (ih.cons e.2 |>.cons e.1)
    · exact ih.cons e.2 |>.cons e.1

/-- A sequence of seven-column replacements, reorientations and transparent insertions. -/
inductive ReplaceChain : List (Nat × Nat) → Nat → List (Nat × Nat) → Nat → Prop
  | refl (E : List (Nat × Nat)) (T : Nat) : ReplaceChain E T E T
  | reorient (E : List (Nat × Nat)) (T u : Nat) (E' : List (Nat × Nat)) (T' : Nat)
      (tail : ReplaceChain (faceAt u E) T E' T') : ReplaceChain E T E' T'
  | replace (E : List (Nat × Nat)) (T : Nat) (u v w : Nat) (rest : List (Nat × Nat)) (t : Bool)
      (E' : List (Nat × Nat)) (T' : Nat)
      (hE : E.Perm ((u, v) :: (u, w) :: rest)) (hv : v ≠ u) (hw : w ≠ u)
      (hrest : ∀ e ∈ rest, e.1 ≠ u ∧ e.2 ≠ u) (ht : (T / 2 ^ u) % 2 = t.toNat)
      (tail : ReplaceChain (substEdges u (List.range 7) v w rest)
        (substTarget u 7 (alternatingTarget t 7) T) E' T') :
      ReplaceChain E T E' T'
  | transparent (E : List (Nat × Nat)) (T : Nat) (g : Nat) (p : List Nat) (s : Bool) (a b : Nat)
      (rest : List (Nat × Nat)) (E' : List (Nat × Nat)) (T' : Nat)
      (hE : E.Perm ((a, b) :: rest)) (hT : Transparent p)
      (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
      (tail : ReplaceChain (insertEdges g p a b rest)
        (insertTarget g p.length (alternatingTarget s p.length) T) E' T') :
      ReplaceChain E T E' T'

/-- **Replacements preserve the count.** -/
theorem replaceChain_count {E : List (Nat × Nat)} {T : Nat} {E' : List (Nat × Nat)} {T' : Nat}
    (h : ReplaceChain E T E' T') (hdeg : ∀ z, (endpoints E).count z ≤ 2) :
    solutionCount E' T' = solutionCount E T ∧ ∀ z, (endpoints E').count z ≤ 2 := by
  revert hdeg
  induction h with
  | refl E T => exact fun hdeg => ⟨rfl, hdeg⟩
  | reorient E T u E' T' _ ih =>
    intro hdeg
    rw [← faceAt_count u E T]
    exact ih fun z => by rw [(faceAt_endpoints u E).count_eq z]; exact hdeg z
  | replace E T u v w rest t E' T' hE hv hw hrest ht _ ih =>
    intro hdeg
    have hdeg' : ∀ z, (endpoints ((u, v) :: (u, w) :: rest)).count z ≤ 2 := fun z => by
      rw [← endpoints_perm hE z]
      exact hdeg z
    obtain ⟨h1, h2⟩ := ih (substitute_degree u v w rest (List.range 7) hv hw hrest (by decide)
      (by decide) hdeg')
    refine ⟨?_, h2⟩
    rw [h1, seven_substitute u v w rest T t hv hw hrest ht (lowTotal_lt u _ hdeg'),
      solutionCount_perm hE.symm]
  | transparent E T g p s a b rest E' T' hE hT hp hne _ ih =>
    intro hdeg
    have hdeg' : ∀ z, (endpoints ((a, b) :: rest)).count z ≤ 2 := fun z => by
      rw [← endpoints_perm hE z]
      exact hdeg z
    obtain ⟨h1, h2⟩ := ih (insert_degree g p a b rest hp hne hdeg')
    refine ⟨?_, h2⟩
    rw [h1, transparent_insert g p s a b rest T hT hp hne (lowTotal_lt g _ hdeg'),
      solutionCount_perm hE.symm]

/-- Replacing the column `1` of a triangle, for the target `5 = 101₂`, keeps its single
solution; both counts are evaluated directly. -/
theorem triangle_replace_check :
    solutionCount (substEdges 1 (List.range 7) 0 2 [(2, 0)])
        (substTarget 1 7 (alternatingTarget false 7) 5) = 1 ∧
      solutionCount [(1, 0), (1, 2), (2, 0)] 5 = 1 := by
  rw [solutionCount_eq, solutionCount_eq]
  decide +kernel

end Instances

end OpenNotebook
