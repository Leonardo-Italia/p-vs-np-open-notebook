import OpenNotebook.ColumnReplacement

set_option autoImplicit false
set_option warningAsError true

/-!
# Consecutive column replacements (Note 12)

At each step the next original column shifts up by six. It may now be the second endpoint
of a wire left by the preceding block. Put it first before permuting the two wires to
the front. The number of steps and the current position are indices of `InOrder`.
-/

namespace OpenNotebook.Instances

/-- Two incident edges, with no loop at the column. Parallel edges are allowed. -/
def ReadyAt (E : List (Nat × Nat)) (u : Nat) : Prop :=
  (endpoints E).count u = 2 ∧ (u, u) ∉ E

private theorem take_incident (E : List (Nat × Nat)) (u : Nat)
    (hs : ∀ e ∈ E, e.2 ≠ u) (hp : 0 < (endpoints E).count u) :
    ∃ v F, E.Perm ((u, v) :: F) ∧ v ≠ u ∧ (∀ e ∈ F, e.2 ≠ u) ∧
      (endpoints E).count u = (endpoints F).count u + 1 := by
  obtain ⟨⟨a, b⟩, he, hu⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp hp)
  have hb : b ≠ u := hs _ he
  have ha : a = u := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    exact (hu.resolve_right (Ne.symm hb)).symm
  subst a
  have p := List.perm_cons_erase he
  refine ⟨b, _, p, hb, fun e hm => hs e (p.mem_iff.mpr (List.mem_cons_of_mem _ hm)), ?_⟩
  rw [endpoints_perm p u]
  simp [endpoints, hb]

/-- Every ready column can be presented to the two-edge replacement rule. -/
theorem faceAt_pair (E : List (Nat × Nat)) (u : Nat) (h : ReadyAt E u) :
    ∃ v w rest, (faceAt u E).Perm ((u, v) :: (u, w) :: rest) ∧
      v ≠ u ∧ w ≠ u ∧ ∀ e ∈ rest, e.1 ≠ u ∧ e.2 ≠ u := by
  have hs : ∀ e ∈ faceAt u E, e.2 ≠ u := by
    intro e he
    obtain ⟨⟨a, b⟩, hm, rfl⟩ := List.mem_map.mp he
    simp only [Prod.swap]
    split
    · intro ha
      apply h.2
      simpa only [show a = u from ha, show b = u by assumption] using hm
    · assumption
  have hc := (faceAt_endpoints u E).count_eq u
  rw [h.1] at hc
  obtain ⟨v, F, p, hv, hs', h₁⟩ := take_incident _ u hs (by omega)
  obtain ⟨w, rest, q, hw, hs'', h₂⟩ := take_incident F u hs' (by omega)
  refine ⟨v, w, rest, p.trans (q.cons _), hv, hw, ?_⟩
  intro e he
  refine ⟨fun heq => ?_, hs'' _ he⟩
  have hm : u ∈ endpoints rest :=
    List.mem_flatMap.mpr ⟨e, he, by simp [heq]⟩
  have := List.count_pos_iff.mpr hm
  omega

private theorem ready_present (E : List (Nat × Nat)) (u x : Nat) (F : List (Nat × Nat))
    (p : (faceAt u E).Perm F) (h : ReadyAt E x) : ReadyAt F x := by
  refine ⟨by rw [← endpoints_perm p, (faceAt_endpoints u E).count_eq, h.1], ?_⟩
  intro hl
  obtain ⟨⟨a, b⟩, hm, he⟩ := List.mem_map.mp (p.mem_iff.mpr hl)
  apply h.2
  split at he <;> simp only [Prod.swap, Prod.mk.injEq] at he <;> simpa [he.1, he.2] using hm

/-- Old columns above the replacement keep their degree and remain free of loops. -/
theorem ready_shift (u v w x : Nat) (rest : List (Nat × Nat)) (hx : u < x)
    (h : ReadyAt ((u, v) :: (u, w) :: rest) x) :
    ReadyAt (substEdges u (List.range 7) v w rest) (x + 6) := by
  let f := shiftCol (u + 1) 6
  have hf : ∀ a, f a = x + 6 ↔ a = x := by
    intro a
    unfold f shiftCol
    split <;> omega
  let R := rest.map (fun e => (f e.1, f e.2))
  let I := internalEdges u (List.range 7)
  have hi : x + 6 ∉ endpoints I := by
    unfold I
    rw [internalEdges_eq, endpoints_map]
    intro hm
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hm
    have hmax : ∀ i ∈ endpoints (internalPairs (List.range 7)), i ≤ 6 := by decide
    have := hmax j hj
    omega
  change ReadyAt ((u + 6, f v) :: (u + 0, f w) :: (R ++ I)) (x + 6)
  constructor
  · have cr : (endpoints R).count (x + 6) = (endpoints rest).count x := by
      unfold R
      rw [endpoints_map, count_map_of_iff _ _ _ _ hf]
    have ci := List.count_eq_zero_of_not_mem hi
    have old := h.1
    change (u :: v :: u :: w :: endpoints rest).count x = 2 at old
    change ((u + 6) :: f v :: (u + 0) :: f w :: endpoints (R ++ I)).count (x + 6) = 2
    have hsplit : endpoints (R ++ I) = endpoints R ++ endpoints I := List.flatMap_append
    rw [hsplit]
    have hu : u ≠ x := by omega
    have hl : u + 0 ≠ x + 6 := by omega
    have hr : u + 6 ≠ x + 6 := by omega
    simp only [List.count_cons, List.count_append, beq_iff_eq, hf, cr, ci, hu, hl, hr, ↓reduceIte] at old ⊢
    omega
  · intro hm
    simp only [List.mem_cons, List.mem_append, Prod.mk.injEq] at hm
    rcases hm with he | he | hr | hI
    · omega
    · omega
    · obtain ⟨⟨a, b⟩, he, eq⟩ := List.mem_map.mp hr
      have ha := (hf a).mp (congrArg Prod.fst eq)
      have hb := (hf b).mp (congrArg Prod.snd eq)
      apply h.2
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa [ha, hb] using he))
    · exact hi (List.mem_flatMap.mpr ⟨_, hI, by simp⟩)

/-- Replace exactly `n` consecutive old columns starting at `u`.
After replacing one column by seven, the next old column is at `u + 7`. -/
inductive InOrder : Nat → Nat → List (Nat × Nat) → Nat → List (Nat × Nat) → Nat → Prop
  | done (u : Nat) (E : List (Nat × Nat)) (T : Nat) : InOrder u 0 E T E T
  | step {u n : Nat} {E : List (Nat × Nat)} {T : Nat} {v w : Nat} {rest : List (Nat × Nat)}
      {t : Bool} {E' : List (Nat × Nat)} {T' : Nat}
      (p : (faceAt u E).Perm ((u, v) :: (u, w) :: rest)) (hv : v ≠ u) (hw : w ≠ u)
      (hr : ∀ e ∈ rest, e.1 ≠ u ∧ e.2 ≠ u) (ht : (T / 2 ^ u) % 2 = t.toNat)
      (tail : InOrder (u + 7) n (substEdges u (List.range 7) v w rest)
        (substTarget u 7 (alternatingTarget t 7) T) E' T') : InOrder u (n + 1) E T E' T'

theorem InOrder.toChain {u n : Nat} {E E' : List (Nat × Nat)} {T T' : Nat}
    (h : InOrder u n E T E' T') : ReplaceChain E T E' T' := by
  induction h with
  | done => exact .refl _ _
  | @step u n E T v w rest t E' T' p hv hw hr ht _ ih =>
    exact .reorient E T u E' T' (.replace _ T u v w rest t E' T' p hv hw hr ht ih)

/-- Existence needs only the local conditions on the columns being replaced. -/
theorem inOrder_exists (n u : Nat) (E : List (Nat × Nat)) (T : Nat)
    (h : ∀ x, u ≤ x → x < u + n → ReadyAt E x) :
    ∃ E' T', InOrder u n E T E' T' := by
  induction n generalizing u E T with
  | zero => exact ⟨E, T, .done _ _ _⟩
  | succ n ih =>
    obtain ⟨v, w, rest, p, hv, hw, hr⟩ := faceAt_pair E u (h u (by omega) (by omega))
    obtain ⟨t, ht⟩ : ∃ t : Bool, (T / 2 ^ u) % 2 = t.toNat := by
      by_cases hz : (T / 2 ^ u) % 2 = 0
      · exact ⟨false, hz⟩
      · exact ⟨true, show (T / 2 ^ u) % 2 = 1 by omega⟩
    obtain ⟨E', T', tail⟩ := ih (u + 7) (substEdges u (List.range 7) v w rest)
      (substTarget u 7 (alternatingTarget t 7) T) (by
        intro y hlo hhi
        have hx := ready_present E u (y - 6) _ p (h (y - 6) (by omega) (by omega))
        have hy := ready_shift u v w (y - 6) rest (by omega) hx
        rwa [Nat.sub_add_cancel (show 6 ≤ y by omega)] at hy)
    exact ⟨E', T', .step p hv hw hr ht tail⟩

/-- Note 12 replaces columns 0 through N−2, leaving the highest column unexpanded.
Every such sequence preserves the count. The first conjunct rules out vacuity. -/
theorem note12_inOrder (N : Nat) (E : List (Nat × Nat)) (T : Nat)
    (hdeg : ∀ z, (endpoints E).count z ≤ 2)
    (h : ∀ x < N - 1, ReadyAt E x) :
    (∃ E' T', InOrder 0 (N - 1) E T E' T') ∧
    ∀ E' T', InOrder 0 (N - 1) E T E' T' →
      solutionCount E' T' = solutionCount E T ∧ ∀ z, (endpoints E').count z ≤ 2 :=
  ⟨inOrder_exists _ _ _ _ fun x _ hx => h x (by omega),
    fun _ _ chain => replaceChain_count chain.toChain hdeg⟩

/-! ## Regression on a six-cycle -/

def sixEdges : List (Nat × Nat) := [(0, 1), (0, 5), (1, 4), (4, 3), (3, 2), (2, 5)]
def firstBlock : List (Nat × Nat) :=
  substEdges 0 (List.range 7) 1 5 [(1, 4), (4, 3), (3, 2), (2, 5)]
def secondRest : List (Nat × Nat) :=
  [(0, 11), (10, 9), (9, 8), (8, 11)] ++ internalEdges 0 (List.range 7)
def secondBlock : List (Nat × Nat) := substEdges 7 (List.range 7) 6 10 secondRest

/-- After replacing 0, old column 1 is 7. Its edges are (6, 7) and (7, 10).
Reordering alone cannot present both with 7 first. -/
theorem permutation_insufficient :
    ReadyAt firstBlock 7 ∧
    ¬ ∃ (v w : Nat) (rest : List (Nat × Nat)), firstBlock.Perm ((7, v) :: (7, w) :: rest) := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rintro ⟨v, w, rest, h⟩
  have hc := (h.map Prod.fst).count_eq 7
  have one : (firstBlock.map Prod.fst).count 7 = 1 := by decide
  rw [one] at hc
  simp only [List.map_cons, List.count_cons_self] at hc
  omega

/-- The two actual replacement steps and their final count. -/
theorem adjacent_replacements :
    InOrder 0 2 sixEdges 42 secondBlock 174762 ∧ solutionCount secondBlock 174762 = 1 := by
  have h : InOrder 0 2 sixEdges 42 secondBlock 174762 := by
    refine InOrder.step (v := 1) (w := 5) (rest := [(1, 4), (4, 3), (3, 2), (2, 5)])
      (t := false) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    change InOrder 7 1 firstBlock 2730 secondBlock 174762
    refine InOrder.step (v := 6) (w := 10) (rest := secondRest) (t := true)
      (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    exact InOrder.done 14 secondBlock 174762
  have hd : ∀ z, (endpoints sixEdges).count z ≤ 2 := by
    intro z
    by_cases hz : z < 6
    · exact (by decide : ∀ i < 6, (endpoints sixEdges).count i ≤ 2) z hz
    · have hsmall : ∀ i ∈ endpoints sixEdges, i < 6 := by decide
      rw [List.count_eq_zero_of_not_mem (fun hm => hz (hsmall _ hm))]
      decide
  refine ⟨h, ?_⟩
  rw [(replaceChain_count h.toChain hd).1]
  decide

end OpenNotebook.Instances
