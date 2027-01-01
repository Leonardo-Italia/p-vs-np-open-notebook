import OpenNotebook.IsolatedGadgets

set_option autoImplicit false
set_option warningAsError true

/-!
# Six columns are necessary (Note 05, Theorem 2)

A single cycle of unary columns that rejects exactly one tuple on three choices has at least
six columns. Restrict each domain to its designated value and one alternative. On the resulting
cube every choice must affect at least two columns, and a unary column is affected by at most
one choice.
-/

namespace OpenNotebook

section Counting

theorem filter_three_disjoint {α : Type} (P Q R : α → Bool) (l : List α)
    (disjoint : ∀ a, a ∈ l → (P a && Q a) = false ∧ (P a && R a) = false ∧ (Q a && R a) = false) :
    (l.filter P).length + (l.filter Q).length + (l.filter R).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := disjoint a List.mem_cons_self
    have ih := ih (fun b hb => disjoint b (List.mem_cons_of_mem _ hb))
    cases hP : P a <;> cases hQ : Q a <;> cases hR : R a <;>
      simp_all <;> omega

theorem filter_length_one {α : Type} (P : α → Bool) (l : List α)
    (h : (l.filter P).length = 1) :
    ∃ pre c post, l = pre ++ c :: post ∧ P c = true ∧ ∀ c', c' ∈ pre ++ post → P c' = false := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases hP : P a
    · simp only [List.filter_cons, hP] at h
      obtain ⟨pre, c, post, rfl, hc, hrest⟩ := ih (by simpa using h)
      refine ⟨a :: pre, c, post, rfl, hc, ?_⟩
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hP
      · exact hrest c' hc'
    · simp only [List.filter_cons, hP, ↓reduceIte, List.length_cons] at h
      have hnil : l.filter P = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨[], a, l, rfl, hP, ?_⟩
      intro c' hc'
      have := List.filter_eq_nil_iff.mp hnil c' (by simpa using hc')
      simpa using this

end Counting

section Minimality

variable {D : Fin 3 → Type}

local notation "setB" => setChoice (D := fun _ => Bool)

/-- Changing coordinate `i` on the cube changes the column somewhere. -/
def AffectsColumn (u alt : (i : Fin 3) → D i) (s : ((i : Fin 3) → D i) → Nat) (i : Fin 3) : Prop :=
  ∃ x : CubePoint (Fin 3), s (cubeChoice u alt (setB x i true)) ≠ s (cubeChoice u alt (setB x i false))

theorem cubeChoice_agree {u alt : (i : Fin 3) → D i} {W : List (Fin 3)} {x y : CubePoint (Fin 3)}
    (h : ∀ j, j ∈ W → x j = y j) : ∀ j, j ∈ W → cubeChoice u alt x j = cubeChoice u alt y j := by
  intro j hj
  simp [cubeChoice, h j hj]

/-- A unary column affected by `i` is a function of coordinate `i` on the cube. -/
theorem affects_reads_only {u alt : (i : Fin 3) → D i} {s : ((i : Fin 3) → D i) → Nat}
    {W : List (Fin 3)} (hW : W.length ≤ 1) (hs : DependsOn W s) {i : Fin 3}
    (ha : AffectsColumn u alt s i) :
    ∀ x y : CubePoint (Fin 3), x i = y i → s (cubeChoice u alt x) = s (cubeChoice u alt y) := by
  have hiW : i ∈ W := by
    apply Classical.byContradiction
    intro hiW
    obtain ⟨x, hx⟩ := ha
    apply hx
    apply hs
    apply cubeChoice_agree
    intro j hj
    have : j ≠ i := fun e => hiW (e ▸ hj)
    rw [setChoice_ne _ _ this, setChoice_ne _ _ this]
  have only : ∀ j, j ∈ W → j = i := by
    intro j hj
    match W, hW, hiW, hj with
    | [a], _, hi, hj =>
      rw [List.mem_singleton] at hi hj
      rw [hi, hj]
  intro x y hxy
  apply hs
  apply cubeChoice_agree
  intro j hj
  rw [only j hj]
  exact hxy

theorem affects_unique {u alt : (i : Fin 3) → D i} {s : ((i : Fin 3) → D i) → Nat}
    {W : List (Fin 3)} (hW : W.length ≤ 1) (hs : DependsOn W s) {i i' : Fin 3}
    (ha : AffectsColumn u alt s i) (ha' : AffectsColumn u alt s i') : i = i' := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨x, hx⟩ := ha'
  apply hx
  apply affects_reads_only hW hs ha
  rw [setChoice_ne _ _ hne, setChoice_ne _ _ hne]

theorem not_affects {u alt : (i : Fin 3) → D i} {s : ((i : Fin 3) → D i) → Nat} {i : Fin 3}
    (h : ¬ AffectsColumn u alt s i) (x : CubePoint (Fin 3)) (hx : x i = true) :
    s (cubeChoice u alt (setB x i false)) = s (cubeChoice u alt x) := by
  apply Classical.byContradiction
  intro hne
  apply h
  refine ⟨x, ?_⟩
  have : setB x i true = x := by rw [← hx]; exact setChoice_self x i
  rw [this]
  exact fun e => hne e.symm

theorem setTop_ne_top (i : Fin 3) : setB (cubeTop (ι := Fin 3)) i false ≠ cubeTop := by
  intro e
  have := congrFun e i
  simp [cubeTop] at this

theorem other_coordinates (i : Fin 3) :
    ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  rcases fin3_cases i with rfl | rfl | rfl
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

variable (u alt : (i : Fin 3) → D i) (halt : ∀ i, alt i ≠ u i)
  (columns : List (((i : Fin 3) → D i) → Nat)) (hcols : ReadsAtMost 1 columns)
  (accepts : ∀ α, CycleSelection (degreesAt columns α) ↔ α ≠ u)

include halt accepts in
theorem cube_accepts (x : CubePoint (Fin 3)) :
    CycleSelection (degreesAt columns (cubeChoice u alt x)) ↔ x ≠ cubeTop := by
  rw [accepts]
  constructor
  · intro h e
    subst e
    exact h (cubeChoice_top u alt)
  · exact cubeChoice_ne_of_ne_top u alt halt x

include halt accepts in
/-- Every choice affects some column. -/
theorem affects_some (i : Fin 3) : ∃ s, s ∈ columns ∧ AffectsColumn u alt s i := by
  apply Classical.byContradiction
  intro hno
  have same : degreesAt columns (cubeChoice u alt cubeTop) =
      degreesAt columns (cubeChoice u alt (setB cubeTop i false)) := by
    apply List.map_congr_left
    intro s hs
    have : ¬ AffectsColumn u alt s i := fun h => hno ⟨s, hs, h⟩
    exact (not_affects this cubeTop rfl).symm
  have acc := (cube_accepts u alt halt columns accepts _).mpr (setTop_ne_top i)
  rw [← same] at acc
  exact (cube_accepts u alt halt columns accepts cubeTop).mp acc rfl

include halt hcols accepts in
/-- No choice affects exactly one column. -/
theorem affects_not_single (i : Fin 3) (pre post : List (((i : Fin 3) → D i) → Nat))
    (s : ((i : Fin 3) → D i) → Nat) (hsplit : columns = pre ++ s :: post)
    (hs : AffectsColumn u alt s i) (hothers : ∀ c, c ∈ pre ++ post → ¬ AffectsColumn u alt c i) :
    False := by
  have rotate : ∀ α, CycleSelection (degreesAt columns α) ↔
      CycleSelection (s α :: degreesAt (post ++ pre) α) := by
    intro α
    rw [hsplit, degreesAt_append, degreesAt_cons, cycleSelection_rotate, degreesAt_append]
    rfl
  have hsmem : s ∈ columns := by rw [hsplit]; simp
  obtain ⟨W, hW, hsW⟩ := hcols s hsmem
  have onlyI := affects_reads_only hW hsW hs
  have hrest : ∀ c, c ∈ post ++ pre → ¬ AffectsColumn u alt c i := by
    intro c hc
    apply hothers
    rcases List.mem_append.mp hc with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h
  have restReads : ReadsAtMost 1 (post ++ pre) := by
    intro c hc
    apply hcols c
    rw [hsplit]
    rcases List.mem_append.mp hc with h | h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · exact List.mem_append_left _ h
  let v1 := s (cubeChoice u alt cubeTop)
  let v0 := s (cubeChoice u alt (setB cubeTop i false))
  have hv : v1 ≠ v0 := by
    obtain ⟨x, hx⟩ := hs
    intro e
    apply hx
    rw [onlyI (setB x i true) cubeTop (by simp [cubeTop]),
      onlyI (setB x i false) (setB cubeTop i false) (by simp)]
    exact e
  -- Path degrees are one at the two points with one other coordinate false.
  have onesAt : ∀ w : Fin 3, w ≠ i → ∀ c, c ∈ post ++ pre →
      c (cubeChoice u alt (setB cubeTop w false)) = 1 := by
    intro w hwi
    let z := setB cubeTop w false
    let z' := setB z i false
    have hzi : z i = true := by simp [z, setChoice_ne _ _ (Ne.symm hwi), cubeTop]
    have hz : z ≠ cubeTop := setTop_ne_top w
    have hz' : z' ≠ cubeTop := by
      intro e
      have := congrFun e w
      simp [z', z, setChoice_ne _ _ hwi, cubeTop] at this
    have sameRest : degreesAt (post ++ pre) (cubeChoice u alt z') =
        degreesAt (post ++ pre) (cubeChoice u alt z) := by
      apply List.map_congr_left
      intro c hc
      exact not_affects (hrest c hc) z hzi
    have cz : s (cubeChoice u alt z) = v1 := onlyI z cubeTop (by simp [hzi, cubeTop])
    have cz' : s (cubeChoice u alt z') = v0 := onlyI z' (setB cubeTop i false) (by simp [z'])
    have acc := (rotate _).mp ((cube_accepts u alt halt columns accepts z).mpr hz)
    have acc' := (rotate _).mp ((cube_accepts u alt halt columns accepts z').mpr hz')
    rw [cz] at acc
    rw [cz', sameRest] at acc'
    have e1 := cycleSelection_sum_even acc
    have e0 := cycleSelection_sum_even acc'
    have le1 := cycleSelection_degree_le acc v1 List.mem_cons_self
    have le0 := cycleSelection_degree_le acc' v0 List.mem_cons_self
    simp only [List.sum_cons] at e1 e0
    obtain ⟨q, hq, h1, h0⟩ : ∃ q, q ≤ 1 ∧ v1 = 2 * q ∧ v0 = 2 * (1 - q) := by
      refine ⟨v1 / 2, by omega, by omega, by omega⟩
    rw [h1] at acc
    rw [h0] at acc'
    have p1 := (cycleSelection_pinned q hq _).mp acc
    have p0 := (cycleSelection_pinned (1 - q) (by omega) _).mp acc'
    have allOnes := pathSelection_both_bits p1 p0 hq
    intro c hc
    exact allOnes _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  obtain ⟨j, k, hj, hk, hjk⟩ := other_coordinates i
  have onesTop : ∀ c, c ∈ post ++ pre → c (cubeChoice u alt cubeTop) = 1 := by
    intro c hc
    obtain ⟨W', hW', hcW'⟩ := restReads c hc
    by_cases hjW : j ∈ W'
    · have hkW : k ∉ W' := by
        intro hkW
        match W', hW', hjW, hkW with
        | [a], _, h1, h2 =>
          rw [List.mem_singleton] at h1 h2
          exact hjk (h1.trans h2.symm)
      rw [← onesAt k hk c hc]
      apply hcW'
      apply cubeChoice_agree
      intro l hl
      have : l ≠ k := fun e => hkW (e ▸ hl)
      rw [setChoice_ne _ _ this]
    · rw [← onesAt j hj c hc]
      apply hcW'
      apply cubeChoice_agree
      intro l hl
      have : l ≠ j := fun e => hjW (e ▸ hl)
      rw [setChoice_ne _ _ this]
  let z := setB cubeTop j false
  have hz : z ≠ cubeTop := setTop_ne_top j
  have hzi : z i = true := by simp [z, setChoice_ne _ _ (Ne.symm hj), cubeTop]
  have sameAll : s (cubeChoice u alt z) :: degreesAt (post ++ pre) (cubeChoice u alt z) =
      s (cubeChoice u alt cubeTop) :: degreesAt (post ++ pre) (cubeChoice u alt cubeTop) := by
    rw [onlyI z cubeTop (by simp [hzi, cubeTop])]
    congr 1
    apply List.map_congr_left
    intro c hc
    rw [onesAt j hj c hc, onesTop c hc]
  have acc := (rotate _).mp ((cube_accepts u alt halt columns accepts z).mpr hz)
  rw [sameAll] at acc
  exact (cube_accepts u alt halt columns accepts cubeTop).mp ((rotate _).mpr acc) rfl

include halt hcols accepts in
/-- **Theorem 2, minimality.** A cycle of unary columns rejecting exactly one tuple on three
choices has at least six columns. -/
theorem sixCycle_minimal : 6 ≤ columns.length := by
  classical
  let count := fun i : Fin 3 => (columns.filter (fun s => decide (AffectsColumn u alt s i))).length
  have two : ∀ i, 2 ≤ count i := by
    intro i
    apply Classical.byContradiction
    intro hlt
    rcases (by omega : count i = 0 ∨ count i = 1) with h0 | h1
    · obtain ⟨s, hs, ha⟩ := affects_some u alt halt columns accepts i
      have hnil := List.eq_nil_of_length_eq_zero h0
      have := List.filter_eq_nil_iff.mp hnil s hs
      simp [ha] at this
    · obtain ⟨pre, s, post, hsplit, hs, hrest⟩ := filter_length_one _ columns h1
      exact affects_not_single u alt halt columns hcols accepts i pre post s hsplit
        (by simpa using hs) (fun c hc => by simpa using hrest c hc)
  have disjoint := filter_three_disjoint
    (fun s => decide (AffectsColumn u alt s 0)) (fun s => decide (AffectsColumn u alt s 1))
    (fun s => decide (AffectsColumn u alt s 2)) columns (by
      intro s hs
      · obtain ⟨W, hW, hsW⟩ := hcols s hs
        have u01 : AffectsColumn u alt s 0 → AffectsColumn u alt s 1 → False := fun h h' =>
          (by decide : (0 : Fin 3) ≠ 1) (affects_unique hW hsW h h')
        have u02 : AffectsColumn u alt s 0 → AffectsColumn u alt s 2 → False := fun h h' =>
          (by decide : (0 : Fin 3) ≠ 2) (affects_unique hW hsW h h')
        have u12 : AffectsColumn u alt s 1 → AffectsColumn u alt s 2 → False := fun h h' =>
          (by decide : (1 : Fin 3) ≠ 2) (affects_unique hW hsW h h')
        by_cases a0 : AffectsColumn u alt s 0 <;> by_cases a1 : AffectsColumn u alt s 1 <;>
          by_cases a2 : AffectsColumn u alt s 2 <;> simp_all)
  have := two 0
  have := two 1
  have := two 2
  simp only [count] at *
  omega

end Minimality

end OpenNotebook
