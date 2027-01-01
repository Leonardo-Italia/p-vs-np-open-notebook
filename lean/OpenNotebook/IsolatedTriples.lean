import OpenNotebook.IsolatedMinimality

set_option autoImplicit false
set_option warningAsError true

/-!
# Disjoint forbidden triples need one cycle each (Note 05, Corollary 3)

The choices are grouped into `k` disjoint triples, and the relation forbids one tuple in each
triple. A disjoint union of cycles with unary columns realizes this relation exactly when it
can do so with `k` cycles; fewer cycles never suffice.

The necessity proof pins cycles one at a time. While some unpinned cycle has a column of
degree different from one at an allowed assignment of the current region, fix the triple read
by that column. Each step fixes at most one triple and pins one more cycle. At the end a free
triple remains; setting it to its forbidden tuple is accepted by every pinned cycle by Lemma 1
and by every unpinned cycle because all of its degrees are one.
-/

namespace OpenNotebook

section Triples

variable {k : Nat} {D : Fin k × Fin 3 → Type}

/-- No triple takes its forbidden tuple. -/
def AllowedTriples (u : (i : Fin k × Fin 3) → D i) (α : (i : Fin k × Fin 3) → D i) : Prop :=
  ∀ t, ∃ r, α (t, r) ≠ u (t, r)

/-- Assignments agreeing with `β` on every triple outside `T`. -/
def InRegion (T : List (Fin k)) (β α : (i : Fin k × Fin 3) → D i) : Prop :=
  ∀ t r, t ∉ T → α (t, r) = β (t, r)

/-- A cycle is pinned on a region when one of its columns has constant degree zero or two. -/
def PinnedOn (T : List (Fin k)) (β : (i : Fin k × Fin 3) → D i)
    (C : List (((i : Fin k × Fin 3) → D i) → Nat)) : Prop :=
  ∃ c, c ∈ C ∧ ∃ q, q ≤ 1 ∧ ∀ α, InRegion T β α → c α = 2 * q

/-- All columns of a cycle have degree one at the allowed assignments of a region. -/
def OnesOn (u : (i : Fin k × Fin 3) → D i) (T : List (Fin k)) (β : (i : Fin k × Fin 3) → D i)
    (C : List (((i : Fin k × Fin 3) → D i) → Nat)) : Prop :=
  ∀ α, InRegion T β α → AllowedTriples u α → ∀ c, c ∈ C → c α = 1

theorem fin3_other (r : Fin 3) : ∃ r' : Fin 3, r' ≠ r := by
  rcases fin3_cases r with rfl | rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

theorem pinned_mono {T T' : List (Fin k)} {β β' : (i : Fin k × Fin 3) → D i}
    (sub : ∀ α, InRegion T' β' α → InRegion T β α) {C : List (((i : Fin k × Fin 3) → D i) → Nat)}
    (h : PinnedOn T β C) : PinnedOn T' β' C := by
  obtain ⟨c, hc, q, hq, hconst⟩ := h
  exact ⟨c, hc, q, hq, fun α hα => hconst α (sub α hα)⟩

theorem filter_length_lt {α : Type} (P P' : α → Bool) (l : List α)
    (mono : ∀ a, a ∈ l → P' a = true → P a = true)
    (strict : ∃ a, a ∈ l ∧ P a = true ∧ P' a = false) :
    (l.filter P').length < (l.filter P).length := by
  induction l with
  | nil => obtain ⟨a, ha, _⟩ := strict; cases ha
  | cons b l ih =>
    have mono' : ∀ a, a ∈ l → P' a = true → P a = true :=
      fun a ha => mono a (List.mem_cons_of_mem _ ha)
    have le : ∀ l' : List α, (∀ a, a ∈ l' → P' a = true → P a = true) →
        (l'.filter P').length ≤ (l'.filter P).length := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons c l' ih' =>
        have := hl' c List.mem_cons_self
        have ih'' := ih' (fun a ha => hl' a (List.mem_cons_of_mem _ ha))
        cases h1 : P' c <;> cases h2 : P c <;> simp_all <;> omega
    obtain ⟨a, ha, hPa, hPa'⟩ := strict
    rcases List.mem_cons.mp ha with rfl | ha
    · have := le l mono'
      simp [hPa, hPa']
      omega
    · have := ih mono' ⟨a, ha, hPa, hPa'⟩
      have hb := mono b List.mem_cons_self
      cases h1 : P' b <;> cases h2 : P b <;> simp_all <;> omega

variable (u alt : (i : Fin k × Fin 3) → D i) (halt : ∀ i, alt i ≠ u i)
  (cycles : List (List (((i : Fin k × Fin 3) → D i) → Nat)))
  (hcols : ∀ C, C ∈ cycles → ReadsAtMost 1 C)
  (accepts : ∀ α, UnionSelection cycles α ↔ AllowedTriples u α)

/-- The assignment with a free triple `t₀` at its forbidden tuple, every other free triple
allowed through its first coordinate, and the fixed triples copied from `β`. -/
def forbiddenAt (T : List (Fin k)) (β : (i : Fin k × Fin 3) → D i) (t₀ : Fin k) :
    (i : Fin k × Fin 3) → D i :=
  fun i => if i.1 = t₀ then u i else if i.1 ∈ T then (if i.2 = 0 then alt i else u i) else β i

include halt in
theorem forbiddenAt_allowed_of (T : List (Fin k)) (β : (i : Fin k × Fin 3) → D i)
    (hβ : ∀ t, t ∉ T → ∃ r, β (t, r) ≠ u (t, r)) (t₀ : Fin k)
    (α : (i : Fin k × Fin 3) → D i)
    (agree : ∀ t r, t ≠ t₀ → α (t, r) = forbiddenAt u alt T β t₀ (t, r))
    (escape : ∃ r, α (t₀, r) ≠ u (t₀, r)) : AllowedTriples u α := by
  intro t
  by_cases ht : t = t₀
  · subst ht; exact escape
  · by_cases hT : t ∈ T
    · refine ⟨0, ?_⟩
      rw [agree t 0 ht]
      simp [forbiddenAt, ht, hT]
      exact halt _
    · obtain ⟨r, hr⟩ := hβ t hT
      refine ⟨r, ?_⟩
      rw [agree t r ht]
      simp [forbiddenAt, ht, hT]
      exact hr

include halt hcols accepts in
/-- The final step: with a free triple left and every cycle pinned or all ones, the
assignment `forbiddenAt` is accepted although it is forbidden. -/
theorem triples_final (T : List (Fin k)) (β : (i : Fin k × Fin 3) → D i)
    (hβ : ∀ t, t ∉ T → ∃ r, β (t, r) ≠ u (t, r)) (t₀ : Fin k) (ht₀ : t₀ ∈ T)
    (each : ∀ C, C ∈ cycles → PinnedOn T β C ∨ OnesOn u T β C) : False := by
  let γ := forbiddenAt u alt T β t₀
  have γregion : InRegion T β γ := by
    intro t r ht
    have : t ≠ t₀ := fun e => ht (e ▸ ht₀)
    simp [γ, forbiddenAt, this, ht]
  have γforbidden : ¬ AllowedTriples u γ := by
    intro h
    obtain ⟨r, hr⟩ := h t₀
    exact hr (by simp [γ, forbiddenAt])
  -- Variants of γ changing one coordinate of the free triple are allowed and in the region.
  have variant : ∀ r, InRegion T β (setChoice γ (t₀, r) (alt (t₀, r))) ∧
      AllowedTriples u (setChoice γ (t₀, r) (alt (t₀, r))) := by
    intro r
    constructor
    · intro t r' ht
      have : (t, r') ≠ (t₀, r) := fun e => by
        have h : t = t₀ := congrArg Prod.fst e
        exact ht (h ▸ ht₀)
      rw [setChoice_ne _ _ this]
      exact γregion t r' ht
    · apply forbiddenAt_allowed_of u alt halt T β hβ t₀
      · intro t r' ht
        have : (t, r') ≠ (t₀, r) := fun e => ht (congrArg Prod.fst e)
        rw [setChoice_ne _ _ this]
      · exact ⟨r, by rw [setChoice_same]; exact halt _⟩
  apply γforbidden
  apply (accepts γ).mp
  intro C hC
  rcases each C hC with pinned | ones
  · -- A pinned cycle is a path with fixed ends; Lemma 1 on the free triple applies.
    obtain ⟨c, hc, q, hq, hconst⟩ := pinned
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hc
    have rotate : ∀ α, CycleSelection (degreesAt C α) ↔
        CycleSelection (c α :: degreesAt (post ++ pre) α) := by
      intro α
      rw [hsplit, degreesAt_append, degreesAt_cons, cycleSelection_rotate, degreesAt_append]
      rfl
    have restReads : ReadsAtMost 1 (post ++ pre) := by
      intro s hs
      apply hcols C hC s
      rw [hsplit]
      rcases List.mem_append.mp hs with h | h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      · exact List.mem_append_left _ h
    let S : List (Fin k × Fin 3) := [(t₀, 0), (t₀, 1), (t₀, 2)]
    have hS : S.Nodup := by
      simp only [S, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        Prod.mk.injEq, true_and, or_false, List.nodup_nil, and_true, not_false_eq_true]
      decide
    have inS : ∀ t r, t = t₀ → (t, r) ∈ S := by
      intro t r ht
      subst ht
      rcases fin3_cases r with rfl | rfl | rfl <;> simp [S]
    have cubeRegion : ∀ x, TopOutside S x → InRegion T β (cubeChoice γ alt x) := by
      intro x hx t r ht
      have hne : t ≠ t₀ := fun e => ht (e ▸ ht₀)
      have : (t, r) ∉ S := by
        simp only [S, List.mem_cons, List.not_mem_nil, Prod.mk.injEq,
          or_false]
        omega
      simp only [cubeChoice, hx _ this, ↓reduceIte]
      exact γregion t r ht
    have path := Classical.byContradiction (fun (h : ¬ PathSelection
        (degreesAt (post ++ pre) γ) q (some q)) => by
      have := path_isolation_cube 1 (post ++ pre) restReads γ alt q (some q) S hS
        (by
          intro x hx hne
          have hreg := cubeRegion x hx
          have hallowed : AllowedTriples u (cubeChoice γ alt x) := by
            apply forbiddenAt_allowed_of u alt halt T β hβ t₀
            · intro t r ht
              have : (t, r) ∉ S := by
                simp only [S, List.mem_cons, List.not_mem_nil,
                  Prod.mk.injEq, or_false]
                omega
              simp [cubeChoice, hx _ this, γ]
            · apply Classical.byContradiction
              intro hno
              apply hne
              funext i
              obtain ⟨t, r⟩ := i
              by_cases ht : t = t₀
              · subst ht
                cases hxi : x (t, r)
                · exfalso
                  apply hno
                  refine ⟨r, ?_⟩
                  simp only [cubeChoice, hxi]
                  exact halt _
                · rfl
              · have : (t, r) ∉ S := by
                  simp only [S, List.mem_cons, List.not_mem_nil,
                    Prod.mk.injEq, or_false]
                  omega
                exact hx _ this
          have acc := (rotate _).mp ((accepts _).mpr hallowed C hC)
          rw [hconst _ hreg] at acc
          exact (cycleSelection_pinned q hq _).mp acc)
        (by simpa using h)
      simp [S] at this)
    apply (rotate γ).mpr
    rw [hconst γ γregion]
    exact (cycleSelection_pinned q hq _).mpr path
  · -- An unpinned cycle has every degree one at γ and even length.
    have onesγ : ∀ c, c ∈ C → c γ = 1 := by
      intro c hc
      obtain ⟨W, hW, hcW⟩ := hcols C hC c hc
      have witness : ∃ α, InRegion T β α ∧ AllowedTriples u α ∧ ∀ i, i ∈ W → α i = γ i := by
        match W, hW with
        | [], _ => exact ⟨_, (variant 0).1, (variant 0).2, fun i hi => nomatch hi⟩
        | [(t, r)], _ =>
          by_cases ht : t = t₀
          · subst ht
            obtain ⟨r', hr'⟩ := fin3_other r
            refine ⟨_, (variant r').1, (variant r').2, ?_⟩
            intro i hi
            rw [List.mem_singleton] at hi
            subst hi
            have : (t, r) ≠ (t, r') := fun e => hr' (congrArg Prod.snd e).symm
            rw [setChoice_ne _ _ this]
          · refine ⟨_, (variant 0).1, (variant 0).2, ?_⟩
            intro i hi
            rw [List.mem_singleton] at hi
            subst hi
            have : (t, r) ≠ (t₀, 0) := fun e => ht (congrArg Prod.fst e)
            rw [setChoice_ne _ _ this]
      obtain ⟨α, hreg, hall, hagree⟩ := witness
      rw [← hcW α γ hagree]
      exact ones α hreg hall c hc
    have onesList : ∀ s, s ∈ degreesAt C γ → s = 1 := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      exact onesγ c hc
    let α₀ := setChoice γ (t₀, 0) (alt (t₀, 0))
    have acc₀ := (accepts α₀).mpr (variant 0).2 C hC
    have onesList₀ : ∀ s, s ∈ degreesAt C α₀ → s = 1 := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      exact ones α₀ (variant 0).1 (variant 0).2 c hc
    have even := (cycleSelection_ones_iff _ onesList₀).mp acc₀
    apply (cycleSelection_ones_iff _ onesList).mpr
    simpa [degreesAt] using even

include halt hcols accepts in
/-- **Corollary 3, necessity.** At least `k` cycles are needed. -/
theorem triples_need_cycles : k ≤ cycles.length := by
  classical
  apply Classical.byContradiction
  intro hfew
  let unpinned := fun (T : List (Fin k)) (β : (i : Fin k × Fin 3) → D i) =>
    (cycles.filter (fun C => decide (¬ PinnedOn T β C))).length
  -- Strong induction on the number of unpinned cycles.
  have descend : ∀ n, ∀ T : List (Fin k), ∀ β : (i : Fin k × Fin 3) → D i,
      unpinned T β = n → T.Nodup → n < T.length →
      (∀ t, t ∉ T → ∃ r, β (t, r) ≠ u (t, r)) → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro T β hn hT hlen hβ
      obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ ∈ T := by
        match T, hlen with
        | t :: _, _ => exact ⟨t, List.mem_cons_self⟩
      by_cases done : ∀ C, C ∈ cycles → PinnedOn T β C ∨ OnesOn u T β C
      · exact triples_final u alt halt cycles hcols accepts T β hβ t₀ ht₀ done
      · obtain ⟨C, hC, hnot⟩ : ∃ C, C ∈ cycles ∧ ¬ (PinnedOn T β C ∨ OnesOn u T β C) := by
          apply Classical.byContradiction
          intro hno
          apply done
          intro C hC
          apply Classical.byContradiction
          intro h
          exact hno ⟨C, hC, h⟩
        have notPinned : ¬ PinnedOn T β C := fun h => hnot (Or.inl h)
        obtain ⟨α, hreg, hall, c, hc, hc1⟩ : ∃ α, InRegion T β α ∧ AllowedTriples u α ∧
            ∃ c, c ∈ C ∧ c α ≠ 1 := by
          apply Classical.byContradiction
          intro hno
          apply hnot
          refine Or.inr (fun α hreg hall c hc => ?_)
          apply Classical.byContradiction
          intro h
          exact hno ⟨α, hreg, hall, c, hc, h⟩
        have hle := cycleSelection_degree_le ((accepts α).mpr hall C hC) (c α)
          (List.mem_map.mpr ⟨c, hc, rfl⟩)
        obtain ⟨q, hq, hcq⟩ : ∃ q, q ≤ 1 ∧ c α = 2 * q := ⟨c α / 2, by omega, by omega⟩
        obtain ⟨W, hW, hcW⟩ := hcols C hC c hc
        -- The column reads a free coordinate; otherwise the cycle is already pinned.
        obtain ⟨t, r, hW', htT⟩ : ∃ t r, W = [(t, r)] ∧ t ∈ T := by
          match W, hW with
          | [], _ =>
            exfalso
            exact notPinned ⟨c, hc, q, hq, fun α' _ => by
              rw [← hcq]; exact hcW α' α (fun i hi => nomatch hi)⟩
          | [(t, r)], _ =>
            by_cases htT : t ∈ T
            · exact ⟨t, r, rfl, htT⟩
            · exfalso
              exact notPinned ⟨c, hc, q, hq, fun α' hα' => by
                rw [← hcq]
                apply hcW α' α
                intro i hi
                rw [List.mem_singleton] at hi
                subst hi
                rw [hα' t r htT, hreg t r htT]⟩
        subst hW'
        let T' := T.erase t
        let β' : (i : Fin k × Fin 3) → D i := fun i => if i.1 = t then α i else β i
        have sub : ∀ α', InRegion T' β' α' → InRegion T β α' := by
          intro α' h t' r' ht'
          have hne : t' ≠ t := fun e => ht' (e ▸ htT)
          have : t' ∉ T' := fun m => ht' (List.mem_of_mem_erase m)
          rw [h t' r' this]
          simp [β', hne]
        have newPinned : PinnedOn T' β' C := by
          refine ⟨c, hc, q, hq, fun α' hα' => ?_⟩
          rw [← hcq]
          apply hcW α' α
          intro i hi
          rw [List.mem_singleton] at hi
          subst hi
          rw [hα' t r (hT.not_mem_erase)]
          simp [β']
        have smaller : unpinned T' β' < unpinned T β := by
          apply filter_length_lt
          · intro C' _ h
            simp only [decide_eq_true_eq] at h ⊢
            exact fun p => h (pinned_mono sub p)
          · exact ⟨C, hC, by simpa using notPinned, by simpa using newPinned⟩
        apply ih (unpinned T' β') (by omega) T' β' rfl (hT.erase t)
        · rw [List.length_erase_of_mem htT]
          omega
        · intro t' ht'
          by_cases he : t' = t
          · subst he
            obtain ⟨r', hr'⟩ := hall t'
            exact ⟨r', by simp [β', hr']⟩
          · have : t' ∉ T := fun m => ht' ((List.mem_erase_of_ne he).mpr m)
            obtain ⟨r', hr'⟩ := hβ t' this
            exact ⟨r', by simp [β', he, hr']⟩
  have start : unpinned (List.finRange k) u ≤ cycles.length := List.length_filter_le _ _
  exact descend _ (List.finRange k) u rfl (List.nodup_finRange k)
    (by rw [List.length_finRange]; omega) (fun t ht => absurd (List.mem_finRange t) ht)

end Triples

/-! ## Sufficiency -/

section Sufficiency

variable {k : Nat} {D : Fin k × Fin 3 → Type} [∀ i, DecidableEq (D i)]

/-- One six-column cycle per triple. -/
def tripleCycles (u : (i : Fin k × Fin 3) → D i) :
    List (List (((i : Fin k × Fin 3) → D i) → Nat)) :=
  (List.finRange k).map (fun t =>
    sixCycleColumns (fun α => decide (α (t, 0) = u (t, 0))) (fun α => decide (α (t, 1) = u (t, 1)))
      (fun α => decide (α (t, 2) = u (t, 2))))

/-- **Corollary 3, sufficiency.** The `k` six-column cycles realize the relation, with unary
columns and a unique selection in every cycle at each allowed assignment. -/
theorem tripleCycles_realize (u : (i : Fin k × Fin 3) → D i) :
    (tripleCycles u).length = k ∧ (∀ C, C ∈ tripleCycles u → ReadsAtMost 1 C) ∧
      (∀ α, UnionSelection (tripleCycles u) α ↔ AllowedTriples u α) ∧
      (∀ α, AllowedTriples u α → ∀ C, C ∈ tripleCycles u →
        ∃ edges, CycleEdges (degreesAt C α) edges ∧
          ∀ other, CycleEdges (degreesAt C α) other → other = edges) := by
  have tripleIff : ∀ (t : Fin k) (α : (i : Fin k × Fin 3) → D i),
      (decide (α (t, 0) = u (t, 0)) = true ∧ decide (α (t, 1) = u (t, 1)) = true ∧
        decide (α (t, 2) = u (t, 2)) = true) ↔ ∀ r, α (t, r) = u (t, r) := by
    intro t α
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩ r
      rcases fin3_cases r with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    · intro h; exact ⟨h 0, h 1, h 2⟩
  refine ⟨by simp [tripleCycles], ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hC
    have reads : ∀ r : Fin 3, ([(t, r)] : List (Fin k × Fin 3)).length ≤ 1 ∧
        DependsOn [(t, r)] (fun α : (i : Fin k × Fin 3) → D i => decide (α (t, r) = u (t, r))) := by
      intro r
      refine ⟨by simp, fun α β h => ?_⟩
      simp [h (t, r) List.mem_cons_self]
    exact sixCycleColumns_reads 1 _ _ _ _ _ _ (reads 0) (reads 1) (reads 2)
  · intro α
    constructor
    · intro h t
      have := (sixCycleColumns_accepts _ _ _ α).mp
        (h _ (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩))
      rw [tripleIff] at this
      apply Classical.byContradiction
      intro hno
      apply this
      intro r
      apply Classical.byContradiction
      intro hr
      exact hno ⟨r, hr⟩
    · intro h C hC
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hC
      rw [sixCycleColumns_accepts, tripleIff]
      intro hall
      obtain ⟨r, hr⟩ := h t
      exact hr (hall r)
  · intro α h C hC
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hC
    apply sixCycleColumns_unique
    rw [tripleIff]
    intro hall
    obtain ⟨r, hr⟩ := h t
    exact hr (hall r)

end Sufficiency

end OpenNotebook
