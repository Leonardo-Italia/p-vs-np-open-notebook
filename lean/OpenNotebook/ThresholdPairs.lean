import OpenNotebook.IsolatedTriples
import OpenNotebook.ThresholdModel

set_option autoImplicit false
set_option warningAsError true

/-!
# Interior pairs need one cycle each in the threshold model (appendix, cycle count)

The choices are grouped into `k` disjoint pairs, and the relation forbids one pair of values on
each pair of variables. In the threshold model of the appendix every column reads one variable
through a function that does not isolate the forbidden value (`ThresholdAt`). A disjoint union
of such cycles realizing the relation has at least `k` cycles, even though every cycle starts
with a free bit.

The descent is the one of Corollary 3 in Note 05: pin cycles one at a time, fixing at most one
pair per cycle. At the end a free pair remains. Setting it to its forbidden values is accepted by
every pinned cycle by `one_fixed_endpoint` and by every unpinned cycle because all its degrees
are one.
-/

namespace OpenNotebook

namespace ThresholdPairs

section Pairs

variable {k : Nat} {D : Fin k × Fin 2 → Type}

/-- No pair takes its forbidden values. -/
def AllowedPairs (u : (i : Fin k × Fin 2) → D i) (α : (i : Fin k × Fin 2) → D i) : Prop :=
  ∀ t, ∃ r, α (t, r) ≠ u (t, r)

/-- Assignments agreeing with `β` on every pair outside `T`. -/
def InRegion (T : List (Fin k)) (β α : (i : Fin k × Fin 2) → D i) : Prop :=
  ∀ t r, t ∉ T → α (t, r) = β (t, r)

/-- A cycle is pinned on a region when one of its columns has constant degree zero or two. -/
def PinnedOn (T : List (Fin k)) (β : (i : Fin k × Fin 2) → D i)
    (C : List (((i : Fin k × Fin 2) → D i) → Nat)) : Prop :=
  ∃ c, c ∈ C ∧ ∃ q, q ≤ 1 ∧ ∀ α, InRegion T β α → c α = 2 * q

/-- All columns of a cycle have degree one at the allowed assignments of a region. -/
def OnesOn (u : (i : Fin k × Fin 2) → D i) (T : List (Fin k)) (β : (i : Fin k × Fin 2) → D i)
    (C : List (((i : Fin k × Fin 2) → D i) → Nat)) : Prop :=
  ∀ α, InRegion T β α → AllowedPairs u α → ∀ c, c ∈ C → c α = 1

theorem fin2_other (r : Fin 2) : ∃ r' : Fin 2, r' ≠ r := by
  rcases fin2_cases r with rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

theorem pair_cases {k : Nat} (i : Fin k × Fin 2) (t₀ : Fin k) (h : i.1 = t₀) :
    i = (t₀, 0) ∨ i = (t₀, 1) := by
  obtain ⟨t, r⟩ := i
  simp only at h
  subst h
  rcases fin2_cases r with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem pinned_mono {T T' : List (Fin k)} {β β' : (i : Fin k × Fin 2) → D i}
    (sub : ∀ α, InRegion T' β' α → InRegion T β α) {C : List (((i : Fin k × Fin 2) → D i) → Nat)}
    (h : PinnedOn T β C) : PinnedOn T' β' C := by
  obtain ⟨c, hc, q, hq, hconst⟩ := h
  exact ⟨c, hc, q, hq, fun α hα => hconst α (sub α hα)⟩

variable (u alt : (i : Fin k × Fin 2) → D i) (halt : ∀ i, alt i ≠ u i)
  (cycles : List (List (((i : Fin k × Fin 2) → D i) → Nat)))
  (hcols : ∀ C, C ∈ cycles → ∀ s, s ∈ C → ThresholdAt u s)
  (accepts : ∀ α, UnionSelection cycles α ↔ AllowedPairs u α)

/-- The assignment with a free pair `t₀` at its forbidden values, every other free pair
allowed through its first coordinate, and the fixed pairs copied from `β`. -/
def forbiddenAt (T : List (Fin k)) (β : (i : Fin k × Fin 2) → D i) (t₀ : Fin k) :
    (i : Fin k × Fin 2) → D i :=
  fun i => if i.1 = t₀ then u i else if i.1 ∈ T then (if i.2 = 0 then alt i else u i) else β i

include halt in
theorem forbiddenAt_allowed_of (T : List (Fin k)) (β : (i : Fin k × Fin 2) → D i)
    (hβ : ∀ t, t ∉ T → ∃ r, β (t, r) ≠ u (t, r)) (t₀ : Fin k)
    (α : (i : Fin k × Fin 2) → D i)
    (agree : ∀ t r, t ≠ t₀ → α (t, r) = forbiddenAt u alt T β t₀ (t, r))
    (escape : ∃ r, α (t₀, r) ≠ u (t₀, r)) : AllowedPairs u α := by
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
/-- The final step: with a free pair left and every cycle pinned or all ones, the
assignment `forbiddenAt` is accepted although it is forbidden. -/
theorem pairs_final (T : List (Fin k)) (β : (i : Fin k × Fin 2) → D i)
    (hβ : ∀ t, t ∉ T → ∃ r, β (t, r) ≠ u (t, r)) (t₀ : Fin k) (ht₀ : t₀ ∈ T)
    (each : ∀ C, C ∈ cycles → PinnedOn T β C ∨ OnesOn u T β C) : False := by
  let γ := forbiddenAt u alt T β t₀
  have γregion : InRegion T β γ := by
    intro t r ht
    have : t ≠ t₀ := fun e => ht (e ▸ ht₀)
    simp [γ, forbiddenAt, this, ht]
  have γforbidden : ¬ AllowedPairs u γ := by
    intro h
    obtain ⟨r, hr⟩ := h t₀
    exact hr (by simp [γ, forbiddenAt])
  -- Variants of γ changing one coordinate of the free pair are allowed and in the region.
  have variant : ∀ r, InRegion T β (setChoice γ (t₀, r) (alt (t₀, r))) ∧
      AllowedPairs u (setChoice γ (t₀, r) (alt (t₀, r))) := by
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
  · -- A pinned cycle is a path with fixed ends; the fixed-end lemma on the free pair applies.
    obtain ⟨c, hc, q, hq, hconst⟩ := pinned
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hc
    have rotate : ∀ α, CycleSelection (degreesAt C α) ↔
        CycleSelection (c α :: degreesAt (post ++ pre) α) := by
      intro α
      rw [hsplit, degreesAt_append, degreesAt_cons, cycleSelection_rotate, degreesAt_append]
      rfl
    have inC : ∀ s, s ∈ post ++ pre → s ∈ C := by
      intro s hs
      rw [hsplit]
      rcases List.mem_append.mp hs with h | h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      · exact List.mem_append_left _ h
    let i₀ : Fin k × Fin 2 := (t₀, 0)
    let i₁ : Fin k × Fin 2 := (t₀, 1)
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    let σ : D i₀ → D i₁ → (i : Fin k × Fin 2) → D i :=
      fun x y => setChoice (setChoice γ i₀ x) i₁ y
    have σ0 : ∀ x y, σ x y i₀ = x := fun x y => by
      simp only [σ, setChoice_ne _ _ h01, setChoice_same]
    have σ1 : ∀ x y, σ x y i₁ = y := fun x y => by simp only [σ, setChoice_same]
    have σout : ∀ x y (i : Fin k × Fin 2), i.1 ≠ t₀ → σ x y i = γ i := by
      intro x y i hi
      have n0 : i ≠ i₀ := fun e => hi (congrArg Prod.fst e)
      have n1 : i ≠ i₁ := fun e => hi (congrArg Prod.fst e)
      simp only [σ, setChoice_ne _ _ n1, setChoice_ne _ _ n0]
    have σγ : σ (u i₀) (u i₁) = γ := by
      funext i
      by_cases e0 : i = i₀
      · subst e0
        exact (σ0 _ _).trans (by simp [γ, forbiddenAt, i₀])
      · by_cases e1 : i = i₁
        · subst e1
          exact (σ1 _ _).trans (by simp [γ, forbiddenAt, i₁])
        · apply σout
          intro hi
          rcases pair_cases i t₀ hi with e | e
          · exact e0 e
          · exact e1 e
    have slice_region : ∀ x y, InRegion T β (σ x y) := by
      intro x y t r ht
      have hne : t ≠ t₀ := fun e => ht (e ▸ ht₀)
      rw [σout x y (t, r) hne]
      exact γregion t r ht
    have slice_allowed : ∀ x y, ¬ (x = u i₀ ∧ y = u i₁) → AllowedPairs u (σ x y) := by
      intro x y hxy
      apply forbiddenAt_allowed_of u alt halt T β hβ t₀
      · intro t r ht
        exact σout x y (t, r) ht
      · by_cases hx : x = u i₀
        · have hy : y ≠ u i₁ := fun hy => hxy ⟨hx, hy⟩
          exact ⟨1, fun e => hy ((σ1 x y).symm.trans e)⟩
        · exact ⟨0, fun e => hx ((σ0 x y).symm.trans e)⟩
    have path := Classical.byContradiction (fun (h : ¬ PathSelection
        (degreesAt (post ++ pre) γ) q (some q)) => by
      let cols : List (D i₀ → D i₁ → Nat) := (post ++ pre).map (fun s => fun x y => s (σ x y))
      have colsAt : ∀ x y, cols.map (fun s => s x y) = degreesAt (post ++ pre) (σ x y) := by
        intro x y
        simp only [cols, List.map_map, degreesAt]
        rfl
      apply one_fixed_endpoint cols (u i₀) (u i₁) _ ⟨alt i₀, halt i₀⟩ ⟨alt i₁, halt i₁⟩ q (some q)
      · intro x y
        rw [colsAt]
        constructor
        · rintro hp ⟨hx, hy⟩
          subst hx
          subst hy
          rw [σγ] at hp
          exact h hp
        · intro hxy
          have acc := (rotate _).mp ((accepts _).mpr (slice_allowed x y hxy) C hC)
          rw [hconst _ (slice_region x y)] at acc
          exact (cycleSelection_pinned q hq _).mp acc
      · intro s' hs'
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        obtain ⟨j, hdep, hiso⟩ := hcols C hC s (inC s hs)
        have at_j : ∀ α β : (i : Fin k × Fin 2) → D i, α j = β j → s α = s β := by
          intro α β e
          apply hdep
          intro i hi
          rw [List.mem_singleton.mp hi]
          exact e
        by_cases e0 : j = i₀
        · subst e0
          exact Or.inl ⟨fun x => s (setChoice u _ x),
            fun x y => at_j _ _ (by rw [σ0, setChoice_same]), hiso⟩
        · by_cases e1 : j = i₁
          · subst e1
            exact Or.inr ⟨fun y => s (setChoice u _ y),
              fun x y => at_j _ _ (by rw [σ1, setChoice_same]), hiso⟩
          · have hjt : j.1 ≠ t₀ := by
              intro hj
              rcases pair_cases j t₀ hj with e | e
              · exact e0 e
              · exact e1 e
            refine Or.inl ⟨fun _ => s γ, fun x y => at_j _ _ (σout x y j hjt), ?_⟩
            intro _
            exact ⟨alt i₀, halt i₀, rfl⟩)
    apply (rotate γ).mpr
    rw [hconst γ γregion]
    exact (cycleSelection_pinned q hq _).mpr path
  · -- An unpinned cycle has every degree one at γ and even length.
    have onesγ : ∀ c, c ∈ C → c γ = 1 := by
      intro c hc
      obtain ⟨j, hcW, _⟩ := hcols C hC c hc
      have witness : ∃ α, InRegion T β α ∧ AllowedPairs u α ∧ α j = γ j := by
        obtain ⟨t, r⟩ := j
        by_cases ht : t = t₀
        · subst ht
          obtain ⟨r', hr'⟩ := fin2_other r
          refine ⟨_, (variant r').1, (variant r').2, ?_⟩
          have : (t, r) ≠ (t, r') := fun e => hr' (congrArg Prod.snd e).symm
          rw [setChoice_ne _ _ this]
        · refine ⟨_, (variant 0).1, (variant 0).2, ?_⟩
          have : (t, r) ≠ (t₀, 0) := fun e => ht (congrArg Prod.fst e)
          rw [setChoice_ne _ _ this]
      obtain ⟨α, hreg, hall, hagree⟩ := witness
      rw [← hcW α γ (fun i hi => by rw [List.mem_singleton.mp hi]; exact hagree)]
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
/-- **Appendix proposition (cycle count).** In the threshold model, excluding one interior pair
of values on each of `k` disjoint pairs of variables, and allowing every other combination,
needs at least `k` cycles. -/
theorem pairs_need_cycles : k ≤ cycles.length := by
  classical
  apply Classical.byContradiction
  intro hfew
  let unpinned := fun (T : List (Fin k)) (β : (i : Fin k × Fin 2) → D i) =>
    (cycles.filter (fun C => decide (¬ PinnedOn T β C))).length
  -- Strong induction on the number of unpinned cycles.
  have descend : ∀ n, ∀ T : List (Fin k), ∀ β : (i : Fin k × Fin 2) → D i,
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
      · exact pairs_final u alt halt cycles hcols accepts T β hβ t₀ ht₀ done
      · obtain ⟨C, hC, hnot⟩ : ∃ C, C ∈ cycles ∧ ¬ (PinnedOn T β C ∨ OnesOn u T β C) := by
          apply Classical.byContradiction
          intro hno
          apply done
          intro C hC
          apply Classical.byContradiction
          intro h
          exact hno ⟨C, hC, h⟩
        have notPinned : ¬ PinnedOn T β C := fun h => hnot (Or.inl h)
        obtain ⟨α, hreg, hall, c, hc, hc1⟩ : ∃ α, InRegion T β α ∧ AllowedPairs u α ∧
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
        obtain ⟨j, hcW, _⟩ := hcols C hC c hc
        obtain ⟨t, r⟩ := j
        -- The column reads a free coordinate; otherwise the cycle is already pinned.
        have htT : t ∈ T := by
          apply Classical.byContradiction
          intro htT
          exact notPinned ⟨c, hc, q, hq, fun α' hα' => by
            rw [← hcq]
            apply hcW α' α
            intro i hi
            rw [List.mem_singleton] at hi
            subst hi
            rw [hα' t r htT, hreg t r htT]⟩
        let T' := T.erase t
        let β' : (i : Fin k × Fin 2) → D i := fun i => if i.1 = t then α i else β i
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

end Pairs

end ThresholdPairs

end OpenNotebook
