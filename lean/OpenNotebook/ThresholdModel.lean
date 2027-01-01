import OpenNotebook.IsolatedBounds

set_option autoImplicit false
set_option warningAsError true

/-!
# Threshold degrees cannot isolate an interior tuple (Note 05 remark, appendix lemma)

In the threshold model of the technical appendix every column degree is constant or depends on
one variable, and a degree function taking at most two consecutive values never isolates the
designated value of its variable: that value also occurs at another point of the domain. This
holds for forward and reverse thresholds at an interior position, for constants on a domain
with at least two values, and vacuously for a marker taking all three values.

`one_fixed_endpoint` is the appendix lemma: a path with a fixed entering wire cannot accept
exactly the pairs other than one designated pair. `threshold_no_interior_tuple` is the remark
of Note 05: no disjoint union of cycles rejects exactly one tuple on three or more choices.
-/

namespace OpenNotebook

/-! ## The threshold condition -/

/-- `g` does not isolate `v`: if `g` takes at most two consecutive values, then the value at `v`
also occurs at another point. -/
def Unisolating {X : Type} (g : X → Nat) (v : X) : Prop :=
  (∀ x y, g x ≤ g y + 1) → ∃ w, w ≠ v ∧ g w = g v

/-- A two-valued step function on `Fin n`, for instance a forward or reverse threshold, does
not isolate an interior position. -/
theorem step_unisolating (n a low high : Nat) (v : Fin n) (h0 : 0 < v.val) (h1 : v.val + 1 < n) :
    Unisolating (fun x : Fin n => if a ≤ x.val then high else low) v := by
  intro _
  by_cases h : a ≤ v.val
  · refine ⟨⟨v.val + 1, h1⟩, fun e => by have := congrArg Fin.val e; simp at this, ?_⟩
    simp [h, show a ≤ v.val + 1 by omega]
  · refine ⟨⟨v.val - 1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega, ?_⟩
    simp [h, show ¬ a ≤ v.val - 1 by omega]

/-- A function taking three values satisfies the condition vacuously. -/
theorem unisolating_of_spread {X : Type} (g : X → Nat) (v x y : X) (h : g y + 1 < g x) :
    Unisolating g v := by
  intro hg
  have := hg x y
  omega

/-! ## Paths on two variables -/

section TwoVariables

variable {X Y : Type}

/-- A function of two variables that reads only one of them. -/
def ReadsOneSide (w : X → Y → Nat) : Prop :=
  (∃ F : X → Nat, ∀ x y, w x y = F x) ∨ (∃ G : Y → Nat, ∀ x y, w x y = G y)

/-- A threshold column on two variables: it reads one side, and its function of that side does
not isolate the designated value. -/
def ThresholdColumn (u : X) (v : Y) (s : X → Y → Nat) : Prop :=
  (∃ F : X → Nat, (∀ x y, s x y = F x) ∧ Unisolating F u) ∨
    (∃ G : Y → Nat, (∀ x y, s x y = G y) ∧ Unisolating G v)

/-- A binary difference `G b - F a` on a full product is constant in one of the variables. -/
theorem binary_difference_one_side {A B : Type} (F : A → Nat) (G : B → Nat)
    (h : ∀ a b, F a ≤ G b ∧ G b ≤ F a + 1) :
    (∀ a a', F a = F a') ∨ (∀ b b', G b = G b') := by
  by_cases hF : ∀ a a', F a = F a'
  · exact Or.inl hF
  · right
    obtain ⟨a₁, a₂, hne⟩ : ∃ a₁ a₂, F a₁ ≠ F a₂ := by
      apply Classical.byContradiction
      intro hno
      apply hF
      intro a a'
      apply Classical.byContradiction
      intro e
      exact hno ⟨a, a', e⟩
    intro b b'
    have := h a₁ b
    have := h a₂ b
    have := h a₁ b'
    have := h a₂ b'
    omega

theorem pathSelection_cons_unfold (d : Nat) (rest : List Nat) (e : Nat) (exit : Option Nat) :
    PathSelection (d :: rest) e exit ↔
      e ≤ 1 ∧ e ≤ d ∧ d ≤ e + 1 ∧ PathSelection rest (d - e) exit := by
  constructor
  · rintro ⟨he, x, hx, sum, tail⟩
    have : x = d - e := by omega
    subst this
    exact ⟨he, by omega, by omega, tail⟩
  · rintro ⟨he, h1, h2, tail⟩
    exact ⟨he, d - e, by omega, by omega, tail⟩

/-- The propagation argument of the appendix lemma, for a wire that reads one side and is
binary on the full product. -/
theorem path_threshold_aux (u : X) (v : Y) (hX : ∃ x, x ≠ u) (hY : ∃ y, y ≠ v)
    (exit : Option Nat) (cols : List (X → Y → Nat))
    (hcols : ∀ s, s ∈ cols → ThresholdColumn u v s) (w : X → Y → Nat) (hone : ReadsOneSide w)
    (hbin : ∀ x y, w x y ≤ 1)
    (accept : ∀ x y, ¬ (x = u ∧ y = v) → PathSelection (cols.map (fun s => s x y)) (w x y) exit)
    (reject : ¬ PathSelection (cols.map (fun s => s u v)) (w u v) exit) : False := by
  induction cols generalizing w with
  | nil =>
    simp only [List.map_nil, PathSelection] at accept reject
    cases exit with
    | none => exact reject ⟨hbin u v, fun b hb => nomatch hb⟩
    | some b =>
      have hne : w u v ≠ b := fun e => reject ⟨hbin u v, fun b' hb' => by cases hb'; exact e⟩
      rcases hone with ⟨F, hF⟩ | ⟨G, hG⟩
      · obtain ⟨y', hy'⟩ := hY
        have := (accept u y' (fun h => hy' h.2)).2 b rfl
        rw [hF] at this hne
        exact hne this
      · obtain ⟨x', hx'⟩ := hX
        have := (accept x' v (fun h => hx' h.1)).2 b rfl
        rw [hG] at this hne
        exact hne this
  | cons s rest ih =>
    simp only [List.map_cons, pathSelection_cons_unfold] at accept reject
    have hs := hcols s List.mem_cons_self
    have hrest : ∀ t, t ∈ rest → ThresholdColumn u v t :=
      fun t ht => hcols t (List.mem_cons_of_mem _ ht)
    by_cases hb : w u v ≤ s u v ∧ s u v ≤ w u v + 1
    · -- The next wire stays binary at the designated pair: propagate.
      have step : ∀ x y, w x y ≤ s x y ∧ s x y ≤ w x y + 1 := by
        intro x y
        by_cases hxy : x = u ∧ y = v
        · obtain ⟨rfl, rfl⟩ := hxy
          exact hb
        · obtain ⟨_, h1, h2, _⟩ := accept x y hxy
          exact ⟨h1, h2⟩
      apply ih hrest (fun x y => s x y - w x y)
      · rcases hone with ⟨F, hF⟩ | ⟨G, hG⟩ <;>
          rcases hs with ⟨F', hF', _⟩ | ⟨G', hG', _⟩
        · exact Or.inl ⟨fun x => F' x - F x, fun x y => by simp only [hF, hF']⟩
        · have diff := binary_difference_one_side F G' (fun x y => by
            have := step x y
            rw [hF, hG'] at this
            exact this)
          rcases diff with hc | hc
          · exact Or.inr ⟨fun y => G' y - F u, fun x y => by simp only [hF, hG', hc x u]⟩
          · exact Or.inl ⟨fun x => G' v - F x, fun x y => by simp only [hF, hG', hc y v]⟩
        · have diff := binary_difference_one_side G F' (fun y x => by
            have := step x y
            rw [hG, hF'] at this
            exact this)
          rcases diff with hc | hc
          · exact Or.inl ⟨fun x => F' x - G v, fun x y => by simp only [hG, hF', hc y v]⟩
          · exact Or.inr ⟨fun y => F' u - G y, fun x y => by simp only [hG, hF', hc x u]⟩
        · exact Or.inr ⟨fun y => G' y - G y, fun x y => by simp only [hG, hG']⟩
      · intro x y
        have := step x y
        omega
      · intro x y hxy
        exact (accept x y hxy).2.2.2
      · intro h
        exact reject ⟨hbin u v, hb.1, hb.2, h⟩
    · -- The next wire fails at the designated pair; the failure spreads to an accepted pair.
      rcases hone with ⟨F, hF⟩ | ⟨G, hG⟩ <;>
        rcases hs with ⟨F', hF', hiso⟩ | ⟨G', hG', hiso⟩
      · obtain ⟨y', hy'⟩ := hY
        obtain ⟨_, h1, h2, _⟩ := accept u y' (fun h => hy' h.2)
        rw [hF, hF'] at h1 h2
        rw [hF, hF'] at hb
        exact hb ⟨h1, h2⟩
      · obtain ⟨x', hx'⟩ := hX
        have range : ∀ y₁ y₂, G' y₁ ≤ G' y₂ + 1 := by
          intro y₁ y₂
          obtain ⟨_, a1, a2, _⟩ := accept x' y₁ (fun h => hx' h.1)
          obtain ⟨_, b1, b2, _⟩ := accept x' y₂ (fun h => hx' h.1)
          rw [hF, hG'] at a1 a2 b1 b2
          omega
        obtain ⟨y', hy', same⟩ := hiso range
        obtain ⟨_, h1, h2, _⟩ := accept u y' (fun h => hy' h.2)
        rw [hF, hG', same] at h1 h2
        rw [hF, hG'] at hb
        exact hb ⟨h1, h2⟩
      · obtain ⟨y', hy'⟩ := hY
        have range : ∀ x₁ x₂, F' x₁ ≤ F' x₂ + 1 := by
          intro x₁ x₂
          obtain ⟨_, a1, a2, _⟩ := accept x₁ y' (fun h => hy' h.2)
          obtain ⟨_, b1, b2, _⟩ := accept x₂ y' (fun h => hy' h.2)
          rw [hG, hF'] at a1 a2 b1 b2
          omega
        obtain ⟨x', hx', same⟩ := hiso range
        obtain ⟨_, h1, h2, _⟩ := accept x' v (fun h => hx' h.1)
        rw [hG, hF', same] at h1 h2
        rw [hG, hF'] at hb
        exact hb ⟨h1, h2⟩
      · obtain ⟨x', hx'⟩ := hX
        obtain ⟨_, h1, h2, _⟩ := accept x' v (fun h => hx' h.1)
        rw [hG, hG'] at h1 h2
        rw [hG, hG'] at hb
        exact hb ⟨h1, h2⟩

/-- **Appendix lemma (one fixed endpoint).** Let each column degree read one of two variables
through a function that does not isolate the designated value. A path with a fixed entering
wire, and a free or fixed exit, cannot accept exactly the pairs other than `(u, v)`. -/
theorem one_fixed_endpoint (cols : List (X → Y → Nat)) (u : X) (v : Y)
    (hcols : ∀ s, s ∈ cols → ThresholdColumn u v s) (hX : ∃ x, x ≠ u) (hY : ∃ y, y ≠ v)
    (e : Nat) (exit : Option Nat)
    (accepts : ∀ x y, PathSelection (cols.map (fun s => s x y)) e exit ↔ ¬ (x = u ∧ y = v)) :
    False := by
  obtain ⟨x', hx'⟩ := hX
  have he : e ≤ 1 := ((accepts x' v).mpr (fun h => hx' h.1)).entering_le
  exact path_threshold_aux u v ⟨x', hx'⟩ hY exit cols hcols (fun _ _ => e)
    (Or.inl ⟨fun _ => e, fun _ _ => rfl⟩) (fun _ _ => he)
    (fun x y h => (accepts x y).mpr h) (fun h => (accepts u v).mp h ⟨rfl, rfl⟩)

end TwoVariables

/-! ## Cycles on the full product -/

section Cycles

variable {ι : Type} [DecidableEq ι] {D : ι → Type}

/-- A threshold column: it reads one variable, and as a function of that variable it does not
isolate the designated value. -/
def ThresholdAt (u : (i : ι) → D i) (s : ((i : ι) → D i) → Nat) : Prop :=
  ∃ j : ι, DependsOn [j] s ∧ Unisolating (fun x : D j => s (setChoice u j x)) (u j)

omit [DecidableEq ι] in
theorem four_corners_even (columns : List (((i : ι) → D i) → Nat)) (α₀ α₁ α₂ α₃ : (i : ι) → D i)
    (h : ∀ s, s ∈ columns → (s α₀ + s α₁ + s α₂ + s α₃) % 2 = 0) :
    ((degreesAt columns α₀).sum + (degreesAt columns α₁).sum + (degreesAt columns α₂).sum +
      (degreesAt columns α₃).sum) % 2 = 0 := by
  induction columns with
  | nil => simp [degreesAt]
  | cons s rest ih =>
    simp only [degreesAt_cons, List.sum_cons]
    have := h s List.mem_cons_self
    have := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    omega

theorem two_others (i₁ i₂ i₃ j : ι) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    ∃ a b, a ≠ b ∧ a ≠ j ∧ b ≠ j := by
  by_cases h1 : i₁ = j
  · subst h1
    exact ⟨i₂, i₃, h23, Ne.symm h12, Ne.symm h13⟩
  · by_cases h2 : i₂ = j
    · subst h2
      exact ⟨i₁, i₃, h13, h1, Ne.symm h23⟩
    · exact ⟨i₁, i₂, h12, h1, h2⟩

theorem setChoice_ne_base (u : (i : ι) → D i) (i : ι) (a : D i) (h : a ≠ u i) :
    setChoice u i a ≠ u := by
  intro e
  have := congrFun e i
  simp only [setChoice_same] at this
  exact h this

/-- **Note 05, threshold remark.** In the threshold model no disjoint union of cycles rejects
exactly one tuple on three or more choices. -/
theorem threshold_no_interior_tuple (cycles : List (List (((i : ι) → D i) → Nat)))
    (u : (i : ι) → D i) (hcols : ∀ C, C ∈ cycles → ∀ s, s ∈ C → ThresholdAt u s)
    (halt : ∀ i, ∃ a : D i, a ≠ u i) (i₁ i₂ i₃ : ι) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃)
    (h23 : i₂ ≠ i₃) (accepts : ∀ α, UnionSelection cycles α ↔ α ≠ u) : False := by
  -- A cycle rejects the designated tuple and accepts every other assignment.
  obtain ⟨C, hC, reject⟩ : ∃ C, C ∈ cycles ∧ ¬ CycleSelection (degreesAt C u) := by
    apply Classical.byContradiction
    intro hno
    apply (accepts u).mp _ rfl
    intro C hC
    apply Classical.byContradiction
    intro h
    exact hno ⟨C, hC, h⟩
  have acc : ∀ α, α ≠ u → CycleSelection (degreesAt C α) :=
    fun α h => (accepts α).mpr h C hC
  have hthr : ∀ s, s ∈ C → ThresholdAt u s := hcols C hC
  -- Parity at the designated tuple.
  obtain ⟨a₁, ha₁⟩ := halt i₁
  obtain ⟨a₂, ha₂⟩ := halt i₂
  let α₁ := setChoice u i₁ a₁
  let α₂ := setChoice u i₂ a₂
  let α₁₂ := setChoice α₁ i₂ a₂
  have n₁ : α₁ ≠ u := setChoice_ne_base u i₁ a₁ ha₁
  have n₂ : α₂ ≠ u := setChoice_ne_base u i₂ a₂ ha₂
  have n₁₂ : α₁₂ ≠ u := by
    intro e
    have := congrFun e i₁
    simp only [α₁₂, α₁, setChoice_ne _ _ h12, setChoice_same] at this
    exact ha₁ this
  have evenTop : (degreesAt C u).sum % 2 = 0 := by
    have corners := four_corners_even C u α₁ α₂ α₁₂ (by
      intro s hs
      obtain ⟨j, hdep, _⟩ := hthr s hs
      have at_j : ∀ α β : (i : ι) → D i, α j = β j → s α = s β := by
        intro α β h
        apply hdep
        intro i hi
        rw [List.mem_singleton.mp hi]
        exact h
      by_cases hj1 : j = i₁
      · subst hj1
        have e2 : s α₂ = s u := at_j _ _ (setChoice_ne _ _ h12)
        have e12 : s α₁₂ = s α₁ := at_j _ _ (setChoice_ne _ _ h12)
        omega
      · by_cases hj2 : j = i₂
        · subst hj2
          have e1 : s α₁ = s u := at_j _ _ (setChoice_ne _ _ (Ne.symm h12))
          have e12 : s α₁₂ = s α₂ := at_j _ _ (by simp [α₁₂, α₂])
          omega
        · have e1 : s α₁ = s u := at_j _ _ (setChoice_ne _ _ hj1)
          have e2 : s α₂ = s u := at_j _ _ (setChoice_ne _ _ hj2)
          have e12 : s α₁₂ = s u := at_j _ _ (by
            simp only [α₁₂, α₁, setChoice_ne _ _ hj2, setChoice_ne _ _ hj1])
          omega)
    have s1 := cycleSelection_sum_even (acc α₁ n₁)
    have s2 := cycleSelection_sum_even (acc α₂ n₂)
    have s12 := cycleSelection_sum_even (acc α₁₂ n₁₂)
    omega
  -- Some column is pinned at the designated tuple.
  obtain ⟨s, hs, hsu⟩ : ∃ s, s ∈ C ∧ s u ≠ 1 := by
    apply Classical.byContradiction
    intro hno
    have ones : ∀ t, t ∈ degreesAt C u → t = 1 := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      apply Classical.byContradiction
      intro h
      exact hno ⟨s, hs, h⟩
    apply reject
    apply cycleSelection_ones_of_even _ ones
    rw [← sum_of_ones _ ones]
    exact evenTop
  obtain ⟨j, hdep, _⟩ := hthr s hs
  have at_j : ∀ α β : (i : ι) → D i, α j = β j → s α = s β := by
    intro α β h
    apply hdep
    intro i hi
    rw [List.mem_singleton.mp hi]
    exact h
  obtain ⟨a, b, hab, haj, hbj⟩ := two_others i₁ i₂ i₃ j h12 h13 h23
  have hle : s u ≤ 2 := by
    obtain ⟨c, hc⟩ := halt a
    have hval : s (setChoice u a c) = s u := at_j _ _ (setChoice_ne _ _ (Ne.symm haj))
    have := cycleSelection_degree_le (acc _ (setChoice_ne_base u a c hc)) (s (setChoice u a c))
      (List.mem_map.mpr ⟨s, hs, rfl⟩)
    omega
  obtain ⟨q, hq, hsq⟩ : ∃ q, q ≤ 1 ∧ s u = 2 * q := ⟨s u / 2, by omega, by omega⟩
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hs
  have rotate : ∀ α, CycleSelection (degreesAt C α) ↔
      CycleSelection (s α :: degreesAt (post ++ pre) α) := by
    intro α
    rw [hsplit, degreesAt_append, degreesAt_cons, cycleSelection_rotate, degreesAt_append]
    rfl
  -- The slice on the two remaining variables `a` and `b`.
  let σ : D a → D b → (i : ι) → D i := fun x y => setChoice (setChoice u a x) b y
  have σj : ∀ x y, σ x y j = u j := by
    intro x y
    simp only [σ, setChoice_ne _ _ (Ne.symm hbj), setChoice_ne _ _ (Ne.symm haj)]
  have σa : ∀ x y, σ x y a = x := by
    intro x y
    simp only [σ, setChoice_ne _ _ hab, setChoice_same]
  have σb : ∀ x y, σ x y b = y := by
    intro x y
    simp only [σ, setChoice_same]
  have σu : ∀ x y, σ x y = u ↔ (x = u a ∧ y = u b) := by
    intro x y
    constructor
    · intro e
      exact ⟨(σa x y).symm.trans (congrFun e a), (σb x y).symm.trans (congrFun e b)⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      by_cases hib : i = b
      · subst hib; exact σb _ _
      · by_cases hia : i = a
        · subst hia; exact σa _ _
        · simp only [σ, setChoice_ne _ _ hib, setChoice_ne _ _ hia]
  have pinned : ∀ x y, CycleSelection (degreesAt C (σ x y)) ↔
      PathSelection (degreesAt (post ++ pre) (σ x y)) q (some q) := by
    intro x y
    rw [rotate, at_j (σ x y) u (σj x y), hsq]
    exact cycleSelection_pinned q hq _
  let cols : List (D a → D b → Nat) := (post ++ pre).map (fun t => fun x y => t (σ x y))
  have colsAt : ∀ x y, cols.map (fun t => t x y) = degreesAt (post ++ pre) (σ x y) := by
    intro x y
    simp only [cols, List.map_map, degreesAt]
    rfl
  apply one_fixed_endpoint cols (u a) (u b) _ (halt a) (halt b) q (some q)
  · intro x y
    rw [colsAt, ← pinned]
    constructor
    · intro h hxy
      apply reject
      rw [← (σu x y).mpr hxy]
      exact h
    · intro hxy
      exact acc _ (fun e => hxy ((σu x y).mp e))
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    have htC : t ∈ C := by
      rw [hsplit]
      rcases List.mem_append.mp ht with h | h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      · exact List.mem_append_left _ h
    obtain ⟨k, hkdep, hiso⟩ := hthr t htC
    have at_k : ∀ α β : (i : ι) → D i, α k = β k → t α = t β := by
      intro α β h
      apply hkdep
      intro i hi
      rw [List.mem_singleton.mp hi]
      exact h
    by_cases hka : k = a
    · subst hka
      refine Or.inl ⟨fun x => t (setChoice u k x), fun x y => at_k _ _ ?_, hiso⟩
      rw [σa, setChoice_same]
    · by_cases hkb : k = b
      · subst hkb
        refine Or.inr ⟨fun y => t (setChoice u k y), fun x y => at_k _ _ ?_, hiso⟩
        rw [σb, setChoice_same]
      · refine Or.inl ⟨fun _ => t u, fun x y => at_k _ _ ?_, ?_⟩
        · simp only [σ, setChoice_ne _ _ hkb, setChoice_ne _ _ hka]
        · intro _
          obtain ⟨c, hc⟩ := halt a
          exact ⟨c, hc, rfl⟩

end Cycles

end OpenNotebook
