set_option autoImplicit false
set_option warningAsError true

/-!
# Integral flows with bounds

A network has a list of arcs, each with a tail, a head and integral lower and upper bounds, and an
integral balance at every vertex. A flow assigns an integer to each arc; it is feasible when it
respects the bounds and the net outflow at every vertex is the balance.

A step uses an arc forward or backward. A step is residual for `f` when the flow can increase by one
(forward) or decrease by one (backward) within the bounds. Walks are lists of steps.

* `augment_feasible`: adding one unit along a closed walk of residual steps whose steps have
  distinct sources keeps the flow feasible.
* `short_walk`: a walk can be shortened to one with distinct sources that does not pass through its
  endpoint before the end, using a subset of its steps.
* `conformal_reach_step`: if `δ` is a circulation and a step goes in the direction of `δ` (forward
  on an arc where `δ > 0`, backward where `δ < 0`), its end reaches its start by such steps;
  `conformal_reach` is the case of a forward step.
-/

namespace OpenNotebook

namespace Flows

structure Arc where
  tail : Nat
  head : Nat
  lo : Int
  hi : Int

instance : Inhabited Arc := ⟨⟨0, 0, 0, 0⟩⟩

/-- A network: arcs and vertex balances. -/
structure Network where
  arcs : List Arc
  bal : Nat → Int

def tl (N : Network) (k : Nat) : Nat := (N.arcs.getD k default).tail
def hd (N : Network) (k : Nat) : Nat := (N.arcs.getD k default).head
def lo (N : Network) (k : Nat) : Int := (N.arcs.getD k default).lo
def hi (N : Network) (k : Nat) : Int := (N.arcs.getD k default).hi

def ind (p : Prop) [Decidable p] : Int := if p then 1 else 0

/-- The net outflow of `f` at `v`. -/
def net (N : Network) (f : Nat → Int) (v : Nat) : Int :=
  ((List.range N.arcs.length).map fun k => f k * (ind (tl N k = v) - ind (hd N k = v))).sum

/-- A feasible integral flow. -/
def Feasible (N : Network) (f : Nat → Int) : Prop :=
  (∀ k < N.arcs.length, lo N k ≤ f k ∧ f k ≤ hi N k) ∧ ∀ v, net N f v = N.bal v

/-! ## Sums of integers -/

theorem isum_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem isum_sub {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem isum_mul {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem isum_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Int)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem isum_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem isum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (F : α → β → Int) :
    (l₁.map fun a => (l₂.map fun b => F a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => F a b).sum).sum := by
  induction l₁ with
  | nil => simp [isum_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← isum_add]

/-- A sum with a single nonzero term. -/
theorem isum_single (l : List Nat) (hl : l.Nodup) (a : Nat) (ha : a ∈ l) (g : Nat → Int) :
    (l.map fun k => if a = k then g k else 0).sum = g a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : a = x
    · subst hx
      rw [isum_congr l _ (fun _ => 0) (fun k hk => by
        have : a ≠ k := fun h => hl.1 (h ▸ hk)
        simp [this]), isum_zero]
      simp
    · rw [List.mem_cons] at ha
      rcases ha with h | h
      · exact absurd h hx
      · rw [ih hl.2 h]
        simp [hx]

theorem isum_neg {α : Type} (l : List α) (t : α → Int) (h : ∀ x ∈ l, t x ≤ 0)
    (h' : ∃ x ∈ l, t x < 0) : (l.map t).sum < 0 := by
  induction l with
  | nil => obtain ⟨x, hx, _⟩ := h'; simp at hx
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hy := h y (by simp)
    have hl : (l.map t).sum ≤ 0 := by
      clear ih h'
      induction l with
      | nil => simp
      | cons z l ih2 =>
        simp only [List.map_cons, List.sum_cons]
        have := h z (by simp)
        have := ih2 (fun x hx => h x (by
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
        omega
    obtain ⟨x, hx, htx⟩ := h'
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨x, hx, htx⟩
      omega

/-! ## Linearity of the net outflow -/

theorem net_add (N : Network) (f g : Nat → Int) (v : Nat) :
    net N (fun k => f k + g k) v = net N f v + net N g v := by
  unfold net
  rw [← isum_add]
  apply isum_congr
  intro k _
  rw [Int.add_mul]

theorem net_sub (N : Network) (f g : Nat → Int) (v : Nat) :
    net N (fun k => f k - g k) v = net N f v - net N g v := by
  unfold net
  rw [← isum_sub]
  apply isum_congr
  intro k _
  rw [Int.sub_mul]

/-! ## Steps and walks -/

/-- A step uses an arc forward or backward. -/
structure Step where
  arc : Nat
  fwd : Bool
  deriving DecidableEq

def src (N : Network) (s : Step) : Nat := if s.fwd then tl N s.arc else hd N s.arc
def dst (N : Network) (s : Step) : Nat := if s.fwd then hd N s.arc else tl N s.arc

/-- A residual step of `f`: the flow on its arc can move by one in its direction. -/
def Residual (N : Network) (f : Nat → Int) (s : Step) : Prop :=
  s.arc < N.arcs.length ∧ (if s.fwd then f s.arc < hi N s.arc else lo N s.arc < f s.arc)

/-- A walk from `u` to `v`. -/
def IsWalk (N : Network) : Nat → List Step → Nat → Prop
  | u, [], v => u = v
  | u, s :: w, v => src N s = u ∧ IsWalk N (dst N s) w v

theorem isWalk_append (N : Network) (A B : List Step) : ∀ u v,
    IsWalk N u (A ++ B) v ↔ ∃ x, IsWalk N u A x ∧ IsWalk N x B v := by
  induction A with
  | nil =>
    intro u v
    simp only [List.nil_append, IsWalk]
    exact ⟨fun h => ⟨u, rfl, h⟩, fun ⟨x, hx, h⟩ => hx ▸ h⟩
  | cons s A ih =>
    intro u v
    simp only [List.cons_append, IsWalk]
    rw [ih]
    constructor
    · rintro ⟨h1, x, h2, h3⟩
      exact ⟨x, ⟨h1, h2⟩, h3⟩
    · rintro ⟨x, ⟨h1, h2⟩, h3⟩
      exact ⟨h1, x, h2, h3⟩

/-- The change of a walk on arc `k`: forward uses minus backward uses. -/
def aug (w : List Step) (k : Nat) : Int :=
  (w.map fun s => if s.arc = k then (if s.fwd then 1 else -1) else 0).sum

theorem aug_cons (s : Step) (w : List Step) (k : Nat) :
    aug (s :: w) k = (if s.arc = k then (if s.fwd then 1 else -1) else 0) + aug w k := by
  simp [aug]

theorem aug_append (A B : List Step) (k : Nat) : aug (A ++ B) k = aug A k + aug B k := by
  simp [aug]

theorem net_step (N : Network) (s : Step) (hs : s.arc < N.arcs.length) (x : Nat) :
    net N (fun k => if s.arc = k then (if s.fwd then 1 else -1) else 0) x =
      ind (src N s = x) - ind (dst N s = x) := by
  unfold net
  have h : ∀ k, (if s.arc = k then (if s.fwd then (1 : Int) else -1) else 0) *
      (ind (tl N k = x) - ind (hd N k = x)) =
      if s.arc = k then (if s.fwd then (1 : Int) else -1) * (ind (tl N k = x) - ind (hd N k = x))
        else 0 := by
    intro k
    split <;> simp
  simp only [h]
  rw [isum_single _ (List.nodup_range) _ (List.mem_range.mpr hs)]
  unfold src dst
  cases s.fwd <;> simp <;> omega

theorem net_zero (N : Network) (x : Nat) : net N (fun _ => 0) x = 0 := by
  unfold net
  simp [isum_zero]

/-- The net change of a walk telescopes. -/
theorem net_walk (N : Network) (w : List Step) (hw : ∀ s ∈ w, s.arc < N.arcs.length) :
    ∀ u v, IsWalk N u w v → ∀ x, net N (aug w) x = ind (u = x) - ind (v = x) := by
  induction w with
  | nil =>
    intro u v h x
    simp only [IsWalk] at h
    subst h
    have : aug [] = fun _ => (0 : Int) := by funext k; rfl
    rw [this, net_zero]
    omega
  | cons s w ih =>
    intro u v h x
    obtain ⟨h1, h2⟩ := h
    have e : aug (s :: w) =
        fun k => (if s.arc = k then (if s.fwd then 1 else -1) else 0) + aug w k := by
      funext k
      exact aug_cons s w k
    rw [e, net_add, net_step N s (hw s (by simp)),
      ih (fun t ht => hw t (List.mem_cons_of_mem _ ht)) _ _ h2, h1]
    omega

/-! ## Augmenting along a closed walk -/

theorem countP_le_one {α : Type} (w : List α) (g : α → Nat) (p : α → Bool) (c : Nat)
    (hnd : (w.map g).Nodup) (hc : ∀ s ∈ w, p s = true → g s = c) : w.countP p ≤ 1 := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.countP_cons]
    have ih' := ih hnd.2 (fun t ht => hc t (List.mem_cons_of_mem _ ht))
    by_cases hps : p s = true
    · have h0 : w.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro t ht hpt
        apply hnd.1
        rw [hc s (by simp) hps, ← hc t (List.mem_cons_of_mem _ ht) hpt]
        exact List.mem_map_of_mem ht
      simp [hps, h0]
    · simp [hps]
      exact ih'

theorem aug_eq_count (w : List Step) (k : Nat) :
    aug w k = (w.countP fun s => s.arc = k && s.fwd) - (w.countP fun s => s.arc = k && !s.fwd) := by
  induction w with
  | nil => simp [aug]
  | cons s w ih =>
    rw [aug_cons, ih, List.countP_cons, List.countP_cons]
    obtain ⟨a, b⟩ := s
    by_cases h1 : a = k <;> cases b <;> simp [h1] <;> omega

/-- **Augmenting along a closed walk.** Adding one unit along a closed walk of residual steps whose
sources are distinct keeps the flow feasible. -/
theorem augment_feasible (N : Network) (f : Nat → Int) (hf : Feasible N f) (u : Nat)
    (w : List Step) (hw : IsWalk N u w u) (hres : ∀ s ∈ w, Residual N f s)
    (hnd : (w.map (src N)).Nodup) : Feasible N (fun k => f k + aug w k) := by
  refine ⟨fun k hk => ?_, fun v => ?_⟩
  · obtain ⟨hlo, hhi⟩ := hf.1 k hk
    show lo N k ≤ f k + aug w k ∧ f k + aug w k ≤ hi N k
    rw [aug_eq_count]
    have cf := countP_le_one w (src N) (fun s => s.arc = k && s.fwd) (tl N k) hnd (by
      intro s _ hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      simp [src, hs.1, hs.2])
    have cb := countP_le_one w (src N) (fun s => s.arc = k && !s.fwd) (hd N k) hnd (by
      intro s _ hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
      simp [src, hs.1, hs.2])
    have pf : 0 < w.countP (fun s => s.arc = k && s.fwd) → f k < hi N k := by
      intro hp
      obtain ⟨s, hs, hps⟩ := List.countP_pos_iff.mp hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hps
      have := (hres s hs).2
      rw [hps.1, hps.2] at this
      simpa using this
    have pb : 0 < w.countP (fun s => s.arc = k && !s.fwd) → lo N k < f k := by
      intro hp
      obtain ⟨s, hs, hps⟩ := List.countP_pos_iff.mp hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hps
      have := (hres s hs).2
      rw [hps.1, hps.2] at this
      simpa using this
    omega
  · rw [net_add, net_walk N w (fun s hs => (hres s hs).1) u u hw v, hf.2 v]
    omega

/-! ## Shortening walks -/

theorem decomp_mem {α : Type} (l : List α) (g : α → Nat) (x : Nat) (h : x ∈ l.map g) :
    ∃ A s B, l = A ++ s :: B ∧ g s = x := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hs
  exact ⟨A, s, B, rfl, rfl⟩

theorem decomp_dup {α : Type} (l : List α) (g : α → Nat) (h : ¬ (l.map g).Nodup) :
    ∃ A s B t C, l = A ++ s :: (B ++ t :: C) ∧ g s = g t := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hx : g x ∈ l.map g
    · obtain ⟨B, t, C, rfl, ht⟩ := decomp_mem l g (g x) hx
      exact ⟨[], x, B, t, C, rfl, ht.symm⟩
    · have hn : ¬ (l.map g).Nodup := fun hn => h ⟨hx, hn⟩
      obtain ⟨A, s, B, t, C, rfl, hst⟩ := ih hn
      exact ⟨x :: A, s, B, t, C, rfl, hst⟩

/-- Reachability by steps satisfying `ok`. -/
def Reach (N : Network) (ok : Step → Prop) (u v : Nat) : Prop :=
  ∃ w, IsWalk N u w v ∧ ∀ s ∈ w, ok s

/-- **Short walks.** A walk from `u` to `v` can be shortened, keeping a subset of its steps, to one
whose steps have distinct sources, none of them `v`. -/
theorem short_walk (N : Network) (w : List Step) (u v : Nat) (hw : IsWalk N u w v) :
    ∃ w', IsWalk N u w' v ∧ (∀ s ∈ w', s ∈ w) ∧ (w'.map (src N)).Nodup ∧
      v ∉ w'.map (src N) := by
  have key : ∀ n, ∀ w : List Step, w.length ≤ n → ∀ u, IsWalk N u w v →
      ∃ w', IsWalk N u w' v ∧ (∀ s ∈ w', s ∈ w) ∧ (w'.map (src N)).Nodup ∧
        v ∉ w'.map (src N) := by
    intro n
    induction n with
    | zero =>
      intro w hl u hw
      have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact ⟨[], hw, by simp, by simp, by simp⟩
    | succ n ih =>
      intro w hl u hw
      by_cases hv : v ∈ w.map (src N)
      · obtain ⟨A, s, B, rfl, hs⟩ := decomp_mem w (src N) v hv
        obtain ⟨x, hA, hB⟩ := (isWalk_append N A (s :: B) u v).mp hw
        have hx : x = v := by rw [← hs]; exact hB.1.symm
        subst hx
        obtain ⟨w', h1, h2, h3, h4⟩ := ih A (by simp at hl; omega) u hA
        exact ⟨w', h1, fun t ht => List.mem_append_left _ (h2 t ht), h3, h4⟩
      · by_cases hnd : (w.map (src N)).Nodup
        · exact ⟨w, hw, fun t ht => ht, hnd, hv⟩
        · obtain ⟨A, s, B, t, C, rfl, hst⟩ := decomp_dup w (src N) hnd
          obtain ⟨x, hA, hrest⟩ := (isWalk_append N A (s :: (B ++ t :: C)) u v).mp hw
          obtain ⟨hsx, hrest'⟩ := hrest
          obtain ⟨y, _, hC⟩ := (isWalk_append N B (t :: C) (dst N s) v).mp hrest'
          have hty : src N t = x := by rw [← hst, hsx]
          have hw2 : IsWalk N u (A ++ t :: C) v :=
            (isWalk_append N A (t :: C) u v).mpr ⟨x, hA, hty, hC.2⟩
          obtain ⟨w', h1, h2, h3, h4⟩ := ih (A ++ t :: C) (by simp at hl ⊢; omega) u hw2
          refine ⟨w', h1, fun z hz => ?_, h3, h4⟩
          have := h2 z hz
          simp only [List.mem_append, List.mem_cons] at this ⊢
          rcases this with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  exact key w.length w (Nat.le_refl _) u hw

/-! ## Circulations and cuts -/

/-- A bound on the vertices that are endpoints of arcs. -/
def vbound (N : Network) : Nat := ((List.range N.arcs.length).map fun k => tl N k + hd N k + 1).sum

theorem le_nsum (l : List Nat) (f : Nat → Nat) (a : Nat) (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h
      omega

theorem endpoints_lt (N : Network) (k : Nat) (hk : k < N.arcs.length) :
    tl N k < vbound N ∧ hd N k < vbound N := by
  have := le_nsum (List.range N.arcs.length) (fun k => tl N k + hd N k + 1) k
    (List.mem_range.mpr hk)
  unfold vbound
  omega

theorem isum_ind (M : Nat) (S : Nat → Prop) [DecidablePred S] (x : Nat) (hx : x < M) :
    ((List.range M).map fun v => ind (S v) * ind (x = v)).sum = ind (S x) := by
  have h : ∀ v, ind (S v) * ind (x = v) = if x = v then ind (S v) else 0 := by
    intro v
    unfold ind
    by_cases h : x = v <;> simp [h]
  simp only [h]
  exact isum_single _ List.nodup_range x (List.mem_range.mpr hx) _

/-- **The cut identity**: the net change of a circulation across any cut is zero. -/
theorem cut_zero (N : Network) (δ : Nat → Int) (hδ : ∀ v, net N δ v = 0) (S : Nat → Prop)
    [DecidablePred S] :
    ((List.range N.arcs.length).map fun k =>
      δ k * (ind (S (tl N k)) - ind (S (hd N k)))).sum = 0 := by
  have h0 : ((List.range (vbound N)).map fun v => ind (S v) * net N δ v).sum = 0 := by
    simp only [hδ, Int.mul_zero, isum_zero]
  rw [← h0]
  unfold net
  simp only [← isum_mul]
  rw [isum_comm]
  apply isum_congr
  intro k hk
  rw [List.mem_range] at hk
  obtain ⟨ht, hh⟩ := endpoints_lt N k hk
  have e : ∀ v, ind (S v) * (δ k * (ind (tl N k = v) - ind (hd N k = v))) =
      δ k * (ind (S v) * ind (tl N k = v)) - δ k * (ind (S v) * ind (hd N k = v)) := by
    intro v
    rw [Int.mul_sub, Int.mul_sub, Int.mul_left_comm (ind (S v)) (δ k) (ind (tl N k = v)),
      Int.mul_left_comm (ind (S v)) (δ k) (ind (hd N k = v))]
  simp only [e]
  rw [isum_sub, isum_mul, isum_mul, isum_ind _ S _ ht, isum_ind _ S _ hh, Int.mul_sub]

/-- A step in the direction of `δ`. -/
def Conformal (N : Network) (δ : Nat → Int) (s : Step) : Prop :=
  s.arc < N.arcs.length ∧ (if s.fwd then 0 < δ s.arc else δ s.arc < 0)

/-- **Conformal reachability.** If `δ` is a circulation and `t` is a step in the direction of `δ`,
the end of `t` reaches its start by steps in the direction of `δ`. -/
theorem conformal_reach_step (N : Network) (δ : Nat → Int) (hδ : ∀ v, net N δ v = 0) (t : Step)
    (ht : Conformal N δ t) : Reach N (Conformal N δ) (dst N t) (src N t) := by
  apply Classical.byContradiction
  intro hne
  let S : Nat → Prop := fun v => Reach N (Conformal N δ) (dst N t) v
  have step : ∀ x (s : Step), S x → Conformal N δ s → src N s = x → S (dst N s) := by
    intro x s hx hs hsx
    obtain ⟨w, hw, hok⟩ := hx
    refine ⟨w ++ [s], (isWalk_append N w [s] _ _).mpr ⟨x, hw, hsx, rfl⟩, fun r hr => ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hok r hr
    · rw [List.mem_singleton] at hr
      rw [hr]
      exact hs
  have hS0 : S (dst N t) := ⟨[], rfl, by simp⟩
  have hS1 : ¬ S (src N t) := hne
  classical
  have hcut := cut_zero N δ hδ S
  have hterm : ∀ k ∈ List.range N.arcs.length,
      δ k * (ind (S (tl N k)) - ind (S (hd N k))) ≤ 0 := by
    intro k hk
    rw [List.mem_range] at hk
    by_cases h1 : S (tl N k) <;> by_cases h2 : S (hd N k) <;> simp only [ind, h1, h2, ↓reduceIte]
    · omega
    · have : ¬ 0 < δ k := fun hp =>
        h2 (step _ ⟨k, true⟩ h1 ⟨hk, by simpa using hp⟩ (by simp [src]))
      omega
    · have : ¬ δ k < 0 := fun hp =>
        h1 (step _ ⟨k, false⟩ h2 ⟨hk, by simpa using hp⟩ (by simp [src]))
      omega
    · omega
  obtain ⟨e, b⟩ := t
  obtain ⟨he, hb⟩ := ht
  have hneg := isum_neg _ _ hterm ⟨e, List.mem_range.mpr he, by
    cases b
    · have h0 : S (tl N e) := by simpa [dst] using hS0
      have h1 : ¬ S (hd N e) := by simpa [src] using hS1
      have : δ e < 0 := by simpa using hb
      simp only [ind, h0, h1, ↓reduceIte]
      omega
    · have h0 : S (hd N e) := by simpa [dst] using hS0
      have h1 : ¬ S (tl N e) := by simpa [src] using hS1
      have : 0 < δ e := by simpa using hb
      simp only [ind, h0, h1, ↓reduceIte]
      omega⟩
  omega

/-- The case of a forward step: if `δ` is a circulation and `δ e > 0`, the head of `e` reaches its
tail by steps in the direction of `δ`. -/
theorem conformal_reach (N : Network) (δ : Nat → Int) (hδ : ∀ v, net N δ v = 0) (e : Nat)
    (he : e < N.arcs.length) (hde : 0 < δ e) : Reach N (Conformal N δ) (hd N e) (tl N e) :=
  conformal_reach_step N δ hδ ⟨e, true⟩ ⟨he, by simpa using hde⟩

end Flows

end OpenNotebook
