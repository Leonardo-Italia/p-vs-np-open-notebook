import OpenNotebook.RunTrees

set_option autoImplicit false
set_option warningAsError true

/-!
# The linear cutwidth of complete binary trees (Note 07)

A vertex of the complete binary tree is its path from the root, a list of bits; the children of
`w` are `w ++ [false]` and `w ++ [true]`. `subVerts w k` and `subEdges w k` are the vertices and
edges of the complete subtree of height `k` below `w`.

* `subtree_cut`: every list containing the vertices of a complete binary tree of height `k ≥ 1`
  has a prefix whose cut is crossed by at least `⌈k/2⌉` of its edges. This is the argument of the
  note: among the four subtrees at the grandchildren, one is neither entered before every other
  vertex nor finished after every other vertex, and at its own best cut the rest of the tree
  adds a crossing edge.
* `binaryTree_linearWidth`: every linear order of the complete binary tree of height `h` has
  width at least `⌈h/2⌉`.
* `separation_linearWidth`: with every edge repeated `2q` times, and any further wires added,
  every order has width at least `2q⌈h/2⌉`. This is the bound `L_* ≥ 2q⌈h/2⌉` of the
  separation family, whose run graph contains the repeated tree.
-/

namespace OpenNotebook

namespace RunTrees

/-! ## Complete binary trees -/

/-- The vertices of the complete subtree of height `k` below `w`. -/
def subVerts (w : List Bool) : Nat → List (List Bool)
  | 0 => [w]
  | k + 1 => w :: (subVerts (w ++ [false]) k ++ subVerts (w ++ [true]) k)

/-- Its edges, each from a vertex to a child. -/
def subEdges (w : List Bool) : Nat → List (List Bool × List Bool)
  | 0 => []
  | k + 1 => (w, w ++ [false]) :: (w, w ++ [true]) ::
      (subEdges (w ++ [false]) k ++ subEdges (w ++ [true]) k)

/-- The tree has `2^{k+1} - 1` vertices and `2^{k+1} - 2` edges. -/
theorem length_subVerts (k : Nat) : ∀ w : List Bool, (subVerts w k).length + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    simp only [subVerts, List.length_cons, List.length_append]
    have h1 := ih (w ++ [false])
    have h2 := ih (w ++ [true])
    rw [Nat.pow_succ]
    omega

theorem length_subEdges (k : Nat) : ∀ w : List Bool, (subEdges w k).length + 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    simp only [subEdges, List.length_cons, List.length_append]
    have h1 := ih (w ++ [false])
    have h2 := ih (w ++ [true])
    rw [Nat.pow_succ]
    omega

theorem subVerts_nodup_two : (subVerts [] 2).Nodup ∧ (subEdges [] 2).length = 6 := by decide

theorem mem_subVerts (k : Nat) : ∀ (w u : List Bool),
    u ∈ subVerts w k ↔ ∃ s : List Bool, u = w ++ s ∧ s.length ≤ k := by
  induction k with
  | zero =>
    intro w u
    simp only [subVerts, List.mem_singleton]
    constructor
    · intro h
      exact ⟨[], by simp [h], by simp⟩
    · rintro ⟨s, rfl, hs⟩
      have : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this]
  | succ k ih =>
    intro w u
    simp only [subVerts, List.mem_cons, List.mem_append, ih]
    constructor
    · rintro (rfl | ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩)
      · exact ⟨[], by simp, by simp⟩
      · exact ⟨false :: s, by simp, by simp only [List.length_cons]; omega⟩
      · exact ⟨true :: s, by simp, by simp only [List.length_cons]; omega⟩
    · rintro ⟨s, rfl, hs⟩
      cases s with
      | nil => exact Or.inl (by simp)
      | cons b s =>
        simp only [List.length_cons] at hs
        cases b
        · exact Or.inr (Or.inl ⟨s, by simp, by omega⟩)
        · exact Or.inr (Or.inr ⟨s, by simp, by omega⟩)

theorem edges_mem (k : Nat) : ∀ (w : List Bool) (e : List Bool × List Bool),
    e ∈ subEdges w k → e.1 ∈ subVerts w k ∧ e.2 ∈ subVerts w k := by
  induction k with
  | zero => intro w e he; simp [subEdges] at he
  | succ k ih =>
    intro w e he
    simp only [subEdges, List.mem_cons, List.mem_append] at he
    simp only [subVerts, List.mem_cons, List.mem_append]
    rcases he with rfl | rfl | he | he
    · refine ⟨Or.inl rfl, Or.inr (Or.inl ?_)⟩
      cases k <;> simp [subVerts]
    · refine ⟨Or.inl rfl, Or.inr (Or.inr ?_)⟩
      cases k <;> simp [subVerts]
    · have := ih _ e he
      exact ⟨Or.inr (Or.inl this.1), Or.inr (Or.inl this.2)⟩
    · have := ih _ e he
      exact ⟨Or.inr (Or.inr this.1), Or.inr (Or.inr this.2)⟩

theorem self_mem_subVerts (w : List Bool) (k : Nat) : w ∈ subVerts w k :=
  (mem_subVerts k w w).mpr ⟨[], by simp, by simp⟩

/-- The subtrees at two different grandchildren are disjoint. -/
theorem grand_disjoint (w u : List Bool) (k k' : Nat) (b₁ b₂ c₁ c₂ : Bool)
    (h₁ : u ∈ subVerts (w ++ [b₁, b₂]) k) (h₂ : u ∈ subVerts (w ++ [c₁, c₂]) k') :
    b₁ = c₁ ∧ b₂ = c₂ := by
  rw [mem_subVerts] at h₁ h₂
  obtain ⟨s, rfl, _⟩ := h₁
  obtain ⟨s', h, _⟩ := h₂
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  have h' := List.append_cancel_left h
  simp only [List.cons.injEq] at h'
  exact ⟨h'.1, h'.2.1⟩

theorem grand_sub (w u : List Bool) (k : Nat) (b₁ b₂ : Bool)
    (h : u ∈ subVerts (w ++ [b₁, b₂]) k) : u ∈ subVerts w (k + 2) := by
  rw [mem_subVerts] at h ⊢
  obtain ⟨s, rfl, hs⟩ := h
  exact ⟨b₁ :: b₂ :: s, by simp, by simp only [List.length_cons]; omega⟩

theorem mem_subVerts_two (w u : List Bool) (k : Nat) (h : u ∈ subVerts w (k + 2)) :
    u = w ∨ (∃ b, u = w ++ [b]) ∨ ∃ b₁ b₂, u ∈ subVerts (w ++ [b₁, b₂]) k := by
  rw [mem_subVerts] at h
  obtain ⟨s, rfl, hs⟩ := h
  match s, hs with
  | [], _ => exact Or.inl (by simp)
  | [b], _ => exact Or.inr (Or.inl ⟨b, rfl⟩)
  | b₁ :: b₂ :: s, hs =>
    simp only [List.length_cons] at hs
    exact Or.inr (Or.inr ⟨b₁, b₂, (mem_subVerts k _ _).mpr ⟨s, by simp, by omega⟩⟩)

/-! ## Cuts -/

theorem not_crosses {V : Type} [DecidableEq V] (S : List V) (e : V × V)
    (h : ¬ Crosses S e = true) : (e.1 ∈ S ↔ e.2 ∈ S) := by
  rw [crosses_iff] at h
  exact Decidable.not_not.mp h

/-- A subtree with no crossing edge lies on one side. -/
theorem side_const (k : Nat) : ∀ (w : List Bool) (A : List (List Bool)),
    cut (subEdges w k) A = 0 → ∀ u ∈ subVerts w k, (u ∈ A ↔ w ∈ A) := by
  induction k with
  | zero =>
    intro w A _ u hu
    simp only [subVerts, List.mem_singleton] at hu
    rw [hu]
  | succ k ih =>
    intro w A h u hu
    have hall := List.countP_eq_zero.mp h
    have e0 := not_crosses A _ (hall (w, w ++ [false]) (by simp [subEdges]))
    have e1 := not_crosses A _ (hall (w, w ++ [true]) (by simp [subEdges]))
    have c0 : cut (subEdges (w ++ [false]) k) A = 0 :=
      List.countP_eq_zero.mpr (fun a ha => hall a (by simp [subEdges, ha]))
    have c1 : cut (subEdges (w ++ [true]) k) A = 0 :=
      List.countP_eq_zero.mpr (fun a ha => hall a (by simp [subEdges, ha]))
    simp only [subVerts, List.mem_cons, List.mem_append] at hu
    rcases hu with rfl | hu | hu
    · exact Iff.rfl
    · rw [ih _ A c0 u hu]
      exact e0.symm
    · rw [ih _ A c1 u hu]
      exact e1.symm

/-- A crossing edge has an end on each side. -/
theorem cut_pos_sides (w : List Bool) (k : Nat) (A : List (List Bool))
    (h : 1 ≤ cut (subEdges w k) A) :
    (∃ x ∈ subVerts w k, x ∈ A) ∧ (∃ y ∈ subVerts w k, y ∉ A) := by
  obtain ⟨e, he, hc⟩ := List.countP_pos_iff.mp h
  have hm := edges_mem k w e he
  rw [crosses_iff] at hc
  by_cases h1 : e.1 ∈ A
  · have h2 : e.2 ∉ A := fun h2 => hc ⟨fun _ => h2, fun _ => h1⟩
    exact ⟨⟨e.1, hm.1, h1⟩, ⟨e.2, hm.2, h2⟩⟩
  · have h2 : e.2 ∈ A := by
      by_cases h2 : e.2 ∈ A
      · exact h2
      · exact absurd ⟨fun h => absurd h h1, fun h => absurd h h2⟩ hc
    exact ⟨⟨e.2, hm.2, h2⟩, ⟨e.1, hm.1, h1⟩⟩

/-- Some prefix of a list containing two distinct members of `T` splits `T`. -/
theorem exists_split {α : Type} [DecidableEq α] (T : List α) (a b : α) (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≠ b) :
    ∀ L : List α, (∀ u ∈ T, u ∈ L) →
      ∃ m, (∃ x ∈ T, x ∈ L.take m) ∧ (∃ y ∈ T, y ∉ L.take m) := by
  intro L
  induction L with
  | nil => intro hT; exact absurd (hT a ha) (by simp)
  | cons z L ih =>
    intro hT
    by_cases hz : z ∈ T
    · refine ⟨1, ⟨z, hz, by simp⟩, ?_⟩
      by_cases hza : a = z
      · refine ⟨b, hb, ?_⟩
        simp only [List.take_succ_cons, List.take_zero, List.mem_singleton]
        intro hbz
        exact hab (hza.trans hbz.symm)
      · refine ⟨a, ha, ?_⟩
        simp only [List.take_succ_cons, List.take_zero, List.mem_singleton]
        exact hza
    · have hT' : ∀ u ∈ T, u ∈ L := by
        intro u hu
        have := hT u hu
        rw [List.mem_cons] at this
        rcases this with rfl | h
        · exact absurd hu hz
        · exact h
      obtain ⟨m, ⟨x, hx, hxm⟩, ⟨y, hy, hym⟩⟩ := ih hT'
      refine ⟨m + 1, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
      · rw [List.take_succ_cons]
        exact List.mem_cons_of_mem _ hxm
      · rw [List.take_succ_cons, List.mem_cons]
        rintro (rfl | h)
        · exact hz hy
        · exact hym h

/-- **Base case.** A tree of height at least one has a crossed prefix cut. -/
theorem cut_pos (k : Nat) (hk : 1 ≤ k) (w : List Bool) (L : List (List Bool))
    (hT : ∀ u ∈ subVerts w k, u ∈ L) : ∃ m, 1 ≤ cut (subEdges w k) (L.take m) := by
  have hc : w ++ [false] ∈ subVerts w k :=
    (mem_subVerts k w _).mpr ⟨[false], rfl, by simp only [List.length_singleton]; omega⟩
  have hne : w ≠ w ++ [false] := by
    intro h
    have := congrArg List.length h
    simp at this
  obtain ⟨m, ⟨x, hx, hxm⟩, ⟨y, hy, hym⟩⟩ :=
    exists_split (subVerts w k) w (w ++ [false]) (self_mem_subVerts w k) hc hne L hT
  refine ⟨m, ?_⟩
  rcases Nat.eq_zero_or_pos (cut (subEdges w k) (L.take m)) with h0 | hpos
  · have sx := side_const k w _ h0 x hx
    have sy := side_const k w _ h0 y hy
    exact absurd (sy.mpr (sx.mp hxm)) hym
  · exact hpos

/-! ## Two levels -/

/-- The six edges of the top two levels. -/
def topEdges (w : List Bool) : List (List Bool × List Bool) :=
  [(w, w ++ [false]), (w, w ++ [true]), (w ++ [false], w ++ [false, false]),
    (w ++ [false], w ++ [false, true]), (w ++ [true], w ++ [true, false]),
    (w ++ [true], w ++ [true, true])]

theorem cut_two_levels (w : List Bool) (k : Nat) (A : List (List Bool)) :
    cut (subEdges w (k + 2)) A = cut (topEdges w) A +
      cut (subEdges (w ++ [false, false]) k) A + cut (subEdges (w ++ [false, true]) k) A +
      cut (subEdges (w ++ [true, false]) k) A + cut (subEdges (w ++ [true, true]) k) A := by
  unfold cut
  simp only [subEdges, topEdges, List.countP_cons, List.countP_append, List.countP_nil,
    List.append_assoc, List.cons_append, List.nil_append]
  omega

theorem top_edge_mem (w : List Bool) (b₁ b₂ : Bool) :
    (w ++ [b₁], w ++ [b₁, b₂]) ∈ topEdges w := by
  cases b₁ <;> cases b₂ <;> simp [topEdges]

/-- **The rest of the tree adds a crossing.** If the vertices outside one grandchild subtree
lie on both sides of a cut, the whole tree has one more crossing edge than that subtree. -/
theorem cross_outside (w : List Bool) (k : Nat) (A : List (List Bool)) (b₁ b₂ : Bool)
    (x y : List Bool) (hx : x ∈ subVerts w (k + 2)) (hxS : x ∉ subVerts (w ++ [b₁, b₂]) k)
    (hxA : x ∈ A) (hy : y ∈ subVerts w (k + 2)) (hyS : y ∉ subVerts (w ++ [b₁, b₂]) k)
    (hyA : y ∉ A) :
    cut (subEdges (w ++ [b₁, b₂]) k) A + 1 ≤ cut (subEdges w (k + 2)) A := by
  rw [cut_two_levels]
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_not_le
  intro hle
  have htop : cut (topEdges w) A = 0 := by
    cases b₁ <;> cases b₂ <;> omega
  have hother : ∀ c₁ c₂ : Bool, ¬ (c₁ = b₁ ∧ c₂ = b₂) →
      cut (subEdges (w ++ [c₁, c₂]) k) A = 0 := by
    intro c₁ c₂ hc
    cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> simp at hc <;> omega
  have hall := List.countP_eq_zero.mp htop
  have e0 := not_crosses A _ (hall (w, w ++ [false]) (by simp [topEdges]))
  have e1 := not_crosses A _ (hall (w, w ++ [true]) (by simp [topEdges]))
  have hc : ∀ c : Bool, (w ++ [c] ∈ A ↔ w ∈ A) := by
    intro c
    cases c
    · exact e0.symm
    · exact e1.symm
  have hg : ∀ c₁ c₂ : Bool, (w ++ [c₁, c₂] ∈ A ↔ w ∈ A) := by
    intro c₁ c₂
    have := not_crosses A _ (hall _ (top_edge_mem w c₁ c₂))
    exact this.symm.trans (hc c₁)
  have hside : ∀ u ∈ subVerts w (k + 2), u ∉ subVerts (w ++ [b₁, b₂]) k → (u ∈ A ↔ w ∈ A) := by
    intro u hu huS
    rcases mem_subVerts_two w u k hu with rfl | ⟨c, rfl⟩ | ⟨c₁, c₂, hu'⟩
    · exact Iff.rfl
    · exact hc c
    · have hne : ¬ (c₁ = b₁ ∧ c₂ = b₂) := by
        rintro ⟨rfl, rfl⟩
        exact huS hu'
      rw [side_const k _ A (hother c₁ c₂ hne) u hu']
      exact hg c₁ c₂
  exact hyA ((hside y hy hyS).mpr ((hside x hx hxS).mp hxA))

/-- **The inductive step**, from height `k ≥ 1` to height `k + 2`. -/
theorem cut_step (k : Nat) (hk : 1 ≤ k)
    (ih : ∀ (w : List Bool) (L : List (List Bool)), (∀ u ∈ subVerts w k, u ∈ L) →
      ∃ m, (k + 1) / 2 ≤ cut (subEdges w k) (L.take m))
    (w : List Bool) (L : List (List Bool)) (hT : ∀ u ∈ subVerts w (k + 2), u ∈ L) :
    ∃ m, (k + 2 + 1) / 2 ≤ cut (subEdges w (k + 2)) (L.take m) := by
  have hm : ∀ b₁ b₂ : Bool, ∃ m, (k + 1) / 2 ≤ cut (subEdges (w ++ [b₁, b₂]) k) (L.take m) :=
    fun b₁ b₂ => ih _ L (fun u hu => hT u (grand_sub w u k b₁ b₂ hu))
  let m : Bool → Bool → Nat := fun b₁ b₂ => Classical.choose (hm b₁ b₂)
  have hmb : ∀ b₁ b₂ : Bool,
      (k + 1) / 2 ≤ cut (subEdges (w ++ [b₁, b₂]) k) (L.take (m b₁ b₂)) :=
    fun b₁ b₂ => Classical.choose_spec (hm b₁ b₂)
  have sides : ∀ b₁ b₂ : Bool,
      (∃ x ∈ subVerts (w ++ [b₁, b₂]) k, x ∈ L.take (m b₁ b₂)) ∧
        (∃ y ∈ subVerts (w ++ [b₁, b₂]) k, y ∉ L.take (m b₁ b₂)) :=
    fun b₁ b₂ => cut_pos_sides _ k _ (by have := hmb b₁ b₂; omega)
  -- entered before every other vertex, or finished after every other vertex
  let early : Bool → Bool → Prop := fun b₁ b₂ => ∀ x ∈ subVerts w (k + 2),
    x ∉ subVerts (w ++ [b₁, b₂]) k → x ∉ L.take (m b₁ b₂)
  let late : Bool → Bool → Prop := fun b₁ b₂ => ∀ x ∈ subVerts w (k + 2),
    x ∉ subVerts (w ++ [b₁, b₂]) k → x ∈ L.take (m b₁ b₂)
  have uniqE : ∀ b₁ b₂ c₁ c₂ : Bool, early b₁ b₂ → early c₁ c₂ → b₁ = c₁ ∧ b₂ = c₂ := by
    intro b₁ b₂ c₁ c₂ hb hc
    apply Classical.byContradiction
    intro hne
    obtain ⟨⟨x, hxS, hxA⟩, _⟩ := sides b₁ b₂
    obtain ⟨⟨x', hxS', hxA'⟩, _⟩ := sides c₁ c₂
    have hx1 : x ∉ subVerts (w ++ [c₁, c₂]) k :=
      fun h => hne (grand_disjoint w x k k b₁ b₂ c₁ c₂ hxS h)
    have hx2 : x' ∉ subVerts (w ++ [b₁, b₂]) k :=
      fun h => hne (grand_disjoint w x' k k b₁ b₂ c₁ c₂ h hxS')
    rcases Nat.le_total (m b₁ b₂) (m c₁ c₂) with hle | hle
    · exact hc x (grand_sub w x k b₁ b₂ hxS) hx1 (List.take_subset_take_left L hle hxA)
    · exact hb x' (grand_sub w x' k c₁ c₂ hxS') hx2 (List.take_subset_take_left L hle hxA')
  have uniqL : ∀ b₁ b₂ c₁ c₂ : Bool, late b₁ b₂ → late c₁ c₂ → b₁ = c₁ ∧ b₂ = c₂ := by
    intro b₁ b₂ c₁ c₂ hb hc
    apply Classical.byContradiction
    intro hne
    obtain ⟨_, ⟨y, hyS, hyA⟩⟩ := sides b₁ b₂
    obtain ⟨_, ⟨y', hyS', hyA'⟩⟩ := sides c₁ c₂
    have hy1 : y ∉ subVerts (w ++ [c₁, c₂]) k :=
      fun h => hne (grand_disjoint w y k k b₁ b₂ c₁ c₂ hyS h)
    have hy2 : y' ∉ subVerts (w ++ [b₁, b₂]) k :=
      fun h => hne (grand_disjoint w y' k k b₁ b₂ c₁ c₂ h hyS')
    rcases Nat.le_total (m b₁ b₂) (m c₁ c₂) with hle | hle
    · exact hyA' (List.take_subset_take_left L hle (hb y' (grand_sub w y' k c₁ c₂ hyS') hy2))
    · exact hyA (List.take_subset_take_left L hle (hc y (grand_sub w y k b₁ b₂ hyS) hy1))
  have pick : ∃ b₁ b₂ : Bool, ¬ early b₁ b₂ ∧ ¬ late b₁ b₂ := by
    apply Classical.byContradiction
    intro hno
    have key : ∀ b₁ b₂ : Bool, early b₁ b₂ ∨ late b₁ b₂ := by
      intro b₁ b₂
      by_cases he : early b₁ b₂
      · exact Or.inl he
      · by_cases hl : late b₁ b₂
        · exact Or.inr hl
        · exact absurd ⟨b₁, b₂, he, hl⟩ hno
    rcases key false false with e1 | e1 <;> rcases key false true with e2 | e2 <;>
      rcases key true false with e3 | e3 <;> rcases key true true with e4 | e4 <;>
      first
        | exact absurd (uniqE _ _ _ _ e1 e2) (by decide)
        | exact absurd (uniqE _ _ _ _ e1 e3) (by decide)
        | exact absurd (uniqE _ _ _ _ e1 e4) (by decide)
        | exact absurd (uniqE _ _ _ _ e2 e3) (by decide)
        | exact absurd (uniqE _ _ _ _ e2 e4) (by decide)
        | exact absurd (uniqE _ _ _ _ e3 e4) (by decide)
        | exact absurd (uniqL _ _ _ _ e1 e2) (by decide)
        | exact absurd (uniqL _ _ _ _ e1 e3) (by decide)
        | exact absurd (uniqL _ _ _ _ e1 e4) (by decide)
        | exact absurd (uniqL _ _ _ _ e2 e3) (by decide)
        | exact absurd (uniqL _ _ _ _ e2 e4) (by decide)
        | exact absurd (uniqL _ _ _ _ e3 e4) (by decide)
  obtain ⟨b₁, b₂, hne, hnl⟩ := pick
  have hx : ∃ x ∈ subVerts w (k + 2), x ∉ subVerts (w ++ [b₁, b₂]) k ∧
      x ∈ L.take (m b₁ b₂) := by
    apply Classical.byContradiction
    intro h
    apply hne
    intro x hx hxS hxA
    exact h ⟨x, hx, hxS, hxA⟩
  have hy : ∃ y ∈ subVerts w (k + 2), y ∉ subVerts (w ++ [b₁, b₂]) k ∧
      y ∉ L.take (m b₁ b₂) := by
    apply Classical.byContradiction
    intro h
    apply hnl
    intro y hy hyS
    apply Classical.byContradiction
    intro hyA
    exact h ⟨y, hy, hyS, hyA⟩
  obtain ⟨x, hx, hxS, hxA⟩ := hx
  obtain ⟨y, hy, hyS, hyA⟩ := hy
  refine ⟨m b₁ b₂, ?_⟩
  have := cross_outside w k _ b₁ b₂ x y hx hxS hxA hy hyS hyA
  have := hmb b₁ b₂
  omega

/-! ## The bound -/

theorem subtree_cut_aux (j : Nat) :
    (∀ (w : List Bool) (L : List (List Bool)), (∀ u ∈ subVerts w (2 * j + 1), u ∈ L) →
      ∃ m, (2 * j + 1 + 1) / 2 ≤ cut (subEdges w (2 * j + 1)) (L.take m)) ∧
    (∀ (w : List Bool) (L : List (List Bool)), (∀ u ∈ subVerts w (2 * j + 2), u ∈ L) →
      ∃ m, (2 * j + 2 + 1) / 2 ≤ cut (subEdges w (2 * j + 2)) (L.take m)) := by
  induction j with
  | zero =>
    refine ⟨fun w L hT => ?_, fun w L hT => ?_⟩
    · obtain ⟨m, hm⟩ := cut_pos 1 (by omega) w L hT
      exact ⟨m, by omega⟩
    · obtain ⟨m, hm⟩ := cut_pos 2 (by omega) w L hT
      exact ⟨m, by omega⟩
  | succ j ih =>
    refine ⟨fun w L hT => ?_, fun w L hT => ?_⟩
    · have h := cut_step (2 * j + 1) (by omega) ih.1 w L
        (by rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega]; exact hT)
      rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega] at h
      exact h
    · have h := cut_step (2 * j + 2) (by omega) ih.2 w L
        (by rw [show 2 * j + 2 + 2 = 2 * (j + 1) + 2 by omega]; exact hT)
      rw [show 2 * j + 2 + 2 = 2 * (j + 1) + 2 by omega] at h
      exact h

/-- **The cutwidth lower bound.** Every list containing the vertices of a complete binary tree
of height `k` has a prefix cut crossed by at least `⌈k/2⌉` of its edges. -/
theorem subtree_cut (k : Nat) (w : List Bool) (L : List (List Bool))
    (hT : ∀ u ∈ subVerts w k, u ∈ L) : ∃ m, (k + 1) / 2 ≤ cut (subEdges w k) (L.take m) := by
  rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    cases j with
    | zero => exact ⟨0, by omega⟩
    | succ j =>
      have := (subtree_cut_aux j).2 w L
        (by rw [show 2 * j + 2 = 2 * (j + 1) by omega]; exact hT)
      rw [show 2 * j + 2 = 2 * (j + 1) by omega] at this
      exact this
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    exact (subtree_cut_aux j).1 w L hT

/-- **Every linear order of the complete binary tree of height `h` has width at least
`⌈h/2⌉`.** -/
theorem binaryTree_linearWidth (h : Nat) (order : List (List Bool))
    (hcov : ∀ u ∈ subVerts [] h, u ∈ order) :
    (h + 1) / 2 ≤ linearWidth (subEdges [] h) order := by
  obtain ⟨m, hm⟩ := subtree_cut h [] order hcov
  exact Nat.le_trans hm (cut_take_le _ _ _)

/-! ## Parallel wires -/

theorem cut_replicate {V : Type} [DecidableEq V] (E : List (V × V)) (c : Nat) (S : List V) :
    cut (E.flatMap (fun e => List.replicate c e)) S = c * cut E S := by
  unfold cut
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_replicate, List.countP_cons,
      Nat.mul_add]
    split <;> omega

theorem cut_append_le {V : Type} [DecidableEq V] (E F : List (V × V)) (S : List V) :
    cut E S ≤ cut (E ++ F) S := by
  unfold cut
  rw [List.countP_append]
  omega

/-- **The linear width of the separation family.** With every tree edge repeated `2q` times and
any further wires `F`, such as the carry path of the runs, every order of the vertices has width
at least `2q⌈h/2⌉`. -/
theorem separation_linearWidth (h q : Nat) (F : List (List Bool × List Bool))
    (order : List (List Bool)) (hcov : ∀ u ∈ subVerts [] h, u ∈ order) :
    2 * q * ((h + 1) / 2) ≤
      linearWidth ((subEdges [] h).flatMap (fun e => List.replicate (2 * q) e) ++ F) order := by
  obtain ⟨m, hm⟩ := subtree_cut h [] order hcov
  have h1 := cut_append_le ((subEdges [] h).flatMap (fun e => List.replicate (2 * q) e)) F
    (order.take m)
  rw [cut_replicate] at h1
  have h2 := Nat.mul_le_mul_left (2 * q) hm
  exact Nat.le_trans (Nat.le_trans h2 h1) (cut_take_le _ _ _)

/-- For the height `9` of the note, every order has width at least `10` when `q = 1`. -/
theorem height_nine (F : List (List Bool × List Bool)) (order : List (List Bool))
    (hcov : ∀ u ∈ subVerts [] 9, u ∈ order) :
    10 ≤ linearWidth ((subEdges [] 9).flatMap (fun e => List.replicate 2 e) ++ F) order :=
  separation_linearWidth 9 1 F order hcov

end RunTrees

end OpenNotebook
