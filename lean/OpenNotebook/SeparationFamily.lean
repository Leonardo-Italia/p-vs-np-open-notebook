import OpenNotebook.TreeCutwidth

set_option autoImplicit false
set_option warningAsError true

/-!
# The tree width of the separation family (Note 07)

The run graph of the separation family of Note 07 is the complete binary tree of height `h` with
every edge repeated `2q` times, plus the carry path through the runs in preorder. Here the tree
has the vertices `subVerts [] h`, listed in preorder, and `sepEdges h q` is that multigraph.

* `group_width`: the grouping tree that merges each vertex with its left subtree and then adds
  its right subtree has width at most `6q + 2`. Its groups are singletons, full subtrees and a
  vertex with its left subtree; at most three tree edges and two carry wires leave each group.
* `singleton_cut`: for `h ≥ 2` the singleton of the left child of the root is crossed by
  `6q + 2` wires, so every tree has width at least `6q + 2`.
* `separation` gives `W_* = 6q + 2` for `h ≥ 2`. For `h ≥ 1`, `separation_with_path` counts
  the carry path as well, giving linear width at least `2q⌈h/2⌉ + 1`.
-/

namespace OpenNotebook

namespace RunTrees

open BTree

/-! ## Vertices and edges of the complete binary tree -/

theorem child_sub (w : List Bool) (c : Bool) (k : Nat) (u : List Bool)
    (h : u ∈ subVerts (w ++ [c]) k) : u ∈ subVerts w (k + 1) := by
  simp only [subVerts, List.mem_cons, List.mem_append]
  cases c
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem length_of_mem (k : Nat) (w u : List Bool) (h : u ∈ subVerts w k) :
    w.length ≤ u.length ∧ u.length ≤ w.length + k := by
  obtain ⟨s, rfl, hs⟩ := (mem_subVerts k w u).mp h
  simp only [List.length_append]
  omega

theorem children_disjoint (w u : List Bool) (k k' : Nat) (h₁ : u ∈ subVerts (w ++ [false]) k)
    (h₂ : u ∈ subVerts (w ++ [true]) k') : False := by
  rw [mem_subVerts] at h₁ h₂
  obtain ⟨s, rfl, _⟩ := h₁
  obtain ⟨s', h, _⟩ := h₂
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  have h' := List.append_cancel_left h
  simp at h'

theorem not_mem_child (w : List Bool) (c : Bool) (k : Nat) : w ∉ subVerts (w ++ [c]) k := by
  intro h
  have := (length_of_mem k _ _ h).1
  simp only [List.length_append, List.length_singleton] at this
  omega

theorem subVerts_nodup (k : Nat) : ∀ w : List Bool, (subVerts w k).Nodup := by
  induction k with
  | zero => intro w; simp [subVerts]
  | succ k ih =>
    intro w
    simp only [subVerts]
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, ih _, ih _, ?_⟩
    · rw [List.mem_append]
      rintro (hw | hw)
      · exact not_mem_child w false k hw
      · exact not_mem_child w true k hw
    · intro a ha b hb hab
      subst hab
      exact children_disjoint w a k k ha hb

/-- Every edge goes from a vertex above the bottom level to one of its children. -/
theorem edge_form (k : Nat) : ∀ (w : List Bool) (e : List Bool × List Bool), e ∈ subEdges w k →
    (∃ b, e.2 = e.1 ++ [b]) ∧ e.1 ∈ subVerts w k ∧ e.1.length < w.length + k := by
  induction k with
  | zero => intro w e he; simp [subEdges] at he
  | succ k ih =>
    intro w e he
    simp only [subEdges, List.mem_cons, List.mem_append] at he
    rcases he with rfl | rfl | he | he
    · exact ⟨⟨false, rfl⟩, self_mem_subVerts w _, by show w.length < w.length + (k + 1); omega⟩
    · exact ⟨⟨true, rfl⟩, self_mem_subVerts w _, by show w.length < w.length + (k + 1); omega⟩
    · obtain ⟨h1, h2, h3⟩ := ih _ e he
      refine ⟨h1, child_sub w false k _ h2, ?_⟩
      simp only [List.length_append, List.length_singleton] at h3
      omega
    · obtain ⟨h1, h2, h3⟩ := ih _ e he
      refine ⟨h1, child_sub w true k _ h2, ?_⟩
      simp only [List.length_append, List.length_singleton] at h3
      omega

/-- The lower ends of the edges are the vertices other than the top. -/
theorem snd_mem (k : Nat) (w x : List Bool) (hx : x ∈ (subEdges w k).map Prod.snd) :
    x ∈ subVerts w k ∧ x ≠ w := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨b, hb⟩, h1, h2⟩ := edge_form k w e he
  obtain ⟨s, hs, _⟩ := (mem_subVerts k w e.1).mp h1
  rw [hs] at h2
  rw [hb, hs]
  constructor
  · refine (mem_subVerts k w _).mpr ⟨s ++ [b], by simp, ?_⟩
    simp only [List.length_append, List.length_singleton] at h2 ⊢
    omega
  · intro h
    have := congrArg List.length h
    simp at this

theorem snd_nodup (k : Nat) : ∀ w : List Bool, ((subEdges w k).map Prod.snd).Nodup := by
  induction k with
  | zero => intro w; simp [subEdges]
  | succ k ih =>
    intro w
    simp only [subEdges, List.map_cons, List.map_append]
    rw [List.nodup_cons, List.nodup_cons, List.nodup_append]
    have hf : ∀ x ∈ (subEdges (w ++ [false]) k).map Prod.snd, x ∈ subVerts (w ++ [false]) k :=
      fun x hx => (snd_mem k _ x hx).1
    have ht : ∀ x ∈ (subEdges (w ++ [true]) k).map Prod.snd, x ∈ subVerts (w ++ [true]) k :=
      fun x hx => (snd_mem k _ x hx).1
    refine ⟨?_, ?_, ih _, ih _, ?_⟩
    · simp only [List.mem_cons, List.mem_append, not_or]
      refine ⟨by simp, fun h => (snd_mem k _ _ h).2 rfl, fun h => ?_⟩
      exact children_disjoint w _ 0 k (self_mem_subVerts _ 0) (ht _ h)
    · simp only [List.mem_append, not_or]
      refine ⟨fun h => ?_, fun h => (snd_mem k _ _ h).2 rfl⟩
      exact children_disjoint w _ k 0 (hf _ h) (self_mem_subVerts _ 0)
    · intro a ha b hb hab
      subst hab
      exact children_disjoint w a k k (hf a ha) (ht a hb)

/-- A list without repetitions has at most `|X|` entries in `X`. -/
theorem countP_mem_le {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (X : List α) :
    ∀ p : α → Bool, (∀ x, p x = true → x ∈ X) → l.countP p ≤ X.length := by
  induction X with
  | nil =>
    intro p hp
    rw [List.countP_eq_zero.mpr (fun x _ hx => absurd (hp x hx) (List.not_mem_nil))]
    exact Nat.le_refl _
  | cons x X ih =>
    intro p hp
    have h := countP_le_add l p (fun y => y == x) (fun y => p y && (y != x)) (by
        intro y _ hy
        by_cases hyx : y = x
        · left
          simp [hyx]
        · right
          simp [hy, hyx])
    have h' := ih (fun y => p y && (y != x)) (fun y hy => by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hy
      have := hp y hy.1
      rw [List.mem_cons] at this
      rcases this with h | h
      · exact absurd h hy.2
      · exact h)
    have hc : l.countP (fun y => y == x) ≤ 1 := by
      rw [← List.count_eq_countP, hl.count]
      split <;> omega
    simp only [List.length_cons]
    omega

/-- If every crossing edge ends below in `X`, at most `|X|` tree edges cross. -/
theorem treeCut_le (h : Nat) (S X : List (List Bool))
    (hX : ∀ e ∈ subEdges [] h, Crosses S e = true → e.2 ∈ X) :
    cut (subEdges [] h) S ≤ X.length := by
  unfold cut
  calc (subEdges [] h).countP (Crosses S)
      ≤ (subEdges [] h).countP (fun e => decide (e.2 ∈ X)) :=
        List.countP_mono_left (fun e he hc => by simpa using hX e he hc)
    _ = ((subEdges [] h).map Prod.snd).countP (fun x => decide (x ∈ X)) := by
        rw [List.countP_map]
        rfl
    _ ≤ X.length := countP_mem_le _ (snd_nodup h []) X _ (fun x hx => by simpa using hx)

/-! ## Tree edges leaving the groups -/

/-- Only the edge above a full subtree crosses it. -/
theorem cross_full (h : Nat) (w : List Bool) (k : Nat) (hk : w.length + k = h)
    (e : List Bool × List Bool) (he : e ∈ subEdges [] h)
    (hc : Crosses (subVerts w k) e = true) : e.2 = w := by
  obtain ⟨⟨b, hb⟩, -, hlen⟩ := edge_form h [] e he
  simp only [List.length_nil, Nat.zero_add] at hlen
  rw [crosses_iff] at hc
  by_cases h1 : e.1 ∈ subVerts w k
  · exfalso
    apply hc
    obtain ⟨s, hs, _⟩ := (mem_subVerts k w e.1).mp h1
    have h2 : e.2 ∈ subVerts w k := by
      refine (mem_subVerts k w e.2).mpr ⟨s ++ [b], by rw [hb, hs]; simp, ?_⟩
      rw [hs] at hlen
      simp only [List.length_append, List.length_singleton] at hlen ⊢
      omega
    exact ⟨fun _ => h2, fun _ => h1⟩
  · have h2 : e.2 ∈ subVerts w k := by
      by_cases h2 : e.2 ∈ subVerts w k
      · exact h2
      · exact absurd ⟨fun h => absurd h h1, fun h => absurd h h2⟩ hc
    obtain ⟨t, ht, htl⟩ := (mem_subVerts k w e.2).mp h2
    rcases List.eq_nil_or_concat t with rfl | ⟨t', c, rfl⟩
    · simpa using ht
    · exfalso
      apply h1
      rw [hb, List.concat_eq_append, ← List.append_assoc] at ht
      have h3 := List.append_inj_left' ht (by simp)
      refine (mem_subVerts k w e.1).mpr ⟨t', h3, ?_⟩
      simp only [List.concat_eq_append, List.length_append, List.length_singleton] at htl
      omega

theorem mem_half (w x : List Bool) (k : Nat) :
    x ∈ w :: subVerts (w ++ [false]) k ↔
      x ∈ subVerts w (k + 1) ∧ x ∉ subVerts (w ++ [true]) k := by
  simp only [subVerts, List.mem_cons, List.mem_append]
  constructor
  · rintro (rfl | hx)
    · exact ⟨Or.inl rfl, not_mem_child x true k⟩
    · exact ⟨Or.inr (Or.inl hx), fun h => children_disjoint w x k k hx h⟩
  · rintro ⟨hx | hx | hx, hn⟩
    · exact Or.inl hx
    · exact Or.inr hx
    · exact absurd hx hn

/-- A vertex with its left subtree is crossed only by the edge above it and the edge to its
right child. -/
theorem cross_half (h : Nat) (w : List Bool) (k : Nat) (hk : w.length + k + 1 = h)
    (e : List Bool × List Bool) (he : e ∈ subEdges [] h)
    (hc : Crosses (w :: subVerts (w ++ [false]) k) e = true) : e.2 = w ∨ e.2 = w ++ [true] := by
  by_cases hA : Crosses (subVerts w (k + 1)) e = true
  · exact Or.inl (cross_full h w (k + 1) (by omega) e he hA)
  · by_cases hB : Crosses (subVerts (w ++ [true]) k) e = true
    · have hl : (w ++ [true]).length + k = h := by
        simp only [List.length_append, List.length_singleton]
        omega
      exact Or.inr (cross_full h (w ++ [true]) k hl e he hB)
    · exfalso
      have a := not_crosses _ e hA
      have b := not_crosses _ e hB
      rw [crosses_iff, mem_half w e.1 k, mem_half w e.2 k, a, b] at hc
      exact hc Iff.rfl

/-- A singleton is crossed by the edges to its parent and to its children. -/
theorem cross_single (h : Nat) (u : List Bool) (e : List Bool × List Bool)
    (he : e ∈ subEdges [] h) (hc : Crosses [u] e = true) :
    e.2 ∈ [u, u ++ [false], u ++ [true]] := by
  obtain ⟨⟨b, hb⟩, -, -⟩ := edge_form h [] e he
  rw [crosses_iff] at hc
  simp only [List.mem_singleton] at hc
  by_cases h2 : e.2 = u
  · simp [h2]
  · have h1 : e.1 = u := by
      by_cases h1 : e.1 = u
      · exact h1
      · exact absurd ⟨fun h => absurd h h1, fun h => absurd h h2⟩ hc
    rw [hb, h1]
    cases b <;> simp

/-! ## The carry path -/

/-- The path through the list in its order. -/
def pathEdges {V : Type} : List V → List (V × V)
  | x :: y :: l => (x, y) :: pathEdges (y :: l)
  | _ => []

/-- The number of changes between consecutive entries. -/
def changes : List Bool → Nat
  | a :: b :: l => changes (b :: l) + if (a != b) = true then 1 else 0
  | _ => 0

theorem changes_cons_cons (a b : Bool) (l : List Bool) :
    changes (a :: b :: l) = changes (b :: l) + if (a != b) = true then 1 else 0 := rfl

theorem cut_path {V : Type} [DecidableEq V] (S : List V) :
    ∀ L : List V, cut (pathEdges L) S = changes (L.map (fun x => decide (x ∈ S)))
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    have ih := cut_path S (y :: l)
    unfold cut at ih ⊢
    show (((x, y) :: pathEdges (y :: l)).countP (Crosses S)) = _
    rw [List.countP_cons, ih]
    rfl

theorem changes_append (l₁ l₂ : List Bool) : changes (l₁ ++ l₂) ≤ changes l₁ + changes l₂ + 1 := by
  induction l₁ with
  | nil => simp only [List.nil_append]; omega
  | cons a l₁ ih =>
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => exact Nat.zero_le _
      | cons b l₂ =>
        rw [List.cons_append, List.nil_append, changes_cons_cons]
        show _ ≤ 0 + _ + 1
        split <;> omega
    | cons b l₁ =>
      rw [List.cons_append, List.cons_append, changes_cons_cons, changes_cons_cons]
      rw [List.cons_append] at ih
      split <;> omega

theorem changes_const (c : Bool) : ∀ l : List Bool, (∀ x ∈ l, x = c) → changes l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    rw [changes_cons_cons, changes_const c (b :: l) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [ha, hb]
    simp

/-- **A block of consecutive entries is crossed by at most two path edges.** -/
theorem cut_path_infix {V : Type} [DecidableEq V] (L S : List V) (hL : L.Nodup)
    (hS : S <:+: L) : cut (pathEdges L) S ≤ 2 := by
  obtain ⟨A, B, rfl⟩ := hS
  rw [List.nodup_append, List.nodup_append] at hL
  obtain ⟨⟨_, _, hAS⟩, _, hASB⟩ := hL
  rw [cut_path, List.map_append, List.map_append]
  have hA : ∀ x ∈ A.map (fun x => decide (x ∈ S)), x = false := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simp only [decide_eq_false_iff_not]
    intro has
    exact hAS a ha a has rfl
  have hS' : ∀ x ∈ S.map (fun x => decide (x ∈ S)), x = true := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simp [ha]
  have hB : ∀ x ∈ B.map (fun x => decide (x ∈ S)), x = false := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    simp only [decide_eq_false_iff_not]
    intro has
    exact hASB a (List.mem_append_right _ has) a ha rfl
  have h1 := changes_append (A.map (fun x => decide (x ∈ S)) ++ S.map (fun x => decide (x ∈ S)))
    (B.map (fun x => decide (x ∈ S)))
  have h2 := changes_append (A.map (fun x => decide (x ∈ S))) (S.map (fun x => decide (x ∈ S)))
  rw [changes_const false _ hA, changes_const true _ hS'] at h2
  rw [changes_const false _ hB] at h1
  omega

theorem subVerts_infix (k : Nat) : ∀ (w w' : List Bool) (k' : Nat), w' ∈ subVerts w k →
    w'.length + k' = w.length + k → subVerts w' k' <:+: subVerts w k := by
  induction k with
  | zero =>
    intro w w' k' hw hk
    simp only [subVerts, List.mem_singleton] at hw
    subst hw
    have : k' = 0 := by omega
    subst this
    exact List.infix_refl _
  | succ k ih =>
    intro w w' k' hw hk
    have hw' := hw
    simp only [subVerts, List.mem_cons, List.mem_append] at hw'
    rcases hw' with rfl | hw' | hw'
    · have : k' = k + 1 := by omega
      subst this
      exact List.infix_refl _
    · have hl : w'.length + k' = (w ++ [false]).length + k := by
        simp only [List.length_append, List.length_singleton]
        omega
      have h1 := ih (w ++ [false]) w' k' hw' hl
      exact h1.trans ⟨[w], subVerts (w ++ [true]) k, by simp [subVerts]⟩
    · have hl : w'.length + k' = (w ++ [true]).length + k := by
        simp only [List.length_append, List.length_singleton]
        omega
      have h1 := ih (w ++ [true]) w' k' hw' hl
      exact h1.trans ⟨w :: subVerts (w ++ [false]) k, [], by simp [subVerts]⟩

/-! ## The grouping tree -/

/-- Merge each vertex with its full left subtree, then add its full right subtree. -/
def group (w : List Bool) : Nat → BTree (List Bool)
  | 0 => leaf w
  | k + 1 => node (node (leaf w) (group (w ++ [false]) k)) (group (w ++ [true]) k)

theorem leaves_group (k : Nat) : ∀ w : List Bool, leaves (group w k) = subVerts w k := by
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    simp only [group, leaves, subVerts, ih, List.cons_append, List.nil_append]

/-- The groups: singletons, full subtrees, and a vertex with its left subtree. -/
theorem subtrees_group (k : Nat) : ∀ (w : List Bool) (s : BTree (List Bool)),
    s ∈ subtrees (group w k) →
      (∃ u ∈ subVerts w k, s = leaf u) ∨
      (∃ w' k', w' ∈ subVerts w k ∧ w'.length + k' = w.length + k ∧ s = group w' k') ∨
      (∃ w' k', w' ∈ subVerts w k ∧ w'.length + k' + 1 = w.length + k ∧
        s = node (leaf w') (group (w' ++ [false]) k')) := by
  induction k with
  | zero =>
    intro w s hs
    simp only [group, subtrees, List.mem_singleton] at hs
    exact Or.inl ⟨w, self_mem_subVerts w 0, hs⟩
  | succ k ih =>
    intro w s hs
    simp only [group, subtrees, List.mem_cons, List.mem_append] at hs
    rcases hs with rfl | (rfl | ((rfl | hs) | hs) | hs) | hs
    · exact Or.inr (Or.inl ⟨w, k + 1, self_mem_subVerts w _, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨w, k, self_mem_subVerts w _, rfl, rfl⟩)
    · exact Or.inl ⟨w, self_mem_subVerts w _, rfl⟩
    · exact absurd hs List.not_mem_nil
    · rcases ih _ s hs with ⟨u, hu, rfl⟩ | ⟨w', k', hw', hk', rfl⟩ | ⟨w', k', hw', hk', rfl⟩
      · exact Or.inl ⟨u, child_sub w false k u hu, rfl⟩
      · refine Or.inr (Or.inl ⟨w', k', child_sub w false k w' hw', ?_, rfl⟩)
        simp only [List.length_append, List.length_singleton] at hk'
        omega
      · refine Or.inr (Or.inr ⟨w', k', child_sub w false k w' hw', ?_, rfl⟩)
        simp only [List.length_append, List.length_singleton] at hk'
        omega
    · rcases ih _ s hs with ⟨u, hu, rfl⟩ | ⟨w', k', hw', hk', rfl⟩ | ⟨w', k', hw', hk', rfl⟩
      · exact Or.inl ⟨u, child_sub w true k u hu, rfl⟩
      · refine Or.inr (Or.inl ⟨w', k', child_sub w true k w' hw', ?_, rfl⟩)
        simp only [List.length_append, List.length_singleton] at hk'
        omega
      · refine Or.inr (Or.inr ⟨w', k', child_sub w true k w' hw', ?_, rfl⟩)
        simp only [List.length_append, List.length_singleton] at hk'
        omega

/-! ## The width -/

/-- The run graph of the separation family: the tree edges repeated `2q` times and the carry
path through the runs in preorder. -/
def sepEdges (h q : Nat) : List (List Bool × List Bool) :=
  (subEdges [] h).flatMap (fun e => List.replicate (2 * q) e) ++ pathEdges (subVerts [] h)

theorem cut_append {V : Type} [DecidableEq V] (E F : List (V × V)) (S : List V) :
    cut (E ++ F) S = cut E S + cut F S := by
  unfold cut
  exact List.countP_append

theorem sep_cut (h q : Nat) (S : List (List Bool)) :
    cut (sepEdges h q) S =
      2 * q * cut (subEdges [] h) S + cut (pathEdges (subVerts [] h)) S := by
  unfold sepEdges
  rw [cut_append, cut_replicate]

theorem treeWidth_le {V : Type} [DecidableEq V] (E : List (V × V)) (c : Nat) :
    ∀ t : BTree V, (∀ s ∈ subtrees t, cut E (leaves s) ≤ c) → treeWidth E t ≤ c
  | leaf v, h => h (leaf v) (self_mem_subtrees _)
  | node a b, h => by
    simp only [treeWidth]
    have ha := treeWidth_le E c a (fun s hs => h s (by simp [subtrees, hs]))
    have hb := treeWidth_le E c b (fun s hs => h s (by simp [subtrees, hs]))
    have hr := h (node a b) (self_mem_subtrees _)
    simp only [leaves] at hr
    omega

theorem leaf_mem_subtrees {V : Type} (t : BTree V) (u : V) (hu : u ∈ leaves t) :
    leaf u ∈ subtrees t := by
  induction t with
  | leaf v =>
    simp only [leaves, List.mem_singleton] at hu
    subst hu
    simp [subtrees]
  | node a b iha ihb =>
    simp only [leaves, List.mem_append] at hu
    simp only [subtrees, List.mem_cons, List.mem_append]
    rcases hu with hu | hu
    · exact Or.inr (Or.inl (iha hu))
    · exact Or.inr (Or.inr (ihb hu))

/-- **The grouping tree has width at most `6q + 2`.** -/
theorem group_width (h q : Nat) : treeWidth (sepEdges h q) (group [] h) ≤ 6 * q + 2 := by
  apply treeWidth_le
  intro s hs
  rw [sep_cut]
  have hnd := subVerts_nodup h []
  rcases subtrees_group h [] s hs with ⟨u, hu, rfl⟩ | ⟨w', k', hw', hk', rfl⟩ |
    ⟨w', k', hw', hk', rfl⟩
  · have t1 : cut (subEdges [] h) [u] ≤ 3 :=
      treeCut_le h [u] [u, u ++ [false], u ++ [true]] (fun e he hc => cross_single h u e he hc)
    have t2 : cut (pathEdges (subVerts [] h)) [u] ≤ 2 := by
      apply cut_path_infix _ _ hnd
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hu
      exact ⟨A, B, by rw [hAB]; simp⟩
    have := Nat.mul_le_mul_left (2 * q) t1
    simp only [leaves]
    omega
  · simp only [List.length_nil, Nat.zero_add] at hk'
    rw [leaves_group]
    have t1 : cut (subEdges [] h) (subVerts w' k') ≤ 1 :=
      treeCut_le h _ [w'] (fun e he hc => by
        rw [cross_full h w' k' hk' e he hc]
        simp)
    have t2 : cut (pathEdges (subVerts [] h)) (subVerts w' k') ≤ 2 :=
      cut_path_infix _ _ hnd (subVerts_infix h [] w' k' hw' (by simp; omega))
    have := Nat.mul_le_mul_left (2 * q) t1
    omega
  · simp only [List.length_nil, Nat.zero_add] at hk'
    simp only [leaves, leaves_group, List.singleton_append]
    have t1 : cut (subEdges [] h) (w' :: subVerts (w' ++ [false]) k') ≤ 2 :=
      treeCut_le h _ [w', w' ++ [true]] (fun e he hc => by
        rcases cross_half h w' k' hk' e he hc with h1 | h1 <;> simp [h1])
    have t2 : cut (pathEdges (subVerts [] h)) (w' :: subVerts (w' ++ [false]) k') ≤ 2 := by
      apply cut_path_infix _ _ hnd
      have h1 : w' :: subVerts (w' ++ [false]) k' <:+: subVerts w' (k' + 1) :=
        ⟨[], subVerts (w' ++ [true]) k', by simp [subVerts]⟩
      exact h1.trans (subVerts_infix h [] w' (k' + 1) hw' (by simp; omega))
    have := Nat.mul_le_mul_left (2 * q) t1
    omega

/-- **The left child of the root is crossed by `6q + 2` wires** when `h ≥ 2`: three tree edges,
each repeated `2q` times, and two carry wires. -/
theorem singleton_cut (k q : Nat) : 6 * q + 2 ≤ cut (sepEdges (k + 2) q) [[false]] := by
  rw [sep_cut]
  have hE : subEdges [] (k + 2) = ([], [false]) :: ([], [true]) ::
      ((([false], [false, false]) :: ([false], [false, true]) ::
        (subEdges [false, false] k ++ subEdges [false, true] k)) ++ subEdges [true] (k + 1)) :=
    rfl
  have h1 : 3 ≤ cut (subEdges [] (k + 2)) [[false]] := by
    rw [hE]
    unfold cut
    rw [List.countP_cons, List.countP_cons, List.countP_append, List.countP_cons,
      List.countP_cons]
    have c1 : Crosses [[false]] ([], [false]) = true := by decide
    have c2 : Crosses [[false]] ([false], [false, false]) = true := by decide
    have c3 : Crosses [[false]] ([false], [false, true]) = true := by decide
    simp only [c1, c2, c3, ↓reduceIte]
    omega
  have hV : ∃ rest, subVerts [] (k + 2) = [] :: [false] :: [false, false] :: rest := by
    cases k with
    | zero => exact ⟨_, rfl⟩
    | succ k => exact ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ := hV
  have h2 : 2 ≤ cut (pathEdges (subVerts [] (k + 2))) [[false]] := by
    rw [hrest]
    unfold cut
    show 2 ≤ (([], [false]) :: ([false], [false, false]) ::
      pathEdges ([false, false] :: rest)).countP (Crosses [[false]])
    rw [List.countP_cons, List.countP_cons]
    have c1 : Crosses [[false]] ([], [false]) = true := by decide
    have c2 : Crosses [[false]] ([false], [false, false]) = true := by decide
    simp only [c1, c2, ↓reduceIte]
    omega
  have := Nat.mul_le_mul_left (2 * q) h1
  omega

/-- **The separation of Note 07.** For `h ≥ 2` the grouping tree has width exactly `6q + 2`,
every binary tree on the runs has width at least `6q + 2`, so `W_* = 6q + 2`, and every linear
order of the runs has width at least `2q⌈h/2⌉`. -/
theorem separation (h q : Nat) (hh : 2 ≤ h) :
    treeWidth (sepEdges h q) (group [] h) = 6 * q + 2 ∧
    (∀ t : BTree (List Bool), (∀ u ∈ subVerts [] h, u ∈ leaves t) →
      6 * q + 2 ≤ treeWidth (sepEdges h q) t) ∧
    (∀ order : List (List Bool), (∀ u ∈ subVerts [] h, u ∈ order) →
      2 * q * ((h + 1) / 2) ≤ linearWidth (sepEdges h q) order) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
  have hf : [false] ∈ subVerts [] (k + 2) :=
    (mem_subVerts (k + 2) [] [false]).mpr ⟨[false], rfl, by simp⟩
  have lower : ∀ t : BTree (List Bool), (∀ u ∈ subVerts [] (k + 2), u ∈ leaves t) →
      6 * q + 2 ≤ treeWidth (sepEdges (k + 2) q) t := fun t ht =>
    Nat.le_trans (singleton_cut k q)
      (cut_le_treeWidth _ t (leaf [false]) (leaf_mem_subtrees t _ (ht _ hf)))
  refine ⟨Nat.le_antisymm (group_width _ q) (lower _ (fun u hu => by
    rw [leaves_group]
    exact hu)), lower, fun order hcov => ?_⟩
  exact separation_linearWidth (k + 2) q _ order hcov

private theorem noChange : ∀ (a : Bool) (l : List Bool), changes (a :: l) = 0 →
    ∀ x ∈ a :: l, x = a
  | a, [], _, x, hx => by simpa using hx
  | a, b :: l, h, x, hx => by
    rw [changes_cons_cons] at h
    have hab : a = b := by
      apply Classical.byContradiction
      intro hne
      rw [ite_eq_left (bne_iff_ne.mpr hne)] at h
      omega
    subst b
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact noChange a l (by omega) x (by simpa only [List.mem_cons] using hx)

private theorem pathCross {V : Type} [DecidableEq V] (L S : List V)
    (hx : ∃ x ∈ L, x ∈ S) (hy : ∃ y ∈ L, y ∉ S) : 1 ≤ cut (pathEdges L) S := by
  obtain ⟨x, xl, xs⟩ := hx
  obtain ⟨y, yl, ys⟩ := hy
  rw [cut_path]
  have ht : true ∈ L.map (fun v => decide (v ∈ S)) :=
    List.mem_map.mpr ⟨x, xl, decide_eq_true xs⟩
  have hf : false ∈ L.map (fun v => decide (v ∈ S)) :=
    List.mem_map.mpr ⟨y, yl, decide_eq_false ys⟩
  generalize L.map (fun v => decide (v ∈ S)) = l at ht hf ⊢
  cases l with
  | nil => simp at ht
  | cons a l =>
    apply Nat.pos_of_ne_zero
    intro hz
    exact Bool.noConfusion ((noChange a l hz true ht).trans (noChange a l hz false hf).symm)

/-- A prefix witnessing the tree bound splits the vertex set. The preorder path
crosses the same cut at least once, even if a path edge parallels a tree edge. -/
theorem separation_with_path (h q : Nat) (hh : 1 ≤ h) (order : List (List Bool))
    (hcov : ∀ u ∈ subVerts [] h, u ∈ order) :
    2 * q * ((h + 1) / 2) + 1 ≤ linearWidth (sepEdges h q) order := by
  obtain ⟨m, hm⟩ := subtree_cut h [] order hcov
  have sides := cut_pos_sides [] h (order.take m) (by omega)
  apply Nat.le_trans _ (cut_take_le _ order m)
  rw [sep_cut]
  exact Nat.add_le_add (Nat.mul_le_mul_left (2 * q) hm) (pathCross _ _ sides.1 sides.2)

/-- For the full run graph of the example, the linear width is at least eleven. -/
theorem height_nine_with_path (order : List (List Bool))
    (hcov : ∀ u ∈ subVerts [] 9, u ∈ order) :
    11 ≤ linearWidth (sepEdges 9 1) order :=
  separation_with_path 9 1 (by decide) order hcov

end RunTrees

end OpenNotebook
