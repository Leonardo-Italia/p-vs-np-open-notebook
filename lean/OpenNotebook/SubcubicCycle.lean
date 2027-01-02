import OpenNotebook.PinFamily

set_option autoImplicit false
set_option warningAsError true

/-!
# The composed selection cycle of Note 12

Note 12 keeps the highest old column `top` and replaces every other old column `u` by the seven
columns `7u, …, 7u+6`; the top column becomes `7·top`. In the selection cycle each old vertex is
replaced by its block path, in either orientation, and the paths are joined in the old cyclic
order. `expand top o order` is this cycle, with `o u` the orientation of the block of `u`.

For an old selection cycle `order` through the columns `0, …, top` (`top ≥ 1`) whose weights lie
below the alternating target, this module proves the structural claims of the section
*Compose without losing the previous restrictions*:

* `expand_perm`: the new cycle passes once through each of the `7·top + 1 = 7N - 6` columns;
* `expand_degree`: every column has at most three neighbors in the simple union of the numerical
  path and the new selection cycle;
* `expand_bipartite`: if every old cycle edge joins columns of opposite parity, so does every new
  one (the numerical path always does);
* `old_top_pair` and `expand_top_pair`: the two highest old columns are not consecutive in the old
  cycle, hence the two highest new columns are not consecutive in the new cycle;
* `expand_weights`: the new edge weights are distinct and below the alternating target of width
  `7·top + 1`;
* `enlarged_alternates` and `enlarged_target`: the enlarged target, with seven alternating bits
  starting and ending at `t` in each block, alternates, and equals the alternating target of the
  new width when the old target is alternating with top bit one.

The counting part of the composition is `note12_inOrder` of `OrderedReplacement`, in the edge
model of Note 09; this module works in the cyclic-order model of `CycleWeights`.
-/

namespace OpenNotebook.SubcubicCycle

open OpenNotebook
open OpenNotebook.PinFamily (UnionAdj degree_le_three cyclic_out_unique cyclic_in_unique
  mem_cyclicEdges)

/-! ## Consecutive pairs of a list -/

/-- The consecutive pairs `[x, y]` of a list. -/
def pairs : List Nat → List (List Nat)
  | x :: y :: t => [x, y] :: pairs (y :: t)
  | _ => []

theorem pairs_sub_cons (x : Nat) (l : List Nat) (e : List Nat) (h : e ∈ pairs l) :
    e ∈ pairs (x :: l) := by
  cases l with
  | nil => simp [pairs] at h
  | cons y t => exact List.mem_cons_of_mem _ h

theorem pairs_of_split (A B : List Nat) (a b : Nat) : [a, b] ∈ pairs (A ++ a :: b :: B) := by
  induction A with
  | nil => exact List.mem_cons_self
  | cons x A ih => exact pairs_sub_cons x _ _ ih

theorem split_of_pairs (l : List Nat) (a b : Nat) (h : [a, b] ∈ pairs l) :
    ∃ A B, l = A ++ a :: b :: B := by
  induction l with
  | nil => simp [pairs] at h
  | cons x l ih =>
    cases l with
    | nil => simp [pairs] at h
    | cons y t =>
      simp only [pairs, List.mem_cons, List.cons.injEq, and_true] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨[], t, rfl⟩
      · obtain ⟨A, B, e⟩ := ih h
        exact ⟨x :: A, B, by rw [e]; rfl⟩

theorem pairs_prefix (L M : List Nat) (a b : Nat) (h : [a, b] ∈ pairs L) :
    [a, b] ∈ pairs (L ++ M) := by
  obtain ⟨A, B, rfl⟩ := split_of_pairs L a b h
  simpa using pairs_of_split A (B ++ M) a b

theorem getLastD_indep (L : List Nat) (h : L ≠ []) (d d' : Nat) : L.getLastD d = L.getLastD d' := by
  cases L with
  | nil => exact absurd rfl h
  | cons x L => rw [List.getLastD_cons, List.getLastD_cons]

theorem last_pair (L : List Nat) (h : L ≠ []) (z : Nat) : [L.getLastD 0, z] ∈ pairs (L ++ [z]) := by
  induction L with
  | nil => exact absurd rfl h
  | cons x L ih =>
    cases L with
    | nil => exact List.mem_cons_self
    | cons y t =>
      have e : (x :: y :: t).getLastD 0 = (y :: t).getLastD 0 := by
        rw [List.getLastD_cons, getLastD_indep _ (by simp) x 0]
      rw [e]
      exact pairs_sub_cons x _ _ (ih (by simp))

/-- A consecutive pair of `A ++ B` lies in `A`, in `B`, or joins the last entry of `A` to the first
entry of `B`. -/
theorem pairs_append (A B : List Nat) (a b : Nat) (h : [a, b] ∈ pairs (A ++ B)) :
    [a, b] ∈ pairs A ∨ [a, b] ∈ pairs B ∨ (a = A.getLastD 0 ∧ b = B.headD 0) := by
  obtain ⟨P, Q, e⟩ := split_of_pairs _ a b h
  rcases List.append_eq_append_iff.1 e with ⟨a', hP, hB⟩ | ⟨c', hA, hc⟩
  · exact Or.inr (Or.inl (by rw [hB]; exact pairs_of_split a' Q a b))
  · match c', hc with
    | [], hc =>
      simp only [List.nil_append] at hc
      exact Or.inr (Or.inl (by rw [← hc]; exact pairs_of_split [] Q a b))
    | [x], hc =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
      obtain ⟨rfl, hc⟩ := hc
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [hA, List.getLastD_concat]
      · rw [← hc]; rfl
    | x :: y :: c'', hc =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨hxa, hyb, _⟩ := hc
      exact Or.inl (by rw [hA, hxa, hyb]; exact pairs_of_split P c'' x y)

theorem headD_append_of_ne (X Y : List Nat) (h : X ≠ []) : (X ++ Y).headD 0 = X.headD 0 := by
  cases X with
  | nil => exact absurd rfl h
  | cons x X => rfl

/-- Consecutive pairs of a concatenation of nonempty blocks followed by `z`. -/
theorem pairs_flatMap (R : Nat → Nat → Prop) (g : Nat → List Nat) (hg : ∀ u, g u ≠ []) (z : Nat) :
    ∀ L : List Nat, L ≠ [] →
      (∀ u, u ∈ L → ∀ a b, [a, b] ∈ pairs (g u) → R a b) →
      (∀ u w, [u, w] ∈ pairs L → R ((g u).getLastD 0) ((g w).headD 0)) →
      R ((g (L.getLastD 0)).getLastD 0) z →
      ∀ a b, [a, b] ∈ pairs (L.flatMap g ++ [z]) → R a b := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons u L ih =>
    intro _ hin hcon hend a b hab
    have e : (u :: L).flatMap g ++ [z] = g u ++ (L.flatMap g ++ [z]) := by
      simp [List.flatMap_cons, List.append_assoc]
    rw [e] at hab
    rcases pairs_append _ _ a b hab with h | h | ⟨ha, hb⟩
    · exact hin u List.mem_cons_self a b h
    · cases L with
      | nil => simp [pairs] at h
      | cons w L' =>
        refine ih (by simp) (fun v hv => hin v (List.mem_cons_of_mem _ hv))
          (fun v x hvx => hcon v x (pairs_sub_cons u _ _ hvx)) ?_ a b h
        rwa [List.getLastD_cons, getLastD_indep _ (by simp) u 0] at hend
    · rw [ha, hb]
      cases L with
      | nil => simpa using hend
      | cons w L' =>
        rw [List.flatMap_cons, List.append_assoc, headD_append_of_ne _ _ (hg w)]
        exact hcon u w List.mem_cons_self

theorem zip_pairs (x : Nat) (l : List Nat) (z : Nat) :
    (x :: l).zipWith (fun a b => [a, b]) (l ++ [z]) = pairs (x :: l ++ [z]) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    show [x, y] :: (y :: l).zipWith (fun a b => [a, b]) (l ++ [z]) = [x, y] :: pairs (y :: l ++ [z])
    rw [ih]

theorem cyclicEdges_eq_pairs (x : Nat) (l : List Nat) : cyclicEdges (x :: l) = pairs (x :: l ++ [x]) :=
  zip_pairs x l x

/-- Every consecutive pair of a list is an edge of its cycle. -/
theorem cyclic_of_split (A B : List Nat) (a b : Nat) : [a, b] ∈ cyclicEdges (A ++ a :: b :: B) := by
  cases A with
  | nil =>
    rw [List.nil_append, cyclicEdges_eq_pairs]
    exact pairs_of_split [] _ a b
  | cons x A =>
    rw [List.cons_append, cyclicEdges_eq_pairs]
    have := pairs_of_split (x :: A) (B ++ [x]) a b
    simpa using this

/-- **Edges of a cycle of blocks.** Joining nonempty blocks in a cyclic order gives a cycle whose
edges are the consecutive pairs of the blocks and the joins from the last entry of one block to
the first entry of the next. -/
theorem cyclic_flatMap (R : Nat → Nat → Prop) (g : Nat → List Nat) (hg : ∀ u, g u ≠ [])
    (order : List Nat) (hne : order ≠ [])
    (hin : ∀ u, u ∈ order → ∀ a b, [a, b] ∈ pairs (g u) → R a b)
    (hcon : ∀ u w, [u, w] ∈ cyclicEdges order → R ((g u).getLastD 0) ((g w).headD 0)) :
    ∀ a b, [a, b] ∈ cyclicEdges (order.flatMap g) → R a b := by
  obtain ⟨u, us, rfl⟩ : ∃ u us, order = u :: us := by
    cases order with
    | nil => exact absurd rfl hne
    | cons u us => exact ⟨u, us, rfl⟩
  obtain ⟨x, xs, hx⟩ : ∃ x xs, g u = x :: xs := by
    cases h : g u with
    | nil => exact absurd h (hg u)
    | cons x xs => exact ⟨x, xs, rfl⟩
  have e : (u :: us).flatMap g = x :: (xs ++ us.flatMap g) := by
    rw [List.flatMap_cons, hx, List.cons_append]
  intro a b hab
  rw [e, cyclicEdges_eq_pairs] at hab
  have hab' : [a, b] ∈ pairs ((u :: us).flatMap g ++ [x]) := by rw [e]; exact hab
  have hcyc : cyclicEdges (u :: us) = pairs (u :: us ++ [u]) := cyclicEdges_eq_pairs u us
  refine pairs_flatMap R g hg x (u :: us) (by simp) hin ?_ ?_ a b hab'
  · intro v w hvw
    apply hcon
    rw [hcyc]
    exact pairs_prefix _ _ v w hvw
  · have := hcon _ _ (by rw [hcyc]; exact last_pair (u :: us) (by simp) u)
    rwa [hx] at this

/-- The pairs inside one block are edges of the joined cycle. -/
theorem pairs_block_sub (g : Nat → List Nat) (order : List Nat) (u : Nat) (hu : u ∈ order)
    (a b : Nat) (h : [a, b] ∈ pairs (g u)) : [a, b] ∈ cyclicEdges (order.flatMap g) := by
  obtain ⟨O₁, O₂, rfl⟩ := List.append_of_mem hu
  obtain ⟨A, B, hAB⟩ := split_of_pairs _ a b h
  have e : (O₁ ++ u :: O₂).flatMap g = (O₁.flatMap g ++ A) ++ a :: b :: (B ++ O₂.flatMap g) := by
    simp [List.flatMap_append, List.flatMap_cons, hAB, List.append_assoc]
  rw [e]
  exact cyclic_of_split _ _ a b

/-! ## The blocks -/

def fwd (s : Nat) : List Nat := [s, s + 1, s + 2, s + 3, s + 4, s + 5, s + 6]

def bwd (s : Nat) : List Nat := [s + 6, s + 5, s + 4, s + 3, s + 2, s + 1, s]

theorem fwd_eq (s : Nat) : fwd s = List.range' s 7 := rfl

theorem bwd_eq (s : Nat) : bwd s = (fwd s).reverse := rfl

/-- The selection path of the old column `u`: the seven columns `7u, …, 7u+6` in numerical order
(`b = true`) or reversed, and the single column `7·top` for the top column. -/
def blockPath (top u : Nat) (b : Bool) : List Nat :=
  if u = top then [7 * u] else if b then fwd (7 * u) else bwd (7 * u)

/-- The composed selection cycle: the block paths joined in the old cyclic order. -/
def expand (top : Nat) (o : Nat → Bool) (order : List Nat) : List Nat :=
  order.flatMap (fun u => blockPath top u (o u))

theorem blockPath_ne (top u : Nat) (b : Bool) : blockPath top u b ≠ [] := by
  unfold blockPath
  split
  · simp
  · cases b <;> simp [fwd, bwd]

theorem block_pairs (top u : Nat) (b : Bool) (x y : Nat) (h : [x, y] ∈ pairs (blockPath top u b)) :
    u ≠ top ∧ 7 * u ≤ x ∧ x < 7 * u + 7 ∧ 7 * u ≤ y ∧ y < 7 * u + 7 ∧ (y = x + 1 ∨ x = y + 1) := by
  unfold blockPath at h
  by_cases hu : u = top
  · simp [hu, pairs] at h
  · simp only [hu, ↓reduceIte] at h
    refine ⟨hu, ?_⟩
    cases b <;> simp [fwd, bwd, pairs] at h <;> omega

theorem block_head (top u : Nat) (b : Bool) :
    (blockPath top u b).headD 0 = 7 * u ∨ (u ≠ top ∧ (blockPath top u b).headD 0 = 7 * u + 6) := by
  unfold blockPath
  by_cases hu : u = top
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    cases b <;> simp [fwd, bwd, hu]

theorem block_last (top u : Nat) (b : Bool) :
    (blockPath top u b).getLastD 0 = 7 * u ∨
      (u ≠ top ∧ (blockPath top u b).getLastD 0 = 7 * u + 6) := by
  unfold blockPath
  by_cases hu : u = top
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    cases b
    · left; rfl
    · right; exact ⟨hu, rfl⟩

/-- Each pair `(7u + j, 7u + j + 1)` with `j < 6` is a new cycle edge in one direction. -/
theorem inner_edge (top : Nat) (o : Nat → Bool) (order : List Nat) (u j : Nat) (hu : u ∈ order)
    (hut : u ≠ top) (hj : j < 6) :
    [7 * u + j, 7 * u + j + 1] ∈ cyclicEdges (expand top o order) ∨
      [7 * u + j + 1, 7 * u + j] ∈ cyclicEdges (expand top o order) := by
  have sub := pairs_block_sub (fun u => blockPath top u (o u)) order u hu
  unfold blockPath at sub
  simp only [hut, ↓reduceIte] at sub
  cases h : o u
  · right
    apply sub
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bwd, pairs]
  · left
    apply sub
    simp only [h, ↓reduceIte]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fwd, pairs]

/-! ## The new cycle is a permutation of the columns -/

theorem blocks_perm (top : Nat) (o : Nat → Bool) :
    ∀ k, k ≤ top → ((List.range k).flatMap (fun u => blockPath top u (o u))).Perm
      (List.range (7 * k)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hr : List.range (7 * (k + 1)) = List.range (7 * k) ++ List.range' (7 * k) 7 := by
      rw [List.range_eq_range', List.range_eq_range', show 7 * (k + 1) = 7 * k + 7 by omega]
      have := List.range'_append (s := 0) (m := 7 * k) (n := 7) (step := 1)
      simpa using this.symm
    rw [hr]
    apply (ih (by omega)).append
    unfold blockPath
    simp only [show k ≠ top by omega, ↓reduceIte]
    cases o k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bwd_eq, fwd_eq]
      exact List.reverse_perm _
    · simp only [↓reduceIte]
      rw [fwd_eq]

/-- **The new cycle passes once through each column.** -/
theorem expand_perm (top : Nat) (o : Nat → Bool) (order : List Nat)
    (hperm : order.Perm (List.range (top + 1))) :
    (expand top o order).Perm (List.range (7 * top + 1)) := by
  unfold expand
  apply (hperm.flatMap_right _).trans
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.range_succ]
  apply (blocks_perm top o top (Nat.le_refl _)).append
  simp [blockPath]

theorem expand_nodup (top : Nat) (o : Nat → Bool) (order : List Nat)
    (hperm : order.Perm (List.range (top + 1))) : (expand top o order).Nodup :=
  (expand_perm top o order hperm).nodup_iff.2 List.nodup_range

theorem order_ne (top : Nat) (order : List Nat)
    (hperm : order.Perm (List.range (top + 1))) : order ≠ [] := by
  intro h
  have := hperm.length_eq
  simp [h] at this

/-! ## At most three neighbors -/

/-- **The simple union is subcubic.** Every new column has at most three neighbors in the simple
union of the numerical path and the new selection cycle. -/
theorem expand_degree (top : Nat) (o : Nat → Bool) (order : List Nat)
    (hperm : order.Perm (List.range (top + 1))) (v : Nat) (hv : v < 7 * top + 1) :
    (List.range (7 * top + 1)).countP
      (fun w => decide (UnionAdj (cyclicEdges (expand top o order)) (7 * top + 1) v w)) ≤ 3 := by
  have hnd := expand_nodup top o order hperm
  apply degree_le_three
  · exact cyclic_out_unique _ hnd v
  · exact cyclic_in_unique _ hnd v
  · by_cases htop : v = 7 * top
    · exact Or.inl (Or.inr (by omega))
    · right
      have hu : v / 7 ∈ order := hperm.mem_iff.2 (List.mem_range.2 (by omega))
      have hut : v / 7 ≠ top := by omega
      by_cases hj : v % 7 < 6
      · refine ⟨v + 1, Or.inr rfl, ?_⟩
        have := inner_edge top o order (v / 7) (v % 7) hu hut hj
        rwa [show 7 * (v / 7) + v % 7 = v by omega] at this
      · refine ⟨v - 1, Or.inl (by omega), ?_⟩
        have := inner_edge top o order (v / 7) 5 hu hut (by omega)
        rw [show 7 * (v / 7) + 5 = v - 1 by omega, show v - 1 + 1 = v by omega] at this
        exact this.symm

/-! ## Bipartiteness, the top pair and distinct endpoints -/

/-- Every edge of the new cycle satisfies `R` if the block pairs and the joins of old edges do. -/
theorem expand_edges (R : Nat → Nat → Prop) (top : Nat) (o : Nat → Bool) (order : List Nat)
    (hperm : order.Perm (List.range (top + 1)))
    (hin : ∀ u, u < top → ∀ a b, 7 * u ≤ a → a < 7 * u + 7 → 7 * u ≤ b → b < 7 * u + 7 →
      (b = a + 1 ∨ a = b + 1) → R a b)
    (hcon : ∀ u w, [u, w] ∈ cyclicEdges order → ∀ a b,
      (a = 7 * u ∨ (u ≠ top ∧ a = 7 * u + 6)) → (b = 7 * w ∨ (w ≠ top ∧ b = 7 * w + 6)) → R a b) :
    ∀ a b, [a, b] ∈ cyclicEdges (expand top o order) → R a b := by
  apply cyclic_flatMap R _ (fun u => blockPath_ne top u (o u)) order (order_ne top order hperm)
  · intro u hu a b hab
    obtain ⟨hut, h1, h2, h3, h4, h5⟩ := block_pairs top u (o u) a b hab
    have : u < top + 1 := List.mem_range.1 (hperm.mem_iff.1 hu)
    exact hin u (by omega) a b h1 h2 h3 h4 h5
  · intro u w huw
    exact hcon u w huw _ _ (block_last top u (o u)) (block_head top w (o w))

/-- **Bipartiteness is preserved.** -/
theorem expand_bipartite (top : Nat) (o : Nat → Bool) (order : List Nat)
    (hperm : order.Perm (List.range (top + 1)))
    (hbip : ∀ a b, [a, b] ∈ cyclicEdges order → a % 2 ≠ b % 2) :
    ∀ a b, [a, b] ∈ cyclicEdges (expand top o order) → a % 2 ≠ b % 2 := by
  apply expand_edges (fun a b => a % 2 ≠ b % 2) top o order hperm
  · intro u _ a b _ _ _ _ h
    omega
  · intro u w huw a b ha hb
    have := hbip u w huw
    omega

theorem cyclic_ne (l : List Nat) (hnd : l.Nodup) (h2 : 2 ≤ l.length) (a b : Nat)
    (h : [a, b] ∈ cyclicEdges l) : a ≠ b := by
  obtain ⟨i, hi, ha, hb⟩ := mem_cyclicEdges l a b h
  intro hab
  have := (hnd.getElem_inj (hi := hi) (hj := cyclicNext_lt hi)).1 (ha.trans (hab.trans hb.symm))
  unfold cyclicNext at this
  split at this <;> omega

/-- The endpoints of every new edge are distinct. -/
theorem expand_ne_ends (top : Nat) (o : Nat → Bool) (order : List Nat) (htop : 1 ≤ top)
    (hperm : order.Perm (List.range (top + 1))) :
    ∀ a b, [a, b] ∈ cyclicEdges (expand top o order) → a ≠ b := by
  have hnd : order.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hlen : 2 ≤ order.length := by rw [hperm.length_eq, List.length_range]; omega
  apply expand_edges (fun a b => a ≠ b) top o order hperm
  · intro u _ a b _ _ _ _ h
    omega
  · intro u w huw a b ha hb
    have := cyclic_ne order hnd hlen u w huw
    omega

/-- **The two highest new columns are not consecutive** when the two highest old columns are not. -/
theorem expand_top_pair (top : Nat) (o : Nat → Bool) (order : List Nat) (htop : 1 ≤ top)
    (hperm : order.Perm (List.range (top + 1)))
    (hold : [top, top - 1] ∉ cyclicEdges order ∧ [top - 1, top] ∉ cyclicEdges order) :
    [7 * top, 7 * top - 1] ∉ cyclicEdges (expand top o order) ∧
      [7 * top - 1, 7 * top] ∉ cyclicEdges (expand top o order) := by
  have key := expand_edges (fun a b => ¬ (a = 7 * top ∧ b = 7 * top - 1) ∧
      ¬ (a = 7 * top - 1 ∧ b = 7 * top)) top o order hperm
    (fun u hu a b _ h2 _ h4 _ => by omega)
    (fun u w huw a b ha hb => by
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · have hu : u = top := by omega
        have hw : w = top - 1 := by omega
        subst hu; subst hw
        exact hold.1 huw
      · have hu : u = top - 1 := by omega
        have hw : w = top := by omega
        subst hu; subst hw
        exact hold.2 huw)
  exact ⟨fun h => (key _ _ h).1 ⟨rfl, rfl⟩, fun h => (key _ _ h).2 ⟨rfl, rfl⟩⟩

/-! ## The alternating target -/

/-- The alternating target of width `n` with top bit one: binary `1010…`. -/
def altTarget : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 ^ (k + 1) + altTarget k

theorem altTarget_lt_pair (n : Nat) : altTarget n < 2 ^ n ∧ altTarget (n + 1) < 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show 2 ^ (n + 1) + altTarget n < 2 ^ (n + 1 + 1)
    have := ih.1
    rw [Nat.pow_succ 2 (n + 1), Nat.pow_succ 2 n] at *
    omega

theorem altTarget_lt (n : Nat) : altTarget n < 2 ^ n := (altTarget_lt_pair n).1

theorem altTarget_ge (n : Nat) (h : 1 ≤ n) : 2 ^ (n - 1) ≤ altTarget n := by
  match n, h with
  | 1, _ => decide
  | k + 2, _ =>
    show 2 ^ (k + 2 - 1) ≤ 2 ^ (k + 1) + altTarget k
    rw [show k + 2 - 1 = k + 1 by omega]
    omega

/-- The top pair of columns outweighs the alternating target. -/
theorem top_pair_gt (top : Nat) (h : 1 ≤ top) : altTarget (top + 1) < 2 ^ top + 2 ^ (top - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, top = k + 1 := ⟨top - 1, by omega⟩
  show 2 ^ (k + 1) + altTarget k < 2 ^ (k + 1) + 2 ^ (k + 1 - 1)
  rw [show k + 1 - 1 = k by omega]
  have := altTarget_lt k
  omega

/-- A weight `2^a + 2^b` on two distinct columns below `M ≥ 5`, other than the top pair, lies
below the alternating target. -/
theorem weight_lt (M a b : Nat) (hM : 5 ≤ M) (ha : a < M) (hb : b < M) (hab : a ≠ b)
    (htop : ¬ (a = M - 1 ∧ b = M - 2) ∧ ¬ (a = M - 2 ∧ b = M - 1)) :
    2 ^ a + 2 ^ b < altTarget M := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 5 := ⟨M - 5, by omega⟩
  have hT : altTarget (k + 5) = 2 ^ (k + 4) + 2 ^ (k + 2) + altTarget (k + 1) := by
    show 2 ^ (k + 3 + 1) + (2 ^ (k + 1 + 1) + altTarget (k + 1)) = _
    rw [show k + 3 + 1 = k + 4 by omega, show k + 1 + 1 = k + 2 by omega]
    omega
  have hg := altTarget_ge (k + 1) (by omega)
  rw [show k + 1 - 1 = k by omega] at hg
  have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add]; omega
  have p3 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [Nat.pow_add]; omega
  have p4 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [Nat.pow_add]; omega
  have hk : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
  have mono : ∀ x y, x ≤ y → 2 ^ x ≤ 2 ^ y := fun x y h => Nat.pow_le_pow_right (by omega) h
  rw [hT]
  -- the larger column is the top column or lies below it
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · by_cases hbt : b = k + 4
    · have := mono a (k + 2) (by omega)
      rw [hbt]; omega
    · have := mono a (k + 2) (by omega)
      have := mono b (k + 3) (by omega)
      omega
  · by_cases hat : a = k + 4
    · have := mono b (k + 2) (by omega)
      rw [hat]; omega
    · have := mono b (k + 2) (by omega)
      have := mono a (k + 3) (by omega)
      omega

theorem edge_form (l : List Nat) (e : List Nat) (h : e ∈ cyclicEdges l) :
    ∃ a b, e = [a, b] ∧ a ∈ l ∧ b ∈ l := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
  have hi' : i < l.length := by rwa [cyclicEdges_length] at hi
  rw [cyclicEdges_getElem l i hi'] at he
  exact ⟨_, _, he.symm, List.getElem_mem _, List.getElem_mem _⟩

theorem positionWeight_pair (a b : Nat) : positionWeight [a, b] = 2 ^ a + 2 ^ b := by
  simp [positionWeight]

/-- **The old top pair.** If every old weight lies below the alternating target, the two highest
old columns are not consecutive in the old cycle. -/
theorem old_top_pair (top : Nat) (order : List Nat) (htop : 1 ≤ top)
    (hw : ∀ w, w ∈ cyclicWeights order → w < altTarget (top + 1)) :
    [top, top - 1] ∉ cyclicEdges order ∧ [top - 1, top] ∉ cyclicEdges order := by
  have gt := top_pair_gt top htop
  constructor
  · intro h
    have := hw _ (List.mem_map_of_mem (f := positionWeight) h)
    rw [positionWeight_pair] at this
    omega
  · intro h
    have := hw _ (List.mem_map_of_mem (f := positionWeight) h)
    rw [positionWeight_pair] at this
    omega

/-- **The new weights.** They are distinct and below the alternating target of the new width. -/
theorem expand_weights (top : Nat) (o : Nat → Bool) (order : List Nat) (htop : 1 ≤ top)
    (hperm : order.Perm (List.range (top + 1)))
    (hw : ∀ w, w ∈ cyclicWeights order → w < altTarget (top + 1)) :
    (cyclicWeights (expand top o order)).Nodup ∧
      ∀ w, w ∈ cyclicWeights (expand top o order) → w < altTarget (7 * top + 1) := by
  have hp := expand_perm top o order hperm
  refine ⟨cyclicWeights_nodup _ (expand_nodup top o order hperm)
    (by rw [hp.length_eq, List.length_range]; omega), ?_⟩
  intro w hwm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hwm
  obtain ⟨a, b, rfl, ha, hb⟩ := edge_form _ e he
  rw [positionWeight_pair]
  have ha' := List.mem_range.1 (hp.mem_iff.1 ha)
  have hb' := List.mem_range.1 (hp.mem_iff.1 hb)
  have hne := expand_ne_ends top o order htop hperm a b he
  have hpair := expand_top_pair top o order htop hperm (old_top_pair top order htop hw)
  apply weight_lt (7 * top + 1) a b (by omega) ha' hb' hne
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · apply hpair.1
    rw [show 7 * top - 1 = b by omega, show 7 * top = a by omega]
    exact he
  · apply hpair.2
    rw [show 7 * top - 1 = a by omega, show 7 * top = b by omega]
    exact he

/-! ## The enlarged target -/

/-- The bit at position `p` of the enlarged target: the seven bits of the block of `u = p / 7`
alternate, starting and ending at the old bit `t u`; the top column keeps `t top`. -/
def newBit (t : Nat → Bool) (top p : Nat) : Bool :=
  if p = 7 * top then t top else if p % 7 % 2 = 0 then t (p / 7) else !t (p / 7)

theorem newBit_inner (t : Nat → Bool) (top u j : Nat) (hj : j < 7) (hu : u < top) :
    newBit t top (7 * u + j) = if j % 2 = 0 then t u else !t u := by
  unfold newBit
  have hne : 7 * u + j ≠ 7 * top := by omega
  simp only [hne, ↓reduceIte]
  rw [show (7 * u + j) % 7 = j by omega, show (7 * u + j) / 7 = u by omega]

theorem newBit_top (t : Nat → Bool) (top : Nat) : newBit t top (7 * top) = t top := by
  simp [newBit]

/-- **The enlarged target alternates** when the old one does. -/
theorem enlarged_alternates (t : Nat → Bool) (top : Nat) (ht : ∀ i, i < top → t i ≠ t (i + 1)) :
    ∀ p, p < 7 * top → newBit t top p ≠ newBit t top (p + 1) := by
  intro p hp
  obtain ⟨u, j, hj, rfl⟩ : ∃ u j, j < 7 ∧ p = 7 * u + j := ⟨p / 7, p % 7, Nat.mod_lt _ (by omega), by omega⟩
  have hu : u < top := by omega
  rw [newBit_inner t top u j hj hu]
  by_cases hj6 : j < 6
  · rw [show 7 * u + j + 1 = 7 * u + (j + 1) by omega, newBit_inner t top u (j + 1) (by omega) hu]
    cases t u <;> by_cases he : j % 2 = 0 <;>
      simp [he, show (j + 1) % 2 = 0 ↔ ¬ j % 2 = 0 by omega]
  · have hj' : j = 6 := by omega
    subst hj'
    simp only [show 6 % 2 = 0 by decide, ↓reduceIte]
    by_cases hlast : u + 1 = top
    · rw [show 7 * u + 6 + 1 = 7 * top by omega, newBit_top, ← hlast]
      exact ht u hu
    · rw [show 7 * u + 6 + 1 = 7 * (u + 1) + 0 by omega,
        newBit_inner t top (u + 1) 0 (by omega) (by omega)]
      simp only [Nat.zero_mod, ↓reduceIte]
      exact ht u hu

/-- The value of a bit function on the positions `0, …, n - 1`. -/
def bitsValue (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsValue f n + (f n).toNat * 2 ^ n

theorem bitsValue_congr (f g : Nat → Bool) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    bitsValue f n = bitsValue g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bitsValue]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

/-- The alternating target has the bit one exactly at the positions `n - 1, n - 3, …`. -/
theorem altTarget_bits (n : Nat) :
    altTarget n = bitsValue (fun i => decide ((n - 1 - i) % 2 = 0)) n ∧
      altTarget (n + 1) = bitsValue (fun i => decide ((n + 1 - 1 - i) % 2 = 0)) (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, by decide⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show 2 ^ (n + 1) + altTarget n = _
    rw [ih.1]
    simp only [bitsValue]
    rw [bitsValue_congr (fun i => decide ((n + 1 + 1 - 1 - i) % 2 = 0))
      (fun i => decide ((n - 1 - i) % 2 = 0)) n (fun i hi => by
        simp only [decide_eq_decide]; omega)]
    have h1 : decide ((n + 1 + 1 - 1 - n) % 2 = 0) = false := by
      simp only [decide_eq_false_iff_not]; omega
    have h2 : decide ((n + 1 + 1 - 1 - (n + 1)) % 2 = 0) = true := by
      simp only [decide_eq_true_eq]; omega
    rw [h1, h2]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    omega

/-- The bits of the alternating target of width `top + 1`. -/
def altBit (top i : Nat) : Bool := decide ((top - i) % 2 = 0)

theorem old_target (top : Nat) : bitsValue (altBit top) (top + 1) = altTarget (top + 1) := by
  rw [(altTarget_bits (top + 1)).1]
  apply bitsValue_congr
  intro i _
  simp only [altBit, decide_eq_decide]
  omega

/-- **The enlarged target.** If the old target is the alternating target of width `top + 1`, the
enlarged target is the alternating target of width `7·top + 1`. -/
theorem enlarged_target (top : Nat) :
    bitsValue (newBit (altBit top) top) (7 * top + 1) = altTarget (7 * top + 1) := by
  rw [(altTarget_bits (7 * top + 1)).1]
  apply bitsValue_congr
  intro p hp
  by_cases htop : p = 7 * top
  · subst htop
    rw [newBit_top]
    simp [altBit]
  · obtain ⟨u, j, hj, rfl⟩ : ∃ u j, j < 7 ∧ p = 7 * u + j :=
      ⟨p / 7, p % 7, Nat.mod_lt _ (by omega), by omega⟩
    rw [newBit_inner _ top u j hj (by omega)]
    by_cases he : j % 2 = 0
    · simp only [he, ↓reduceIte, altBit, decide_eq_decide]
      omega
    · simp only [he, ↓reduceIte, altBit]
      rw [← decide_not]
      simp only [decide_eq_decide]
      omega

/-- **The structural promises of the composition.** For an old selection cycle through the
columns `0, …, top` with `top ≥ 1`, whose weights lie below the alternating target, and for every
choice of orientations, the composed cycle passes once through the `7·top + 1` new columns, the
simple union is subcubic, the new weights are distinct and below the new alternating target, the
two highest new columns are not consecutive, and bipartiteness is preserved. -/
theorem subcubic_promises (top : Nat) (o : Nat → Bool) (order : List Nat) (htop : 1 ≤ top)
    (hperm : order.Perm (List.range (top + 1)))
    (hw : ∀ w, w ∈ cyclicWeights order → w < altTarget (top + 1)) :
    (expand top o order).Perm (List.range (7 * top + 1)) ∧
      (∀ v, v < 7 * top + 1 → (List.range (7 * top + 1)).countP
        (fun w => decide (UnionAdj (cyclicEdges (expand top o order)) (7 * top + 1) v w)) ≤ 3) ∧
      (cyclicWeights (expand top o order)).Nodup ∧
      (∀ w, w ∈ cyclicWeights (expand top o order) → w < altTarget (7 * top + 1)) ∧
      ([7 * top, 7 * top - 1] ∉ cyclicEdges (expand top o order) ∧
        [7 * top - 1, 7 * top] ∉ cyclicEdges (expand top o order)) ∧
      ((∀ a b, [a, b] ∈ cyclicEdges order → a % 2 ≠ b % 2) →
        ∀ a b, [a, b] ∈ cyclicEdges (expand top o order) → a % 2 ≠ b % 2) := by
  have weights := expand_weights top o order htop hperm hw
  exact ⟨expand_perm top o order hperm, expand_degree top o order hperm, weights.1, weights.2,
    expand_top_pair top o order htop hperm (old_top_pair top order htop hw),
    expand_bipartite top o order hperm⟩

/-- The six-cycle `0, 1, 4, 3, 2, 5` of the note with the alternating target `42 = 101010₂`
satisfies the hypotheses of `subcubic_promises`. -/
theorem six_cycle_hyps :
    [0, 1, 4, 3, 2, 5].Perm (List.range (5 + 1)) ∧ altTarget (5 + 1) = 42 ∧
      ∀ w, w ∈ cyclicWeights [0, 1, 4, 3, 2, 5] → w < altTarget (5 + 1) := by
  decide

/-- Hence its expansion to `36` columns, in any orientation, passes once through the columns, is
subcubic in the simple union, and has distinct weights below the alternating target of width 36. -/
theorem six_cycle_promises (o : Nat → Bool) :
    (expand 5 o [0, 1, 4, 3, 2, 5]).Perm (List.range 36) ∧
      (∀ v, v < 36 → (List.range 36).countP
        (fun w => decide (UnionAdj (cyclicEdges (expand 5 o [0, 1, 4, 3, 2, 5])) 36 v w)) ≤ 3) ∧
      (cyclicWeights (expand 5 o [0, 1, 4, 3, 2, 5])).Nodup ∧
      ∀ w, w ∈ cyclicWeights (expand 5 o [0, 1, 4, 3, 2, 5]) → w < altTarget 36 := by
  obtain ⟨h1, h2, h3, h4, -⟩ :=
    subcubic_promises 5 o [0, 1, 4, 3, 2, 5] (by decide) six_cycle_hyps.1 six_cycle_hyps.2.2
  exact ⟨h1, h2, h3, h4⟩

end OpenNotebook.SubcubicCycle
