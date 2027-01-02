import OpenNotebook.GroupedInstance
import OpenNotebook.EulerInstance

set_option autoImplicit false
set_option warningAsError true

/-!
# The Subset Sum instances of the separation family (Note 07)

Note 07 makes one bit column for every departure on an Euler circuit of the complete binary tree
`B_h` with every edge repeated `2q` times, groups the columns of each vertex contiguously in bit
order, with the groups in preorder, gives successive groups alternating target bits, and puts the
columns in selection order along the circuit. The satisfiable variant makes two consecutive
columns for every departure.

* `departures_sub`, `departures_pos`: the departures are vertices of `B_h`, and for `h ≥ 1` every
  vertex is left at least once, so every run is nonempty.
* `departures_quotient`, `visits_quotient`: for both instances the run graph, with every run
  named by the preorder position of its vertex, has the cuts of `sepEdges h q`.
* `quotient_widths`: hence its tree width is `6q + 2` for `h ≥ 2`, attained by the grouping tree,
  and every linear order of the runs has width at least `2q⌈h/2⌉ + 1`.
-/

namespace OpenNotebook
namespace SeparationInstance

open RunTrees EulerInstance GroupedInstance

/- The grouping lemmas count entries and locate labels with the equality test derived from
decidable equality; use the same test here. -/
attribute [local instance 2000] instBEqOfDecidableEq

/-! ## The departures -/

theorem mem_trips (n : Nat) (w c v : List Bool) (h : v ∈ trips n w c) : v = w ∨ v = c := by
  unfold trips at h
  obtain ⟨l, hl, hv⟩ := List.mem_flatten.mp h
  rw [(List.mem_replicate.mp hl).2] at hv
  simpa using hv

theorem length_trips (n : Nat) (w c : List Bool) : (trips n w c).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold trips at ih ⊢
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

theorem euler_sub (q : Nat) (k : Nat) :
    ∀ (w v : List Bool), v ∈ euler q w k → v ∈ subVerts w k := by
  induction k with
  | zero => intro w v hv; simp [euler] at hv
  | succ k ih =>
    intro w v hv
    have hsub : ∀ c : Bool, ∀ x ∈ subVerts (w ++ [c]) k, x ∈ subVerts w (k + 1) := by
      intro c x hx
      cases c
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
    have hw : w ∈ subVerts w (k + 1) := List.mem_cons_self
    have hpart : ∀ c : Bool, ∀ x ∈ euler q (w ++ [c]) k ++ [w ++ [c]] ++ trips (q - 1) w (w ++ [c]),
        x ∈ subVerts w (k + 1) := by
      intro c x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact hsub c x (ih _ x hx)
        · rw [List.mem_singleton.mp hx]
          exact hsub c _ (self_mem_subVerts _ k)
      · rcases mem_trips _ _ _ x hx with rfl | rfl
        · exact hw
        · exact hsub c _ (self_mem_subVerts _ k)
    have hv' : v ∈ w :: (euler q (w ++ [false]) k ++ [w ++ [false]] ++
        trips (q - 1) w (w ++ [false])) ++
        w :: (euler q (w ++ [true]) k ++ [w ++ [true]] ++ trips (q - 1) w (w ++ [true])) := hv
    rcases List.mem_append.mp hv' with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact hw
      · exact hpart false v h
    · rcases List.mem_cons.mp h with rfl | h
      · exact hw
      · exact hpart true v h

/-- The circuit leaves every vertex along each incident edge `q` times: `2q` departures for
every edge. -/
theorem length_euler (q : Nat) (hq : 1 ≤ q) (k : Nat) :
    ∀ w, (euler q w k).length = 2 * q * (subEdges w k).length := by
  induction k with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    simp only [euler, subEdges, List.length_append, List.length_cons, List.length_nil,
      length_trips, ih]
    simp only [Nat.mul_add, Nat.mul_one]
    omega

theorem departures_sub (q h : Nat) : ∀ x ∈ euler q [] h, x ∈ subVerts [] h :=
  fun x hx => euler_sub q h [] x hx

theorem departures_pos (q h : Nat) (hh : 1 ≤ h) :
    ∀ v ∈ subVerts [] h, 0 < (euler q [] h).count v :=
  fun v hv => List.count_pos_iff.mpr (mem_euler q h hh [] v hv)

/-- Closing the circuit: the departures followed by the first one are the closed walk. -/
theorem euler_close (q h : Nat) (hh : 1 ≤ h) : euler q [] h ++ (euler q [] h).take 1 = walk q [] h := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  simp [walk, euler]

/-! ## Two columns for every departure -/

theorem changes_dup_aux (a : Bool) : ∀ (X Y : List Bool),
    changes (a :: (dup X ++ Y)) = changes (a :: (X ++ Y))
  | [], _ => rfl
  | x :: X, Y => by
    have ih := changes_dup_aux x X Y
    show changes (a :: x :: x :: (dup X ++ Y)) = changes (a :: x :: (X ++ Y))
    rw [changes_cons_cons a x, changes_cons_cons x x, changes_cons_cons a x, ih]
    simp

theorem changes_dup_close : ∀ B : List Bool, changes (dup B ++ (dup B).take 1) = changes (B ++ B.take 1)
  | [] => rfl
  | b :: B => by
    show changes (b :: b :: (dup B ++ [b])) = changes (b :: (B ++ [b]))
    rw [changes_cons_cons, changes_dup_aux]
    simp

/-- Doubling the entries of a cyclic sequence adds only loops. -/
theorem cut_dup_close (D S : List (List Bool)) :
    cut (pathEdges (dup D ++ (dup D).take 1)) S = cut (pathEdges (D ++ D.take 1)) S := by
  rw [cut_path, cut_path, List.map_append, List.map_append, List.map_take, List.map_take, map_dup,
    changes_dup_close]

/-! ## The quotient by target runs -/

/-- The run graph of the instance grouped from `D`, with each run named by the preorder position
of its vertex, has the cuts of the run graph of the separation family. -/
def IsSepQuotient (h q : Nat) (D : List (List Bool)) : Prop :=
  ∀ S : List (List Bool),
    cut (runGraph (subVerts [] h) D) (S.map (subVerts [] h).idxOf) = cut (sepEdges h q) S

/-- **One column for every departure.** The quotient by target runs is the doubled-and-repeated
tree with the preorder carry path added. -/
theorem departures_quotient (h q : Nat) (hh : 1 ≤ h) (hq : 1 ≤ q) :
    IsSepQuotient h q (euler q [] h) := by
  intro S
  rw [runGraph_cut _ _ (subVerts_nodup h []) (departures_sub q h) (departures_pos q h hh),
    euler_close q h hh, walk_cut q hq h [] S, sep_cut]

/-- **Two columns for every departure.** The satisfiable variant has the same quotient. -/
theorem visits_quotient (h q : Nat) (hh : 1 ≤ h) (hq : 1 ≤ q) :
    IsSepQuotient h q (dup (euler q [] h)) := by
  intro S
  have hsub : ∀ x ∈ dup (euler q [] h), x ∈ subVerts [] h :=
    fun x hx => departures_sub q h x ((mem_dup x _).mp hx)
  have hpos : ∀ v ∈ subVerts [] h, 0 < (dup (euler q [] h)).count v :=
    fun v hv => List.count_pos_iff.mpr ((mem_dup v _).mpr (mem_euler q h hh [] v hv))
  rw [runGraph_cut _ _ (subVerts_nodup h []) hsub hpos, cut_dup_close, euler_close q h hh,
    walk_cut q hq h [] S, sep_cut]

/-! ## Relabelling runs -/

/-- The vertex of a run. -/
def label (h i : Nat) : List Bool := (subVerts [] h).getD i []

theorem label_idxOf (h : Nat) (u : List Bool) (hu : u ∈ subVerts [] h) :
    label h ((subVerts [] h).idxOf u) = u := by
  unfold label
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hu),
    Option.getD_some, List.getElem_idxOf]

theorem idxOf_label (h : Nat) (L : List Nat) (hL : ∀ i ∈ L, i < (subVerts [] h).length) :
    (L.map (label h)).map (subVerts [] h).idxOf = L := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id L]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp, label, id]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hL i hi), Option.getD_some]
  exact idxOf_getElem_of_nodup _ (subVerts_nodup h []) i (hL i hi)

theorem quotient_cut_runs (h q : Nat) (D : List (List Bool)) (hQ : IsSepQuotient h q D)
    (R : List Nat) (hR : ∀ i ∈ R, i < (subVerts [] h).length) :
    cut (runGraph (subVerts [] h) D) R = cut (sepEdges h q) (R.map (label h)) := by
  have e := hQ (R.map (label h))
  rw [idxOf_label h R hR] at e
  exact e

/-- Relabel the leaves of a binary tree. -/
def mapTree {α β : Type} (f : α → β) : BTree α → BTree β
  | .leaf v => .leaf (f v)
  | .node a b => .node (mapTree f a) (mapTree f b)

theorem leaves_mapTree {α β : Type} (f : α → β) (t : BTree α) :
    leaves (mapTree f t) = (leaves t).map f := by
  induction t with
  | leaf v => rfl
  | node a b iha ihb => simp [mapTree, leaves, iha, ihb]

theorem leaves_sub {α : Type} : ∀ (t s : BTree α), s ∈ subtrees t → ∀ x ∈ leaves s, x ∈ leaves t
  | .leaf v, s, hs, x, hx => by
    simp only [subtrees, List.mem_singleton] at hs
    subst hs
    exact hx
  | .node a b, s, hs, x, hx => by
    simp only [subtrees, List.mem_cons, List.mem_append] at hs
    simp only [leaves]
    rcases hs with rfl | hs | hs
    · exact hx
    · exact List.mem_append_left _ (leaves_sub a s hs x hx)
    · exact List.mem_append_right _ (leaves_sub b s hs x hx)

theorem treeWidth_mapTree {α β : Type} [DecidableEq α] [DecidableEq β] (E : List (α × α))
    (E' : List (β × β)) (f : α → β) : ∀ t : BTree α,
    (∀ s ∈ subtrees t, cut E' ((leaves s).map f) = cut E (leaves s)) →
      treeWidth E' (mapTree f t) = treeWidth E t
  | .leaf v, h => h (.leaf v) (self_mem_subtrees _)
  | .node a b, h => by
    have hn := h (.node a b) (self_mem_subtrees _)
    simp only [leaves, List.map_append] at hn
    simp only [mapTree, treeWidth, leaves_mapTree]
    rw [hn,
      treeWidth_mapTree E E' f a (fun s hs => h s (by simp [subtrees, hs])),
      treeWidth_mapTree E E' f b (fun s hs => h s (by simp [subtrees, hs]))]

/-- **The widths of the instances.** For `h ≥ 2`, a run graph with the cuts of the separation
family has tree width `6q + 2`, attained by the grouping tree, and every linear order of its runs
has width at least `2q⌈h/2⌉ + 1`. -/
theorem quotient_widths (h q : Nat) (D : List (List Bool)) (hQ : IsSepQuotient h q D)
    (hh : 2 ≤ h) :
    treeWidth (runGraph (subVerts [] h) D) (mapTree (subVerts [] h).idxOf (group [] h)) =
        6 * q + 2 ∧
    (∀ t : BTree Nat, (∀ i ∈ leaves t, i < (subVerts [] h).length) →
      (∀ i, i < (subVerts [] h).length → i ∈ leaves t) →
      6 * q + 2 ≤ treeWidth (runGraph (subVerts [] h) D) t) ∧
    (∀ order : List Nat, (∀ i ∈ order, i < (subVerts [] h).length) →
      (∀ i, i < (subVerts [] h).length → i ∈ order) →
      2 * q * ((h + 1) / 2) + 1 ≤ linearWidth (runGraph (subVerts [] h) D) order) := by
  obtain ⟨hgroup, hlower, _⟩ := separation h q hh
  have hcov : ∀ (L : List Nat), (∀ i, i < (subVerts [] h).length → i ∈ L) →
      ∀ u ∈ subVerts [] h, u ∈ L.map (label h) := by
    intro L hL u hu
    exact List.mem_map.mpr ⟨_, hL _ (List.idxOf_lt_length_of_mem hu), label_idxOf h u hu⟩
  refine ⟨?_, fun t hlt hall => ?_, fun order hlt hall => ?_⟩
  · rw [treeWidth_mapTree (sepEdges h q) _ _ (group [] h) (fun s _ => hQ (leaves s)), hgroup]
  · rw [← treeWidth_mapTree (runGraph (subVerts [] h) D) (sepEdges h q) (label h) t
      (fun s hs => (quotient_cut_runs h q D hQ (leaves s)
        (fun i hi => hlt i (leaves_sub t s hs i hi))).symm)]
    apply hlower
    rw [leaves_mapTree]
    exact hcov _ hall
  · have e : linearWidth (runGraph (subVerts [] h) D) order =
        linearWidth (sepEdges h q) (order.map (label h)) := by
      unfold linearWidth
      rw [List.length_map]
      congr 1
      apply List.map_congr_left
      intro k _
      rw [← List.map_take]
      exact quotient_cut_runs h q D hQ _ (fun i hi => hlt i (List.mem_of_mem_take hi))
    rw [e]
    exact separation_with_path h q (by omega) _ (hcov _ hall)

/-! ## The satisfiable instance -/

/-- **The satisfiable instance.** With two consecutive columns for every departure, the
selection order visits each column once. Its closure is a simple cycle when there are at
least three columns. Selecting exactly the internal edges of two-column visits in one runs
hits the target with carries zero. -/
theorem visits_solution (q h : Nat) :
    (order (subVerts [] h) (dup (euler q [] h))).Perm
        (List.range (bits (subVerts [] h) (dup (euler q [] h))).length) ∧
    (pairSel (fun v => decide ((subVerts [] h).idxOf v % 2 = 1)) (euler q [] h)).length =
        (order (subVerts [] h) (dup (euler q [] h))).length ∧
    cycleSum (order (subVerts [] h) (dup (euler q [] h)))
        (pairSel (fun v => decide ((subVerts [] h).idxOf v % 2 = 1)) (euler q [] h)) =
      binaryValue (bits (subVerts [] h) (dup (euler q [] h))) :=
  ⟨order_cycle _ _ (subVerts_nodup h [])
      (fun x hx => departures_sub q h x ((mem_dup x _).mp hx)),
    dup_solution _ _ (subVerts_nodup h []) (departures_sub q h)⟩

/-- **The example of Note 07.** For `h = 9` and `q = 1` the satisfiable instance has 1,023 runs
and 4,088 columns; its tree width is 8, and every linear order of its runs has width at
least 11. -/
theorem height_nine :
    (subVerts [] 9).length = 1023 ∧ (dup (euler 1 [] 9)).length = 4088 ∧
    treeWidth (runGraph (subVerts [] 9) (dup (euler 1 [] 9)))
        (mapTree (subVerts [] 9).idxOf (group [] 9)) = 8 ∧
    (∀ order : List Nat, (∀ i ∈ order, i < 1023) → (∀ i, i < 1023 → i ∈ order) →
      11 ≤ linearWidth (runGraph (subVerts [] 9) (dup (euler 1 [] 9))) order) := by
  have hr : (subVerts [] 9).length = 1023 := by
    have := length_subVerts 9 []
    omega
  have he : (subEdges [] 9).length = 1022 := by
    have := length_subEdges 9 []
    omega
  obtain ⟨hw, -, hl⟩ := quotient_widths 9 1 _ (visits_quotient 9 1 (by decide) (by decide))
    (by decide)
  refine ⟨hr, ?_, hw, fun order hlt hall => ?_⟩
  · rw [length_dup, length_euler 1 (by decide) 9 [], he]
  · exact hl order (fun i hi => hr ▸ hlt i hi) (fun i hi => hall i (hr ▸ hi))

end SeparationInstance
end OpenNotebook
