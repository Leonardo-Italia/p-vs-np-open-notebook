import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# Tree width against linear width (Note 07)

A multigraph is a list of wires, parallel wires repeated. For a set `S` of vertices, `cut E S`
counts the wires with exactly one end in `S`. The width of a linear order is its largest prefix
cut. The width of a rooted binary tree whose leaves are the vertices is its largest cut at a
node, leaves and root included.

* `caterpillar_width`: the caterpillar tree on the prefixes of an order has width at most twice
  the width of the order, so `W_* ≤ 2 L_*`.
* `heavyOrder_width`: visiting the child with more leaves first gives an order of width at most
  `W ⌊log₂ r⌋` for a tree of width `W` with `r ≥ 2` leaves, so `L_* ≤ W_* ⌊log₂ r⌋`.

The statements hold for every multigraph, in particular for the run graph of the note.
-/

namespace OpenNotebook

namespace RunTrees

variable {V : Type} [DecidableEq V]

/-! ## Cuts -/

/-- A wire with exactly one end in `S`. -/
def Crosses (S : List V) (e : V × V) : Bool := decide (e.1 ∈ S) != decide (e.2 ∈ S)

/-- The number of wires with exactly one end in `S`. -/
def cut (E : List (V × V)) (S : List V) : Nat := E.countP (Crosses S)

theorem crosses_iff (S : List V) (e : V × V) : Crosses S e = true ↔ ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
  unfold Crosses
  by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [h1, h2]

theorem cut_congr (E : List (V × V)) (S S' : List V) (h : ∀ x, x ∈ S ↔ x ∈ S') :
    cut E S = cut E S' := by
  unfold cut
  apply List.countP_congr
  intro e _
  rw [crosses_iff, crosses_iff, h e.1, h e.2]

omit [DecidableEq V] in
theorem countP_le_add {α : Type} (l : List α) (p q r : α → Bool)
    (h : ∀ x, x ∈ l → p x = true → q x = true ∨ r x = true) :
    l.countP p ≤ l.countP q + l.countP r := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> simp_all <;> omega

omit [DecidableEq V] in
theorem countP_le_sum {α β : Type} (l : List α) (p : α → Bool) (parts : List β)
    (q : β → α → Bool) (h : ∀ x, x ∈ l → p x = true → ∃ s, s ∈ parts ∧ q s x = true) :
    l.countP p ≤ (parts.map (fun s => l.countP (q s))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have rest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.countP_cons]
    rw [sum_map_add_nat]
    by_cases hp : p a = true
    · obtain ⟨s, hs, hqs⟩ := h a List.mem_cons_self hp
      have one : 1 ≤ (parts.map (fun s => if q s a = true then 1 else 0)).sum := by
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hs
        simp [hqs, List.sum_append]
        omega
      simp only [hp, ↓reduceIte]
      omega
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      omega

/-- A single vertex not in `P`: each of its crossing wires crosses the cut just before it or
just after it. -/
theorem cut_singleton_le (E : List (V × V)) (P : List V) (v : V) (hv : v ∉ P) :
    cut E [v] ≤ cut E P + cut E (P ++ [v]) := by
  apply countP_le_add
  intro e _ h
  obtain ⟨a, b⟩ := e
  rw [crosses_iff] at h
  rw [crosses_iff, crosses_iff]
  simp only [List.mem_singleton, List.mem_append] at h ⊢
  by_cases ha : a = v <;> by_cases hb : b = v <;> by_cases haP : a ∈ P <;>
    by_cases hbP : b ∈ P <;> simp_all

/-! ## Largest elements -/

def maxList : List Nat → Nat := List.foldr max 0

theorem le_maxList {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ maxList l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [maxList, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maxList_le {l : List Nat} {c : Nat} (h : ∀ x, x ∈ l → x ≤ c) : maxList l ≤ c := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    simp only [maxList, List.foldr_cons] at ih ⊢
    exact Nat.max_le.mpr ⟨h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

/-! ## Linear orders -/

/-- The width of a linear order: its largest prefix cut. -/
def linearWidth (E : List (V × V)) (order : List V) : Nat :=
  maxList ((List.range (order.length + 1)).map (fun k => cut E (order.take k)))

theorem cut_take_le (E : List (V × V)) (order : List V) (k : Nat) :
    cut E (order.take k) ≤ linearWidth E order := by
  by_cases hk : k ≤ order.length
  · exact le_maxList (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
  · rw [List.take_of_length_le (by omega)]
    have h : cut E (order.take order.length) ≤ linearWidth E order :=
      le_maxList (List.mem_map.mpr ⟨order.length, List.mem_range.mpr (Nat.lt_succ_self _), rfl⟩)
    rw [List.take_length] at h
    exact h

theorem cut_prefix_le (E : List (V × V)) (order P : List V) (h : P <+: order) :
    cut E P ≤ linearWidth E order := by
  rw [List.prefix_iff_eq_take.mp h]
  exact cut_take_le E order _

theorem linearWidth_le (E : List (V × V)) (order : List V) (c : Nat)
    (h : ∀ k, k ≤ order.length → cut E (order.take k) ≤ c) : linearWidth E order ≤ c := by
  apply maxList_le
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  exact h k (by have := List.mem_range.mp hk; omega)

/-! ## Binary trees -/

inductive BTree (V : Type) where
  | leaf (v : V)
  | node (a b : BTree V)

open BTree

omit [DecidableEq V] in
/-- The leaves in left-to-right order. -/
def leaves : BTree V → List V
  | leaf v => [v]
  | node a b => leaves a ++ leaves b

omit [DecidableEq V] in
/-- All nodes of a tree, as subtrees. -/
def subtrees : BTree V → List (BTree V)
  | leaf v => [leaf v]
  | node a b => node a b :: (subtrees a ++ subtrees b)

/-- The width of a tree: its largest cut at a node. -/
def treeWidth (E : List (V × V)) : BTree V → Nat
  | leaf v => cut E [v]
  | node a b => max (cut E (leaves a ++ leaves b)) (max (treeWidth E a) (treeWidth E b))

omit [DecidableEq V] in
theorem leaves_pos (t : BTree V) : 0 < (leaves t).length := by
  induction t with
  | leaf v => simp [leaves]
  | node a b iha _ => simp only [leaves, List.length_append]; omega

omit [DecidableEq V] in
theorem self_mem_subtrees (t : BTree V) : t ∈ subtrees t := by
  cases t <;> simp [subtrees]

theorem cut_le_treeWidth (E : List (V × V)) (t s : BTree V) (hs : s ∈ subtrees t) :
    cut E (leaves s) ≤ treeWidth E t := by
  induction t with
  | leaf v =>
    simp only [subtrees, List.mem_singleton] at hs
    subst hs
    exact Nat.le_refl _
  | node a b iha ihb =>
    simp only [subtrees, List.mem_cons, List.mem_append] at hs
    simp only [treeWidth]
    rcases hs with rfl | hs | hs
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (iha hs) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · exact Nat.le_trans (ihb hs) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-! ## From an order to a tree -/

omit [DecidableEq V] in
/-- The caterpillar on the prefixes: `caterpillar first l` has leaves `first :: l.reverse`. -/
def caterpillar (first : V) : List V → BTree V
  | [] => leaf first
  | v :: rest => node (caterpillar first rest) (leaf v)

omit [DecidableEq V] in
theorem leaves_caterpillar (first : V) (l : List V) :
    leaves (caterpillar first l) = first :: l.reverse := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [caterpillar, leaves, ih]

theorem caterpillar_width_aux (E : List (V × V)) (order : List V) (hnd : order.Nodup) (first : V)
    (l : List V) (hpre : first :: l.reverse <+: order) :
    treeWidth E (caterpillar first l) ≤ 2 * linearWidth E order := by
  induction l with
  | nil =>
    have := cut_prefix_le E order [first] hpre
    simp only [caterpillar, treeWidth]
    omega
  | cons v l ih =>
    simp only [List.reverse_cons] at hpre
    have hpre' : first :: l.reverse <+: order :=
      List.IsPrefix.trans (List.prefix_append _ _) (by simpa using hpre)
    have inner := ih hpre'
    have whole := cut_prefix_le E order _ hpre
    have before := cut_prefix_le E order _ hpre'
    have hv : v ∉ first :: l.reverse := by
      have nd := (List.IsPrefix.sublist hpre).nodup hnd
      rw [← List.cons_append, List.nodup_append] at nd
      intro m
      exact nd.2.2 v m v List.mem_cons_self rfl
    have single := cut_singleton_le E (first :: l.reverse) v hv
    simp only [caterpillar, treeWidth, leaves_caterpillar, leaves, List.cons_append] at whole single ⊢
    have : cut E [v] ≤ 2 * linearWidth E order := by omega
    exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨inner, this⟩⟩

/-- **`W_* ≤ 2 L_*`.** The caterpillar of an order without repetitions has the order as its
leaves and width at most twice the width of the order. -/
theorem caterpillar_width (E : List (V × V)) (first : V) (rest : List V)
    (hnd : (first :: rest).Nodup) :
    leaves (caterpillar first rest.reverse) = first :: rest ∧
      treeWidth E (caterpillar first rest.reverse) ≤ 2 * linearWidth E (first :: rest) := by
  refine ⟨by simp [leaves_caterpillar], ?_⟩
  apply caterpillar_width_aux E _ hnd
  simp

/-! ## From a tree to an order -/

omit [DecidableEq V] in
/-- Visit the child with more leaves first. -/
def heavyOrder : BTree V → List V
  | leaf v => [v]
  | node a b =>
      if (leaves b).length ≤ (leaves a).length then heavyOrder a ++ heavyOrder b
      else heavyOrder b ++ heavyOrder a

omit [DecidableEq V] in
theorem heavyOrder_perm (t : BTree V) : (heavyOrder t).Perm (leaves t) := by
  induction t with
  | leaf v => exact List.Perm.refl _
  | node a b iha ihb =>
    simp only [heavyOrder, leaves]
    split
    · exact iha.append ihb
    · exact (ihb.append iha).trans List.perm_append_comm

omit [DecidableEq V] in
theorem heavyOrder_length (t : BTree V) : (heavyOrder t).length = (leaves t).length :=
  (heavyOrder_perm t).length_eq

omit [DecidableEq V] in
theorem mem_subtrees_trans {s t u : BTree V} (hs : s ∈ subtrees t) (ht : t ∈ subtrees u) :
    s ∈ subtrees u := by
  induction u with
  | leaf v =>
    simp only [subtrees, List.mem_singleton] at ht
    subst ht
    exact hs
  | node a b iha ihb =>
    simp only [subtrees, List.mem_cons, List.mem_append] at ht ⊢
    rcases ht with rfl | ht | ht
    · simpa [subtrees] using hs
    · exact Or.inr (Or.inl (iha ht))
    · exact Or.inr (Or.inr (ihb ht))

/-- A prefix decomposition: the first `k` vertices of a heavy-first order. -/
def PrefixParts (t : BTree V) (k : Nat) (parts : List (BTree V)) : Prop :=
  (∀ s, s ∈ parts → s ∈ subtrees t) ∧ 2 ^ parts.length ≤ (leaves t).length ∧
    ∀ x, x ∈ (heavyOrder t).take k ↔ ∃ s, s ∈ parts ∧ x ∈ leaves s

omit [DecidableEq V] in
theorem prefixParts_node (a b : BTree V) (t : BTree V) (ht : ∀ s, s ∈ subtrees a → s ∈ subtrees t)
    (ht' : ∀ s, s ∈ subtrees b → s ∈ subtrees t) (hsize : (leaves t).length = (leaves a).length + (leaves b).length)
    (horder : heavyOrder t = heavyOrder a ++ heavyOrder b) (hab : (leaves b).length ≤ (leaves a).length)
    (iha : ∀ k, k < (leaves a).length → ∃ parts, PrefixParts a k parts)
    (ihb : ∀ k, k < (leaves b).length → ∃ parts, PrefixParts b k parts)
    (k : Nat) (hk : k < (leaves t).length) : ∃ parts, PrefixParts t k parts := by
  have la := heavyOrder_length a
  have pb := leaves_pos b
  by_cases hka : k < (leaves a).length
  · obtain ⟨parts, sub, pow, mem⟩ := iha k hka
    refine ⟨parts, fun s hs => ht s (sub s hs), by omega, ?_⟩
    intro x
    rw [horder, List.take_append_of_le_length (by omega)]
    exact mem x
  · by_cases hke : k = (leaves a).length
    · refine ⟨[a], fun s hs => ?_, by simp; omega, ?_⟩
      · rw [List.mem_singleton.mp hs]
        exact ht a (self_mem_subtrees a)
      · intro x
        rw [horder, List.take_append_of_le_length (by omega), hke, ← la, List.take_length]
        simp only [List.mem_singleton, exists_eq_left]
        exact (heavyOrder_perm a).mem_iff
    · obtain ⟨parts, sub, pow, mem⟩ := ihb (k - (leaves a).length) (by omega)
      refine ⟨a :: parts, fun s hs => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact ht s (self_mem_subtrees s)
        · exact ht' s (sub s hs)
      · rw [List.length_cons, Nat.pow_succ]
        omega
      · intro x
        rw [horder, List.take_append, List.take_of_length_le (by omega), List.mem_append, la, mem x,
          (heavyOrder_perm a).mem_iff]
        simp only [List.mem_cons, exists_eq_or_imp]

omit [DecidableEq V] in
/-- Every proper prefix of the heavy-first order is a union of at most `⌊log₂ r⌋` subtrees. -/
theorem prefix_parts (t : BTree V) (k : Nat) (hk : k < (leaves t).length) :
    ∃ parts, PrefixParts t k parts := by
  induction t generalizing k with
  | leaf v =>
    have hk0 : k = 0 := by
      have : (leaves (leaf v)).length = 1 := rfl
      omega
    subst hk0
    refine ⟨[], ?_⟩
    unfold PrefixParts
    refine ⟨(fun s hs => nomatch hs), by simp [leaves], ?_⟩
    simp
  | node a b iha ihb =>
    have sa : ∀ s, s ∈ subtrees a → s ∈ subtrees (node a b) :=
      fun s hs => by simp [subtrees, hs]
    have sb : ∀ s, s ∈ subtrees b → s ∈ subtrees (node a b) :=
      fun s hs => by simp [subtrees, hs]
    have hsize : (leaves (node a b)).length = (leaves a).length + (leaves b).length := by
      simp [leaves]
    by_cases hab : (leaves b).length ≤ (leaves a).length
    · exact prefixParts_node a b (node a b) sa sb hsize (by simp [heavyOrder, hab]) hab iha ihb k hk
    · exact prefixParts_node b a (node a b) sb sa (by omega)
        (by simp [heavyOrder, hab]) (by omega) ihb iha k hk

theorem cut_parts_le (E : List (V × V)) (t : BTree V) (S : List V) (parts : List (BTree V))
    (sub : ∀ s, s ∈ parts → s ∈ subtrees t) (mem : ∀ x, x ∈ S ↔ ∃ s, s ∈ parts ∧ x ∈ leaves s) :
    cut E S ≤ parts.length * treeWidth E t := by
  have bound := countP_le_sum E (Crosses S) parts (fun s => Crosses (leaves s)) (by
    intro e _ h
    rw [crosses_iff] at h
    by_cases h1 : e.1 ∈ S
    · have h2 : e.2 ∉ S := fun h2 => h ⟨fun _ => h2, fun _ => h1⟩
      obtain ⟨s, hs, hx⟩ := (mem e.1).mp h1
      refine ⟨s, hs, (crosses_iff _ _).mpr fun iff => h2 ((mem e.2).mpr ⟨s, hs, iff.mp hx⟩)⟩
    · have h2 : e.2 ∈ S := by
        apply Classical.byContradiction
        intro h2
        exact h ⟨fun h1' => absurd h1' h1, fun h2' => absurd h2' h2⟩
      obtain ⟨s, hs, hx⟩ := (mem e.2).mp h2
      refine ⟨s, hs, (crosses_iff _ _).mpr fun iff => h1 ((mem e.1).mpr ⟨s, hs, iff.mpr hx⟩)⟩)
  have each := sum_map_le_nat parts (fun s => E.countP (Crosses (leaves s))) (treeWidth E t)
    (fun s hs => cut_le_treeWidth E t s (sub s hs))
  unfold cut
  rw [Nat.mul_comm]
  omega

/-- **`L_* ≤ W_* ⌊log₂ r⌋`.** For a tree with `r ≥ 2` leaves, the heavy-first order lists the
leaves and has width at most the tree width times `⌊log₂ r⌋`. -/
theorem heavyOrder_width (E : List (V × V)) (t : BTree V) (hr : 2 ≤ (leaves t).length) :
    (heavyOrder t).Perm (leaves t) ∧
      linearWidth E (heavyOrder t) ≤ treeWidth E t * Nat.log2 (leaves t).length := by
  refine ⟨heavyOrder_perm t, ?_⟩
  have hlog : 1 ≤ Nat.log2 (leaves t).length := (Nat.le_log2 (by omega)).mpr (by simpa using hr)
  apply linearWidth_le
  intro k hk
  rw [heavyOrder_length] at hk
  by_cases hlt : k < (leaves t).length
  · obtain ⟨parts, sub, pow, mem⟩ := prefix_parts t k hlt
    have hc : parts.length ≤ Nat.log2 (leaves t).length := (Nat.le_log2 (by omega)).mpr pow
    have := cut_parts_le E t _ parts sub mem
    have := Nat.mul_le_mul_right (treeWidth E t) hc
    rw [Nat.mul_comm (treeWidth E t)]
    omega
  · have hfull : k = (heavyOrder t).length := by rw [heavyOrder_length]; omega
    rw [hfull, List.take_length, cut_congr E _ (leaves t) (fun x => (heavyOrder_perm t).mem_iff)]
    have := cut_le_treeWidth E t t (self_mem_subtrees t)
    have := Nat.mul_le_mul_left (treeWidth E t) hlog
    omega

end RunTrees

end OpenNotebook
