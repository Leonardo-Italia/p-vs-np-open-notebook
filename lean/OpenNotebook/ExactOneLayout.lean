import OpenNotebook.SwitchRelations

set_option autoImplicit false
set_option warningAsError true

/-!
# A passive Exact-One segment, a two-position guard and the anchored layout (Note 06)

The Note 06 section *A five-column passive Exact-One segment and a two-position guard*, at the
level of the degree words that the prescribed carry profile requires, in the path and cycle
model of `IsolatedModel`.

* `segment_outputs`, `segment_iff`, `acceptance`, `segment_unique`: between zero edge bits the
  segment `(1-x, 1, 1-y, 1, 1-z)` has the successive outputs `1-x, x, 1-x-y, x+y, 1-x-y-z`,
  accepts exactly the one-hot inputs, and has a unique witness.
* `guard_early`, `guard_late`, `guard_iff`: the guard `(P, F, 1, L, 1)` of a rising zero run
  with `n ≥ 3` slots accepts a switch at slot `s` exactly when `s = 1` or `s = n`, with the
  outgoing bits `(1,1,0,1,0)` and `(0,0,1,1,0)`; this holds for every `n`, so independently of the
  occurrence count.
* `anchored_iff`, `anchored_count`: a cycle of segments each preceded by an anchor of degree zero
  has a selection exactly when every segment accepts between zero edge bits, and then exactly one.
* `layout_iff`, `layout_count_le`, `encode_iff`, `encode_decode`, `layout_length`: the single-cycle
  layout of `m` guards and the clause segments has a selection exactly when every switch is at
  `F` or `L` and the decoded assignment satisfies every clause with exactly one true literal;
  the selection is then unique, switch vectors and assignments correspond, and the layout has
  `6(m+h)` columns.

The numerical instance itself (column indices, bit order, the cycle as a permutation and the run
boundary carries) is not constructed here: the theorems concern the degree words it requires.
-/

namespace OpenNotebook
namespace ExactOneLayout

open SwitchRelations (intOutputs)

/-! ## The clause segment -/

/-- The five degrees `(1-x, 1, 1-y, 1, 1-z)` of a clause segment. -/
def segment (x y z : Bool) : List Nat := [1 - x.toNat, 1, 1 - y.toNat, 1, 1 - z.toNat]

/-- Starting from zero, the successive outgoing values. -/
theorem segment_outputs (x y z : Bool) :
    intOutputs (segment x y z) 0 =
      [1 - (x.toNat : Int), (x.toNat : Int), 1 - (x.toNat : Int) - y.toNat,
        (x.toNat : Int) + y.toNat, 1 - (x.toNat : Int) - y.toNat - z.toNat] := by
  cases x <;> cases y <;> cases z <;> rfl

/-- **Exact one.** Between zero edge bits the segment accepts exactly the one-hot inputs. -/
theorem segment_iff (x y z : Bool) :
    PathSelection (segment x y z) 0 (some 0) ↔ x.toNat + y.toNat + z.toNat = 1 := by
  cases x <;> cases y <;> cases z <;> decide

/-- The acceptance bits of the eight inputs in lexicographic order. -/
theorem acceptance :
    [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
      (true, false, false), (true, false, true), (true, true, false), (true, true, true)].map
      (fun t : Bool × Bool × Bool => decide (PathSelection (segment t.1 t.2.1 t.2.2) 0 (some 0))) =
      [false, true, true, false, true, false, false, false] := by
  decide

/-- The witness of an accepting input is unique. -/
theorem segment_unique (x y z : Bool) (edges edges' : List Nat)
    (h : edges.head? = some 0 ∧ PathEdges (segment x y z) edges (some 0))
    (h' : edges'.head? = some 0 ∧ PathEdges (segment x y z) edges' (some 0)) : edges = edges' :=
  pathEdges_unique h.2 h'.2 (by rw [h.1, h'.1])

/-! ## The guard -/

/-- The degree of the one-based slot `i` of a rising zero run with its switch at slot `s`:
zero before the switch, two at it and one after it. -/
def slotDegree (s i : Nat) : Nat := if i < s then 0 else if i = s then 2 else 1

/-- The guard `(P, F, 1, L, 1)` of a variable run with `n` slots, where `F` is slot 1, `P` slot 2
and `L` slot `n`; the two numerical entries are constant-degree-one fillers. -/
def guard (n s : Nat) : List Nat := [slotDegree s 2, slotDegree s 1, 1, slotDegree s n, 1]

/-- An early switch gives the degrees `(1,2,1,1,1)`. -/
theorem guard_early (n : Nat) (hn : 3 ≤ n) : guard n 1 = [1, 2, 1, 1, 1] := by
  have h1 : ¬ n < 1 := by omega
  have h2 : n ≠ 1 := by omega
  simp [guard, slotDegree, h1, h2]

/-- A late switch gives the degrees `(0,0,1,2,1)`. -/
theorem guard_late (n : Nat) (hn : 3 ≤ n) : guard n n = [0, 0, 1, 2, 1] := by
  have h1 : 2 < n := by omega
  have h2 : 1 < n := by omega
  simp [guard, slotDegree, h1, h2]

/-- The outgoing bits `(1,1,0,1,0)` of an early switch, after the entering zero. -/
theorem guard_early_edges : PathEdges [1, 2, 1, 1, 1] [0, 1, 1, 0, 1, 0] (some 0) := by
  simp [PathEdges]

/-- The outgoing bits `(0,0,1,1,0)` of a late switch, after the entering zero. -/
theorem guard_late_edges : PathEdges [0, 0, 1, 2, 1] [0, 0, 0, 1, 1, 0] (some 0) := by
  simp [PathEdges]

/-- At a strictly interior switch `F` has degree zero and `L` degree one. -/
theorem guard_interior (n s : Nat) (h1 : 1 < s) (hn : s < n) :
    guard n s = [slotDegree s 2, 0, 1, 1, 1] := by
  have a : ¬ n < s := by omega
  have b : n ≠ s := by omega
  simp [guard, slotDegree, h1, a, b]

/-- **The guard enforces the two positions.** -/
theorem guard_iff (n s : Nat) (hn : 3 ≤ n) (h1 : 1 ≤ s) (hs : s ≤ n) :
    PathSelection (guard n s) 0 (some 0) ↔ s = 1 ∨ s = n := by
  by_cases e1 : s = 1
  · subst e1
    rw [guard_early n hn]
    exact ⟨fun _ => Or.inl rfl, fun _ => by decide⟩
  · by_cases en : s = n
    · subst en
      rw [guard_late s hn]
      exact ⟨fun _ => Or.inr rfl, fun _ => by decide⟩
    · rw [guard_interior n s (by omega) (by omega)]
      constructor
      · rintro ⟨_, x, hx, _, tail⟩
        have : PathSelection [0, 1, 1, 1] x (some 0) := tail
        rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
        · exact absurd this (by decide)
        · exact absurd this (by decide)
      · rintro (h | h)
        · exact absurd h e1
        · exact absurd h en

/-- Every occurrence port has degree `1 - x` when the switch is at `F` (false) or `L` (true). -/
theorem port_degree (n s p : Nat) (hn : 3 ≤ n) (hs : s = 1 ∨ s = n) (hp : 2 < p) (hpn : p < n) :
    slotDegree s p = 1 - (decide (s = n)).toNat := by
  rcases hs with rfl | rfl
  · have a : ¬ p < 1 := by omega
    have b : p ≠ 1 := by omega
    have c : (1 = n) = False := by
      apply propext; constructor
      · intro h; omega
      · intro h; exact h.elim
    simp [slotDegree, a, b, c]
  · simp [slotDegree, hpn]

/-! ## Anchored cycles -/

theorem anchored_path (blocks : List (List Nat)) (x : Nat) :
    PathSelection (blocks.flatMap (fun b => 0 :: b)) x (some 0) ↔
      x = 0 ∧ ∀ b ∈ blocks, PathSelection b 0 (some 0) := by
  induction blocks generalizing x with
  | nil =>
    simp only [List.flatMap_nil, PathSelection, List.not_mem_nil, false_implies, implies_true,
      and_true]
    constructor
    · rintro ⟨_, h⟩
      exact h 0 rfl
    · rintro rfl
      exact ⟨by decide, fun b hb => Option.some.inj hb⟩
  | cons b bs ih =>
    rw [List.flatMap_cons, List.cons_append]
    constructor
    · rintro ⟨_, y, _, sum, tail⟩
      have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      subst hx0
      subst hy0
      obtain ⟨z, hb, hrest⟩ := (pathSelection_append b _ 0 (some 0)).mp tail
      obtain ⟨hz, hall⟩ := (ih z).mp hrest
      subst hz
      refine ⟨rfl, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hb
      · exact hall c hc
    · rintro ⟨rfl, hall⟩
      refine ⟨by decide, 0, by decide, rfl, ?_⟩
      exact (pathSelection_append b _ 0 (some 0)).mpr
        ⟨0, hall b (by simp), (ih 0).mpr ⟨rfl, fun c hc => hall c (List.mem_cons_of_mem b hc)⟩⟩

/-- No selection enters an anchored cycle with bit one. -/
theorem anchored_not_one (b : List Nat) (bs : List (List Nat)) :
    ¬ PathSelection ((b :: bs).flatMap (fun b => 0 :: b)) 1 (some 1) := by
  rw [List.flatMap_cons, List.cons_append]
  rintro ⟨_, y, _, sum, _⟩
  omega

/-- **Anchors separate the segments.** -/
theorem anchored_iff (blocks : List (List Nat)) (hne : blocks ≠ []) :
    CycleSelection (blocks.flatMap (fun b => 0 :: b)) ↔ ∀ b ∈ blocks, PathSelection b 0 (some 0) := by
  cases blocks with
  | nil => exact absurd rfl hne
  | cons b bs =>
    rw [cycleSelection_iff_seeds]
    constructor
    · rintro (h | h)
      · exact ((anchored_path _ 0).mp h).2
      · exact absurd h (anchored_not_one b bs)
    · intro h
      exact Or.inl ((anchored_path _ 0).mpr ⟨rfl, h⟩)

/-- An anchored cycle has exactly one selection when every segment accepts, and none otherwise. -/
theorem anchored_count (blocks : List (List Nat)) (hne : blocks ≠ []) :
    cycleCount (blocks.flatMap (fun b => 0 :: b)) =
      if ∀ b ∈ blocks, PathSelection b 0 (some 0) then 1 else 0 := by
  cases blocks with
  | nil => exact absurd rfl hne
  | cons b bs =>
    unfold cycleCount
    have h1 := anchored_not_one b bs
    by_cases hall : ∀ c ∈ b :: bs, PathSelection c 0 (some 0)
    · have h0 := (anchored_path (b :: bs) 0).mpr ⟨rfl, hall⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_left_of_eq_true _ _ (eq_true hall)]
    · have h0 : ¬ PathSelection ((b :: bs).flatMap (fun b => 0 :: b)) 0 (some 0) :=
        fun h => hall ((anchored_path _ 0).mp h).2
      rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false hall)]

/-! ## The single-cycle layout -/

/-- A literal occurrence: its variable and the one-based slot of its port in the variable's run. -/
structure Port where
  var : Nat
  slot : Nat

/-- A positive clause on three occurrence ports. -/
abbrev Clause := Port × Port × Port

/-- The clause segment read from the switch positions. -/
def clauseWord (s : Nat → Nat) (c : Clause) : List Nat :=
  [slotDegree (s c.1.var) c.1.slot, 1, slotDegree (s c.2.1.var) c.2.1.slot, 1,
    slotDegree (s c.2.2.var) c.2.2.slot]

/-- The segments in traversal order: the `m` guards, then the clause segments. -/
def blocks (m : Nat) (n s : Nat → Nat) (clauses : List Clause) : List (List Nat) :=
  (List.range m).map (fun i => guard (n i) (s i)) ++ clauses.map (clauseWord s)

/-- The degree word of the layout: each segment preceded by an anchor. -/
def layout (m : Nat) (n s : Nat → Nat) (clauses : List Clause) : List Nat :=
  (blocks m n s clauses).flatMap (fun b => 0 :: b)

/-- Each run has the slots `F, P`, its ports and `L`; every port lies strictly between `P` and `L`
of its variable's run. -/
def WellFormed (m : Nat) (n : Nat → Nat) (clauses : List Clause) : Prop :=
  (∀ i, i < m → 3 ≤ n i) ∧
    ∀ c ∈ clauses, ∀ q ∈ [c.1, c.2.1, c.2.2], q.var < m ∧ 2 < q.slot ∧ q.slot < n q.var

/-- The decoded assignment: a variable is true when its switch is at `L`. -/
def decode (n s : Nat → Nat) (i : Nat) : Bool := decide (s i = n i)

/-- The switch of an assignment: `F` for false and `L` for true. -/
def encode (n : Nat → Nat) (x : Nat → Bool) (i : Nat) : Nat := if x i then n i else 1

/-- A clause with exactly one true literal. -/
def ExactOne (x : Nat → Bool) (c : Clause) : Prop :=
  (x c.1.var).toNat + (x c.2.1.var).toNat + (x c.2.2.var).toNat = 1

theorem blocks_ne (m : Nat) (n s : Nat → Nat) (clauses : List Clause) (hne : 0 < m + clauses.length) :
    blocks m n s clauses ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [blocks, List.length_append, List.length_map, List.length_range, List.length_nil] at this
  omega

theorem clauseWord_eq (m : Nat) (n s : Nat → Nat) (clauses : List Clause) (wf : WellFormed m n clauses)
    (ends : ∀ i, i < m → s i = 1 ∨ s i = n i) (c : Clause) (hc : c ∈ clauses) :
    clauseWord s c = segment (decode n s c.1.var) (decode n s c.2.1.var) (decode n s c.2.2.var) := by
  have port : ∀ q ∈ [c.1, c.2.1, c.2.2], slotDegree (s q.var) q.slot = 1 - (decode n s q.var).toNat := by
    intro q hq
    obtain ⟨hv, hp, hpn⟩ := wf.2 c hc q hq
    exact port_degree (n q.var) (s q.var) q.slot (wf.1 _ hv) (ends _ hv) hp hpn
  simp only [clauseWord, segment]
  rw [port c.1 (by simp), port c.2.1 (by simp), port c.2.2 (by simp)]

/-- **The layout decides Positive Exact-One 3-SAT under the prescribed profile.** -/
theorem layout_iff (m : Nat) (n s : Nat → Nat) (clauses : List Clause) (wf : WellFormed m n clauses)
    (hs : ∀ i, i < m → 1 ≤ s i ∧ s i ≤ n i) (hne : 0 < m + clauses.length) :
    CycleSelection (layout m n s clauses) ↔
      (∀ i, i < m → s i = 1 ∨ s i = n i) ∧ ∀ c ∈ clauses, ExactOne (decode n s) c := by
  unfold layout
  rw [anchored_iff _ (blocks_ne m n s clauses hne)]
  have guards : (∀ i, i < m → PathSelection (guard (n i) (s i)) 0 (some 0)) ↔
      ∀ i, i < m → s i = 1 ∨ s i = n i := by
    constructor
    · intro h i hi
      exact (guard_iff (n i) (s i) (wf.1 i hi) (hs i hi).1 (hs i hi).2).mp (h i hi)
    · intro h i hi
      exact (guard_iff (n i) (s i) (wf.1 i hi) (hs i hi).1 (hs i hi).2).mpr (h i hi)
  constructor
  · intro h
    have g : ∀ i, i < m → s i = 1 ∨ s i = n i := guards.mp (fun i hi =>
      h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
    refine ⟨g, fun c hc => ?_⟩
    have := h _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
    rw [clauseWord_eq m n s clauses wf g c hc, segment_iff] at this
    exact this
  · rintro ⟨g, hcl⟩ b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      exact guards.mpr g i (List.mem_range.mp hi)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      rw [clauseWord_eq m n s clauses wf g c hc, segment_iff]
      exact hcl c hc

/-- The selection of the layout is unique when it exists. -/
theorem layout_count_le (m : Nat) (n s : Nat → Nat) (clauses : List Clause) (hne : 0 < m + clauses.length) :
    cycleCount (layout m n s clauses) ≤ 1 := by
  unfold layout
  rw [anchored_count _ (blocks_ne m n s clauses hne)]
  split <;> omega

/-- The encoded switches of an assignment: the layout has a selection exactly when the
assignment satisfies every clause with exactly one true literal. -/
theorem encode_iff (m : Nat) (n : Nat → Nat) (clauses : List Clause) (wf : WellFormed m n clauses)
    (hne : 0 < m + clauses.length) (x : Nat → Bool) :
    CycleSelection (layout m n (encode n x) clauses) ↔ ∀ c ∈ clauses, ExactOne x c := by
  have dec : ∀ i, i < m → decode n (encode n x) i = x i := by
    intro i hi
    have h3 := wf.1 i hi
    unfold decode encode
    cases x i
    · have : ¬ (1 = n i) := by omega
      simp [this]
    · simp
  rw [layout_iff m n (encode n x) clauses wf]
  · constructor
    · rintro ⟨_, h⟩ c hc
      have := h c hc
      unfold ExactOne at this ⊢
      rw [dec _ (wf.2 c hc c.1 (by simp)).1, dec _ (wf.2 c hc c.2.1 (by simp)).1,
        dec _ (wf.2 c hc c.2.2 (by simp)).1] at this
      exact this
    · intro h
      refine ⟨fun i _ => ?_, fun c hc => ?_⟩
      · unfold encode
        cases x i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have := h c hc
        unfold ExactOne at this ⊢
        rw [dec _ (wf.2 c hc c.1 (by simp)).1, dec _ (wf.2 c hc c.2.1 (by simp)).1,
          dec _ (wf.2 c hc c.2.2 (by simp)).1]
        exact this
  · intro i hi
    have := wf.1 i hi
    unfold encode
    cases x i <;> simp <;> omega
  · exact hne

/-- Switches at `F` or `L` are the encoding of their decoded assignment. -/
theorem encode_decode (m : Nat) (n s : Nat → Nat) (ends : ∀ i, i < m → s i = 1 ∨ s i = n i) :
    ∀ i, i < m → encode n (decode n s) i = s i := by
  intro i hi
  unfold encode decode
  by_cases h : s i = n i
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases ends i hi with e | e
    · exact e.symm
    · exact absurd e h

theorem anchored_length (bs : List (List Nat)) (h : ∀ b ∈ bs, b.length = 5) :
    (bs.flatMap (fun b => 0 :: b)).length = 6 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, h b (by simp),
      ih (fun c hc => h c (List.mem_cons_of_mem b hc)), List.length_cons]
    omega

/-- The layout has `6(m+h)` columns. -/
theorem layout_length (m : Nat) (n s : Nat → Nat) (clauses : List Clause) :
    (layout m n s clauses).length = 6 * (m + clauses.length) := by
  unfold layout
  rw [anchored_length]
  · simp [blocks]
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      rfl
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      rfl

end ExactOneLayout
end OpenNotebook
