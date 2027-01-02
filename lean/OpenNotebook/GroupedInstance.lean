import OpenNotebook.SeparationFamily
import OpenNotebook.CarryProfiles

set_option autoImplicit false
set_option warningAsError true

/-!
# Grouping a labelled cycle into target runs

Infrastructure for constructions that make one bit column for every entry of a cyclic sequence
`D` of labels, group the columns of each label contiguously in bit order, with the groups in the
order of a list `P` of labels, and give successive groups alternating target bits. The selection
cycle visits the columns in the order of `D`.

* `order_perm`: the selection order is a permutation of the `|D|` columns. Closing the order
  gives a simple cycle if `|D| ≥ 3`.
* `runOf_col`: when every label occurs, the target runs are exactly the groups: the run of the
  column of an entry is the position of its label in `P`.
* `runGraph_cut`: the run graph of the instance (the selection wires between the runs of
  consecutive columns, closing edge included, and the carry path through the runs) has, at the
  set of runs of any set `S` of labels, the cut of the cyclic sequence plus that of the path
  through `P`.
-/

namespace OpenNotebook
namespace GroupedInstance

open RunTrees

variable {V : Type} [DecidableEq V]

/-! ## Occurrence ranks -/

/-- Increase the counter of `x`. -/
def bump (seen : V → Nat) (x : V) : V → Nat := fun y => if y = x then seen x + 1 else seen y

/-- Each entry with its occurrence rank, counting from `seen`. -/
def circ : List V → (V → Nat) → List (V × Nat)
  | [], _ => []
  | x :: rest, seen => (x, seen x) :: circ rest (bump seen x)

theorem mem_circ (D : List V) : ∀ (seen : V → Nat) (v : V) (t : Nat),
    (v, t) ∈ circ D seen ↔ seen v ≤ t ∧ t < seen v + D.count v := by
  induction D with
  | nil => intro seen v t; simp [circ]
  | cons x rest ih =>
    intro seen v t
    simp only [circ, List.mem_cons, Prod.mk.injEq, ih, bump, List.count_cons]
    by_cases h : v = x
    · subst h
      simp
      omega
    · simp [h, Ne.symm h]

theorem circ_nodup (D : List V) : ∀ (seen : V → Nat), (circ D seen).Nodup := by
  induction D with
  | nil => intro _; exact List.nodup_nil
  | cons x rest ih =>
    intro seen
    rw [circ, List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro hm
    have := ((mem_circ rest (bump seen x) x (seen x)).mp hm).1
    simp only [bump, ↓reduceIte] at this
    omega

theorem circ_fst (D : List V) : ∀ (seen : V → Nat), (circ D seen).map Prod.fst = D := by
  induction D with
  | nil => intro _; rfl
  | cons x rest ih => intro seen; simp [circ, ih]

/-! ## Columns -/

/-- The entries grouped by label, in the order of `P`. -/
def grouped (P D : List V) : List (V × Nat) :=
  P.flatMap (fun v => (List.range (D.count v)).map (fun t => (v, t)))

/-- The first column of the group of `v`. -/
def off (P D : List V) (v : V) : Nat := ((P.take (P.idxOf v)).map (fun u => D.count u)).sum

/-- The column of the `t`-th entry with label `v`. -/
def colOf (P D : List V) (p : V × Nat) : Nat := off P D p.1 + p.2

/-- The number of columns. -/
def size (P D : List V) : Nat := (P.map (fun u => D.count u)).sum

theorem mem_grouped (P D : List V) (v : V) (t : Nat) :
    (v, t) ∈ grouped P D ↔ v ∈ P ∧ t < D.count v := by
  simp [grouped]

theorem grouped_nodup (P D : List V) (hP : P.Nodup) : (grouped P D).Nodup := by
  unfold grouped
  induction P with
  | nil => exact List.nodup_nil
  | cons v P ih =>
    obtain ⟨hv, hP'⟩ := List.nodup_cons.mp hP
    rw [List.flatMap_cons, List.nodup_append]
    have hm : ((List.range (D.count v)).map (fun t => (v, t))).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      exact List.nodup_range.imp (fun hne heq => hne (by simpa using heq))
    refine ⟨hm, ih hP', ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨u, hu, hut⟩ := List.mem_flatMap.mp hb
    obtain ⟨_, _, e⟩ := List.mem_map.mp hut
    simp only [Prod.mk.injEq] at e
    exact hv (e.1 ▸ hu)

/-- Entries in circuit order and entries grouped by label are the same pairs. -/
theorem circ_perm (P D : List V) (hP : P.Nodup) (hD : ∀ x ∈ D, x ∈ P) :
    (circ D (fun _ => 0)).Perm (grouped P D) := by
  rw [List.perm_ext_iff_of_nodup (circ_nodup D _) (grouped_nodup P D hP)]
  rintro ⟨v, t⟩
  rw [mem_circ, mem_grouped]
  constructor
  · rintro ⟨_, ht⟩
    refine ⟨hD v (List.count_pos_iff.mp (by omega)), by omega⟩
  · rintro ⟨_, ht⟩
    exact ⟨Nat.zero_le _, by omega⟩

theorem off_cons_self (v : V) (P D : List V) : off (v :: P) D v = 0 := by
  simp [off]

theorem off_cons_of_ne (v u : V) (P D : List V) (h : u ≠ v) :
    off (v :: P) D u = D.count v + off P D u := by
  have : (v :: P).idxOf u = P.idxOf u + 1 := by
    rw [List.idxOf_cons, beq_false_of_ne (Ne.symm h)]
    rfl
  simp [off, this, List.take_succ_cons]

/-- The grouped columns are `0, 1, …, size - 1` in order. -/
theorem grouped_cols (P D : List V) (hP : P.Nodup) :
    (grouped P D).map (colOf P D) = List.range (size P D) := by
  induction P with
  | nil => rfl
  | cons v P ih =>
    obtain ⟨hv, hP'⟩ := List.nodup_cons.mp hP
    have hcol : ∀ p ∈ grouped P D, colOf (v :: P) D p = D.count v + colOf P D p := by
      rintro ⟨u, t⟩ hp
      have hu : u ∈ P := ((mem_grouped P D u t).mp hp).1
      have hne : u ≠ v := fun e => hv (e ▸ hu)
      simp only [colOf, off_cons_of_ne v u P D hne]
      omega
    unfold grouped at hcol ⊢
    rw [List.flatMap_cons, List.map_append, List.map_congr_left hcol]
    have h1 : ((List.range (D.count v)).map (fun t => (v, t))).map (colOf (v :: P) D) =
        List.range (D.count v) := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id (List.range (D.count v))]
      apply List.map_congr_left
      intro t _
      simp [colOf, off_cons_self]
    have h2 : (P.flatMap (fun v => (List.range (D.count v)).map (fun t => (v, t)))).map
        (fun p => D.count v + colOf P D p) =
        ((P.flatMap (fun v => (List.range (D.count v)).map (fun t => (v, t)))).map (colOf P D)).map
          (fun x => D.count v + x) := by
      rw [List.map_map]
      rfl
    rw [h1, h2]
    unfold grouped at ih
    rw [ih hP']
    simp only [size, List.map_cons, List.sum_cons]
    rw [List.range_add]

/-- The selection order: the column of each entry, in the order of `D`. -/
def order (P D : List V) : List Nat := (circ D (fun _ => 0)).map (colOf P D)

theorem length_order (P D : List V) : (order P D).length = D.length := by
  have := congrArg List.length (circ_fst D (fun _ => 0))
  simp only [List.length_map] at this
  simp [order, this]

theorem size_eq (P D : List V) (hP : P.Nodup) (hD : ∀ x ∈ D, x ∈ P) : size P D = D.length := by
  have h := (circ_perm P D hP hD).length_eq
  have h2 := congrArg List.length (grouped_cols P D hP)
  have h3 := congrArg List.length (circ_fst D (fun _ => 0))
  simp only [List.length_map, List.length_range] at h2 h3
  omega

/-- **One simple selection cycle.** The selection order is a permutation of the columns. -/
theorem order_perm (P D : List V) (hP : P.Nodup) (hD : ∀ x ∈ D, x ∈ P) :
    (order P D).Perm (List.range D.length) := by
  rw [← size_eq P D hP hD, ← grouped_cols P D hP]
  exact (circ_perm P D hP hD).map _

/-! ## Target bits and runs -/

/-- The target bits: the group of each label in turn, with alternating bits from `b`. -/
def gbits (D : List V) : List V → Bool → List Bool
  | [], _ => []
  | v :: P, b => List.replicate (D.count v) b ++ gbits D P (!b)

/-- The target bits of the instance, starting with zero. -/
def bits (P D : List V) : List Bool := gbits D P false

/-- The run of a column: the number of bit changes up to it. -/
def runOf (bits : List Bool) (c : Nat) : Nat := changes (bits.take (c + 1))

theorem changes_replicate (n : Nat) (b : Bool) : changes (List.replicate n b) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ, List.replicate_succ, changes_cons_cons, ← List.replicate_succ, ih]
      simp

theorem changes_replicate_append (n : Nat) (b y : Bool) (L : List Bool) :
    changes (List.replicate (n + 1) b ++ y :: L) = changes (y :: L) + if (b != y) = true then 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append,
      changes_cons_cons, ← List.cons_append, ← List.replicate_succ, ih]
    simp

theorem length_gbits (D : List V) : ∀ (P : List V) (b : Bool),
    (gbits D P b).length = size P D := by
  intro P
  induction P with
  | nil => intro _; rfl
  | cons v P ih => intro b; simp [gbits, ih, size]

theorem gbits_head (D : List V) (v : V) (P : List V) (b : Bool) (hv : 0 < D.count v) :
    ∃ L, gbits D (v :: P) b = b :: L := by
  obtain ⟨n, hn⟩ : ∃ n, D.count v = n + 1 := ⟨D.count v - 1, by omega⟩
  exact ⟨List.replicate n b ++ gbits D P (!b), by simp [gbits, hn, List.replicate_succ]⟩

/-- The group of a column. -/
def grp (D : List V) : List V → Nat → Nat
  | [], _ => 0
  | v :: P, c => if c < D.count v then 0 else grp D P (c - D.count v) + 1

/-- When every group is nonempty, the runs are the groups. -/
theorem runOf_gbits (D : List V) : ∀ (P : List V) (b : Bool) (c : Nat),
    (∀ v ∈ P, 0 < D.count v) → c < size P D → runOf (gbits D P b) c = grp D P c := by
  intro P
  induction P with
  | nil => intro b c _ hc; exact absurd hc (by simp [size])
  | cons v P ih =>
    intro b c hpos hc
    have hv := hpos v List.mem_cons_self
    unfold runOf
    by_cases h : c < D.count v
    · have : (gbits D (v :: P) b).take (c + 1) = List.replicate (c + 1) b := by
        simp only [gbits, List.take_append, List.take_replicate, List.length_replicate]
        have e1 : min (c + 1) (D.count v) = c + 1 := by omega
        have e2 : c + 1 - D.count v = 0 := by omega
        rw [e1, e2, List.take_zero, List.append_nil]
      rw [this, changes_replicate]
      simp [grp, h]
    · have hrest : c - D.count v < size P D := by
        simp only [size, List.map_cons, List.sum_cons] at hc
        unfold size
        omega
      obtain ⟨u, P', rfl⟩ : ∃ u P', P = u :: P' := by
        cases P with
        | nil => exact absurd hrest (by simp [size])
        | cons u P' => exact ⟨u, P', rfl⟩
      have hu := hpos u (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨L, hL⟩ := gbits_head D u P' (!b) hu
      obtain ⟨n, hn⟩ : ∃ n, D.count v = n + 1 := ⟨D.count v - 1, by omega⟩
      have htake : (gbits D (v :: u :: P') b).take (c + 1) =
          List.replicate (n + 1) b ++ (gbits D (u :: P') (!b)).take (c - D.count v + 1) := by
        rw [gbits, List.take_append, List.take_replicate, List.length_replicate, hn]
        have e1 : min (c + 1) (n + 1) = n + 1 := by omega
        have e2 : c + 1 - (n + 1) = c - (n + 1) + 1 := by omega
        rw [e1, e2]
      have hih := ih (!b) (c - D.count v) (fun w hw => hpos w (List.mem_cons_of_mem _ hw)) hrest
      unfold runOf at hih
      rw [htake, hL, List.take_succ_cons, changes_replicate_append, ← List.take_succ_cons, ← hL, hih]
      simp [grp, h]

theorem grp_colOf (D : List V) : ∀ (P : List V), P.Nodup → ∀ v ∈ P, ∀ t, t < D.count v →
    grp D P (colOf P D (v, t)) = P.idxOf v := by
  intro P
  induction P with
  | nil => intro _ v hv; exact absurd hv List.not_mem_nil
  | cons u P ih =>
    intro hP v hv t ht
    obtain ⟨hu, hP'⟩ := List.nodup_cons.mp hP
    by_cases e : v = u
    · subst e
      simp [grp, colOf, off_cons_self, ht]
    · have hvP : v ∈ P := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h e
        · exact h
      have hidx : (u :: P).idxOf v = P.idxOf v + 1 := by
        rw [List.idxOf_cons, beq_false_of_ne (Ne.symm e)]
        rfl
      have hc : colOf (u :: P) D (v, t) = D.count u + colOf P D (v, t) := by
        simp only [colOf, off_cons_of_ne u v P D e]
        omega
      have hge : ¬ colOf (u :: P) D (v, t) < D.count u := by omega
      rw [hidx, grp, ite_eq_right_of_eq_false _ _ (eq_false hge), hc, Nat.add_sub_cancel_left,
        ih hP' v hvP t ht]

theorem colOf_lt_size (P D : List V) (hP : P.Nodup) (v : V) (hv : v ∈ P) (t : Nat)
    (ht : t < D.count v) : colOf P D (v, t) < size P D := by
  have hm : colOf P D (v, t) ∈ (grouped P D).map (colOf P D) :=
    List.mem_map.mpr ⟨(v, t), (mem_grouped P D v t).mpr ⟨hv, ht⟩, rfl⟩
  rw [grouped_cols P D hP] at hm
  exact List.mem_range.mp hm

/-- **The runs are the groups.** When every label of `P` occurs in `D`, the target run of the
column of the `t`-th entry with label `v` is the position of `v` in `P`. -/
theorem runOf_col (P D : List V) (hP : P.Nodup) (hpos : ∀ v ∈ P, 0 < D.count v) (v : V)
    (hv : v ∈ P) (t : Nat) (ht : t < D.count v) :
    runOf (bits P D) (colOf P D (v, t)) = P.idxOf v := by
  unfold bits
  rw [runOf_gbits D P false _ hpos (colOf_lt_size P D hP v hv t ht), grp_colOf D P hP v hv t ht]

/-! ## The run graph -/

/-- The image of a graph under a map of its vertices. -/
def quot {α β : Type} (f : α → β) (E : List (α × α)) : List (β × β) :=
  E.map (fun e => (f e.1, f e.2))

theorem quot_append {α β : Type} (f : α → β) (E F : List (α × α)) :
    quot f (E ++ F) = quot f E ++ quot f F := List.map_append

theorem pathEdges_map {α β : Type} (f : α → β) :
    ∀ L : List α, pathEdges (L.map f) = quot f (pathEdges L)
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by
    have ih := pathEdges_map f (y :: l)
    show (f x, f y) :: pathEdges ((y :: l).map f) = ((x, y) :: pathEdges (y :: l)).map _
    rw [ih]
    rfl

theorem mem_pathEdges {α : Type} : ∀ (L : List α) (e : α × α), e ∈ pathEdges L → e.1 ∈ L ∧ e.2 ∈ L
  | [], e, h => by simp [pathEdges] at h
  | [_], e, h => by simp [pathEdges] at h
  | x :: y :: l, e, h => by
    simp only [pathEdges, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · have := mem_pathEdges (y :: l) e h
      exact ⟨List.mem_cons_of_mem _ this.1, List.mem_cons_of_mem _ this.2⟩

/-- A cut of an image graph is the cut of the graph at any set with the same membership at the
endpoints. -/
theorem cut_quot {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (E : List (α × α))
    (S : List α) (R : List β) (h : ∀ e ∈ E, (f e.1 ∈ R ↔ e.1 ∈ S) ∧ (f e.2 ∈ R ↔ e.2 ∈ S)) :
    cut (quot f E) R = cut E S := by
  unfold cut quot
  rw [List.countP_map]
  apply List.countP_congr
  intro e he
  simp only [Function.comp_def, crosses_iff]
  rw [(h e he).1, (h e he).2]

theorem idxOf_inj (P : List V) : ∀ (v w : V), v ∈ P → P.idxOf w = P.idxOf v → w = v := by
  induction P with
  | nil => intro v w hv; exact absurd hv List.not_mem_nil
  | cons x P ih =>
    intro v w hv e
    by_cases hxv : x = v
    · by_cases hxw : x = w
      · exact hxw.symm.trans hxv
      · subst hxv
        rw [List.idxOf_cons, List.idxOf_cons, beq_false_of_ne hxw, beq_self_eq_true] at e
        simp at e
    · have hvP : v ∈ P := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h.symm hxv
        · exact h
      by_cases hxw : x = w
      · subst hxw
        rw [List.idxOf_cons, List.idxOf_cons, beq_false_of_ne hxv, beq_self_eq_true] at e
        simp at e
      · rw [List.idxOf_cons, List.idxOf_cons, beq_false_of_ne hxv, beq_false_of_ne hxw] at e
        exact ih v w hvP (by simpa using e)

/-- A run lies in the set of runs of `S` exactly when its label lies in `S`. -/
theorem idxOf_mem_map (P S : List V) (v : V) (hv : v ∈ P) :
    P.idxOf v ∈ S.map P.idxOf ↔ v ∈ S := by
  constructor
  · intro h
    obtain ⟨w, hw, e⟩ := List.mem_map.mp h
    by_cases hwP : w ∈ P
    · exact idxOf_inj P v w hv e ▸ hw
    · have := List.idxOf_lt_length_of_mem hv
      rw [List.idxOf_eq_length hwP] at e
      omega
  · intro h
    exact List.mem_map.mpr ⟨v, h, rfl⟩

/-- Relabelling a graph on `P` by positions keeps all its cuts. -/
theorem cut_idx (P : List V) (L S : List V) (hL : ∀ x ∈ L, x ∈ P) :
    cut (pathEdges (L.map P.idxOf)) (S.map P.idxOf) = cut (pathEdges L) S := by
  rw [pathEdges_map]
  apply cut_quot
  intro e he
  have hm := mem_pathEdges L e he
  exact ⟨idxOf_mem_map P S _ (hL _ hm.1), idxOf_mem_map P S _ (hL _ hm.2)⟩

theorem changes_flatMap_rep {α : Type} (g : α → Bool) (n : α → Nat) :
    ∀ L : List α, (∀ v ∈ L, 0 < n v) →
      changes (L.flatMap (fun v => List.replicate (n v) (g v))) = changes (L.map g)
  | [], _ => rfl
  | [v], _ => by
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, changes_replicate]
    rfl
  | v :: w :: L, h => by
    obtain ⟨a, ha⟩ : ∃ a, n v = a + 1 := ⟨n v - 1, by have := h v List.mem_cons_self; omega⟩
    obtain ⟨b, hb⟩ : ∃ b, n w = b + 1 :=
      ⟨n w - 1, by have := h w (List.mem_cons_of_mem _ List.mem_cons_self); omega⟩
    have ih := changes_flatMap_rep g n (w :: L) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons, hb, List.replicate_succ, List.cons_append] at ih
    rw [List.flatMap_cons, List.flatMap_cons, ha, hb, List.replicate_succ (n := b),
      List.cons_append, changes_replicate_append, ih]
    rfl

/-- The selection wires: consecutive columns of the selection order, closing wire included. -/
def selWires (P D : List V) : List (Nat × Nat) := pathEdges (order P D ++ (order P D).take 1)

/-- The carry wires: consecutive columns in bit order. -/
def carryWires (P D : List V) : List (Nat × Nat) := pathEdges (List.range (size P D))

/-- The run graph: all wires of the instance, each column replaced by its target run. -/
def runGraph (P D : List V) : List (Nat × Nat) :=
  quot (runOf (bits P D)) (selWires P D ++ carryWires P D)

theorem grouped_fst (P D : List V) :
    (grouped P D).map Prod.fst = P.flatMap (fun v => List.replicate (D.count v) v) := by
  induction P with
  | nil => rfl
  | cons v P ih =>
    unfold grouped at ih ⊢
    rw [List.flatMap_cons, List.map_append, ih, List.flatMap_cons, List.map_map]
    simp [Function.comp_def, List.map_const']

/-- The selection wires pass to the steps of the cyclic sequence. -/
theorem sel_quot (P D : List V) (hP : P.Nodup) (hD : ∀ x ∈ D, x ∈ P)
    (hpos : ∀ v ∈ P, 0 < D.count v) :
    quot (runOf (bits P D)) (selWires P D) = pathEdges ((D ++ D.take 1).map P.idxOf) := by
  unfold selWires order
  rw [← List.map_take, ← List.map_append, ← pathEdges_map, List.map_map]
  have hC : ∀ p ∈ circ D (fun _ => 0) ++ (circ D (fun _ => 0)).take 1,
      (runOf (bits P D) ∘ colOf P D) p = (P.idxOf ∘ Prod.fst) p := by
    rintro ⟨v, t⟩ hp
    have hp' : (v, t) ∈ circ D (fun _ => 0) := by
      rcases List.mem_append.mp hp with hp | hp
      · exact hp
      · exact List.mem_of_mem_take hp
    have hm := (mem_circ D _ v t).mp hp'
    have hvD : v ∈ D := List.count_pos_iff.mp (by omega)
    exact runOf_col P D hP hpos v (hD v hvD) t (by omega)
  rw [List.map_congr_left hC, ← List.map_map, List.map_append, List.map_take, circ_fst]

/-- The carry wires pass to the path through the runs, with loops inside each run. -/
theorem carry_quot (P D : List V) (hP : P.Nodup) (hpos : ∀ v ∈ P, 0 < D.count v) :
    quot (runOf (bits P D)) (carryWires P D) =
      pathEdges ((P.flatMap (fun v => List.replicate (D.count v) v)).map P.idxOf) := by
  unfold carryWires
  rw [← pathEdges_map, ← grouped_cols P D hP, List.map_map]
  have hC : ∀ p ∈ grouped P D, (runOf (bits P D) ∘ colOf P D) p = (P.idxOf ∘ Prod.fst) p := by
    rintro ⟨v, t⟩ hp
    have hm := (mem_grouped P D v t).mp hp
    exact runOf_col P D hP hpos v hm.1 t hm.2
  rw [List.map_congr_left hC, ← List.map_map, grouped_fst]

/-- **The quotient by target runs.** At the runs of any set `S` of labels, the run graph is cut
by the steps of the cyclic sequence `D` crossing `S` plus the steps of the path through `P`
crossing `S`. -/
theorem runGraph_cut (P D : List V) (hP : P.Nodup) (hD : ∀ x ∈ D, x ∈ P)
    (hpos : ∀ v ∈ P, 0 < D.count v) (S : List V) :
    cut (runGraph P D) (S.map P.idxOf) =
      cut (pathEdges (D ++ D.take 1)) S + cut (pathEdges P) S := by
  unfold runGraph
  rw [quot_append, cut_append, sel_quot P D hP hD hpos, carry_quot P D hP hpos]
  have hsel : ∀ x ∈ D ++ D.take 1, x ∈ P := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hD x hx
    · exact hD x (List.mem_of_mem_take hx)
  have hfl : ∀ x ∈ P.flatMap (fun v => List.replicate (D.count v) v), x ∈ P := by
    intro x hx
    obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp hx
    rw [List.eq_of_mem_replicate hx]
    exact hu
  rw [cut_idx P _ S hsel, cut_idx P _ S hfl]
  simp only [cut_path]
  rw [List.map_flatMap]
  simp only [List.map_replicate]
  rw [changes_flatMap_rep (fun x => decide (x ∈ S)) (fun v => D.count v) P hpos]

theorem idxOf_getElem_of_nodup : ∀ (P : List V), P.Nodup → ∀ (i : Nat) (hi : i < P.length),
    P.idxOf P[i] = i
  | [], _, i, hi => absurd hi (by simp)
  | v :: P, _, 0, _ => by simp
  | v :: P, hP, i + 1, hi => by
    obtain ⟨hv, hP'⟩ := List.nodup_cons.mp hP
    have hi' : i < P.length := by simpa using hi
    have hne : v ≠ P[i] := fun e => hv (e ▸ List.getElem_mem hi')
    rw [List.getElem_cons_succ, List.idxOf_cons, beq_false_of_ne hne]
    show P.idxOf P[i] + 1 = i + 1
    rw [idxOf_getElem_of_nodup P hP' i hi']

/-- The target bits have `size P D` entries, one for each column. -/
theorem length_bits (P D : List V) : (bits P D).length = size P D := length_gbits D P false

/-! ## The satisfiable variant -/

/-- Every entry twice in a row. -/
def dup {α : Type} : List α → List α
  | [] => []
  | v :: D => v :: v :: dup D

theorem mem_dup {α : Type} (x : α) : ∀ D : List α, x ∈ dup D ↔ x ∈ D
  | [] => by simp [dup]
  | v :: D => by simp [dup, mem_dup x D]

theorem map_dup {α β : Type} (f : α → β) : ∀ D : List α, (dup D).map f = dup (D.map f)
  | [] => rfl
  | v :: D => by simp [dup, map_dup f D]

theorem length_dup {α : Type} : ∀ D : List α, (dup D).length = 2 * D.length
  | [] => rfl
  | v :: D => by simp only [dup, List.length_cons, length_dup D]; omega

/-- The order visits each column once. For at least three columns its closure is a simple cycle. -/
theorem order_cycle (P D : List V) (hP : P.Nodup) (hD : ∀ x ∈ D, x ∈ P) :
    (order P D).Perm (List.range (bits P D).length) := by
  rw [length_bits, size_eq P D hP hD]
  exact order_perm P D hP hD

theorem gbits_getD (D : List V) : ∀ (P : List V) (b : Bool) (c : Nat), c < size P D →
    (gbits D P b).getD c false = (b != decide (grp D P c % 2 = 1)) := by
  intro P
  induction P with
  | nil => intro b c hc; exact absurd hc (by simp [size])
  | cons v P ih =>
    intro b c hc
    simp only [gbits, grp]
    by_cases h : c < D.count v
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h),
        List.getElem?_replicate]
      simp [h]
    · have hrest : c - D.count v < size P D := by
        simp only [size, List.map_cons, List.sum_cons] at hc
        unfold size
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
        List.length_replicate, ← List.getD_eq_getElem?_getD, ih (!b) _ hrest]
      simp only [h, ↓reduceIte]
      cases b <;> by_cases hg : grp D P (c - D.count v) % 2 = 1 <;> simp [hg] <;> omega

/-- The target bit of a column is the parity of its run. -/
theorem bits_col (P D : List V) (hP : P.Nodup) (v : V) (hv : v ∈ P) (t : Nat)
    (ht : t < D.count v) :
    (bits P D).getD (colOf P D (v, t)) false = decide (P.idxOf v % 2 = 1) := by
  unfold bits
  rw [gbits_getD D P false _ (colOf_lt_size P D hP v hv t ht), grp_colOf D P hP v hv t ht]
  simp

theorem getD_replicate_false : ∀ (n c : Nat), (List.replicate n false).getD c false = false
  | 0, _ => rfl
  | n + 1, 0 => rfl
  | n + 1, c + 1 => by
    rw [List.replicate_succ, List.getD_cons_succ]
    exact getD_replicate_false n c

theorem carryFeasible_zero : ∀ bits : List Bool,
    CarryFeasible bits false (List.replicate bits.length false)
  | [] => rfl
  | t :: rest => by
    rw [List.length_cons, List.replicate_succ]
    exact ⟨Nat.zero_le _, by cases t <;> decide, carryFeasible_zero rest⟩

theorem requiredAt_zero (bits : List Bool) (c : Nat) (hc : c < bits.length) :
    requiredAt bits (List.replicate bits.length false) c = (bits.getD c false).toNat := by
  unfold requiredAt
  rw [CarryProfiles.requiredDegrees_getD _ _ _ (by simp) c hc, getD_replicate_false,
    ← List.replicate_succ, getD_replicate_false]
  simp

/-- Select the first edge of every two-column visit when its bit is one, and no other edge. -/
def pairSel (β : V → Bool) : List V → List Bool
  | [] => []
  | v :: D => β v :: false :: pairSel β D

/-- The selection bits as numbers. -/
def pairNat (f : V → Nat) : List V → List Nat
  | [] => []
  | v :: D => f v :: 0 :: pairNat f D

omit [DecidableEq V] in
theorem pairSel_toNat (β : V → Bool) :
    ∀ D : List V, (pairSel β D).map Bool.toNat = pairNat (fun v => (β v).toNat) D
  | [] => rfl
  | v :: D => by simp [pairSel, pairNat, pairSel_toNat β D]

omit [DecidableEq V] in
theorem length_pairSel (β : V → Bool) : ∀ D : List V, (pairSel β D).length = (dup D).length
  | [] => rfl
  | v :: D => by simp [pairSel, dup, length_pairSel β D]

omit [DecidableEq V] in
theorem pairNat_concat (f : V → Nat) : ∀ D : List V, D ≠ [] → ∃ N, pairNat f D = N ++ [0]
  | [], h => absurd rfl h
  | [v], _ => ⟨[f v], rfl⟩
  | v :: w :: D, _ => by
    obtain ⟨N, hN⟩ := pairNat_concat f (w :: D) (List.cons_ne_nil _ _)
    refine ⟨f v :: 0 :: N, ?_⟩
    show f v :: 0 :: pairNat f (w :: D) = f v :: 0 :: N ++ [0]
    rw [hN]
    rfl

omit [DecidableEq V] in
theorem zip_pairNat (f : V → Nat) : ∀ D : List V,
    List.zipWith (· + ·) (0 :: pairNat f D) (pairNat f D) = dup (D.map f)
  | [] => rfl
  | v :: D => by
    show (0 + f v) :: (f v + 0) :: List.zipWith (· + ·) (0 :: pairNat f D) (pairNat f D) =
      f v :: f v :: dup (D.map f)
    rw [zip_pairNat f D, Nat.zero_add, Nat.add_zero]

omit [DecidableEq V] in
/-- Every column of a two-column visit has selection degree equal to the bit of the visit. -/
theorem cycleDegrees_pairSel (β : V → Bool) (D : List V) :
    cycleDegrees (pairSel β D) = dup (D.map (fun v => (β v).toNat)) := by
  unfold cycleDegrees
  rw [pairSel_toNat]
  by_cases hD : D = []
  · subst hD
    rfl
  · obtain ⟨N, hN⟩ := pairNat_concat (fun v => (β v).toNat) D hD
    rw [← zip_pairNat, hN, cyclicPrev_concat]
    have hl : (0 :: N).length = (N ++ [0]).length := by simp
    have e := List.zipWith_append (f := (· + ·)) (l₁' := [0]) (l₂' := []) hl
    rw [List.zipWith_nil_right, List.append_nil, List.append_nil] at e
    rw [← e]
    rfl

theorem required_dup (P D : List V) (hP : P.Nodup) (hD : ∀ x ∈ D, x ∈ P) :
    (order P (dup D)).map
        (requiredAt (bits P (dup D)) (List.replicate (bits P (dup D)).length false)) =
      dup (D.map (fun v => (decide (P.idxOf v % 2 = 1)).toNat)) := by
  have hD2 : ∀ x ∈ dup D, x ∈ P := fun x hx => hD x ((mem_dup x D).mp hx)
  unfold order
  rw [List.map_map]
  have hC : ∀ p ∈ circ (dup D) (fun _ => 0),
      (requiredAt (bits P (dup D)) (List.replicate (bits P (dup D)).length false) ∘
        colOf P (dup D)) p = ((fun v => (decide (P.idxOf v % 2 = 1)).toNat) ∘ Prod.fst) p := by
    rintro ⟨v, t⟩ hp
    have hm := (mem_circ (dup D) _ v t).mp hp
    have hvD : v ∈ dup D := List.count_pos_iff.mp (by omega)
    have hvP := hD2 v hvD
    have hc := colOf_lt_size P (dup D) hP v hvP t (by omega)
    simp only [Function.comp]
    rw [requiredAt_zero _ _ (by rw [length_bits]; exact hc),
      bits_col P (dup D) hP v hvP t (by omega)]
  rw [List.map_congr_left hC, ← List.map_map, circ_fst, map_dup]

/-- **The satisfiable variant.** With two consecutive columns for every entry, selecting the
internal edge of every two-column visit in a one run, and no other edge, gives every column the
selection degree of its target bit, so the selected weights sum to the target with carries zero. -/
theorem dup_solution (P D : List V) (hP : P.Nodup) (hD : ∀ x ∈ D, x ∈ P) :
    (pairSel (fun v => decide (P.idxOf v % 2 = 1)) D).length = (order P (dup D)).length ∧
    cycleSum (order P (dup D)) (pairSel (fun v => decide (P.idxOf v % 2 = 1)) D) =
      binaryValue (bits P (dup D)) := by
  have hD2 : ∀ x ∈ dup D, x ∈ P := fun x hx => hD x ((mem_dup x D).mp hx)
  have hlen : (pairSel (fun v => decide (P.idxOf v % 2 = 1)) D).length =
      (order P (dup D)).length := by
    rw [length_pairSel, length_order]
  refine ⟨hlen, ?_⟩
  rw [cycleSolution_iff _ _ (order_cycle P (dup D) hP hD2) _ hlen]
  refine ⟨List.replicate (bits P (dup D)).length false, carryFeasible_zero _, ?_⟩
  rw [required_dup P D hP hD, cycleDegrees_pairSel]

end GroupedInstance
end OpenNotebook
