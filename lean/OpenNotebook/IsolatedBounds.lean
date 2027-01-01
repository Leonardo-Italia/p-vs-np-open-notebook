import OpenNotebook.CubeDegree

set_option autoImplicit false
set_option warningAsError true

/-!
# How many choices one forbidden tuple can involve (Note 05, Lemma 1, Theorems 2 and 4)

A path with a fixed entering bit whose columns each read at most `p` choices cannot reject
exactly one tuple on more than `2p` choices. A cycle, or a disjoint union of cycles, cannot
reject exactly one tuple on more than `3p` choices. The case `p = 1` gives Lemma 1 and the
upper bound of Theorem 2.

The proofs restrict every domain to its designated value and one alternative. On the
resulting Boolean cube, the path penalty of the note has degree at most `2p` and the total
required degree has degree at most `p`, in the sense of `LowDegree`.
-/

namespace OpenNotebook

section Bounds

variable {ι : Type} [DecidableEq ι] {D : ι → Type}

/-- Each listed column reads at most `p` choices. -/
def ReadsAtMost (p : Nat) (columns : List (((i : ι) → D i) → Nat)) : Prop :=
  ∀ s, s ∈ columns → ∃ W : List ι, W.length ≤ p ∧ DependsOn W s

/-- The required degrees of the listed columns at one assignment. -/
def degreesAt (columns : List (((i : ι) → D i) → Nat)) (α : (i : ι) → D i) : List Nat :=
  columns.map (fun s => s α)

omit [DecidableEq ι] in
theorem degreesAt_append (first second : List (((i : ι) → D i) → Nat)) (α : (i : ι) → D i) :
    degreesAt (first ++ second) α = degreesAt first α ++ degreesAt second α := by
  simp [degreesAt]

omit [DecidableEq ι] in
theorem degreesAt_cons (s : ((i : ι) → D i) → Nat) (rest : List (((i : ι) → D i) → Nat))
    (α : (i : ι) → D i) : degreesAt (s :: rest) α = s α :: degreesAt rest α := rfl

/-- A cube point selects the designated value where it is true and the alternative elsewhere. -/
def cubeChoice (u alt : (i : ι) → D i) (x : CubePoint ι) : (i : ι) → D i :=
  fun i => if x i then u i else alt i

omit [DecidableEq ι] in
@[simp] theorem cubeChoice_top (u alt : (i : ι) → D i) : cubeChoice u alt cubeTop = u := by
  funext i; simp [cubeChoice, cubeTop]

omit [DecidableEq ι] in
theorem cubeChoice_dependsOn {X : Type} {W : List ι} {s : ((i : ι) → D i) → X}
    (hs : DependsOn W s) (u alt : (i : ι) → D i) :
    DependsOn (D := fun _ => Bool) W (fun x => s (cubeChoice u alt x)) := by
  intro x y hxy
  apply hs
  intro i hi
  simp [cubeChoice, hxy i hi]

/-! ### The path penalty -/

/-- The penalty `Σ xⱼ(xⱼ-1) + (x_last - b_out)²` along the propagated integer wires. -/
def pathPenalty : List Int → Int → Option Nat → Int
  | [], w, exit => w * (w - 1) + (match exit with | none => 0 | some b => (w - b) * (w - b))
  | s :: rest, w, exit => w * (w - 1) + pathPenalty rest (s - w) exit

theorem int_mul_pred_nonneg (w : Int) : 0 ≤ w * (w - 1) := by
  rcases Int.le_total w 0 with h | h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · rcases Int.le_total w 1 with h' | h'
    · have : w = 0 ∨ w = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · exact Int.mul_nonneg (by omega) (by omega)

theorem int_mul_pred_eq_zero (w : Int) : w * (w - 1) = 0 ↔ w = 0 ∨ w = 1 := by
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h | h <;> omega
  · rintro (rfl | rfl) <;> decide

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total a 0 with h | h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  · exact Int.mul_nonneg h h

theorem pathPenalty_nonneg (degrees : List Int) (w : Int) (exit : Option Nat) :
    0 ≤ pathPenalty degrees w exit := by
  induction degrees generalizing w with
  | nil =>
    cases exit with
    | none => simp only [pathPenalty]; have := int_mul_pred_nonneg w; omega
    | some b =>
      simp only [pathPenalty]
      have := int_mul_pred_nonneg w
      have := int_mul_self_nonneg (w - b)
      omega
  | cons s rest ih =>
    simp only [pathPenalty]
    have := int_mul_pred_nonneg w
    have := ih (s - w)
    omega

/-- The penalty vanishes exactly on accepted assignments. -/
theorem pathPenalty_eq_zero_iff (degrees : List Nat) (w : Int) (exit : Option Nat) :
    pathPenalty (degrees.map (fun n : Nat => (n : Int))) w exit = 0 ↔
      ∃ e : Nat, w = e ∧ PathSelection degrees e exit := by
  induction degrees generalizing w with
  | nil =>
    simp only [List.map_nil, pathPenalty, PathSelection]
    have h1 := int_mul_pred_nonneg w
    have h2 := int_mul_pred_eq_zero w
    cases exit with
    | none =>
      simp only [Int.add_zero, h2]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, rfl, by omega, fun b hb => nomatch hb⟩
        · exact ⟨1, rfl, by omega, fun b hb => nomatch hb⟩
      · rintro ⟨e, rfl, he, _⟩
        omega
    | some b =>
      simp only
      have h3 := int_mul_self_nonneg (w - b)
      constructor
      · intro h
        have hw : w * (w - 1) = 0 := by omega
        have hb : (w - b) * (w - b) = 0 := by omega
        have hb' : w - b = 0 := by
          rcases Int.mul_eq_zero.mp hb with h | h <;> exact h
        rcases h2.mp hw with rfl | rfl
        · exact ⟨0, rfl, by omega, fun b' hb'' => by
            have := Option.some.inj hb''; subst this; omega⟩
        · exact ⟨1, rfl, by omega, fun b' hb'' => by
            have := Option.some.inj hb''; subst this; omega⟩
      · rintro ⟨e, rfl, he, hexit⟩
        have := hexit b rfl
        subst this
        have : ((e : Int) - (e : Int)) = 0 := by omega
        rw [this]
        rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> decide
  | cons s rest ih =>
    simp only [List.map_cons, pathPenalty, PathSelection]
    have h1 := int_mul_pred_nonneg w
    have h2 := int_mul_pred_eq_zero w
    have h3 := pathPenalty_nonneg (rest.map (fun n : Nat => (n : Int))) ((s : Int) - w) exit
    constructor
    · intro h
      have hw : w * (w - 1) = 0 := by omega
      have hr : pathPenalty (rest.map (fun n : Nat => (n : Int))) ((s : Int) - w) exit = 0 := by
        omega
      obtain ⟨x, hx, tail⟩ := (ih _).mp hr
      rcases h2.mp hw with rfl | rfl
      · exact ⟨0, rfl, by omega, x, tail.entering_le, by omega, tail⟩
      · exact ⟨1, rfl, by omega, x, tail.entering_le, by omega, tail⟩
    · rintro ⟨e, rfl, he, x, hx, sum, tail⟩
      have hw : (e : Int) * ((e : Int) - 1) = 0 := (h2).mpr (by omega)
      have hr : pathPenalty (rest.map (fun n : Nat => (n : Int))) ((s : Int) - (e : Int)) exit = 0 :=
        (ih _).mpr ⟨x, by omega, tail⟩
      omega

omit [DecidableEq ι] in
theorem LowDegree.congr {d : Nat} {f g : CubePoint ι → Int} (h : ∀ x, f x = g x)
    (hf : LowDegree d f) : LowDegree d g := by
  have : f = g := funext h
  subst this
  exact hf

omit [DecidableEq ι] in
theorem column_lowDegree {p : Nat} {s : ((i : ι) → D i) → Nat} {W : List ι} (hW : W.length ≤ p)
    (hs : DependsOn W s) (u alt : (i : ι) → D i) :
    LowDegree p (fun x => ((s (cubeChoice u alt x) : Nat) : Int)) := by
  apply LowDegree.junta W hW
  intro x y hxy
  have := cubeChoice_dependsOn hs u alt x y hxy
  simp only at this
  show ((s (cubeChoice u alt x) : Nat) : Int) = ((s (cubeChoice u alt y) : Nat) : Int)
  rw [this]

omit [DecidableEq ι] in
/-- On the cube, the path penalty has degree at most `2p`. -/
theorem pathPenalty_lowDegree (p : Nat) (columns : List (((i : ι) → D i) → Nat))
    (hcols : ReadsAtMost p columns) (u alt : (i : ι) → D i) (exit : Option Nat)
    (w : CubePoint ι → Int) (hw : LowDegree p w) :
    LowDegree (2 * p) (fun x =>
      pathPenalty ((degreesAt columns (cubeChoice u alt x)).map (fun n : Nat => (n : Int)))
        (w x) exit) := by
  induction columns generalizing w with
  | nil =>
    have hq : LowDegree (2 * p) (fun x => w x * (w x - 1)) := by
      rw [Nat.two_mul]; exact hw.mul (hw.sub (LowDegree.const 1))
    cases exit with
    | none =>
      apply LowDegree.congr _ hq
      intro x; simp [degreesAt, pathPenalty]
    | some b =>
      have hb : LowDegree (2 * p) (fun x => (w x - b) * (w x - b)) := by
        rw [Nat.two_mul]
        exact (hw.sub (LowDegree.const b)).mul (hw.sub (LowDegree.const b))
      apply LowDegree.congr _ (hq.add hb)
      intro x; simp [degreesAt, pathPenalty]
  | cons s rest ih =>
    obtain ⟨W, hW, hs⟩ := hcols s List.mem_cons_self
    have hrest : ReadsAtMost p rest := fun t ht => hcols t (List.mem_cons_of_mem _ ht)
    have hq : LowDegree (2 * p) (fun x => w x * (w x - 1)) := by
      rw [Nat.two_mul]; exact hw.mul (hw.sub (LowDegree.const 1))
    have hnext : LowDegree p (fun x => ((s (cubeChoice u alt x) : Nat) : Int) - w x) :=
      (column_lowDegree hW hs u alt).sub hw
    have := hq.add (ih hrest _ hnext)
    apply LowDegree.congr _ this
    intro x
    simp [degreesAt, pathPenalty]

omit [DecidableEq ι] in
/-- On the cube, the total required degree has degree at most `p`. -/
theorem totalDegree_lowDegree (p : Nat) (columns : List (((i : ι) → D i) → Nat))
    (hcols : ReadsAtMost p columns) (u alt : (i : ι) → D i) :
    LowDegree p (fun x => (((degreesAt columns (cubeChoice u alt x)).sum : Nat) : Int)) := by
  induction columns with
  | nil =>
    apply LowDegree.congr _ (LowDegree.const 0)
    intro x; simp [degreesAt]
  | cons s rest ih =>
    obtain ⟨W, hW, hs⟩ := hcols s List.mem_cons_self
    have hrest : ReadsAtMost p rest := fun t ht => hcols t (List.mem_cons_of_mem _ ht)
    apply LowDegree.congr _ ((column_lowDegree hW hs u alt).add (ih hrest))
    intro x
    simp [degreesAt, List.sum_cons]

/-! ### The path bound -/

/-- **Theorem 4, path case, on the cube.** A fixed-entry path of columns reading at most `p`
choices that accepts every point of the subcube `TopOutside S` except the top point and rejects
the designated assignment has at most `2p` free coordinates. -/
theorem path_isolation_cube (p : Nat) (columns : List (((i : ι) → D i) → Nat))
    (hcols : ReadsAtMost p columns) (u alt : (i : ι) → D i) (e : Nat) (exit : Option Nat)
    (S : List ι) (hS : S.Nodup)
    (accept : ∀ x, TopOutside S x → x ≠ cubeTop →
      PathSelection (degreesAt columns (cubeChoice u alt x)) e exit)
    (reject : ¬ PathSelection (degreesAt columns u) e exit) : S.length ≤ 2 * p := by
  apply Classical.byContradiction
  intro hlen
  have hdeg := pathPenalty_lowDegree p columns hcols u alt exit (fun _ => (e : Int))
    (LowDegree.const _)
  have top := hdeg.top_eq_zero S hS (by omega) (by
    intro y hy hne
    exact (pathPenalty_eq_zero_iff _ _ _).mpr ⟨e, rfl, accept y hy hne⟩)
  simp only [cubeChoice_top] at top
  obtain ⟨e', he', sel⟩ := (pathPenalty_eq_zero_iff _ _ _).mp top
  have : e' = e := by omega
  subst this
  exact reject sel

/-! ### The cycle bound -/

theorem length_filter_add_not {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

theorem filter_mem_length_le (S W : List ι) (hS : S.Nodup) :
    (S.filter (fun i => decide (i ∈ W))).length ≤ W.length := by
  apply List.Nodup.length_le_of_subset (hS.filter _)
  intro i hi
  simpa using (List.mem_filter.mp hi).2

/-- **Theorem 4, cycle case, on the cube.** -/
theorem cycle_isolation_cube (p : Nat) (columns : List (((i : ι) → D i) → Nat))
    (hcols : ReadsAtMost p columns) (u alt : (i : ι) → D i) (S : List ι) (hS : S.Nodup)
    (accept : ∀ x, TopOutside S x → x ≠ cubeTop →
      CycleSelection (degreesAt columns (cubeChoice u alt x)))
    (reject : ¬ CycleSelection (degreesAt columns u)) : S.length ≤ 3 * p := by
  apply Classical.byContradiction
  intro hlen
  -- The total required degree is even at the designated assignment.
  have evenTop : (degreesAt columns u).sum % 2 = 0 := by
    have hdeg := totalDegree_lowDegree p columns hcols u alt
    have hsub : (S.take (p + 1)).Nodup := (List.take_sublist _ _).nodup hS
    have hlen' : p < (S.take (p + 1)).length := by rw [List.length_take]; omega
    have := hdeg.top_even (S.take (p + 1)) hsub hlen' (by
      intro y hy hne
      have hyS : TopOutside S y := by
        intro j hj
        exact hy j (fun m => hj (List.mem_of_mem_take m))
      have := cycleSelection_sum_even (accept y hyS hne)
      omega)
    simp only [cubeChoice_top] at this
    omega
  -- Some column has degree different from one at the designated assignment.
  have notAllOnes : ∃ s, s ∈ columns ∧ s u ≠ 1 := by
    apply Classical.byContradiction
    intro hno
    have ones : ∀ t, t ∈ degreesAt columns u → t = 1 := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      apply Classical.byContradiction
      intro h
      exact hno ⟨s, hs, h⟩
    apply reject
    apply cycleSelection_ones_of_even _ ones
    rw [← sum_of_ones _ ones]
    exact evenTop
  obtain ⟨s, hs, hsu⟩ := notAllOnes
  obtain ⟨W, hW, hsW⟩ := hcols s hs
  -- That degree is zero or two.
  have hle : s u ≤ 2 := by
    apply Classical.byContradiction
    intro hbig
    have : ∃ i, i ∈ S ∧ i ∉ W := by
      apply Classical.byContradiction
      intro hno
      have hsub : S ⊆ W := by
        intro i hi
        apply Classical.byContradiction
        intro hiW
        exact hno ⟨i, hi, hiW⟩
      have := List.Nodup.length_le_of_subset hS hsub
      omega
    obtain ⟨i, hiS, hiW⟩ := this
    let y : CubePoint ι := setChoice (D := fun _ => Bool) cubeTop i false
    have hy : TopOutside S y := by
      intro j hj
      have : j ≠ i := fun e => hj (e ▸ hiS)
      simp [y, setChoice_ne _ _ this, cubeTop]
    have hne : y ≠ cubeTop := by
      intro e
      have := congrFun e i
      simp [y, cubeTop] at this
    have hval : s (cubeChoice u alt y) = s u := by
      apply hsW
      intro j hj
      have : j ≠ i := fun e => hiW (e ▸ hj)
      simp [cubeChoice, y, setChoice_ne _ _ this, cubeTop]
    have := cycleSelection_degree_le (accept y hy hne) (s (cubeChoice u alt y))
      (List.mem_map.mpr ⟨s, hs, rfl⟩)
    omega
  obtain ⟨q, hq, hsq⟩ : ∃ q, q ≤ 1 ∧ s u = 2 * q := ⟨s u / 2, by omega, by omega⟩
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hs
  have rotate : ∀ α, CycleSelection (degreesAt columns α) ↔
      CycleSelection (s α :: degreesAt (post ++ pre) α) := by
    intro α
    rw [hsplit, degreesAt_append, degreesAt_cons, cycleSelection_rotate, degreesAt_append]
    rfl
  let S' := S.filter (fun i => !decide (i ∈ W))
  have hS' : S'.Nodup := hS.filter _
  have hrest : ReadsAtMost p (post ++ pre) := by
    intro t ht
    apply hcols t
    rw [hsplit]
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · exact List.mem_append_left _ h
  have pathBound := path_isolation_cube p (post ++ pre) hrest u alt q (some q) S' hS'
    (by
      intro x hx hne
      have hxS : TopOutside S x := by
        intro j hj
        apply hx j
        intro m
        exact hj (List.mem_filter.mp m).1
      have hval : s (cubeChoice u alt x) = 2 * q := by
        rw [← hsq]
        apply hsW
        intro j hj
        have : x j = true := by
          apply hx j
          intro m
          have := (List.mem_filter.mp m).2
          simp [hj] at this
        simp [cubeChoice, this]
      have := (rotate _).mp (accept x hxS hne)
      rw [hval] at this
      exact (cycleSelection_pinned q hq _).mp this)
    (by
      intro h
      apply reject
      apply (rotate u).mpr
      rw [hsq]
      exact (cycleSelection_pinned q hq _).mpr h)
  have split := length_filter_add_not (fun i => decide (i ∈ W)) S
  have small := filter_mem_length_le S W hS
  have : S.length ≤ 3 * p := by
    have : S'.length = (S.filter (fun i => !decide (i ∈ W))).length := rfl
    omega
  omega

/-- A disjoint union of cycles accepts when every cycle accepts. -/
def UnionSelection (cycles : List (List (((i : ι) → D i) → Nat))) (α : (i : ι) → D i) : Prop :=
  ∀ C, C ∈ cycles → CycleSelection (degreesAt C α)

/-- **Theorem 4, unions of cycles, on the cube.** -/
theorem cycles_isolation_cube (p : Nat) (cycles : List (List (((i : ι) → D i) → Nat)))
    (hcols : ∀ C, C ∈ cycles → ReadsAtMost p C) (u alt : (i : ι) → D i) (S : List ι)
    (hS : S.Nodup)
    (accept : ∀ x, TopOutside S x → x ≠ cubeTop → UnionSelection cycles (cubeChoice u alt x))
    (reject : ¬ UnionSelection cycles u) : S.length ≤ 3 * p := by
  have : ∃ C, C ∈ cycles ∧ ¬ CycleSelection (degreesAt C u) := by
    apply Classical.byContradiction
    intro hno
    apply reject
    intro C hC
    apply Classical.byContradiction
    intro h
    exact hno ⟨C, hC, h⟩
  obtain ⟨C, hC, hrej⟩ := this
  exact cycle_isolation_cube p C (hcols C hC) u alt S hS
    (fun x hx hne => accept x hx hne C hC) hrej

end Bounds

/-! ### Statements on `m` choices -/

section Statements

variable {m : Nat} {D : Fin m → Type}

theorem cubeChoice_ne_of_ne_top (u alt : (i : Fin m) → D i) (halt : ∀ i, alt i ≠ u i)
    (x : CubePoint (Fin m)) (hx : x ≠ cubeTop) : cubeChoice u alt x ≠ u := by
  intro e
  apply hx
  funext i
  cases h : x i
  · have := congrFun e i
    simp [cubeChoice, h] at this
    exact absurd this (halt i)
  · rfl

theorem topOutside_finRange (x : CubePoint (Fin m)) : TopOutside (List.finRange m) x :=
  fun j hj => absurd (List.mem_finRange j) hj

/-- **Theorem 4 (paths).** If every column of a path with fixed entering bit reads at most
`p` of the `m` choices, and the path accepts exactly the assignments other than one designated
tuple, then `m ≤ 2p`. The exit may be fixed or free. -/
theorem path_forbidden_tuple_le (p : Nat) (columns : List (((i : Fin m) → D i) → Nat))
    (hcols : ReadsAtMost p columns) (u alt : (i : Fin m) → D i) (halt : ∀ i, alt i ≠ u i)
    (e : Nat) (exit : Option Nat)
    (accepts : ∀ α, PathSelection (degreesAt columns α) e exit ↔ α ≠ u) : m ≤ 2 * p := by
  have := path_isolation_cube p columns hcols u alt e exit (List.finRange m)
    (List.nodup_finRange m)
    (fun x _ hne => (accepts _).mpr (cubeChoice_ne_of_ne_top u alt halt x hne))
    (fun h => (accepts u).mp h rfl)
  simpa using this

/-- **Theorem 4 (cycles).** A disjoint union of cycles whose columns read at most `p` of the
`m` choices cannot accept exactly the assignments other than one tuple unless `m ≤ 3p`. -/
theorem cycles_forbidden_tuple_le (p : Nat) (cycles : List (List (((i : Fin m) → D i) → Nat)))
    (hcols : ∀ C, C ∈ cycles → ReadsAtMost p C) (u alt : (i : Fin m) → D i)
    (halt : ∀ i, alt i ≠ u i)
    (accepts : ∀ α, UnionSelection cycles α ↔ α ≠ u) : m ≤ 3 * p := by
  have := cycles_isolation_cube p cycles hcols u alt (List.finRange m) (List.nodup_finRange m)
    (fun x _ hne => (accepts _).mpr (cubeChoice_ne_of_ne_top u alt halt x hne))
    (fun h => (accepts u).mp h rfl)
  simpa using this

/-- **Lemma 1.** With columns that are constant or read one choice, a path with fixed entering
bit cannot reject exactly one tuple on three or more choices. -/
theorem path_forbidden_tuple_le_two (columns : List (((i : Fin m) → D i) → Nat))
    (hcols : ReadsAtMost 1 columns) (u alt : (i : Fin m) → D i) (halt : ∀ i, alt i ≠ u i)
    (e : Nat) (exit : Option Nat)
    (accepts : ∀ α, PathSelection (degreesAt columns α) e exit ↔ α ≠ u) : m ≤ 2 :=
  path_forbidden_tuple_le 1 columns hcols u alt halt e exit accepts

/-- **Theorem 2, upper bound.** No disjoint union of cycles with unary degree functions rejects
exactly one tuple on four or more choices. -/
theorem cycles_forbidden_tuple_le_three (cycles : List (List (((i : Fin m) → D i) → Nat)))
    (hcols : ∀ C, C ∈ cycles → ReadsAtMost 1 C) (u alt : (i : Fin m) → D i)
    (halt : ∀ i, alt i ≠ u i)
    (accepts : ∀ α, UnionSelection cycles α ↔ α ≠ u) : m ≤ 3 :=
  cycles_forbidden_tuple_le 1 cycles hcols u alt halt accepts

end Statements

end OpenNotebook
