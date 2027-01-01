set_option autoImplicit false
set_option warningAsError true

/-!
# The unary-degree model of Note 05

Choices are dependent functions `(i : ι) → D i` on an arbitrary index type with
decidable equality. A column is a required-degree function of the choices. A path
or a cycle of columns accepts an assignment when binary selection bits on its
edges meet every required degree.
-/

namespace OpenNotebook

section Choices

variable {ι : Type} [DecidableEq ι] {D : ι → Type}

/-- Change one coordinate of a dependent assignment. -/
def setChoice (α : (i : ι) → D i) (i : ι) (a : D i) : (j : ι) → D j :=
  fun j => if h : j = i then h ▸ a else α j

@[simp] theorem setChoice_same (α : (i : ι) → D i) (i : ι) (a : D i) :
    setChoice α i a i = a := by
  simp [setChoice]

theorem setChoice_ne (α : (i : ι) → D i) {i j : ι} (a : D i) (h : j ≠ i) :
    setChoice α i a j = α j := by
  simp [setChoice, h]

theorem setChoice_setChoice_same (α : (i : ι) → D i) (i : ι) (a b : D i) :
    setChoice (setChoice α i a) i b = setChoice α i b := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [setChoice_ne _ _ h, setChoice_ne _ _ h, setChoice_ne _ _ h]

theorem setChoice_comm (α : (i : ι) → D i) {i k : ι} (a : D i) (b : D k) (h : i ≠ k) :
    setChoice (setChoice α i a) k b = setChoice (setChoice α k b) i a := by
  funext j
  by_cases hk : j = k
  · subst hk
    rw [setChoice_same, setChoice_ne _ _ (Ne.symm h), setChoice_same]
  · by_cases hi : j = i
    · subst hi
      rw [setChoice_ne _ _ hk, setChoice_same, setChoice_same]
    · rw [setChoice_ne _ _ hk, setChoice_ne _ _ hi, setChoice_ne _ _ hi, setChoice_ne _ _ hk]

theorem setChoice_self (α : (i : ι) → D i) (i : ι) : setChoice α i (α i) = α := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · exact setChoice_ne _ _ h

/-- `f` reads only the listed coordinates. -/
def DependsOn {X : Type} (W : List ι) (f : ((i : ι) → D i) → X) : Prop :=
  ∀ α β : (i : ι) → D i, (∀ i, i ∈ W → α i = β i) → f α = f β

theorem DependsOn.setChoice_eq {X : Type} {W : List ι} {f : ((i : ι) → D i) → X}
    (hf : DependsOn W f) (α : (i : ι) → D i) {i : ι} (hi : i ∉ W) (a : D i) :
    f (setChoice α i a) = f α := by
  apply hf
  intro j hj
  have : j ≠ i := fun e => hi (e ▸ hj)
  exact setChoice_ne _ _ this

end Choices

/-! ## Paths and cycles of required degrees -/

/-- Binary selection bits on a path. The first edge carries `entering`; each listed column
sums the bits on its two incident edges. A fixed exit prescribes the last edge. -/
def PathSelection : List Nat → Nat → Option Nat → Prop
  | [], entering, exit => entering ≤ 1 ∧ ∀ b, exit = some b → entering = b
  | s :: rest, entering, exit =>
      entering ≤ 1 ∧ ∃ x, x ≤ 1 ∧ entering + x = s ∧ PathSelection rest x exit

/-- A cycle accepts when some binary bit on the closing edge extends around the cycle. -/
def CycleSelection (degrees : List Nat) : Prop :=
  ∃ b, PathSelection degrees b (some b)

/-- The explicit list of edge bits of a path, beginning with the entering edge. -/
def PathEdges : List Nat → List Nat → Option Nat → Prop
  | [], [e], exit => e ≤ 1 ∧ ∀ b, exit = some b → e = b
  | s :: rest, e :: x :: edges, exit => e ≤ 1 ∧ e + x = s ∧ PathEdges rest (x :: edges) exit
  | _, _, _ => False

/-- The edge bits of a cycle, listed from the closing edge and returning to it. -/
def CycleEdges (degrees edges : List Nat) : Prop :=
  ∃ b, edges.head? = some b ∧ PathEdges degrees edges (some b)

theorem PathSelection.entering_le {degrees : List Nat} {e : Nat} {exit : Option Nat}
    (h : PathSelection degrees e exit) : e ≤ 1 := by
  cases degrees with
  | nil => exact h.1
  | cons s rest => exact h.1

theorem pathSelection_iff_edges (degrees : List Nat) (e : Nat) (exit : Option Nat) :
    PathSelection degrees e exit ↔ ∃ edges, edges.head? = some e ∧ PathEdges degrees edges exit := by
  induction degrees generalizing e with
  | nil =>
    constructor
    · intro h; exact ⟨[e], rfl, h⟩
    · rintro ⟨edges, head, h⟩
      match edges, head, h with
      | [e'], head, h =>
        simp only [List.head?_cons, Option.some.injEq] at head
        subst head; exact h
  | cons s rest ih =>
    constructor
    · rintro ⟨he, x, hx, sum, tail⟩
      obtain ⟨edges, head, tailEdges⟩ := (ih x).mp tail
      match edges, head, tailEdges with
      | x' :: edges', head, tailEdges =>
        simp only [List.head?_cons, Option.some.injEq] at head
        subst head
        exact ⟨e :: x' :: edges', rfl, he, sum, tailEdges⟩
    · rintro ⟨edges, head, h⟩
      match edges, head, h with
      | e' :: x :: edges', head, h =>
        simp only [List.head?_cons, Option.some.injEq] at head
        subst head
        obtain ⟨he, sum, tail⟩ := h
        have hx : x ≤ 1 := by
          cases rest with
          | nil => match edges', tail with | [], t => exact t.1
          | cons _ _ => match edges', tail with | _ :: _, t => exact t.1
        exact ⟨he, x, hx, sum, (ih x).mpr ⟨x :: edges', rfl, tail⟩⟩

/-- The entering bit determines every edge bit of a path. -/
theorem pathEdges_unique {degrees edges edges' : List Nat} {exit exit' : Option Nat}
    (h : PathEdges degrees edges exit) (h' : PathEdges degrees edges' exit')
    (head : edges.head? = edges'.head?) : edges = edges' := by
  induction degrees generalizing edges edges' with
  | nil =>
    match edges, edges', h, h' with
    | [e], [e'], _, _ =>
      simp only [List.head?_cons, Option.some.injEq] at head
      rw [head]
  | cons s rest ih =>
    match edges, edges', h, h' with
    | e :: x :: tail, e' :: x' :: tail', ⟨_, sum, rest1⟩, ⟨_, sum', rest2⟩ =>
      simp only [List.head?_cons, Option.some.injEq] at head
      subst head
      have hx : x = x' := by omega
      subst hx
      have := ih rest1 rest2 rfl
      rw [this]

/-- A path selection splits at any column boundary. -/
theorem pathSelection_append (first second : List Nat) (e : Nat) (exit : Option Nat) :
    PathSelection (first ++ second) e exit ↔
      ∃ x, PathSelection first e (some x) ∧ PathSelection second x exit := by
  induction first generalizing e with
  | nil =>
    constructor
    · intro h
      exact ⟨e, ⟨h.entering_le, fun b hb => (Option.some.inj hb)⟩, h⟩
    · rintro ⟨x, ⟨_, hx⟩, h⟩
      have := hx x rfl
      subst this
      exact h
  | cons s rest ih =>
    constructor
    · rintro ⟨he, y, hy, sum, tail⟩
      obtain ⟨x, h1, h2⟩ := (ih y).mp tail
      exact ⟨x, ⟨he, y, hy, sum, h1⟩, h2⟩
    · rintro ⟨x, ⟨he, y, hy, sum, h1⟩, h2⟩
      exact ⟨he, y, hy, sum, (ih y).mpr ⟨x, h1, h2⟩⟩

/-- A cycle may start at any column. -/
theorem cycleSelection_rotate (first second : List Nat) :
    CycleSelection (first ++ second) ↔ CycleSelection (second ++ first) := by
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨x, h1, h2⟩ := (pathSelection_append first second b (some b)).mp h
    exact ⟨x, (pathSelection_append second first x (some x)).mpr ⟨b, h2, h1⟩⟩
  · rintro ⟨b, h⟩
    obtain ⟨x, h1, h2⟩ := (pathSelection_append second first b (some b)).mp h
    exact ⟨x, (pathSelection_append first second x (some x)).mpr ⟨b, h2, h1⟩⟩

/-- A column of degree zero or two pins both incident edges. -/
theorem cycleSelection_pinned (q : Nat) (hq : q ≤ 1) (rest : List Nat) :
    CycleSelection ((2 * q) :: rest) ↔ PathSelection rest q (some q) := by
  constructor
  · rintro ⟨b, hb, x, hx, sum, tail⟩
    have hb' : b = q := by omega
    have hx' : x = q := by omega
    subst hb' hx'
    exact tail
  · intro h
    exact ⟨q, hq, q, hq, by omega, h⟩

/-- No column of degree at least three can be met. -/
theorem pathSelection_degree_le {degrees : List Nat} {e : Nat} {exit : Option Nat}
    (h : PathSelection degrees e exit) : ∀ s, s ∈ degrees → s ≤ 2 := by
  induction degrees generalizing e with
  | nil => intro s hs; cases hs
  | cons t rest ih =>
    obtain ⟨he, x, hx, sum, tail⟩ := h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · exact ih tail s hs

theorem cycleSelection_degree_le {degrees : List Nat} (h : CycleSelection degrees) :
    ∀ s, s ∈ degrees → s ≤ 2 := by
  obtain ⟨b, hb⟩ := h
  exact pathSelection_degree_le hb

/-- The total required degree on a path counts each internal edge twice. -/
theorem pathSelection_sum {degrees : List Nat} {e f : Nat}
    (h : PathSelection degrees e (some f)) :
    (degrees.sum + f + e) % 2 = 0 := by
  induction degrees generalizing e with
  | nil =>
    have := h.2 f rfl
    simp only [List.sum_nil]
    omega
  | cons s rest ih =>
    obtain ⟨_, x, _, sum, tail⟩ := h
    have := ih tail
    simp only [List.sum_cons]
    omega

/-- The total required degree of an accepting cycle is even. -/
theorem cycleSelection_sum_even {degrees : List Nat} (h : CycleSelection degrees) :
    degrees.sum % 2 = 0 := by
  obtain ⟨b, hb⟩ := h
  have := pathSelection_sum hb
  omega

/-- A path with both entering bits feasible, with complementary exits, has every degree one. -/
theorem pathSelection_both_bits {degrees : List Nat} {e f : Nat}
    (h : PathSelection degrees e (some f)) (h' : PathSelection degrees (1 - e) (some (1 - f)))
    (he : e ≤ 1) : ∀ s, s ∈ degrees → s = 1 := by
  induction degrees generalizing e f with
  | nil => intro s hs; cases hs
  | cons t rest ih =>
    obtain ⟨_, x, hx, sum, tail⟩ := h
    obtain ⟨_, x', hx', sum', tail'⟩ := h'
    have ht : t = 1 := by omega
    have hx'' : x' = 1 - x := by omega
    subst hx''
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ht
    · exact ih tail tail' hx s hs

/-- A cycle whose degrees are all one accepts exactly when its length is even. -/
theorem pathSelection_ones (n e : Nat) (he : e ≤ 1) :
    PathSelection (List.replicate n 1) e (some ((e + n) % 2)) := by
  induction n generalizing e with
  | zero =>
    refine ⟨he, fun b hb => ?_⟩
    have := Option.some.inj hb
    omega
  | succ n ih =>
    refine ⟨he, 1 - e, by omega, by omega, ?_⟩
    have := ih (1 - e) (by omega)
    have heq : (1 - e + n) % 2 = (e + (n + 1)) % 2 := by omega
    rw [heq] at this
    exact this

theorem cycleSelection_ones_of_even (degrees : List Nat) (ones : ∀ s, s ∈ degrees → s = 1)
    (even : degrees.length % 2 = 0) : CycleSelection degrees := by
  have hd : degrees = List.replicate degrees.length 1 := List.eq_replicate_iff.mpr ⟨rfl, ones⟩
  refine ⟨0, ?_⟩
  have := pathSelection_ones degrees.length 0 (by omega)
  rw [← hd] at this
  have h0 : (0 + degrees.length) % 2 = 0 := by omega
  rw [h0] at this
  exact this

theorem sum_of_ones (degrees : List Nat) (ones : ∀ s, s ∈ degrees → s = 1) :
    degrees.sum = degrees.length := by
  induction degrees with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.sum_cons, List.length_cons]
    rw [ones s List.mem_cons_self, ih (fun t ht => ones t (List.mem_cons_of_mem _ ht))]
    omega

/-- The counting form of acceptance: an all-ones cycle accepts only at even length. -/
theorem cycleSelection_ones_iff (degrees : List Nat) (ones : ∀ s, s ∈ degrees → s = 1) :
    CycleSelection degrees ↔ degrees.length % 2 = 0 := by
  constructor
  · intro h
    have := cycleSelection_sum_even h
    rw [sum_of_ones degrees ones] at this
    exact this
  · exact cycleSelection_ones_of_even degrees ones

/-! ## Executable checks -/

/-- Propagate the forced edge bits of a path. -/
def pathCheck : List Nat → Nat → Option Nat → Bool
  | [], e, exit => decide (e ≤ 1) && (match exit with | none => true | some b => decide (e = b))
  | s :: rest, e, exit => decide (e ≤ 1) && decide (e ≤ s) && pathCheck rest (s - e) exit

theorem pathCheck_iff (degrees : List Nat) (e : Nat) (exit : Option Nat) :
    pathCheck degrees e exit = true ↔ PathSelection degrees e exit := by
  induction degrees generalizing e with
  | nil =>
    cases exit with
    | none => simp [pathCheck, PathSelection]
    | some b => simp [pathCheck, PathSelection]
  | cons s rest ih =>
    simp only [pathCheck, Bool.and_eq_true, decide_eq_true_eq, ih, PathSelection]
    constructor
    · rintro ⟨⟨he, hs⟩, tail⟩
      exact ⟨he, s - e, tail.entering_le, by omega, tail⟩
    · rintro ⟨he, x, _, sum, tail⟩
      have hx : s - e = x := by omega
      rw [hx]
      exact ⟨⟨he, by omega⟩, tail⟩

instance (degrees : List Nat) (e : Nat) (exit : Option Nat) :
    Decidable (PathSelection degrees e exit) :=
  decidable_of_iff _ (pathCheck_iff degrees e exit)

theorem cycleSelection_iff_seeds (degrees : List Nat) :
    CycleSelection degrees ↔ PathSelection degrees 0 (some 0) ∨ PathSelection degrees 1 (some 1) := by
  constructor
  · rintro ⟨b, hb⟩
    have := hb.entering_le
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

instance (degrees : List Nat) : Decidable (CycleSelection degrees) :=
  decidable_of_iff _ (cycleSelection_iff_seeds degrees).symm

/-- The number of binary seeds on the closing edge that extend around the cycle. -/
def cycleCount (degrees : List Nat) : Nat :=
  (if PathSelection degrees 0 (some 0) then 1 else 0) +
    (if PathSelection degrees 1 (some 1) then 1 else 0)

/-- Cyclic edge vectors are in bijection with valid seeds: with exactly one valid seed the
cycle has a unique selection vector. -/
theorem cycleEdges_existsUnique (degrees : List Nat) (h : cycleCount degrees = 1) :
    ∃ edges, CycleEdges degrees edges ∧ ∀ other, CycleEdges degrees other → other = edges := by
  have seeds : ∃ b, b ≤ 1 ∧ PathSelection degrees b (some b) ∧
      ¬ PathSelection degrees (1 - b) (some (1 - b)) := by
    unfold cycleCount at h
    by_cases h0 : PathSelection degrees 0 (some 0)
    · by_cases h1 : PathSelection degrees 1 (some 1)
      · simp [h0, h1] at h
      · exact ⟨0, by omega, h0, h1⟩
    · by_cases h1 : PathSelection degrees 1 (some 1)
      · exact ⟨1, by omega, h1, h0⟩
      · simp [h0, h1] at h
  obtain ⟨b, hb, yes, no⟩ := seeds
  obtain ⟨edges, head, pe⟩ := (pathSelection_iff_edges degrees b (some b)).mp yes
  refine ⟨edges, ⟨b, head, pe⟩, ?_⟩
  rintro other ⟨b', head', pe'⟩
  have sel' : PathSelection degrees b' (some b') :=
    (pathSelection_iff_edges degrees b' (some b')).mpr ⟨other, head', pe'⟩
  have hb' := sel'.entering_le
  have same : b' = b := by
    apply Classical.byContradiction
    intro ne
    have : b' = 1 - b := by omega
    subst this
    exact no sel'
  subst same
  exact pathEdges_unique pe' pe (by rw [head, head'])

theorem cycleEdges_none (degrees : List Nat) (h : ¬ CycleSelection degrees) :
    ∀ edges, ¬ CycleEdges degrees edges := by
  rintro edges ⟨b, head, pe⟩
  exact h ⟨b, (pathSelection_iff_edges degrees b (some b)).mpr ⟨edges, head, pe⟩⟩

end OpenNotebook
