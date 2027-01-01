set_option autoImplicit false
set_option warningAsError true

/-!
# Paired controls of signed windows (Note 21, Section 3)

A row `bm` has a charge `b` and a three-bit mask `m`. With binary `x_i, z_i` on a cycle, row `i`
requires
`L_{i0}(x_i) + L_{i1}(x_{i+1}) + L_{i2}(x_{i+2}) + z_i = b_i (mod 3)`,
where `L(x) = x` at mask bit zero and `1 - x` at mask bit one, the mask read in descending bit
order. The row allows the transition `ab → bc` of consecutive bit pairs when some binary `z`
solves it. A product of the row matrices records which pair states are joined by a solution of
the rows in between (`prod_iff`), and a cyclic solution is a diagonal entry.

* `negative_infeasible`: the negative control `A^q B` has no cyclic solution, for every `q`.
* `positive_projection`: for every `q ≥ 1`, the projection of the solutions of the positive
  control `A^q C` onto `(x_0, x_1, x_2, z_0)` is exactly
  `R = {0000, 0111, 1011, 1101, 1110}`.
* `four_triples`: in a digraph on four vertices without loops or opposite pairs, at most two of
  the four triples are cyclic. This is the last step of Section 4; the reduction from integral
  flows to this digraph is not formalized.
-/

namespace OpenNotebook

namespace SignedWindows

/-- A row `bm`: charge `b` and three-bit mask `m`. -/
structure Row where
  charge : Nat
  mask : Nat

/-- `L(x) = x` at mask bit zero and `1 - x` at mask bit one. -/
def lit (mb x : Bool) : Nat := if mb then (if x then 0 else 1) else x.toNat

def maskBit (m j : Nat) : Bool := (m / 2 ^ j) % 2 == 1

/-- Equation (1) of the note with the binary pivot `z`. -/
def rowEq (ρ : Row) (a b c z : Bool) : Bool :=
  (lit (maskBit ρ.mask 2) a + lit (maskBit ρ.mask 1) b + lit (maskBit ρ.mask 0) c + z.toNat) % 3
    == ρ.charge % 3

/-- Some binary pivot solves the row. -/
def allowed (ρ : Row) (a b c : Bool) : Bool := rowEq ρ a b c false || rowEq ρ a b c true

/-! ## Transfer matrices on consecutive bit pairs -/

abbrev State := Bool × Bool

abbrev Mat := State → State → Bool

def states : List State := [(false, false), (false, true), (true, false), (true, true)]

theorem mem_states (u : State) : u ∈ states := by
  obtain ⟨a, b⟩ := u
  cases a <;> cases b <;> simp [states]

def mul (M N : Mat) : Mat := fun s t => states.any (fun u => M s u && N u t)

def one : Mat := fun s t => decide (s = t)

/-- The row allows `ab → bc`. -/
def rowMat (ρ : Row) : Mat := fun s t => decide (s.2 = t.1) && allowed ρ s.1 s.2 t.2

/-- The product of the row matrices, in row order. -/
def prod : List Row → Mat
  | [] => one
  | ρ :: rest => mul (rowMat ρ) (prod rest)

theorem mul_iff (M N : Mat) (s t : State) : mul M N s t = true ↔ ∃ u, M s u = true ∧ N u t = true := by
  unfold mul
  rw [List.any_eq_true]
  constructor
  · rintro ⟨u, _, hu⟩
    rw [Bool.and_eq_true] at hu
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, mem_states u, by rw [Bool.and_eq_true]; exact hu⟩

/-- **Path semantics.** An entry of the product is true exactly when a bit sequence starting at
the first state and ending at the second satisfies every row in between. -/
theorem prod_iff (rows : List Row) : ∀ s t : State, prod rows s t = true ↔
    ∃ y : Nat → Bool, (y 0, y 1) = s ∧ (y rows.length, y (rows.length + 1)) = t ∧
      ∀ i (h : i < rows.length), allowed rows[i] (y i) (y (i + 1)) (y (i + 2)) = true := by
  induction rows with
  | nil =>
    intro s t
    simp only [prod, one, decide_eq_true_eq, List.length_nil]
    constructor
    · intro h
      subst h
      refine ⟨fun i => if i = 0 then s.1 else s.2, by simp, by simp, fun i h => absurd h (by omega)⟩
    · rintro ⟨y, h1, h2, _⟩
      rw [← h1, ← h2]
  | cons ρ rest ih =>
    intro s t
    simp only [prod, List.length_cons]
    rw [mul_iff]
    constructor
    · rintro ⟨u, hu, hp⟩
      obtain ⟨y', h1, h2, h3⟩ := (ih u t).mp hp
      simp only [rowMat, Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨hsu, hall⟩ := hu
      refine ⟨fun i => if i = 0 then s.1 else y' (i - 1), ?_, ?_, ?_⟩
      · simp only [↓reduceIte, Nat.one_ne_zero, Nat.sub_self]
        rw [show y' 0 = u.1 by rw [← h1]]
        rw [← hsu]
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact h2
      · intro i h
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, ↓reduceIte, Nat.zero_add, Nat.one_ne_zero,
            Nat.sub_self, show (2 : Nat) ≠ 0 by decide, show 2 - 1 = 1 from rfl]
          rw [show y' 0 = u.1 by rw [← h1], show y' 1 = u.2 by rw [← h1], ← hsu]
          exact hall
        | succ j =>
          simp only [List.getElem_cons_succ, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, show j + 1 + 1 = j + 2 from rfl,
            show j + 1 + 2 = (j + 2) + 1 from rfl]
          exact h3 j (by omega)
    · rintro ⟨y, h1, h2, h3⟩
      refine ⟨(y 1, y 2), ?_, ?_⟩
      · simp only [rowMat, Bool.and_eq_true, decide_eq_true_eq]
        rw [← h1]
        exact ⟨rfl, h3 0 (by omega)⟩
      · refine (ih _ t).mpr ⟨fun i => y (i + 1), rfl, ?_, ?_⟩
        · rw [← h2]
        · intro i h
          have := h3 (i + 1) (by omega)
          simp only [List.getElem_cons_succ] at this
          exact this

/-! ## Cyclic solutions -/

/-- A cyclic solution of the rows, with some binary pivot at each row. -/
def Solution (rows : List Row) (x : Nat → Bool) : Prop :=
  (∀ i, x (i + rows.length) = x i) ∧
    ∀ i (h : i < rows.length), allowed rows[i] (x i) (x (i + 1)) (x (i + 2)) = true

/-- **A cyclic solution through given first bits** is a first transition followed by a path
back through the other rows. -/
theorem prefix_iff (ρ : Row) (rest : List Row) (hr : 1 ≤ rest.length) (a b c : Bool) :
    (∃ x, Solution (ρ :: rest) x ∧ x 0 = a ∧ x 1 = b ∧ x 2 = c) ↔
      allowed ρ a b c = true ∧ prod rest (b, c) (a, b) = true := by
  constructor
  · rintro ⟨x, ⟨hper, hsol⟩, rfl, rfl, rfl⟩
    refine ⟨hsol 0 (by simp), (prod_iff rest _ _).mpr ⟨fun i => x (i + 1), rfl, ?_, ?_⟩⟩
    · have e1 := hper 0
      have e2 := hper 1
      simp only [List.length_cons, Nat.zero_add] at e1 e2
      simp only
      rw [e1, show rest.length + 1 + 1 = 1 + (rest.length + 1) by omega, e2]
    · intro i h
      have := hsol (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      exact this
  · rintro ⟨hρ, hp⟩
    obtain ⟨y, h1, h2, h3⟩ := (prod_iff rest _ _).mp hp
    simp only [Prod.mk.injEq] at h1 h2
    obtain ⟨hy0, hy1⟩ := h1
    obtain ⟨hym, hym1⟩ := h2
    let n := rest.length + 1
    let x : Nat → Bool := fun i => if i % n = 0 then a else y (i % n - 1)
    have hxk : ∀ k, 1 ≤ k → k ≤ rest.length + 2 → x k = y (k - 1) := by
      intro k hk1 hk2
      simp only [x]
      by_cases hkn : k < n
      · rw [Nat.mod_eq_of_lt hkn]
        simp only [show k ≠ 0 by omega, ↓reduceIte]
      · by_cases hke : k = n
        · rw [hke, Nat.mod_self]
          simp only [↓reduceIte]
          rw [show n - 1 = rest.length by simp [n], hym]
        · have hk : k = n + 1 := by simp only [n] at hkn hke ⊢; omega
          rw [hk, Nat.add_mod_left, Nat.mod_eq_of_lt (by simp only [n]; omega)]
          simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
          rw [show n + 1 - 1 = rest.length + 1 by simp [n], hym1, hy0]
    refine ⟨x, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i
      simp only [x, List.length_cons]
      rw [Nat.add_mod_right]
    · intro i h
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.zero_add]
        rw [hxk 1 (by omega) (by omega), hxk 2 (by omega) (by omega)]
        simp only [x, Nat.zero_mod, ↓reduceIte, Nat.sub_self, show 2 - 1 = 1 from rfl]
        rw [hy0, hy1]
        exact hρ
      | succ j =>
        simp only [List.length_cons] at h
        simp only [List.getElem_cons_succ]
        rw [hxk (j + 1) (by omega) (by omega), hxk (j + 1 + 1) (by omega) (by omega),
          hxk (j + 1 + 2) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel, show j + 1 + 1 - 1 = j + 1 by omega,
          show j + 1 + 2 - 1 = j + 2 by omega]
        exact h3 j (by omega)
    · simp [x]
    · rw [hxk 1 (by omega) (by omega)]
      exact hy0
    · rw [hxk 2 (by omega) (by omega)]
      exact hy1

/-- A cyclic solution gives a true diagonal entry of the product. -/
theorem solution_diag (ρ : Row) (rest : List Row) (hr : 1 ≤ rest.length) (x : Nat → Bool)
    (hx : Solution (ρ :: rest) x) : prod (ρ :: rest) (x 0, x 1) (x 0, x 1) = true := by
  obtain ⟨hρ, hp⟩ := (prefix_iff ρ rest hr (x 0) (x 1) (x 2)).mp ⟨x, hx, rfl, rfl, rfl⟩
  simp only [prod]
  rw [mul_iff]
  refine ⟨(x 1, x 2), ?_, hp⟩
  simp [rowMat, hρ]

/-! ## The blocks -/

def row (b m : Nat) : Row := ⟨b, m⟩

def blockA : List Row := [row 0 0, row 0 0, row 1 2]
def blockB : List Row := [row 0 0, row 2 2, row 1 1, row 0 1]
def blockC : List Row := [row 1 0, row 2 2, row 1 1, row 0 1]
def blockD : List Row := [row 0 0, row 1 2]

/-- `A^q`. -/
def reps : Nat → List Row
  | 0 => []
  | q + 1 => blockA ++ reps q

theorem prod_congr (l : List Row) (X Y : List Row) (h : prod X = prod Y) :
    prod (l ++ X) = prod (l ++ Y) := by
  induction l with
  | nil => exact h
  | cons ρ l ih => simp only [List.cons_append, prod, ih]

theorem mat_ext (M N : Mat) (h : ∀ a b c d : Bool, M (a, b) (c, d) = N (a, b) (c, d)) : M = N := by
  funext s t
  exact h s.1 s.2 t.1 t.2

/-- The products displayed in the note. -/
theorem prod_AA : prod (blockA ++ blockA) = prod blockA := mat_ext _ _ (by decide)
theorem prod_AB : prod (blockA ++ blockB) = prod blockB := mat_ext _ _ (by decide)
theorem prod_DAC : prod (blockD ++ (blockA ++ blockC)) = prod (blockD ++ blockC) :=
  mat_ext _ _ (by decide)
theorem prod_AAC : prod (blockA ++ (blockA ++ blockC)) = prod (blockA ++ blockC) :=
  mat_ext _ _ (by decide)

/-- The negative product has zero diagonal. -/
theorem diag_B : ∀ a b : Bool, prod blockB (a, b) (a, b) = false := by decide

theorem prod_negative (q : Nat) : prod (reps q ++ blockB) = prod blockB := by
  induction q with
  | zero => rfl
  | succ q ih =>
    show prod (blockA ++ reps q ++ blockB) = prod blockB
    rw [List.append_assoc, prod_congr blockA _ _ ih, prod_AB]

theorem prod_tail (q : Nat) : prod (blockD ++ (reps q ++ blockC)) = prod (blockD ++ blockC) := by
  cases q with
  | zero => rfl
  | succ q =>
    have h : prod (reps (q + 1) ++ blockC) = prod (blockA ++ blockC) := by
      induction q with
      | zero => rfl
      | succ q ih =>
        show prod (blockA ++ reps (q + 1) ++ blockC) = prod (blockA ++ blockC)
        rw [List.append_assoc, prod_congr blockA _ _ ih, prod_AAC]
    rw [prod_congr blockD _ _ h, prod_DAC]

theorem length_reps (q : Nat) : (reps q).length = 3 * q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [reps, List.length_append, ih, blockA, List.length_cons, List.length_nil]
    omega

/-- **The negative control `A^q B` has no cyclic solution.** -/
theorem negative_infeasible (q : Nat) (x : Nat → Bool) : ¬ Solution (reps q ++ blockB) x := by
  intro hx
  cases q with
  | zero =>
    have := solution_diag (row 0 0) [row 2 2, row 1 1, row 0 1] (by decide) x hx
    change prod blockB (x 0, x 1) (x 0, x 1) = true at this
    rw [diag_B] at this
    exact absurd this (by decide)
  | succ q =>
    have hrows : reps (q + 1) ++ blockB = row 0 0 :: (row 0 0 :: row 1 2 :: (reps q ++ blockB)) :=
      rfl
    rw [hrows] at hx
    have := solution_diag _ _ (by simp) x hx
    rw [← hrows, prod_negative, diag_B] at this
    exact absurd this (by decide)

/-! ## The positive control -/

/-- A cyclic solution together with its binary pivots. -/
def SolutionZ (rows : List Row) (x z : Nat → Bool) : Prop :=
  (∀ i, x (i + rows.length) = x i) ∧
    ∀ i (h : i < rows.length), rowEq rows[i] (x i) (x (i + 1)) (x (i + 2)) (z i) = true

/-- The projection `R` on `(x_0, x_1, x_2, z_0)`. -/
def projR : List (List Bool) :=
  [[false, false, false, false], [false, true, true, true], [true, false, true, true],
    [true, true, false, true], [true, true, true, false]]

theorem rowEq_allowed (ρ : Row) (a b c z : Bool) (h : rowEq ρ a b c z = true) :
    allowed ρ a b c = true := by
  unfold allowed
  cases z <;> simp [h]

theorem allowed_witness (ρ : Row) (a b c : Bool) (h : allowed ρ a b c = true) :
    rowEq ρ a b c (rowEq ρ a b c true) = true := by
  unfold allowed at h
  cases ht : rowEq ρ a b c true
  · rw [ht, Bool.or_false] at h
    exact h
  · exact ht

/-- The finite table behind the projection. -/
theorem projR_table : ∀ a b c d : Bool,
    (rowEq (row 0 0) a b c d && prod (blockD ++ blockC) (b, c) (a, b)) =
      decide ([a, b, c, d] ∈ projR) := by
  decide

/-- **The projection of the positive control.** For every `q ≥ 1`, the words
`(x_0, x_1, x_2, z_0)` of the cyclic solutions of `A^q C` are exactly the five words of `R`. -/
theorem positive_projection (q : Nat) (a b c d : Bool) :
    (∃ x z, SolutionZ (reps (q + 1) ++ blockC) x z ∧ x 0 = a ∧ x 1 = b ∧ x 2 = c ∧ z 0 = d) ↔
      [a, b, c, d] ∈ projR := by
  have hrows : reps (q + 1) ++ blockC = row 0 0 :: (blockD ++ (reps q ++ blockC)) := rfl
  have hlen : 1 ≤ (blockD ++ (reps q ++ blockC)).length := by simp [blockD]
  have htab := projR_table a b c d
  rw [hrows]
  constructor
  · rintro ⟨x, z, ⟨hper, hsol⟩, rfl, rfl, rfl, rfl⟩
    have h0 := hsol 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hS : Solution (row 0 0 :: (blockD ++ (reps q ++ blockC))) x :=
      ⟨hper, fun i h => rowEq_allowed _ _ _ _ _ (hsol i h)⟩
    obtain ⟨_, hp⟩ := (prefix_iff _ _ hlen (x 0) (x 1) (x 2)).mp ⟨x, hS, rfl, rfl, rfl⟩
    rw [prod_tail] at hp
    rw [h0, hp, Bool.and_true] at htab
    exact of_decide_eq_true htab.symm
  · intro hR
    rw [decide_eq_true hR, Bool.and_eq_true] at htab
    obtain ⟨h0, hp⟩ := htab
    obtain ⟨x, ⟨hper, hsol⟩, hx0, hx1, hx2⟩ := (prefix_iff _ _ hlen a b c).mpr
      ⟨rowEq_allowed _ _ _ _ _ h0, by rw [prod_tail]; exact hp⟩
    let rows := row 0 0 :: (blockD ++ (reps q ++ blockC))
    let z : Nat → Bool := fun i => if i = 0 then d else
      if h : i < rows.length then rowEq rows[i] (x i) (x (i + 1)) (x (i + 2)) true else false
    refine ⟨x, z, ⟨hper, ?_⟩, hx0, hx1, hx2, by simp [z]⟩
    intro i h
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, z, ↓reduceIte, Nat.zero_add]
      rw [hx0, hx1, hx2]
      exact h0
    | succ j =>
      have hz : z (j + 1) = rowEq rows[j + 1] (x (j + 1)) (x (j + 1 + 1)) (x (j + 1 + 2)) true := by
        have h' : j + 1 < rows.length := h
        simp only [z, Nat.add_one_ne_zero, ↓reduceIte]
        rw [dite_eq_left_of_eq_true (eq_true h')]
      rw [hz]
      exact allowed_witness _ _ _ _ (hsol (j + 1) h)

/-- The positive control has cyclic solutions for every `q ≥ 1`. -/
theorem positive_feasible (q : Nat) : ∃ x z, SolutionZ (reps (q + 1) ++ blockC) x z := by
  obtain ⟨x, z, h, _⟩ := (positive_projection q false false false false).mpr (by decide)
  exact ⟨x, z, h⟩

/-- With no copies of A, the first row of C rules out 0000, a member of R. -/
theorem projection_zero_repetitions :
    [false, false, false, false] ∈ projR ∧
    ¬ ∃ x z, SolutionZ blockC x z ∧ x 0 = false ∧ x 1 = false ∧
      x 2 = false ∧ z 0 = false := by
  refine ⟨by decide, ?_⟩
  rintro ⟨x, z, hs, h0, h1, h2, hz⟩
  have bad := hs.2 0 (by decide)
  rw [h0, show 0 + 1 = 1 by rfl, h1, show 0 + 2 = 2 by rfl, h2, hz] at bad
  exact (by decide : rowEq blockC[0] false false false false ≠ true) bad

/-! ## The last step of Section 4 -/

/-- A digraph on four vertices without loops or opposite pairs: for each pair `i < j` of
`{0,1,2,3}`, no arc, `i → j`, or `j → i`. -/
def arc (o : Nat → Nat) (i j : Nat) : Bool :=
  let p := if i < j then i * 4 + j else j * 4 + i
  (i < j && o p == 1) || (j < i && o p == 2)

def cyclicTriple (o : Nat → Nat) (i j k : Nat) : Bool :=
  (arc o i j && arc o j k && arc o k i) || (arc o i k && arc o k j && arc o j i)

def cyclicCount (o : Nat → Nat) : Nat :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)].countP (fun t => cyclicTriple o t.1 t.2.1 t.2.2)

/-- The six pairs. -/
def orient (c01 c02 c03 c12 c13 c23 : Nat) : Nat → Nat := fun p =>
  if p = 1 then c01 else if p = 2 then c02 else if p = 3 then c03 else
  if p = 6 then c12 else if p = 7 then c13 else if p = 11 then c23 else 0

/-- **At most two of the four triples are cyclic**, over all `3^6 = 729` digraphs on four
vertices without loops or opposite pairs. In particular the four triples cannot all be cyclic,
which is the contradiction of Section 4. -/
theorem four_triples : ∀ c01 c02 c03 c12 c13 c23 : Fin 3,
    cyclicCount (orient c01 c02 c03 c12 c13 c23) ≤ 2 := by
  decide

end SignedWindows

end OpenNotebook
