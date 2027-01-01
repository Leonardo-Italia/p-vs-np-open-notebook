import OpenNotebook.SignedWindows
import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# Counting packet lifts of signed windows (Note 21)

A local weight assigns a natural number to each row and three consecutive bits. The weighted
matrix of a row has the local weight as its entry from `ab` to `bc`, and zero elsewhere.
`trace_cyclic` proves that the trace of the product of these matrices is the sum, over all cyclic
bit words, of the product of the local weights of the windows. `wprod_pos` proves that a weighted
entry is positive exactly when the Boolean entry of Section 3 is true, when the weight is positive
exactly on allowed windows.

The packet weight of the note is zero when the pivot would be `2`, two when the first two signed
terms `s₀ x + s₁ y` vanish modulo three, and one otherwise, with `s = (-1)^m` for the mask bit
`m`.

* `weighted_A`: the weighted block `A` of the note, lower triangular in the order `00, 10, 01, 11`
  with diagonal `8, 2, 1, 1` (`weighted_A_triangular`).
* `cayley_hamilton`: `A⁴ + 37 A² + 16 I = 12 A³ + 42 A` for the weighted block, applied to any
  matrix.
* `positive_trace`: `tr(A^q C) = 2^(3q+1) + 2^(q+5) - 4q - 22` for every `q`, including `q = 0`.
* `negative_trace`: `tr(A^q B) = 0` for every `q`.
* `seven_windows`: at `q = 1` the seven feasible Boolean vectors carry `54` packet assignments.

That the packet weight counts the codes of the decoded packet tables is the modelling step of the
note and is not formalized.
-/

namespace OpenNotebook

namespace SignedWindows

/-! ## Sums over lists -/

theorem sum_map_mul {α : Type} (l : List α) (k : Nat) (f : α → Nat) :
    (l.map fun x => k * f x).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_pos_iff {α : Type} (l : List α) (f : α → Nat) :
    0 < (l.map f).sum ↔ ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    constructor
    · intro h
      by_cases hx : 0 < f x
      · exact ⟨x, Or.inl rfl, hx⟩
      · obtain ⟨y, hy, hy'⟩ := ih.mp (by omega)
        exact ⟨y, Or.inr hy, hy'⟩
    · rintro ⟨y, rfl | hy, hy'⟩
      · omega
      · have := ih.mpr ⟨y, hy, hy'⟩
        omega

theorem sum_allBoolLists_succ (n : Nat) (f : List Bool → Nat) :
    ((allBoolLists (n + 1)).map f).sum =
      ((allBoolLists n).map fun l => f (false :: l) + f (true :: l)).sum := by
  simp only [allBoolLists]
  generalize allBoolLists n = L
  induction L with
  | nil => rfl
  | cons l L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ih]
    omega

theorem sum_allBoolLists_add (n k : Nat) (f : List Bool → Nat) :
    ((allBoolLists (n + k)).map f).sum =
      ((allBoolLists n).map fun l₁ => ((allBoolLists k).map fun l₂ => f (l₁ ++ l₂)).sum).sum := by
  induction n generalizing f with
  | zero => simp [allBoolLists]
  | succ n ih =>
    rw [show n + 1 + k = (n + k) + 1 by omega, sum_allBoolLists_succ (n + k), sum_map_add_nat, ih, ih,
      sum_allBoolLists_succ n, sum_map_add_nat]
    simp only [List.cons_append]

/-! ## Weighted transfer matrices -/

abbrev NMat := State → State → Nat

def nmul (M N : NMat) : NMat := fun s t => (states.map fun u => M s u * N u t).sum

def nid : NMat := fun s t => if s = t then 1 else 0

def trace (M : NMat) : Nat := (states.map fun s => M s s).sum

instance : Inhabited Row := ⟨⟨0, 0⟩⟩

/-- A local weight of a row and three consecutive bits. Rows are of any type `R`: the rows of the
note, or rows that may be deleted. -/
abbrev Weight (R : Type) := R → Bool → Bool → Bool → Nat

variable {R : Type}

/-- The weighted matrix of a row: the entry from `ab` to `bc` is the local weight. -/
def wMat (w : Weight R) (ρ : R) : NMat := fun s t => if s.2 = t.1 then w ρ s.1 s.2 t.2 else 0

/-- The product of the weighted matrices, in row order. -/
def wprod (w : Weight R) : List R → NMat
  | [] => nid
  | ρ :: rest => nmul (wMat w ρ) (wprod w rest)

theorem nmat_ext (M N : NMat) (h : ∀ a b c d : Bool, M (a, b) (c, d) = N (a, b) (c, d)) :
    M = N := by
  funext s t
  exact h s.1 s.2 t.1 t.2

theorem nmul_assoc (M N P : NMat) : nmul (nmul M N) P = nmul M (nmul N P) := by
  funext s t
  simp only [nmul, states, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

theorem nid_nmul (N : NMat) : nmul nid N = N := by
  funext s t
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> simp [nmul, nid, states]

theorem wprod_append (w : Weight R) (l₁ l₂ : List R) :
    wprod w (l₁ ++ l₂) = nmul (wprod w l₁) (wprod w l₂) := by
  induction l₁ with
  | nil => simp only [List.nil_append, wprod, nid_nmul]
  | cons ρ l ih => simp only [List.cons_append, wprod, ih, nmul_assoc]

theorem nmul_wMat (w : Weight R) (ρ : R) (N : NMat) (a b : Bool) (t : State) :
    nmul (wMat w ρ) N (a, b) t = w ρ a b false * N (b, false) t + w ρ a b true * N (b, true) t := by
  cases b <;> simp [nmul, wMat, states]

/-! ## Path semantics -/

/-- The product of the local weights along an open word: row `i` reads the bits `i, i+1, i+2`. -/
def openW (w : Weight R) : List R → List Bool → Nat
  | [], _ => 1
  | ρ :: rest, a :: b :: c :: v => w ρ a b c * openW w rest (b :: c :: v)
  | _ :: _, _ => 0

/-- The last pair state of a word that starts with `a b`. -/
def fin2 : Bool → Bool → List Bool → State
  | a, b, [] => (a, b)
  | _, b, c :: v => fin2 b c v

theorem mul_ite_zero (k x : Nat) (p : Prop) [Decidable p] :
    (k * if p then x else 0) = if p then k * x else 0 := by
  split <;> simp

/-- An entry of the weighted product is the total weight of the words joining its two states. -/
theorem wprod_open (w : Weight R) (rows : List R) : ∀ (a b : Bool) (t : State),
    wprod w rows (a, b) t = ((allBoolLists rows.length).map fun v =>
      if fin2 a b v = t then openW w rows (a :: b :: v) else 0).sum := by
  induction rows with
  | nil =>
    intro a b t
    simp [wprod, nid, allBoolLists, fin2, openW]
    rfl
  | cons ρ rest ih =>
    intro a b t
    simp only [wprod, List.length_cons]
    rw [nmul_wMat, ih, ih, sum_allBoolLists_succ, sum_map_add_nat, ← sum_map_mul, ← sum_map_mul]
    simp only [fin2, openW, mul_ite_zero]
    rfl

theorem fin2_append (y : List Bool) : ∀ a b c d : Bool, fin2 a b (y ++ [c, d]) = (c, d) := by
  induction y with
  | nil => intro a b c d; rfl
  | cons e y ih => intro a b c d; exact ih b e c d

theorem allBoolLists_two :
    allBoolLists 2 = [[false, false], [true, false], [false, true], [true, true]] := rfl

/-- The closed words through `ab` are the words `y ++ [a, b]`. -/
theorem closed_sum (w : Weight R) (rows : List R) (k : Nat) (a b : Bool) :
    ((allBoolLists (k + 2)).map fun v =>
      if fin2 a b v = (a, b) then openW w rows (a :: b :: v) else 0).sum =
    ((allBoolLists k).map fun y => openW w rows (a :: b :: (y ++ [a, b]))).sum := by
  rw [sum_allBoolLists_add k 2]
  congr 1
  apply List.map_congr_left
  intro y _
  rw [allBoolLists_two]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fin2_append]
  cases a <;> cases b <;> simp

/-- The index form of `openW`. -/
theorem openW_eq [Inhabited R] (w : Weight R) (rows : List R) : ∀ v : List Bool, rows.length + 2 ≤ v.length →
    openW w rows v = ((List.range rows.length).map fun i =>
      w (rows.getD i default) (v.getD i false) (v.getD (i + 1) false) (v.getD (i + 2) false)).prod := by
  induction rows with
  | nil => intro v _; rfl
  | cons ρ rest ih =>
    intro v hv
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, u⟩⟩⟩
    · simp only [List.length_cons, List.length_nil] at hv; omega
    · simp only [List.length_cons, List.length_nil] at hv; omega
    · simp only [List.length_cons, List.length_nil] at hv; omega
    · simp only [List.length_cons] at hv
      simp only [openW, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.prod_cons]
      rw [ih (b :: c :: u) (by simp only [List.length_cons]; omega)]
      congr 1

/-- **The weight of a cyclic word**: the product over the windows `i` of the local weight of row
`i` at the bits `i, i+1, i+2`, indices modulo the number of rows. -/
def cycWeight [Inhabited R] (w : Weight R) (rows : List R) (x : List Bool) : Nat :=
  ((List.range rows.length).map fun i =>
    w (rows.getD i default) (x.getD (i % rows.length) false) (x.getD ((i + 1) % rows.length) false)
      (x.getD ((i + 2) % rows.length) false)).prod

theorem cyc_open [Inhabited R] (w : Weight R) (rows : List R) (a b : Bool) (y : List Bool)
    (h : rows.length = y.length + 2) :
    cycWeight w rows (a :: b :: y) = openW w rows (a :: b :: (y ++ [a, b])) := by
  have hlen : rows.length + 2 ≤ (a :: b :: (y ++ [a, b])).length := by
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  rw [openW_eq w rows _ hlen]
  unfold cycWeight
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hv : ∀ j, j < rows.length + 2 →
      (a :: b :: (y ++ [a, b])).getD j false = (a :: b :: y).getD (j % rows.length) false := by
    intro j hj
    have happ : a :: b :: (y ++ [a, b]) = (a :: b :: y) ++ [a, b] := rfl
    have hx : (a :: b :: y).length = rows.length := by simp only [List.length_cons]; omega
    rw [happ]
    by_cases hjn : j < rows.length
    · rw [Nat.mod_eq_of_lt hjn]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hx]
      by_cases hje : j = rows.length
      · subst hje
        rw [Nat.mod_self, Nat.sub_self]
        rfl
      · have hj1 : j = rows.length + 1 := by omega
        subst hj1
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]
        rfl
  rw [hv i (by omega), hv (i + 1) (by omega), hv (i + 2) (by omega)]

/-- **A diagonal entry and cyclic words.** The diagonal entry at `ab` is the sum, over the cyclic
words starting with `a b`, of the product of the local weights of the windows. -/
theorem diag_cyclic [Inhabited R] (w : Weight R) (rows : List R) (k : Nat)
    (hk : rows.length = k + 2) (a b : Bool) :
    wprod w rows (a, b) (a, b) =
      ((allBoolLists k).map fun y => cycWeight w rows (a :: b :: y)).sum := by
  rw [wprod_open, hk, closed_sum]
  congr 1
  apply List.map_congr_left
  intro y hy
  have hyl : y.length = k := (mem_allBoolLists k y).mp hy
  rw [cyc_open w rows a b y (by omega)]

/-- **Trace and cyclic words.** The trace of the weighted product is the sum, over all cyclic bit
words, of the product of the local weights of the windows. -/
theorem trace_cyclic [Inhabited R] (w : Weight R) (rows : List R) (h : 2 ≤ rows.length) :
    trace (wprod w rows) = ((allBoolLists rows.length).map (cycWeight w rows)).sum := by
  obtain ⟨k, hk⟩ : ∃ k, rows.length = k + 2 := ⟨rows.length - 2, by omega⟩
  have hL : trace (wprod w rows) = ((allBoolLists k).map fun y =>
      (openW w rows (false :: false :: (y ++ [false, false])) +
        openW w rows (true :: false :: (y ++ [true, false]))) +
      (openW w rows (false :: true :: (y ++ [false, true])) +
        openW w rows (true :: true :: (y ++ [true, true])))).sum := by
    simp only [trace, states, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [wprod_open, wprod_open, wprod_open, wprod_open, hk, closed_sum, closed_sum, closed_sum,
      closed_sum, sum_map_add_nat, sum_map_add_nat, sum_map_add_nat]
    omega
  rw [hL, hk, sum_allBoolLists_succ, sum_allBoolLists_succ]
  congr 1
  apply List.map_congr_left
  intro y hy
  have hyl : y.length = k := (mem_allBoolLists k y).mp hy
  rw [cyc_open w rows _ _ y (by omega), cyc_open w rows _ _ y (by omega),
    cyc_open w rows _ _ y (by omega), cyc_open w rows _ _ y (by omega)]

/-! ## Positive entries and the Boolean transfer -/

/-- The Boolean matrix of a local predicate: `ab → bc` when the predicate holds. -/
def bMat (ok : R → Bool → Bool → Bool → Bool) (ρ : R) : Mat :=
  fun s t => decide (s.2 = t.1) && ok ρ s.1 s.2 t.2

/-- The product of the Boolean matrices, in row order. -/
def bprod (ok : R → Bool → Bool → Bool → Bool) : List R → Mat
  | [] => one
  | ρ :: rest => mul (bMat ok ρ) (bprod ok rest)

/-- The product of Section 3 is the Boolean product of the predicate `allowed`. -/
theorem prod_eq_bprod (rows : List Row) : prod rows = bprod allowed rows := by
  induction rows with
  | nil => rfl
  | cons ρ rest ih => exact congrArg (mul (rowMat ρ)) ih

theorem wMat_pos (ok : R → Bool → Bool → Bool → Bool) (w : Weight R)
    (hw : ∀ ρ a b c, 0 < w ρ a b c ↔ ok ρ a b c = true) (ρ : R) (s u : State) :
    0 < wMat w ρ s u ↔ bMat ok ρ s u = true := by
  unfold wMat bMat
  by_cases h : s.2 = u.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), hw]
    simp [h]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp [h]

/-- **A weighted entry is positive exactly when the Boolean entry is true**, for a weight that is
positive exactly where the local predicate holds. -/
theorem wprod_pos (ok : R → Bool → Bool → Bool → Bool) (w : Weight R)
    (hw : ∀ ρ a b c, 0 < w ρ a b c ↔ ok ρ a b c = true)
    (rows : List R) : ∀ s t, 0 < wprod w rows s t ↔ bprod ok rows s t = true := by
  induction rows with
  | nil =>
    intro s t
    simp only [wprod, nid, bprod, one]
    by_cases h : s = t <;> simp [h]
  | cons ρ rest ih =>
    intro s t
    simp only [wprod, bprod]
    rw [mul_iff]
    unfold nmul
    rw [sum_pos_iff]
    constructor
    · rintro ⟨u, _, hu⟩
      have h1 : 0 < wMat w ρ s u := Nat.pos_of_ne_zero (fun h => by simp [h] at hu)
      have h2 : 0 < wprod w rest u t := Nat.pos_of_ne_zero (fun h => by simp [h] at hu)
      exact ⟨u, (wMat_pos ok w hw ρ s u).mp h1, (ih u t).mp h2⟩
    · rintro ⟨u, h1, h2⟩
      exact ⟨u, mem_states u, Nat.mul_pos ((wMat_pos ok w hw ρ s u).mpr h1) ((ih u t).mpr h2)⟩

/-- **The negative control has zero weighted trace**, for every `q` and every weight positive
exactly on allowed windows: the Boolean transfer already excludes a closed path. -/
theorem negative_trace (w : Weight Row)
    (hw : ∀ ρ a b c, 0 < w ρ a b c ↔ allowed ρ a b c = true)
    (q : Nat) : trace (wprod w (reps q ++ blockB)) = 0 := by
  have hz : ∀ s, wprod w (reps q ++ blockB) s s = 0 := by
    intro s
    have : ¬ 0 < wprod w (reps q ++ blockB) s s := by
      rw [wprod_pos allowed w hw, ← prod_eq_bprod, prod_negative]
      obtain ⟨a, b⟩ := s
      rw [diag_B]
      decide
    omega
  simp [trace, states, hz]

/-! ## The packet weight -/

/-- The signed term `s x` with `s = (-1)^m`, as a residue modulo three. -/
def sgn (m x : Bool) : Nat := if m then (if x then 2 else 0) else x.toNat

/-- **The packet weight**: zero when no binary pivot exists, two auxiliary codes when the first two
signed terms vanish modulo three, one otherwise. -/
def packetW : Weight Row := fun ρ a b c =>
  if allowed ρ a b c = true then
    (if (sgn (maskBit ρ.mask 2) a + sgn (maskBit ρ.mask 1) b) % 3 = 0 then 2 else 1)
  else 0

/-- The indicator of an allowed window. -/
def boolW : Weight Row := fun ρ a b c => if allowed ρ a b c = true then 1 else 0

theorem packetW_pos (ρ : Row) (a b c : Bool) : 0 < packetW ρ a b c ↔ allowed ρ a b c = true := by
  unfold packetW
  by_cases h : allowed ρ a b c = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact ⟨fun _ => h, fun _ => by split <;> omega⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp [h]

theorem boolW_pos (ρ : Row) (a b c : Bool) : 0 < boolW ρ a b c ↔ allowed ρ a b c = true := by
  unfold boolW
  by_cases h : allowed ρ a b c = true <;> simp [h]

/-- A matrix given by its rows in the state order `00, 01, 10, 11`. -/
def idx : State → Nat
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

def ofRows (L : List (List Nat)) : NMat := fun s t => (L.getD (idx s) []).getD (idx t) 0

/-- The weighted block `A` of the note, rows and columns in the order `00, 01, 10, 11`:
```
8 0 0 0
0 1 2 0
0 0 2 0
0 1 3 1
```
-/
def matA : NMat
  | (false, false), (false, false) => 8
  | (false, true), (false, true) => 1
  | (false, true), (true, false) => 2
  | (true, false), (true, false) => 2
  | (true, true), (false, true) => 1
  | (true, true), (true, false) => 3
  | (true, true), (true, true) => 1
  | _, _ => 0

def matC : NMat := ofRows [[2, 16, 12, 4], [0, 4, 2, 0], [0, 8, 6, 2], [2, 0, 2, 0]]

/-- **The weighted block `A`** displayed in the note. -/
theorem weighted_A : wprod packetW blockA = matA := nmat_ext _ _ (by decide)

theorem weighted_C : wprod packetW blockC = matC := nmat_ext _ _ (by decide)

/-- The order `00, 10, 01, 11`. -/
def ord : State → Nat
  | (false, false) => 0
  | (true, false) => 1
  | (false, true) => 2
  | (true, true) => 3

/-- In the order `00, 10, 01, 11` the weighted block `A` is lower triangular with diagonal
`8, 2, 1, 1`; hence its characteristic polynomial is `(t-8)(t-2)(t-1)^2`. -/
theorem weighted_A_triangular :
    (∀ s t : State, ord s < ord t → matA s t = 0) ∧
      matA (false, false) (false, false) = 8 ∧ matA (true, false) (true, false) = 2 ∧
      matA (false, true) (false, true) = 1 ∧ matA (true, true) (true, true) = 1 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro s t
  obtain ⟨a, b⟩ := s
  obtain ⟨c, d⟩ := t
  revert a b c d
  decide

/-- **Cayley–Hamilton** for the weighted block: `A⁴ + 37 A² + 16 I = 12 A³ + 42 A`, applied to any
matrix `P`. -/
theorem cayley_hamilton (P : NMat) (s t : State) :
    nmul matA (nmul matA (nmul matA (nmul matA P))) s t + 37 * nmul matA (nmul matA P) s t +
        16 * P s t =
      12 * nmul matA (nmul matA (nmul matA P)) s t + 42 * nmul matA P s t := by
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;>
    simp [nmul, states, matA] <;> omega

/-! ## The trace formula -/

/-- `A^q P` for the weighted block `A`. -/
def applyA : Nat → NMat → NMat
  | 0, P => P
  | q + 1, P => nmul matA (applyA q P)

theorem wprod_positive (q : Nat) : wprod packetW (reps q ++ blockC) = applyA q matC := by
  induction q with
  | zero => exact weighted_C
  | succ q ih =>
    show wprod packetW (blockA ++ reps q ++ blockC) = nmul matA (applyA q matC)
    rw [List.append_assoc, wprod_append, weighted_A, ih]

/-- The weighted trace of the positive control `A^q C`. -/
def posTrace (q : Nat) : Nat := trace (wprod packetW (reps q ++ blockC))

theorem posTrace_eq (q : Nat) : posTrace q = trace (applyA q matC) := by
  unfold posTrace
  rw [wprod_positive]

/-- The recurrence given by the Cayley–Hamilton identity. -/
theorem posTrace_rec (q : Nat) :
    posTrace (q + 4) + 37 * posTrace (q + 2) + 16 * posTrace q =
      12 * posTrace (q + 3) + 42 * posTrace (q + 1) := by
  simp only [posTrace_eq]
  have h := fun s => cayley_hamilton (applyA q matC) s s
  have h1 := h (false, false)
  have h2 := h (false, true)
  have h3 := h (true, false)
  have h4 := h (true, true)
  show trace (nmul matA (nmul matA (nmul matA (nmul matA (applyA q matC))))) +
      37 * trace (nmul matA (nmul matA (applyA q matC))) + 16 * trace (applyA q matC) =
    12 * trace (nmul matA (nmul matA (nmul matA (applyA q matC)))) +
      42 * trace (nmul matA (applyA q matC))
  simp only [trace, states, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- The four values computed in the note. -/
theorem posTrace_base :
    posTrace 0 = 12 ∧ posTrace 1 = 54 ∧ posTrace 2 = 226 ∧ posTrace 3 = 1246 := by
  simp only [posTrace_eq]
  decide

theorem pow_shift (m j : Nat) : 2 ^ (m + j) = 2 ^ j * 2 ^ m := by
  rw [Nat.pow_add, Nat.mul_comm]

/-- **The trace formula** in additive form, for every `q`. -/
theorem positive_trace_add (q : Nat) :
    posTrace q + 4 * q + 22 = 2 ^ (3 * q + 1) + 2 ^ (q + 5) := by
  have key : ∀ q, (posTrace q + 4 * q + 22 = 2 ^ (3 * q + 1) + 2 ^ (q + 5)) ∧
      (posTrace (q + 1) + 4 * (q + 1) + 22 = 2 ^ (3 * (q + 1) + 1) + 2 ^ (q + 1 + 5)) ∧
      (posTrace (q + 2) + 4 * (q + 2) + 22 = 2 ^ (3 * (q + 2) + 1) + 2 ^ (q + 2 + 5)) ∧
      (posTrace (q + 3) + 4 * (q + 3) + 22 = 2 ^ (3 * (q + 3) + 1) + 2 ^ (q + 3 + 5)) := by
    intro q
    induction q with
    | zero =>
      obtain ⟨h0, h1, h2, h3⟩ := posTrace_base
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, h1, h2, h3]
    | succ q ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      refine ⟨h1, ?_, ?_, ?_⟩
      · rw [show q + 1 + 1 = q + 2 by omega]; exact h2
      · rw [show q + 1 + 2 = q + 3 by omega]; exact h3
      · have hr := posTrace_rec q
        rw [show q + 1 + 3 = q + 4 by omega]
        have e1 := pow_shift (3 * q + 1) 3
        have e2 := pow_shift (3 * q + 1) 6
        have e3 := pow_shift (3 * q + 1) 9
        have e4 := pow_shift (3 * q + 1) 12
        have f1 := pow_shift (q + 5) 1
        have f2 := pow_shift (q + 5) 2
        have f3 := pow_shift (q + 5) 3
        have f4 := pow_shift (q + 5) 4
        rw [show 3 * (q + 1) + 1 = 3 * q + 1 + 3 by omega] at h1
        rw [show 3 * (q + 2) + 1 = 3 * q + 1 + 6 by omega] at h2
        rw [show 3 * (q + 3) + 1 = 3 * q + 1 + 9 by omega] at h3
        rw [show 3 * (q + 4) + 1 = 3 * q + 1 + 12 by omega]
        rw [show q + 1 + 5 = q + 5 + 1 by omega] at h1
        rw [show q + 2 + 5 = q + 5 + 2 by omega] at h2
        rw [show q + 3 + 5 = q + 5 + 3 by omega] at h3
        rw [show q + 4 + 5 = q + 5 + 4 by omega]
        simp only [Nat.reducePow] at e1 e2 e3 e4 f1 f2 f3 f4
        omega
  exact (key q).1

/-- **The trace formula of the note**: `tr(A^q C) = 2^(3q+1) + 2^(q+5) - 4q - 22` for every `q`.
The note states it for `q ≥ 1`; it also holds at `q = 0`, where `tr C = 12`. -/
theorem positive_trace (q : Nat) : posTrace q = 2 ^ (3 * q + 1) + 2 ^ (q + 5) - 4 * q - 22 := by
  have := positive_trace_add q
  omega

/-- **Seven windows.** At `q = 1`, so `r = 7`, exactly seven cyclic bit words satisfy every
window, and together they carry `54` packet assignments. -/
theorem seven_windows :
    ((allBoolLists 7).map (cycWeight boolW (reps 1 ++ blockC))).sum = 7 ∧
      ((allBoolLists 7).map (cycWeight packetW (reps 1 ++ blockC))).sum = 54 := by
  have hl : (reps 1 ++ blockC).length = 7 := rfl
  have e1 := trace_cyclic boolW (reps 1 ++ blockC) (by rw [hl]; omega)
  have e2 := trace_cyclic packetW (reps 1 ++ blockC) (by rw [hl]; omega)
  rw [hl] at e1 e2
  rw [← e1, ← e2]
  refine ⟨?_, posTrace_base.2.1⟩
  rw [wprod_append]
  decide

end SignedWindows

end OpenNotebook
