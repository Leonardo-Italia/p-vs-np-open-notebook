import OpenNotebook.LocalMinima
import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# A parsimonious encoding into sparse 4-CNF (Note 01)

A selection cycle on `N` columns lists its bit positions in cyclic order; edge `p` joins
`order[p]` and `order[p+1]`, cyclically. The formula has one variable per edge (`0, …, N-1`)
and one per internal carry (`N + v` is the carry out of column `v`, for `v + 1 < N`), so
`2N - 1` variables. The external carries are zero.

At column `v = order[p]` the free local bits are the two incident edge bits `a, b`, the incoming
carry `c` unless `v = 0`, and the outgoing carry `d` unless `v = N - 1`. For every assignment of
these bits violating `a + b + c = t_v + 2d`, the formula contains the clause excluding just that
assignment.

`cnf_iff` proves that an assignment satisfies the formula exactly when every column equation
holds. `sparse_parsimonious` proves that restriction to the edge bits is a bijection from models
to subsets of target weight, and `cnf_size` that there are at most `12 N` clauses, each of width
at most four.
-/

namespace OpenNotebook.SparseCNF

open OpenNotebook OpenNotebook.LocalMinima

/-! ## Clauses -/

/-- A literal `(x, b)` is true when variable `x` has value `b`. -/
abbrev Literal := Nat × Bool
abbrev Clause := List Literal

def ClauseTrue (σ : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, σ l.1 = l.2

def CNFTrue (σ : Nat → Bool) (F : List Clause) : Prop := ∀ c ∈ F, ClauseTrue σ c

/-- The clause excluding just the assignment `vals` to `vars`: the positive literal for an
assigned zero and the negative literal for an assigned one. -/
def exclude (vars : List Nat) (vals : List Bool) : Clause :=
  List.zipWith (fun x b => (x, !b)) vars vals

theorem clause_exclude (σ : Nat → Bool) (vars : List Nat) (vals : List Bool)
    (hlen : vals.length = vars.length) :
    ClauseTrue σ (exclude vars vals) ↔ vars.map σ ≠ vals := by
  induction vars generalizing vals with
  | nil =>
    cases vals with
    | nil => simp [ClauseTrue, exclude]
    | cons b bs => simp at hlen
  | cons x xs ih =>
    cases vals with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have := ih bs hlen
      simp only [ClauseTrue, exclude, List.zipWith_cons_cons, List.mem_cons, exists_eq_or_imp,
        List.map_cons, ne_eq, List.cons.injEq, not_and] at this ⊢
      rw [this]
      cases σ x <;> cases b <;> simp

theorem mem_exclude (vars : List Nat) (vals : List Bool) (l : Literal)
    (hl : l ∈ exclude vars vals) : l.1 ∈ vars := by
  induction vars generalizing vals with
  | nil => simp [exclude] at hl
  | cons x xs ih =>
    cases vals with
    | nil => simp [exclude] at hl
    | cons b bs =>
      simp only [exclude, List.zipWith_cons_cons, List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp
      · exact List.mem_cons_of_mem _ (ih bs hl)

/-- The clauses of a local constraint: one for every violating assignment. -/
def localClauses (vars : List Nat) (valid : List Bool → Bool) : List Clause :=
  ((allBoolLists vars.length).filter (fun vals => !valid vals)).map (exclude vars)

theorem localClauses_iff (σ : Nat → Bool) (vars : List Nat) (valid : List Bool → Bool) :
    CNFTrue σ (localClauses vars valid) ↔ valid (vars.map σ) = true := by
  constructor
  · intro h
    cases hv : valid (vars.map σ) with
    | true => rfl
    | false =>
      exfalso
      have hmem : exclude vars (vars.map σ) ∈ localClauses vars valid := by
        unfold localClauses
        refine List.mem_map.mpr ⟨vars.map σ, ?_, rfl⟩
        rw [List.mem_filter, mem_allBoolLists]
        simp [hv]
      have := (clause_exclude σ vars (vars.map σ) (by simp)).1 (h _ hmem)
      exact this rfl
  · intro hv c hc
    unfold localClauses at hc
    obtain ⟨vals, hvals, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_filter, mem_allBoolLists] at hvals
    rw [clause_exclude σ vars vals hvals.1]
    intro heq
    rw [heq] at hv
    simp [hv] at hvals

theorem localClauses_width (vars : List Nat) (valid : List Bool → Bool) :
    ∀ c ∈ localClauses vars valid, c.length = vars.length := by
  intro c hc
  unfold localClauses at hc
  obtain ⟨vals, hvals, rfl⟩ := List.mem_map.mp hc
  rw [List.mem_filter, mem_allBoolLists] at hvals
  simp [exclude, hvals.1]

/-! ## The formula of a selection cycle -/

section Formula

variable (N : Nat)

/-- The incoming carry of column `v`. -/
def carryIn (σ : Nat → Bool) (v : Nat) : Bool := if v = 0 then false else σ (N + v - 1)

/-- The outgoing carry of column `v`. -/
def carryOut (σ : Nat → Bool) (v : Nat) : Bool := if v + 1 < N then σ (N + v) else false

/-- The free local bits of column `v` at cyclic position `p`. -/
def colVars (p v : Nat) : List Nat :=
  [prevPos N p, p] ++ (if v = 0 then [] else [N + v - 1]) ++ (if v + 1 < N then [N + v] else [])

/-- The column equation on an assignment of the local bits. -/
def colCheck (v : Nat) (t : Bool) (vals : List Bool) : Bool :=
  let a := vals.getD 0 false
  let b := vals.getD 1 false
  let c := if v = 0 then false else vals.getD 2 false
  let d := if v + 1 < N then vals.getD (if v = 0 then 2 else 3) false else false
  a.toNat + b.toNat + c.toNat == t.toNat + 2 * d.toNat

end Formula

/-- The 4-CNF of the cycle `order` with target bits `bits`. -/
def cnf (order : List Nat) (bits : List Bool) : List Clause :=
  (List.range bits.length).flatMap fun p =>
    localClauses (colVars bits.length p (order.getD p 0))
      (colCheck bits.length (order.getD p 0) (bits.getD (order.getD p 0) false))

/-- The equation of the column at cyclic position `p`. -/
def ColumnEq (order : List Nat) (bits : List Bool) (σ : Nat → Bool) (p : Nat) : Prop :=
  (σ (prevPos bits.length p)).toNat + (σ p).toNat +
      (carryIn bits.length σ (order.getD p 0)).toNat =
    (bits.getD (order.getD p 0) false).toNat + 2 * (carryOut bits.length σ (order.getD p 0)).toNat

theorem colCheck_map (N p v : Nat) (t : Bool) (σ : Nat → Bool) :
    colCheck N v t ((colVars N p v).map σ) = true ↔
      (σ (prevPos N p)).toNat + (σ p).toNat + (carryIn N σ v).toNat =
        t.toNat + 2 * (carryOut N σ v).toNat := by
  unfold colCheck colVars carryIn carryOut
  by_cases h1 : v + 1 < N
  · simp only [h1, ↓reduceIte]
    by_cases h0 : v = 0
    · simp only [h0, ↓reduceIte]
      simp
    · simp only [h0, ↓reduceIte]
      simp
  · simp only [h1, ↓reduceIte]
    by_cases h0 : v = 0
    · simp only [h0, ↓reduceIte]
      simp
    · simp only [h0, ↓reduceIte]
      simp

/-- **The formula expresses the column equations.** -/
theorem cnf_iff (order : List Nat) (bits : List Bool) (σ : Nat → Bool) :
    CNFTrue σ (cnf order bits) ↔ ∀ p, p < bits.length → ColumnEq order bits σ p := by
  constructor
  · intro h p hp
    have := (localClauses_iff σ _ _).1 (fun c hc => h c (List.mem_flatMap.mpr
      ⟨p, List.mem_range.mpr hp, hc⟩))
    exact (colCheck_map _ _ _ _ σ).1 this
  · intro h c hc
    obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
    exact (localClauses_iff σ _ _).2 ((colCheck_map _ _ _ _ σ).2 (h p (List.mem_range.mp hp))) c hc

/-! ## Column equations and carry chains -/

/-- A carry chain through consecutive columns, read position by position. -/
theorem segment_iff (D : Nat → Nat) (bits : List Bool) (off : Nat) (inc : Bool) (cs : List Bool) :
    CarrySegment (columnsFrom D bits off) inc false cs ↔
      cs.length = bits.length ∧
      (∀ i, i < bits.length → D (off + i) + (if i = 0 then inc else cs.getD (i - 1) false).toNat =
        (bits.getD i false).toNat + 2 * (cs.getD i false).toNat) ∧
      (if bits.length = 0 then inc = false else cs.getD (bits.length - 1) false = false) := by
  induction bits generalizing off inc cs with
  | nil =>
    cases cs with
    | nil => simp [columnsFrom, CarrySegment]
    | cons c cs => simp [columnsFrom, CarrySegment]
  | cons t rest ih =>
    cases cs with
    | nil => simp [columnsFrom, CarrySegment]
    | cons out cs =>
      simp only [columnsFrom, CarrySegment]
      rw [ih (off + 1) out cs]
      constructor
      · rintro ⟨h0, hlen, hall, hfin⟩
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => simpa using h0
          | succ j =>
            have := hall j (by simp at hi; omega)
            rw [show off + (j + 1) = off + 1 + j by omega]
            cases j with
            | zero => simpa using this
            | succ k => simpa using this
        · simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          cases hr : rest.length with
          | zero =>
            simp only [hr, ↓reduceIte] at hfin
            simp only [List.getD_cons_zero]
            exact hfin
          | succ k =>
            simp only [hr, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hfin
            simp only [List.getD_cons_succ]
            exact hfin
      · rintro ⟨hlen, hall, hfin⟩
        refine ⟨?_, by simpa using hlen, ?_, ?_⟩
        · have := hall 0 (by simp)
          simpa using this
        · intro j hj
          have := hall (j + 1) (by simp; omega)
          rw [show off + (j + 1) = off + 1 + j by omega] at this
          cases j with
          | zero => simpa using this
          | succ k => simpa using this
        · simp only [List.length_cons, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel] at hfin
          cases hr : rest.length with
          | zero =>
            rw [hr] at hfin
            simp only [↓reduceIte]
            simpa using hfin
          | succ k =>
            rw [hr] at hfin
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            simpa using hfin

section Cycle

variable (order : List Nat) (bits : List Bool)

/-- The edge bits of an assignment. -/
def edgeBits (σ : Nat → Bool) : List Bool := (List.range bits.length).map σ

/-- The outgoing carries of an assignment, with the last one zero. -/
def carryBits (σ : Nat → Bool) : List Bool := (List.range bits.length).map (carryOut bits.length σ)

theorem getD_of_lt (l : List Nat) (p : Nat) (h : p < l.length) : l.getD p 0 = l[p] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem perm_lt (hperm : order.Perm (List.range bits.length)) (p : Nat) (hp : p < bits.length) :
    order.getD p 0 < bits.length := by
  have hlen : order.length = bits.length := by simpa using hperm.length_eq
  have hmem : order.getD p 0 ∈ order := by
    rw [getD_of_lt order p (by omega)]
    exact List.getElem_mem _
  exact List.mem_range.mp (hperm.mem_iff.mp hmem)

theorem perm_idx (hperm : order.Perm (List.range bits.length)) (p : Nat) (hp : p < bits.length) :
    order.idxOf (order.getD p 0) = p := by
  have hlen : order.length = bits.length := by simpa using hperm.length_eq
  have hnd : order.Nodup := hperm.nodup_iff.mpr List.nodup_range
  rw [getD_of_lt order p (by omega)]
  exact hnd.idxOf_getElem p (by omega)

theorem perm_get (hperm : order.Perm (List.range bits.length)) (v : Nat) (hv : v < bits.length) :
    order.idxOf v < bits.length ∧ order.getD (order.idxOf v) 0 = v := by
  have hlen : order.length = bits.length := by simpa using hperm.length_eq
  have hmem : v ∈ order := hperm.mem_iff.mpr (List.mem_range.mpr hv)
  have hlt := List.idxOf_lt_length_of_mem hmem
  refine ⟨by omega, ?_⟩
  rw [getD_of_lt order _ hlt]
  exact List.getElem_idxOf hlt

/-- **Column equations as a carry chain.** -/
theorem columns_iff_segment (hperm : order.Perm (List.range bits.length)) (σ : Nat → Bool) :
    (∀ p, p < bits.length → ColumnEq order bits σ p) ↔
      CarrySegment (columnsFrom (positionDegree order (edgeBits bits σ)) bits 0) false false
        (carryBits bits σ) := by
  have hlen : order.length = bits.length := by simpa using hperm.length_eq
  have hsel : (edgeBits bits σ).length = bits.length := by simp [edgeBits]
  have hcs : ∀ i, i < bits.length → (carryBits bits σ).getD i false = carryOut bits.length σ i := by
    intro i hi
    simp [carryBits, List.getD_eq_getElem?_getD, hi]
  have hin : ∀ i, i < bits.length → (if i = 0 then false else (carryBits bits σ).getD (i - 1) false) =
      carryIn bits.length σ i := by
    intro i hi
    by_cases h0 : i = 0
    · simp [h0, carryIn]
    · rw [hcs (i - 1) (by omega)]
      simp only [h0, ↓reduceIte, carryIn, carryOut, show i - 1 + 1 < bits.length by omega]
      congr 1
      omega
  have hdeg : ∀ p, p < bits.length → positionDegree order (edgeBits bits σ) (order.getD p 0) =
      (σ (prevPos bits.length p)).toNat + (σ p).toNat := by
    intro p hp
    unfold positionDegree
    rw [perm_idx order bits hperm p hp, cycleDegrees_getD _ p (by omega), hsel]
    have hprev : prevPos bits.length p < bits.length := by unfold prevPos; split <;> omega
    simp [edgeBits, List.getD_eq_getElem?_getD, hp, hprev]
  rw [segment_iff]
  constructor
  · intro h
    refine ⟨by simp [carryBits], fun i hi => ?_, ?_⟩
    · obtain ⟨hp, hv⟩ := perm_get order bits hperm i hi
      have := h _ hp
      unfold ColumnEq at this
      rw [hv] at this
      rw [Nat.zero_add, hin i hi, hcs i hi, ← hv, hdeg _ hp, hv]
      exact this
    · by_cases h0 : bits.length = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [hcs _ (by omega)]
        simp [carryOut, show ¬ (bits.length - 1 + 1 < bits.length) by omega]
  · rintro ⟨_, hall, _⟩ p hp
    have hv := perm_lt order bits hperm p hp
    have := hall _ hv
    rw [Nat.zero_add, hin _ hv, hcs _ hv, hdeg p hp] at this
    exact this

/-- The weighted sum of a selection is the value of its columns. -/
theorem cycleSum_columns (hperm : order.Perm (List.range bits.length)) (sel : List Bool)
    (hlen : sel.length = order.length) :
    cycleSum order sel = selectedValue (columnsFrom (positionDegree order sel) bits 0) := by
  have hnd : order.Nodup := hperm.nodup_iff.mpr List.nodup_range
  rw [cycleSum_eq_degrees order sel hlen, ← map_positionDegree order sel hnd hlen, powerDot,
    zipWith_map_self, (hperm.map _).sum_nat]
  have := selectedValue_columnsFrom (positionDegree order sel) bits 0
  simp only [Nat.pow_zero, Nat.one_mul] at this
  rw [this, sum_map_range']

/-- A selection reaches the target exactly when its columns have a carry chain. -/
theorem cycleSum_iff_segment (hperm : order.Perm (List.range bits.length)) (sel : List Bool)
    (hlen : sel.length = order.length) :
    cycleSum order sel = binaryValue bits ↔
      ∃ cs, CarrySegment (columnsFrom (positionDegree order sel) bits 0) false false cs := by
  rw [cycleSum_columns order bits hperm sel hlen]
  have bounded := columnsFrom_bounded (positionDegree order sel) bits 0
    (positionDegree_le_two order sel)
  have key := hasCarrySegment_iff (columnsFrom (positionDegree order sel) bits 0) false false bounded
  simp only [Bool.toNat_false, Nat.add_zero, Nat.mul_zero, targetValue_columnsFrom] at key
  rw [← key]
  rfl

end Cycle

/-! ## Models and subsets -/

section Bijection

variable (order : List Nat) (bits : List Bool)

/-- The models of the formula, as lists of `2N - 1` values. -/
abbrev Models :=
  {m : List Bool // m.length = 2 * bits.length - 1 ∧ CNFTrue (fun x => m.getD x false) (cnf order bits)}

/-- The subsets of target weight, as selection lists. -/
abbrev Subsets := {sel : List Bool // sel.length = bits.length ∧ cycleSum order sel = binaryValue bits}

theorem map_getD_range (l : List Bool) (n : Nat) (h : n ≤ l.length) :
    (List.range n).map (fun x => l.getD x false) = l.take n := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega)]

theorem restrict_spec (hperm : order.Perm (List.range bits.length)) (m : Models order bits) :
    (m.val.take bits.length).length = bits.length ∧
      cycleSum order (m.val.take bits.length) = binaryValue bits := by
  have hlen : order.length = bits.length := by simpa using hperm.length_eq
  have hN : bits.length ≤ m.val.length := by rw [m.2.1]; omega
  have hseg := (columns_iff_segment order bits hperm _).1 ((cnf_iff order bits _).1 m.2.2)
  unfold edgeBits at hseg
  rw [map_getD_range _ _ hN] at hseg
  exact ⟨by simp; omega,
    (cycleSum_iff_segment order bits hperm _ (by simp; omega)).2 ⟨_, hseg⟩⟩

/-- Restriction of a model to its edge bits. -/
def restrict (hperm : order.Perm (List.range bits.length)) (m : Models order bits) :
    Subsets order bits :=
  ⟨m.val.take bits.length, restrict_spec order bits hperm m⟩

/-- The extension of a subset by its carry chain. -/
theorem extend_spec (hperm : order.Perm (List.range bits.length)) (sel : List Bool)
    (hsel : sel.length = bits.length) (cs : List Bool)
    (hcs : CarrySegment (columnsFrom (positionDegree order sel) bits 0) false false cs) :
    (sel ++ cs.take (bits.length - 1)).length = 2 * bits.length - 1 ∧
      carryBits bits (fun x => (sel ++ cs.take (bits.length - 1)).getD x false) = cs ∧
      CNFTrue (fun x => (sel ++ cs.take (bits.length - 1)).getD x false) (cnf order bits) := by
  obtain ⟨hlen, _, hfin⟩ := (segment_iff _ bits 0 false cs).1 hcs
  have hcarry : carryBits bits (fun x => (sel ++ cs.take (bits.length - 1)).getD x false) = cs := by
    apply List.ext_getElem
    · simp [carryBits, hlen]
    · intro i h1 h2
      simp only [carryBits, List.length_map, List.length_range] at h1
      simp only [carryBits, List.getElem_map, List.getElem_range, carryOut]
      by_cases hi : i + 1 < bits.length
      · simp only [hi, ↓reduceIte, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by omega), show bits.length + i - sel.length = i by omega,
          List.getElem?_take]
        simp [List.getElem?_eq_getElem h2, show i < bits.length - 1 by omega]
      · simp only [hi, ↓reduceIte]
        have hN : bits.length ≠ 0 := by omega
        simp only [hN, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show bits.length - 1 < cs.length by omega)] at hfin
        have : i = bits.length - 1 := by omega
        subst this
        simp at hfin
        exact hfin.symm
  have hedge : edgeBits bits (fun x => (sel ++ cs.take (bits.length - 1)).getD x false) = sel := by
    unfold edgeBits
    rw [map_getD_range _ _ (by simp; omega), List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  refine ⟨by simp; omega, hcarry, ?_⟩
  rw [cnf_iff, columns_iff_segment order bits hperm, hedge, hcarry]
  exact hcs

/-- **Parsimony of the 4-CNF encoding.** Restriction to the edge bits and extension by the unique
carry chain are inverse maps between the models of the formula and the subsets of target
weight. -/
theorem sparse_parsimonious (hperm : order.Perm (List.range bits.length)) :
    ∃ extend : Subsets order bits → Models order bits,
      (∀ s, restrict order bits hperm (extend s) = s) ∧
      (∀ m, extend (restrict order bits hperm m) = m) := by
  have hlen : order.length = bits.length := by simpa using hperm.length_eq
  have ex : ∀ s : Subsets order bits,
      ∃ cs, CarrySegment (columnsFrom (positionDegree order s.val) bits 0) false false cs :=
    fun s => (cycleSum_iff_segment order bits hperm s.val (by omega)).1 s.2.2
  let cs := fun s => Classical.choose (ex s)
  have hcs : ∀ s, CarrySegment (columnsFrom (positionDegree order s.val) bits 0) false false
      (cs s) := fun s => Classical.choose_spec (ex s)
  refine ⟨fun s => ⟨s.val ++ (cs s).take (bits.length - 1),
    (extend_spec order bits hperm s.val s.2.1 _ (hcs s)).1,
    (extend_spec order bits hperm s.val s.2.1 _ (hcs s)).2.2⟩, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    show (s.val ++ (cs s).take (bits.length - 1)).take bits.length = s.val
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · intro m
    apply Subtype.ext
    have hN : bits.length ≤ m.val.length := by rw [m.2.1]; omega
    let r := restrict order bits hperm m
    have hseg := (columns_iff_segment order bits hperm _).1 ((cnf_iff order bits _).1 m.2.2)
    have hedge : edgeBits bits (fun x => m.val.getD x false) = m.val.take bits.length := by
      unfold edgeBits
      rw [map_getD_range _ _ hN]
    rw [hedge] at hseg
    have hu : cs r = carryBits bits (fun x => m.val.getD x false) :=
      carrySegment_unique _ _ _ _ _ (hcs r) hseg
    show m.val.take bits.length ++ (cs r).take (bits.length - 1) = m.val
    rw [hu]
    conv => rhs; rw [← List.take_append_drop bits.length m.val]
    congr 1
    apply List.ext_getElem
    · simp [carryBits, m.2.1]; omega
    · intro i h1 h2
      simp only [List.length_take, carryBits, List.length_map, List.length_range] at h1
      simp only [List.getElem_take, carryBits, List.getElem_map, List.getElem_range, carryOut,
        show i + 1 < bits.length by omega, ↓reduceIte, List.getElem_drop,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show bits.length + i < m.val.length by
          rw [m.2.1]; omega), Option.getD_some]

end Bijection

/-! ## Size -/

theorem length_allBoolLists (n : Nat) : (allBoolLists n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBoolLists, List.length_flatMap, List.length_cons, List.length_nil]
    have : ∀ l : List (List Bool), (l.map (fun _ => 2)).sum = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
    rw [this, ih, Nat.pow_succ]
    omega

/-- The column equation of an internal column. -/
def check4 (t : Bool) (vals : List Bool) : Bool :=
  (vals.getD 0 false).toNat + (vals.getD 1 false).toNat + (vals.getD 2 false).toNat ==
    t.toNat + 2 * (vals.getD 3 false).toNat

/-- An internal column has four valid rows out of sixteen, so twelve clauses. -/
theorem internal_clauses (t : Bool) :
    ((allBoolLists 4).filter (fun vals => !check4 t vals)).length = 12 := by
  cases t <;> decide

theorem colClauses_le (N p v : Nat) (t : Bool) :
    (localClauses (colVars N p v) (colCheck N v t)).length ≤ 12 ∧
      (v = 0 ∨ N ≤ v + 1 → (localClauses (colVars N p v) (colCheck N v t)).length ≤ 8) := by
  unfold localClauses
  rw [List.length_map]
  have hle : ∀ k (f : List Bool → Bool), ((allBoolLists k).filter f).length ≤ 2 ^ k := by
    intro k f
    rw [← length_allBoolLists k]
    exact List.length_filter_le _ _
  by_cases h0 : v = 0
  · have hk : (colVars N p v).length ≤ 3 := by
      unfold colVars; simp only [h0, ↓reduceIte]; split <;> simp
    have := hle (colVars N p v).length (fun vals => !colCheck N v t vals)
    have : 2 ^ (colVars N p v).length ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hk
    exact ⟨by omega, fun _ => by omega⟩
  · by_cases h1 : v + 1 < N
    · have hk : (colVars N p v).length = 4 := by
        unfold colVars; simp [h0, h1]
      have hc : (fun vals => !colCheck N v t vals) = (fun vals => !check4 t vals) := by
        funext vals
        unfold colCheck check4
        simp only [h0, h1, ↓reduceIte]
      rw [hk, hc, internal_clauses]
      exact ⟨by omega, fun h => by omega⟩
    · have hk : (colVars N p v).length = 3 := by
        unfold colVars; simp [h0, h1]
      rw [hk]
      have := hle 3 (fun vals => !colCheck N v t vals)
      exact ⟨by omega, fun _ => by omega⟩

/-- **Size of the encoding.** At most `12 N` clauses, each of width at most four, on the
variables below `2N - 1`. -/
theorem cnf_size (order : List Nat) (bits : List Bool)
    (hperm : order.Perm (List.range bits.length)) :
    (cnf order bits).length ≤ 12 * bits.length ∧
      (∀ c ∈ cnf order bits, c.length ≤ 4) ∧
      (∀ c ∈ cnf order bits, ∀ l ∈ c, l.1 < 2 * bits.length - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cnf
    rw [List.length_flatMap]
    have : ∀ n, n ≤ bits.length → ((List.range n).map (fun p =>
        (localClauses (colVars bits.length p (order.getD p 0))
          (colCheck bits.length (order.getD p 0) (bits.getD (order.getD p 0) false))).length)).sum ≤
        12 * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have := (colClauses_le bits.length n (order.getD n 0)
          (bits.getD (order.getD n 0) false)).1
        have := ih (by omega)
        omega
    exact this _ (Nat.le_refl _)
  · intro c hc
    unfold cnf at hc
    obtain ⟨p, _, hc⟩ := List.mem_flatMap.mp hc
    rw [localClauses_width _ _ c hc]
    unfold colVars
    split <;> split <;> simp
  · intro c hc l hl
    unfold cnf at hc
    obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
    have hp := List.mem_range.mp hp
    have hv := perm_lt order bits hperm p hp
    unfold localClauses at hc
    obtain ⟨vals, _, rfl⟩ := List.mem_map.mp hc
    have hx := mem_exclude _ _ l hl
    unfold colVars at hx
    have hprev : prevPos bits.length p < bits.length := by unfold prevPos; split <;> omega
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | hx
    · rcases hx with hx | hx <;> omega
    · split at hx
      · simp at hx
      · rename_i h0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
    · split at hx
      · rename_i h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
      · simp at hx

end OpenNotebook.SparseCNF
