import OpenNotebook.CarryProof
import OpenNotebook.BlockLayout
import OpenNotebook.CycleWeights
import OpenNotebook.IsolatedGadgets

set_option autoImplicit false
set_option warningAsError true

/-!
# Carries as the search variables (Note 02, first section)

A single-cycle Subset Sum instance lists its bit columns in cyclic order. Edge `j` joins the
columns `order[j]` and `order[j+1]`, cyclically, and has weight `2^order[j] + 2^order[j+1]`.
A subset is a list of selection bits, one per edge.

For a fixed carry vector the required degree of every column is known. A subset solves the
instance exactly when its degree at each column is the required degree of its unique carry
vector. The edge bits around the cycle are then determined by one seed bit, so each carry
vector is realized by at most two subsets.
-/

namespace OpenNotebook

/-! ## Degrees and weighted sums on a cycle -/

/-- The selection bit of the edge entering each column, in cyclic order. -/
def cyclicPrev (l : List Nat) : List Nat :=
  match l.reverse with
  | [] => []
  | z :: r => z :: r.reverse

/-- The degree of each column, listed in cyclic order. -/
def cycleDegrees (sel : List Bool) : List Nat :=
  List.zipWith (· + ·) (cyclicPrev (sel.map Bool.toNat)) (sel.map Bool.toNat)

/-- The weighted sum of the selected edges. -/
def cycleSum (order : List Nat) (sel : List Bool) : Nat :=
  (List.zipWith (fun b w => b.toNat * w) sel (cyclicWeights order)).sum

/-- `Σ sⱼ 2^{xⱼ}`. -/
def powerDot (s xs : List Nat) : Nat := (List.zipWith (fun b x => b * 2 ^ x) s xs).sum

theorem cyclicPrev_length (sel : List Nat) : (cyclicPrev sel).length = sel.length := by
  unfold cyclicPrev
  split
  · rename_i h; have := congrArg List.length h; simp at this; simp [this]
  · rename_i z r h; have := congrArg List.length h; simp at this; simp; omega

theorem cyclicPrev_concat (l : List Nat) (z : Nat) : cyclicPrev (l ++ [z]) = z :: l := by
  simp [cyclicPrev]

theorem mem_cyclicPrev {l : List Nat} {x : Nat} (h : x ∈ cyclicPrev l) : x ∈ l := by
  unfold cyclicPrev at h
  split at h
  · cases h
  · rename_i z r hr
    have : x ∈ l.reverse := by rw [hr]; simpa using h
    simpa using this

theorem sum_zipWith_add (f g : Nat → Nat → Nat) (a : List Nat) (b : List Nat) :
    (List.zipWith (fun x y => f x y + g x y) a b).sum =
      (List.zipWith f a b).sum + (List.zipWith g a b).sum := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b => simp only [List.zipWith_cons_cons, List.sum_cons, ih]; omega

theorem powerDot_add (p q xs : List Nat) (hp : p.length = xs.length) (hq : q.length = xs.length) :
    powerDot (List.zipWith (· + ·) p q) xs = powerDot p xs + powerDot q xs := by
  induction p generalizing q xs with
  | nil =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hp.symm)
    subst this; simp [powerDot]
  | cons d p ih =>
    cases q with
    | nil => simp at hq; simp at hp; omega
    | cons e q =>
      cases xs with
      | nil => simp at hp
      | cons x xs =>
        have := ih q xs (by simpa using hp) (by simpa using hq)
        simp only [powerDot, List.zipWith_cons_cons, List.sum_cons] at this ⊢
        rw [this, Nat.add_mul]
        omega

theorem weights_split (s xs ys : List Nat) (hx : s.length = xs.length) (hy : xs.length = ys.length) :
    (List.zipWith (fun b w => b * w) s (List.zipWith (fun x y => 2 ^ x + 2 ^ y) xs ys)).sum =
      powerDot s xs + powerDot s ys := by
  induction s generalizing xs ys with
  | nil => simp [powerDot]
  | cons b s ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        have := ih xs ys (by simpa using hx) (by simpa using hy)
        simp only [powerDot, List.zipWith_cons_cons, List.sum_cons] at this ⊢
        rw [this, Nat.mul_add]
        omega

theorem powerDot_rotate (init xs : List Nat) (z a : Nat) (h : init.length = xs.length) :
    powerDot (init ++ [z]) (xs ++ [a]) = powerDot (z :: init) (a :: xs) := by
  simp only [powerDot, List.zipWith_append h, List.zipWith_cons_cons, List.zipWith_nil_left,
    List.sum_append, List.sum_cons, List.sum_nil]
  omega

theorem map_positionWeight_pairs (xs ys : List Nat) :
    (List.zipWith (fun a b => [a, b]) xs ys).map positionWeight =
      List.zipWith (fun x y => 2 ^ x + 2 ^ y) xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [positionWeight, ih]

theorem cyclicWeights_cons (a : Nat) (os : List Nat) :
    cyclicWeights (a :: os) = List.zipWith (fun x y => 2 ^ x + 2 ^ y) (a :: os) (os ++ [a]) := by
  unfold cyclicWeights cyclicEdges
  exact map_positionWeight_pairs _ _

theorem zipWith_toNat (sel : List Bool) (ws : List Nat) :
    List.zipWith (fun b w => b.toNat * w) sel ws = List.zipWith (fun b w => b * w) (sel.map Bool.toNat) ws := by
  induction sel generalizing ws with
  | nil => simp
  | cons b sel ih => cases ws <;> simp [ih]

/-- The weighted sum is the sum of column degrees times their powers of two. -/
theorem cycleSum_eq_degrees (order : List Nat) (sel : List Bool) (hlen : sel.length = order.length) :
    cycleSum order sel = powerDot (cycleDegrees sel) order := by
  cases order with
  | nil =>
    have : sel = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst this; rfl
  | cons a os =>
    obtain ⟨init, z, hsel⟩ : ∃ init z, sel = init ++ [z] := by
      have hne : sel ≠ [] := by intro e; subst e; simp at hlen
      exact ⟨sel.dropLast, sel.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    subst hsel
    have hinit : init.length = os.length := by simpa using hlen
    unfold cycleSum cycleDegrees
    rw [cyclicWeights_cons, zipWith_toNat, List.map_append, List.map_cons, List.map_nil,
      cyclicPrev_concat, weights_split _ _ _ (by simp [hinit]) (by simp)]
    rw [powerDot_add _ _ _ (by simp [hinit]) (by simp [hinit])]
    rw [powerDot_rotate _ _ _ _ (by simp [hinit])]
    omega

/-! ## Columns in bit order -/

/-- Columns at consecutive positions starting from `offset`, with the given degrees. -/
def columnsFrom (degree : Nat → Nat) : List Bool → Nat → List Column
  | [], _ => []
  | t :: rest, offset => ⟨degree offset, t⟩ :: columnsFrom degree rest (offset + 1)

theorem targetValue_columnsFrom (degree : Nat → Nat) (bits : List Bool) (offset : Nat) :
    targetValue (columnsFrom degree bits offset) = binaryValue bits := by
  induction bits generalizing offset with
  | nil => rfl
  | cons t rest ih => simp [columnsFrom, targetValue, binaryValue, ih]

theorem selectedValue_columnsFrom (degree : Nat → Nat) (bits : List Bool) (offset : Nat) :
    2 ^ offset * selectedValue (columnsFrom degree bits offset) =
      ((List.range' offset bits.length).map (fun v => degree v * 2 ^ v)).sum := by
  induction bits generalizing offset with
  | nil => simp [columnsFrom, selectedValue]
  | cons t rest ih =>
    simp only [columnsFrom, selectedValue, List.length_cons, List.range'_succ, List.map_cons,
      List.sum_cons]
    rw [← ih (offset + 1)]
    have key : 2 ^ offset * (2 * selectedValue (columnsFrom degree rest (offset + 1))) =
        2 ^ (offset + 1) * selectedValue (columnsFrom degree rest (offset + 1)) := by
      rw [← Nat.mul_assoc, Nat.pow_succ]
    rw [Nat.mul_add, key, Nat.mul_comm (2 ^ offset) (degree offset)]

theorem columnsFrom_bounded (degree : Nat → Nat) (bits : List Bool) (offset : Nat)
    (h : ∀ v, degree v ≤ 2) : ∀ column, column ∈ columnsFrom degree bits offset → column.selected ≤ 2 := by
  induction bits generalizing offset with
  | nil => intro c hc; cases hc
  | cons t rest ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h offset
    · exact ih (offset + 1) c hc

/-! ## Carry vectors and required degrees -/

/-- Admissible outgoing carries: each required degree `t + 2·out - in` lies in `[0, 2]`, and the
final carry is zero. -/
def CarryFeasible : List Bool → Bool → List Bool → Prop
  | [], incoming, [] => incoming = false
  | t :: rest, incoming, out :: carries =>
      incoming.toNat ≤ t.toNat + 2 * out.toNat ∧ t.toNat + 2 * out.toNat ≤ incoming.toNat + 2 ∧
        CarryFeasible rest out carries
  | _, _, _ => False

/-- The required degree of each column for a carry vector, in bit order. -/
def requiredDegrees : List Bool → Bool → List Bool → List Nat
  | t :: rest, incoming, out :: carries =>
      (t.toNat + 2 * out.toNat - incoming.toNat) :: requiredDegrees rest out carries
  | _, _, _ => []

/-- The required degree at a bit position. -/
def requiredAt (bits : List Bool) (carries : List Bool) (v : Nat) : Nat :=
  (requiredDegrees bits false carries).getD v 0

theorem carrySegment_columnsFrom_iff (degree : Nat → Nat) (hdeg : ∀ v, degree v ≤ 2)
    (bits : List Bool) (offset : Nat) (incoming : Bool) (carries : List Bool) :
    CarrySegment (columnsFrom degree bits offset) incoming false carries ↔
      CarryFeasible bits incoming carries ∧
        ∀ i, i < bits.length → degree (offset + i) = (requiredDegrees bits incoming carries).getD i 0 := by
  induction bits generalizing offset incoming carries with
  | nil =>
    cases carries with
    | nil =>
      simp only [columnsFrom, CarrySegment, CarryFeasible, List.length_nil, Nat.not_lt_zero]
      constructor
      · intro h; exact ⟨h, fun _ h => absurd h (by simp)⟩
      · intro h; exact h.1
    | cons c cs => simp [columnsFrom, CarrySegment, CarryFeasible]
  | cons t rest ih =>
    cases carries with
    | nil => simp [columnsFrom, CarrySegment, CarryFeasible]
    | cons out cs =>
      simp only [columnsFrom, CarrySegment, CarryFeasible, requiredDegrees]
      rw [ih (offset + 1) out cs]
      have hd := hdeg offset
      constructor
      · rintro ⟨eq, feas, rest⟩
        refine ⟨⟨by omega, by omega, feas⟩, ?_⟩
        intro i hi
        cases i with
        | zero => simp only [Nat.add_zero, List.getD_cons_zero]; omega
        | succ i =>
          have := rest i (by simpa using hi)
          rw [List.getD_cons_succ, show offset + (i + 1) = offset + 1 + i by omega]
          exact this
      · rintro ⟨⟨h1, h2, feas⟩, degs⟩
        refine ⟨?_, feas, ?_⟩
        · have := degs 0 (by simp)
          simp only [Nat.add_zero, List.getD_cons_zero] at this
          omega
        · intro i hi
          have := degs (i + 1) (by simpa using hi)
          rw [List.getD_cons_succ, show offset + (i + 1) = offset + 1 + i by omega] at this
          exact this

/-! ## The bijection with carry vectors -/

/-- The degree of a column at a bit position, read through the cyclic order. -/
def positionDegree (order : List Nat) (sel : List Bool) (v : Nat) : Nat :=
  (cycleDegrees sel).getD (order.idxOf v) 0

theorem cycleDegrees_length (sel : List Bool) : (cycleDegrees sel).length = sel.length := by
  simp [cycleDegrees, cyclicPrev_length]

theorem zipWith_add_le_two (p q : List Nat) (hp : ∀ x, x ∈ p → x ≤ 1) (hq : ∀ x, x ∈ q → x ≤ 1) :
    ∀ d, d ∈ List.zipWith (· + ·) p q → d ≤ 2 := by
  induction p generalizing q with
  | nil => intro d hd; simp at hd
  | cons x p ih =>
    cases q with
    | nil => intro d hd; simp at hd
    | cons y q =>
      intro d hd
      simp only [List.zipWith_cons_cons, List.mem_cons] at hd
      rcases hd with rfl | hd
      · have := hp x List.mem_cons_self
        have := hq y List.mem_cons_self
        omega
      · exact ih q (fun x hx => hp x (List.mem_cons_of_mem _ hx))
          (fun x hx => hq x (List.mem_cons_of_mem _ hx)) d hd

theorem cycleDegrees_le_two (sel : List Bool) : ∀ d, d ∈ cycleDegrees sel → d ≤ 2 := by
  have bits : ∀ x, x ∈ sel.map Bool.toNat → x ≤ 1 := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp
  exact zipWith_add_le_two _ _ (fun x hx => bits x (mem_cyclicPrev hx)) bits

theorem map_positionDegree (order : List Nat) (sel : List Bool) (hnd : order.Nodup)
    (hlen : sel.length = order.length) :
    order.map (positionDegree order sel) = cycleDegrees sel := by
  apply List.ext_getElem
  · simp [cycleDegrees_length, hlen]
  · intro i h1 h2
    simp only [List.getElem_map, positionDegree]
    rw [List.Nodup.idxOf_getElem hnd]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem positionDegree_le_two (order : List Nat) (sel : List Bool) (v : Nat) :
    positionDegree order sel v ≤ 2 := by
  unfold positionDegree
  rw [List.getD_eq_getElem?_getD]
  cases h : (cycleDegrees sel)[order.idxOf v]? with
  | none => simp
  | some d =>
    simp only [Option.getD_some]
    exact cycleDegrees_le_two sel d (List.mem_of_getElem? h)

theorem sum_map_range' (f : Nat → Nat) (n : Nat) :
    ((List.range' 0 n).map f).sum = ((List.range n).map f).sum := by
  rw [List.range_eq_range']

theorem zipWith_map_self (f : Nat → Nat) (l : List Nat) :
    List.zipWith (fun d v => d * 2 ^ v) (l.map f) l = l.map (fun v => f v * 2 ^ v) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

theorem positionDegree_eq_of_map (order : List Nat) (sel : List Bool) (d : Nat → Nat)
    (h : cycleDegrees sel = order.map d) (v : Nat) (hv : v ∈ order) :
    positionDegree order sel v = d v := by
  have hlt : order.idxOf v < order.length := List.idxOf_lt_length_iff.mpr hv
  unfold positionDegree
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
  simp [List.getElem_idxOf hlt]

/-- **Carries as search variables.** A subset of a single cycle through all columns solves the
instance exactly when some admissible carry vector requires, at every column, the degree of the
subset there. -/
theorem cycleSolution_iff (order : List Nat) (bits : List Bool)
    (hperm : order.Perm (List.range bits.length)) (sel : List Bool)
    (hlen : sel.length = order.length) :
    cycleSum order sel = binaryValue bits ↔
      ∃ carries, CarryFeasible bits false carries ∧
        cycleDegrees sel = order.map (requiredAt bits carries) := by
  have hnd : order.Nodup := hperm.nodup_iff.mpr List.nodup_range
  let degree := positionDegree order sel
  have hdeg : ∀ v, degree v ≤ 2 := positionDegree_le_two order sel
  have value : cycleSum order sel = selectedValue (columnsFrom degree bits 0) := by
    rw [cycleSum_eq_degrees order sel hlen, ← map_positionDegree order sel hnd hlen, powerDot,
      zipWith_map_self, (hperm.map _).sum_nat]
    have := selectedValue_columnsFrom degree bits 0
    simp only [Nat.pow_zero, Nat.one_mul] at this
    rw [this, sum_map_range']
  rw [value]
  have bounded := columnsFrom_bounded degree bits 0 hdeg
  have key := hasCarrySegment_iff (columnsFrom degree bits 0) false false bounded
  simp only [Bool.toNat_false, Nat.add_zero, Nat.mul_zero, targetValue_columnsFrom] at key
  rw [← key]
  simp only [HasCarrySegment]
  constructor
  · rintro ⟨carries, seg⟩
    obtain ⟨feas, degs⟩ := (carrySegment_columnsFrom_iff degree hdeg bits 0 false carries).mp seg
    refine ⟨carries, feas, ?_⟩
    rw [← map_positionDegree order sel hnd hlen]
    apply List.map_congr_left
    intro v hv
    have hvlt : v < bits.length := List.mem_range.mp (hperm.mem_iff.mp hv)
    have := degs v hvlt
    simpa [requiredAt] using this
  · rintro ⟨carries, feas, degs⟩
    refine ⟨carries, (carrySegment_columnsFrom_iff degree hdeg bits 0 false carries).mpr ⟨feas, ?_⟩⟩
    intro i hi
    have hi' : i ∈ order := hperm.mem_iff.mpr (List.mem_range.mpr hi)
    rw [Nat.zero_add]
    exact positionDegree_eq_of_map order sel _ degs i hi'

/-- The carry vector of a solution is unique. -/
theorem cycleSolution_carries_unique (order : List Nat) (bits : List Bool)
    (hperm : order.Perm (List.range bits.length)) (sel : List Bool)
    (c c' : List Bool)
    (hc : CarryFeasible bits false c ∧ cycleDegrees sel = order.map (requiredAt bits c))
    (hc' : CarryFeasible bits false c' ∧ cycleDegrees sel = order.map (requiredAt bits c')) :
    c = c' := by
  let degree := positionDegree order sel
  have hdeg : ∀ v, degree v ≤ 2 := positionDegree_le_two order sel
  have seg : ∀ d, CarryFeasible bits false d → cycleDegrees sel = order.map (requiredAt bits d) →
      CarrySegment (columnsFrom degree bits 0) false false d := by
    intro d feas degs
    apply (carrySegment_columnsFrom_iff degree hdeg bits 0 false d).mpr ⟨feas, ?_⟩
    intro i hi
    have hi' : i ∈ order := hperm.mem_iff.mpr (List.mem_range.mpr hi)
    rw [Nat.zero_add]
    exact positionDegree_eq_of_map order sel _ degs i hi'
  exact carrySegment_unique _ _ _ _ _ (seg c hc.1 hc.2) (seg c' hc'.1 hc'.2)

end OpenNotebook
