import OpenNotebook.ReturnExcursions

set_option autoImplicit false
set_option warningAsError true

/-!
# A balanced example with large width and large balance band (Note 06)

The *balanced example* of the section *Skipping pairs outside complementary signature classes*
of Note 06, for every `m ≥ 1` and every order within each sign, in the carry model of
`TwoRunCertificates`.

Both runs have `2m` slots: the zero-run slot `i` is column `i - 1` and the one-run slot `i` is
column `2m + i - 1`. The cycle has run labels `(A, A, B, B)^m`. With sign `-1` at the first
traversal position, block `i` visits the zero-run column `m + an i` (negative), the zero-run
column `ap i` (positive), the one-run column `3m + bn i` (negative) and the one-run column
`2m + bp i` (positive), where `ap, an, bp, bn` are arbitrary permutations of `0, …, m - 1`. Thus
each run has its first `m` slots at positive positions and its last `m` at negative positions.

* `balOrder_perm`: the traversal is one cycle through the `4m` columns.
* `altSum_balOrder`: the signed sum of any degree assignment does not depend on the permutations.
* `bal_signatures`: the signatures are `2 - j` and `j - 2m - 2` on the zero run and `k - 2` and
  `2m + 2 - k` on the one run, on the first and last `m` slots.
* `bal_internal`: `h = 2m`, hence width `2m + 1`.
* `bal_twice`: every signature value occurs at most twice per run.
* `bal_closure`: the number `C_b` of switch pairs passing closure alone is at most `2p = N`.
-/

namespace OpenNotebook
namespace BalancedSignatures

open DegreeBalance CarryProfiles TwoRunCertificates TwoRunFamilies

/-! ## Permutations of `0, …, m - 1` -/

/-- `f` permutes `0, …, m - 1`. -/
def IsPerm (m : Nat) (f : Nat → Nat) : Prop := ((List.range m).map f).Perm (List.range m)

theorem IsPerm.lt {m : Nat} {f : Nat → Nat} (h : IsPerm m f) {i : Nat} (hi : i < m) : f i < m :=
  List.mem_range.mp (h.mem_iff.mp (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem IsPerm.surj {m : Nat} {f : Nat → Nat} (h : IsPerm m f) {v : Nat} (hv : v < m) :
    ∃ i, i < m ∧ f i = v := by
  obtain ⟨i, hi, e⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_range.mpr hv))
  exact ⟨i, List.mem_range.mp hi, e⟩

theorem IsPerm.inj {m : Nat} {f : Nat → Nat} (h : IsPerm m f) {a b : Nat} (ha : a < m) (hb : b < m)
    (e : f a = f b) : a = b := by
  have hn : ((List.range m).map f).Nodup := h.nodup_iff.mpr List.nodup_range
  rw [List.Nodup, List.pairwise_map, List.pairwise_iff_getElem] at hn
  apply Classical.byContradiction
  intro hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := hn a b (by simpa using ha) (by simpa using hb) hlt
    simp only [List.getElem_range] at this
    exact this e
  · have := hn b a (by simpa using hb) (by simpa using ha) hlt
    simp only [List.getElem_range] at this
    exact this e.symm

theorem sum_cast (X : Nat → Nat) : ∀ l : List Nat,
    (l.map (fun i => (X i : Int))).sum = ((l.map X).sum : Int)
  | [] => rfl
  | i :: l => by
    simp only [List.map_cons, List.sum_cons, sum_cast X l, Int.natCast_add]

/-- Summing over a permutation of the indices does not change the sum. -/
theorem IsPerm.sumInt {m : Nat} {f : Nat → Nat} (h : IsPerm m f) (g : Nat → Nat) :
    ((List.range m).map (fun i => (g (f i) : Int))).sum = ((List.range m).map (fun c => (g c : Int))).sum := by
  rw [sum_cast (fun i => g (f i)), sum_cast g]
  have := (h.map g).sum_nat
  rw [List.map_map] at this
  exact congrArg (fun n : Nat => (n : Int)) this

theorem sum_lin4 (X Y Z W : Nat → Int) : ∀ l : List Nat,
    (l.map (fun i => X i + Y i - Z i - W i)).sum =
      (l.map X).sum + (l.map Y).sum - (l.map Z).sum - (l.map W).sum
  | [] => rfl
  | i :: l => by
    simp only [List.map_cons, List.sum_cons, sum_lin4 X Y Z W l]
    omega

/-! ## The traversal -/

/-- The traversal: block `i` visits `A_{m + an i + 1}`, `A_{ap i + 1}`, `B_{m + bn i + 1}` and
`B_{bp i + 1}`. -/
def balOrder (m : Nat) (ap an bp bn : Nat → Nat) : List Nat :=
  (List.range m).flatMap (fun i => [m + an i, ap i, 3 * m + bn i, 2 * m + bp i])

section Order

variable {m : Nat} {ap an bp bn : Nat → Nat}

theorem mem_balOrder (hap : IsPerm m ap) (han : IsPerm m an) (hbp : IsPerm m bp)
    (hbn : IsPerm m bn) (v : Nat) : v ∈ balOrder m ap an bp bn ↔ v < 2 * m + 2 * m := by
  unfold balOrder
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, hi, hv⟩
    have := hap.lt hi
    have := han.lt hi
    have := hbp.lt hi
    have := hbn.lt hi
    omega
  · intro hv
    by_cases h1 : v < m
    · obtain ⟨i, hi, e⟩ := hap.surj h1
      exact ⟨i, hi, by omega⟩
    · by_cases h2 : v < 2 * m
      · obtain ⟨i, hi, e⟩ := han.surj (show v - m < m by omega)
        exact ⟨i, hi, by omega⟩
      · by_cases h3 : v < 3 * m
        · obtain ⟨i, hi, e⟩ := hbp.surj (show v - 2 * m < m by omega)
          exact ⟨i, hi, by omega⟩
        · obtain ⟨i, hi, e⟩ := hbn.surj (show v - 3 * m < m by omega)
          exact ⟨i, hi, by omega⟩

theorem balOrder_nodup (hap : IsPerm m ap) (han : IsPerm m an) (hbp : IsPerm m bp)
    (hbn : IsPerm m bn) : (balOrder m ap an bp bn).Nodup := by
  apply nodup_flatMap_of _ _ List.nodup_range
  · intro i hi
    have hi' := List.mem_range.mp hi
    have := hap.lt hi'
    have := han.lt hi'
    have := hbp.lt hi'
    have := hbn.lt hi'
    simp [List.nodup_cons]
    omega
  · intro a b x ha hb hxa hxb
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    have := hap.lt ha'
    have := han.lt ha'
    have := hbp.lt ha'
    have := hbn.lt ha'
    have := hap.lt hb'
    have := han.lt hb'
    have := hbp.lt hb'
    have := hbn.lt hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxa hxb
    rcases hxa with h | h | h | h <;> rcases hxb with h' | h' | h' | h'
    all_goals first
      | (exfalso; omega)
      | exact han.inj ha' hb' (by omega)
      | exact hap.inj ha' hb' (by omega)
      | exact hbn.inj ha' hb' (by omega)
      | exact hbp.inj ha' hb' (by omega)

/-- **One cycle through all `4m` columns**, for every choice of the four permutations. -/
theorem balOrder_perm (hap : IsPerm m ap) (han : IsPerm m an) (hbp : IsPerm m bp)
    (hbn : IsPerm m bn) : (balOrder m ap an bp bn).Perm (List.range (2 * m + 2 * m)) := by
  rw [List.perm_ext_iff_of_nodup (balOrder_nodup hap han hbp hbn) List.nodup_range]
  intro v
  rw [mem_balOrder hap han hbp hbn, List.mem_range]

theorem length_balOrder (hap : IsPerm m ap) (han : IsPerm m an) (hbp : IsPerm m bp)
    (hbn : IsPerm m bn) : (balOrder m ap an bp bn).length = 2 * m + 2 * m := by
  rw [(balOrder_perm hap han hbp hbn).length_eq, List.length_range]

/-- The signed sum of `S g o = Σ_{c < m} g (o + c)` over one quarter of the columns. -/
def quarter (m : Nat) (g : Nat → Nat) (o : Nat) : Int :=
  ((List.range m).map (fun c => (g (o + c) : Int))).sum

/-- **The signed sum does not depend on the order within each sign**: the first `m` slots of
each run enter with sign `+1` and the last `m` with sign `-1`. -/
theorem altSum_balOrder (hap : IsPerm m ap) (han : IsPerm m an) (hbp : IsPerm m bp)
    (hbn : IsPerm m bn) (g : Nat → Nat) :
    altSum ((balOrder m ap an bp bn).map g) =
      quarter m g 0 + quarter m g (2 * m) - quarter m g m - quarter m g (3 * m) := by
  unfold balOrder
  rw [List.map_flatMap, ReturnExcursions.altSum_flatMap _ (fun i => by simp)]
  have e : ∀ i ∈ List.range m, altSum ([m + an i, ap i, 3 * m + bn i, 2 * m + bp i].map g) =
      (fun i => (g (ap i) : Int)) i + (fun i => (g (2 * m + bp i) : Int)) i -
        (fun i => (g (m + an i) : Int)) i - (fun i => (g (3 * m + bn i) : Int)) i := by
    intro i _
    simp only [List.map_cons, List.map_nil, altSum]
    omega
  rw [List.map_congr_left e, sum_lin4]
  have q0 : ((List.range m).map (fun i => (g (ap i) : Int))).sum = quarter m g 0 := by
    rw [hap.sumInt g]
    unfold quarter
    simp
  have q2 : ((List.range m).map (fun i => (g (2 * m + bp i) : Int))).sum = quarter m g (2 * m) :=
    hbp.sumInt (fun c => g (2 * m + c))
  have q1 : ((List.range m).map (fun i => (g (m + an i) : Int))).sum = quarter m g m :=
    han.sumInt (fun c => g (m + c))
  have q3 : ((List.range m).map (fun i => (g (3 * m + bn i) : Int))).sum = quarter m g (3 * m) :=
    hbn.sumInt (fun c => g (3 * m + c))
  rw [q0, q1, q2, q3]

end Order

/-! ## Signatures -/

/-- The degree word of the switch cell `(j, k)`. -/
def balWord (m : Nat) (ap an bp bn : Nat → Nat) (j k : Nat) : List Nat :=
  (balOrder m ap an bp bn).map (switchDeg (2 * m) j k)

/-- The signature of the zero run at the switch `j`. -/
def sigA (m : Nat) (ap an bp bn : Nat → Nat) (j : Nat) : Int :=
  altSum ((balOrder m ap an bp bn).map (fun v => if v < 2 * m then zeroDeg j v else 0))

/-- The signature of the one run at the switch `k`. -/
def sigB (m : Nat) (ap an bp bn : Nat → Nat) (k : Nat) : Int :=
  altSum ((balOrder m ap an bp bn).map (fun v => if v < 2 * m then 0 else oneDeg (2 * m) k v))

theorem quarter_const (m : Nat) (g : Nat → Nat) (o c : Nat) (h : ∀ i, i < m → g (o + i) = c) :
    quarter m g o = m * (c : Int) :=
  ReturnExcursions.sum_range_const m c _ (fun i hi => by rw [h i hi])

theorem quarter_piece (m : Nat) (g : Nat → Nat) (o a : Nat) (ha : a < m) (c₁ c₂ c₃ : Nat)
    (h : ∀ i, i < m → g (o + i) = if i < a then c₁ else if i = a then c₂ else c₃) :
    quarter m g o = a * (c₁ : Int) + c₂ + ((m - a - 1 : Nat) : Int) * c₃ :=
  ReturnExcursions.sum_range_piece m a ha c₁ c₂ c₃ _ (fun i hi => by
    rw [h i hi]
    split
    · rfl
    · split <;> rfl)

section Signatures

variable {m : Nat} {ap an bp bn : Nat → Nat}

theorem sigA_eq (hap : IsPerm m ap) (han : IsPerm m an) (hbp : IsPerm m bp) (hbn : IsPerm m bn)
    (j : Nat) (hj : 1 ≤ j ∧ j ≤ 2 * m) :
    sigA m ap an bp bn j = if j ≤ m then 2 - (j : Int) else (j : Int) - 2 * m - 2 := by
  unfold sigA
  rw [altSum_balOrder hap han hbp hbn]
  have z2 := quarter_const m (fun v => if v < 2 * m then zeroDeg j v else 0) (2 * m) 0
    (fun i _ => by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))])
  have z3 := quarter_const m (fun v => if v < 2 * m then zeroDeg j v else 0) (3 * m) 0
    (fun i _ => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))])
  rw [z2, z3]
  by_cases hjm : j ≤ m
  · have q0 := quarter_piece m (fun v => if v < 2 * m then zeroDeg j v else 0) 0 (j - 1) (by omega)
      0 2 1 (fun i hi => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        unfold zeroDeg
        repeat' split
        all_goals first | rfl | (exfalso; omega))
    have q1 := quarter_const m (fun v => if v < 2 * m then zeroDeg j v else 0) m 1
      (fun i hi => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        unfold zeroDeg
        repeat' split
        all_goals first | rfl | (exfalso; omega))
    rw [q0, q1, ite_eq_left_of_eq_true _ _ (eq_true hjm)]
    have : ((m - (j - 1) - 1 : Nat) : Int) = (m : Int) - j := by omega
    rw [this]
    simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add, Int.natCast_one, Int.mul_one]
    omega
  · have q0 := quarter_const m (fun v => if v < 2 * m then zeroDeg j v else 0) 0 0
      (fun i hi => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        unfold zeroDeg
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))])
    have q1 := quarter_piece m (fun v => if v < 2 * m then zeroDeg j v else 0) m (j - m - 1)
      (by omega) 0 2 1 (fun i hi => by
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        unfold zeroDeg
        repeat' split
        all_goals first | rfl | (exfalso; omega))
    rw [q0, q1, ite_eq_right_of_eq_false _ _ (eq_false hjm)]
    have : ((m - (j - m - 1) - 1 : Nat) : Int) = 2 * (m : Int) - j := by omega
    rw [this]
    simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add, Int.natCast_one, Int.mul_one]
    omega

theorem sigB_eq (hap : IsPerm m ap) (han : IsPerm m an) (hbp : IsPerm m bp) (hbn : IsPerm m bn)
    (k : Nat) (hk : 1 ≤ k ∧ k ≤ 2 * m) :
    sigB m ap an bp bn k = if k ≤ m then (k : Int) - 2 else 2 * (m : Int) + 2 - k := by
  unfold sigB
  rw [altSum_balOrder hap han hbp hbn]
  have z0 := quarter_const m (fun v => if v < 2 * m then 0 else oneDeg (2 * m) k v) 0 0
    (fun i hi => by
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))])
  have z1 := quarter_const m (fun v => if v < 2 * m then 0 else oneDeg (2 * m) k v) m 0
    (fun i hi => by
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))])
  rw [z0, z1]
  by_cases hkm : k ≤ m
  · have q2 := quarter_piece m (fun v => if v < 2 * m then 0 else oneDeg (2 * m) k v) (2 * m) (k - 1)
      (by omega) 2 0 1 (fun i hi => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        unfold oneDeg
        repeat' split
        all_goals first | rfl | (exfalso; omega))
    have q3 := quarter_const m (fun v => if v < 2 * m then 0 else oneDeg (2 * m) k v) (3 * m) 1
      (fun i hi => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        unfold oneDeg
        repeat' split
        all_goals first | rfl | (exfalso; omega))
    rw [q2, q3, ite_eq_left_of_eq_true _ _ (eq_true hkm)]
    have : ((m - (k - 1) - 1 : Nat) : Int) = (m : Int) - k := by omega
    rw [this]
    have : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    rw [this]
    simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add, Int.natCast_one, Int.mul_one]
    omega
  · have q2 := quarter_const m (fun v => if v < 2 * m then 0 else oneDeg (2 * m) k v) (2 * m) 2
      (fun i hi => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        unfold oneDeg
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))])
    have q3 := quarter_piece m (fun v => if v < 2 * m then 0 else oneDeg (2 * m) k v) (3 * m)
      (k - m - 1) (by omega) 2 0 1 (fun i hi => by
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        unfold oneDeg
        repeat' split
        all_goals first | rfl | (exfalso; omega))
    rw [q2, q3, ite_eq_right_of_eq_false _ _ (eq_false hkm)]
    have : ((m - (k - m - 1) - 1 : Nat) : Int) = 2 * (m : Int) - k := by omega
    rw [this]
    have : ((k - m - 1 : Nat) : Int) = (k : Int) - m - 1 := by omega
    rw [this]
    simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add, Int.natCast_one, Int.mul_one]
    omega

/-- **The signatures.** On either constant-sign stretch a forward switch move changes the
signature by one, so the values are linear on the first and on the last `m` slots. The signed
degree sum of a cell is the sum of the two signatures. -/
theorem bal_signatures (hap : IsPerm m ap) (han : IsPerm m an) (hbp : IsPerm m bp)
    (hbn : IsPerm m bn) :
    (∀ j, 1 ≤ j ∧ j ≤ 2 * m →
      sigA m ap an bp bn j = if j ≤ m then 2 - (j : Int) else (j : Int) - 2 * m - 2) ∧
    (∀ k, 1 ≤ k ∧ k ≤ 2 * m →
      sigB m ap an bp bn k = if k ≤ m then (k : Int) - 2 else 2 * (m : Int) + 2 - k) ∧
    (∀ j k, altSum (balWord m ap an bp bn j k) = sigA m ap an bp bn j + sigB m ap an bp bn k) := by
  refine ⟨sigA_eq hap han hbp hbn, sigB_eq hap han hbp hbn, fun j k => ?_⟩
  unfold balWord sigA sigB
  rw [← ReturnExcursions.altSum_map_add]
  congr 1
  apply List.map_congr_left
  intro v _
  unfold switchDeg
  split <;> simp

end Signatures

/-! ## Width and the closure count -/

theorem changes_blocks : ∀ n : Nat,
    RunTrees.changes ((List.replicate n [true, true, false, false]).flatten ++ [true]) = 2 * n
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons]
    obtain ⟨Y, hY⟩ : ∃ Y, (List.replicate n [true, true, false, false]).flatten ++ [true] = true :: Y := by
      cases n with
      | zero => exact ⟨[], rfl⟩
      | succ n => exact ⟨_, by rw [List.replicate_succ, List.flatten_cons]; rfl⟩
    have ih := changes_blocks n
    rw [hY] at ih
    show RunTrees.changes (true :: true :: false :: false ::
      ((List.replicate n [true, true, false, false]).flatten ++ [true])) = _
    rw [hY]
    simp only [RunTrees.changes_cons_cons]
    rw [ih]
    simp
    omega

/-- **`h = 2m`, width `2m + 1`.** The runs alternate in pairs, so half of the `4m` selection edges
are internal. -/
theorem bal_internal {m : Nat} {ap an bp bn : Nat → Nat} (hm : 1 ≤ m) (hap : IsPerm m ap)
    (han : IsPerm m an) (hbp : IsPerm m bp) (hbn : IsPerm m bn) :
    internal (2 * m) (balOrder m ap an bp bn) = 2 * m ∧
      (2 * m + 2 * m) - internal (2 * m) (balOrder m ap an bp bn) + 1 = 2 * m + 1 := by
  have htake : (balOrder m ap an bp bn).take 1 = [m + an 0] := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    unfold balOrder
    rw [List.range_succ_eq_map, List.flatMap_cons]
    rfl
  have hind : (balOrder m ap an bp bn ++ (balOrder m ap an bp bn).take 1).map (fun v => decide (v < 2 * m)) =
      (List.replicate m [true, true, false, false]).flatten ++ [true] := by
    rw [htake, List.map_append]
    have h0 := han.lt (show 0 < m by omega)
    congr 1
    · unfold balOrder
      rw [List.map_flatMap]
      rw [IdentityMatrix.flatMap_congr' _ _ (fun _ => [true, true, false, false]) (fun i hi => by
        have hi' := List.mem_range.mp hi
        have := hap.lt hi'
        have := han.lt hi'
        simp only [List.map_cons, List.map_nil, List.cons.injEq, decide_eq_true_eq,
          decide_eq_false_iff_not, and_true]
        omega), List.flatMap_def, List.map_const', List.length_range]
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, decide_eq_true_eq, and_true]
      omega
  have hlen : (balOrder m ap an bp bn ++ (balOrder m ap an bp bn).take 1).length = 4 * m + 1 := by
    rw [List.length_append, htake, length_balOrder hap han hbp hbn]
    simp only [List.length_cons, List.length_nil]
    omega
  have hint : internal (2 * m) (balOrder m ap an bp bn) = 2 * m := by
    rw [internal_eq, length_pathEdges, hind, hlen, changes_blocks]
    omega
  exact ⟨hint, by omega⟩

/-- A predicate true for at most one number holds at most once on an interval. -/
theorem countP_le_one (P : Nat → Bool) (h : ∀ x y, P x = true → P y = true → x = y) :
    ∀ s n, (List.range' s n).countP P ≤ 1
  | _, 0 => by simp
  | s, n + 1 => by
    rw [List.range'_succ, List.countP_cons]
    have ih := countP_le_one P h (s + 1) n
    by_cases hs : P s = true
    · have : (List.range' (s + 1) n).countP P = 0 := by
        rw [List.countP_eq_zero]
        intro a ha hPa
        have := h a s hPa hs
        have := List.mem_range'_1.mp ha
        omega
      rw [this, ite_eq_left_of_eq_true _ _ (eq_true hs)]
      exact Nat.le_refl _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      omega

/-- A predicate that picks one value on each of the two halves holds at most twice. -/
theorem countP_halves (m : Nat) (P : Nat → Bool) (c₁ c₂ : Int)
    (h₁ : ∀ j, 1 ≤ j → j ≤ m → (P j = true ↔ (j : Int) = c₁))
    (h₂ : ∀ j, m < j → j ≤ 2 * m → (P j = true ↔ (j : Int) = c₂)) :
    (List.range' 1 (2 * m)).countP P ≤ 2 := by
  rw [show 2 * m = m + m by omega, ← List.range'_append, List.countP_append]
  have e1 : (List.range' 1 m).countP P = (List.range' 1 m).countP (fun (j : Nat) => decide ((j : Int) = c₁)) := by
    apply List.countP_congr
    intro j hj
    have := List.mem_range'_1.mp hj
    rw [h₁ j (by omega) (by omega), decide_eq_true_iff]
  have e2 : (List.range' (1 + 1 * m) m).countP P =
      (List.range' (1 + 1 * m) m).countP (fun (j : Nat) => decide ((j : Int) = c₂)) := by
    apply List.countP_congr
    intro j hj
    have := List.mem_range'_1.mp hj
    rw [h₂ j (by omega) (by omega), decide_eq_true_iff]
  have b1 := countP_le_one (fun (j : Nat) => decide ((j : Int) = c₁)) (fun x y hx hy => by
    simp only [decide_eq_true_eq] at hx hy
    omega) 1 m
  have b2 := countP_le_one (fun (j : Nat) => decide ((j : Int) = c₂)) (fun x y hx hy => by
    simp only [decide_eq_true_eq] at hx hy
    omega) (1 + 1 * m) m
  omega

section Counts

variable {m : Nat} {ap an bp bn : Nat → Nat}

/-- **Every signature occurs at most twice per run.** -/
theorem bal_twice (hap : IsPerm m ap) (han : IsPerm m an) (hbp : IsPerm m bp) (hbn : IsPerm m bn)
    (s : Int) :
    (List.range' 1 (2 * m)).countP (fun j => decide (sigA m ap an bp bn j = s)) ≤ 2 ∧
      (List.range' 1 (2 * m)).countP (fun k => decide (sigB m ap an bp bn k = s)) ≤ 2 := by
  constructor
  · apply countP_halves m _ (2 - s) (s + 2 * m + 2)
    · intro j h1 h2
      rw [decide_eq_true_iff, sigA_eq hap han hbp hbn j ⟨h1, by omega⟩,
        ite_eq_left_of_eq_true _ _ (eq_true h2)]
      omega
    · intro j h1 h2
      rw [decide_eq_true_iff, sigA_eq hap han hbp hbn j ⟨by omega, h2⟩,
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      omega
  · apply countP_halves m _ (s + 2) (2 * m + 2 - s)
    · intro k h1 h2
      rw [decide_eq_true_iff, sigB_eq hap han hbp hbn k ⟨h1, by omega⟩,
        ite_eq_left_of_eq_true _ _ (eq_true h2)]
      omega
    · intro k h1 h2
      rw [decide_eq_true_iff, sigB_eq hap han hbp hbn k ⟨by omega, h2⟩,
        ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      omega

theorem sum_le_const (c : Nat) (F : Nat → Nat) : ∀ l : List Nat, (∀ x ∈ l, F x ≤ c) →
    (l.map F).sum ≤ l.length * c
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h x (List.mem_cons_self ..)
    have := sum_le_const c F l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **`C_b ≤ 2p = N`.** For either seed, the switch pairs passing closure alone are at most
`4m`: each zero-run switch has at most two partners. -/
theorem bal_closure (hap : IsPerm m ap) (han : IsPerm m an) (hbp : IsPerm m bp) (hbn : IsPerm m bn) :
    ((List.range' 1 (2 * m)).map (fun j =>
      (List.range' 1 (2 * m)).countP (fun k => decide (Closes (balWord m ap an bp bn j k))))).sum ≤
      2 * m + 2 * m := by
  have hlen : ∀ j k, (balWord m ap an bp bn j k).length = 2 * m + 2 * m := by
    intro j k
    rw [balWord, List.length_map, length_balOrder hap han hbp hbn]
  have hc : ∀ j k, Closes (balWord m ap an bp bn j k) ↔
      sigB m ap an bp bn k = -sigA m ap an bp bn j := by
    intro j k
    unfold Closes
    rw [hlen, ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
      (bal_signatures hap han hbp hbn).2.2 j k]
    omega
  have hrow : ∀ j ∈ List.range' 1 (2 * m),
      (List.range' 1 (2 * m)).countP (fun k => decide (Closes (balWord m ap an bp bn j k))) ≤ 2 := by
    intro j _
    have e : (List.range' 1 (2 * m)).countP (fun k => decide (Closes (balWord m ap an bp bn j k))) =
        (List.range' 1 (2 * m)).countP (fun k => decide (sigB m ap an bp bn k = -sigA m ap an bp bn j)) := by
      apply List.countP_congr
      intro k _
      rw [decide_eq_true_iff, decide_eq_true_iff, hc]
    rw [e]
    exact (bal_twice hap han hbp hbn _).2
  have := sum_le_const 2 _ _ hrow
  rw [List.length_range'] at this
  omega

end Counts

end BalancedSignatures
end OpenNotebook
