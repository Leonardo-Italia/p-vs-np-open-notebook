import OpenNotebook.Instances

set_option autoImplicit false
set_option warningAsError true

/-!
# Inserting a block into an instance

Notes 09–11 insert a block of `n` consecutive new columns into a numerical gap `g` of an
instance, and route one old selection edge `(a, b)` through the block's selection path
`p = (p₀, …, p_{n-1})`: the edge is replaced by `(a, g + p₀)`, the internal path edges and
`(g + p_{n-1}, b)`. The old columns at or above `g` move up by `n`, and the target gets the
block's local target `U` in the new columns.

`insert_count` is the composition theorem behind all these constructions. If the block accepts
exactly the boundary settings `(c, l, c, l)` whose carry `c` is allowed, each with one internal
completion, then the new instance has exactly as many solutions as the old one has solutions
whose carry across the gap `g` is allowed. The hypotheses are that `p` is a permutation of the
block columns, `U < 2^n`, and that the endpoints below `g` weigh less than `2^{g+1}`; the last
holds when every column is an endpoint of at most two edges (`lowTotal_le`).

* `transparent_insert`: a transparent block preserves the count.
* `pin_insert`: a pin keeps exactly the solutions with the pinned carry.
* `insert_degree`: the insertion keeps every column an endpoint of at most two edges, so
  insertions can be repeated.
-/

namespace OpenNotebook

namespace Instances

/-! ## Low and high parts -/

def highPart (g u : Nat) : Nat := if u < g then 0 else 2 ^ (u - g)

def lowWeight (g : Nat) (e : Nat × Nat) : Nat := lowPart g e.1 + lowPart g e.2

def highWeight (g : Nat) (e : Nat × Nat) : Nat := highPart g e.1 + highPart g e.2

/-- The old column `u` after inserting `n` columns at the gap `g`. -/
def shiftCol (g n u : Nat) : Nat := if u < g then u else u + n

def shiftEdge (g n : Nat) (e : Nat × Nat) : Nat × Nat := (shiftCol g n e.1, shiftCol g n e.2)

theorem pow_split (g u : Nat) : 2 ^ u = lowPart g u + 2 ^ g * highPart g u := by
  unfold lowPart highPart
  by_cases h : u < g
  · simp [h]
  · simp only [h, ↓reduceIte, Nat.zero_add]
    rw [← Nat.pow_add]
    congr 1
    omega

theorem pow_shift (g n u : Nat) :
    2 ^ shiftCol g n u = lowPart g u + 2 ^ (g + n) * highPart g u := by
  unfold shiftCol lowPart highPart
  by_cases h : u < g
  · simp [h]
  · simp only [h, ↓reduceIte, Nat.zero_add]
    rw [← Nat.pow_add]
    congr 1
    omega

theorem edgeWeight_split (g : Nat) (e : Nat × Nat) :
    edgeWeight e = lowWeight g e + 2 ^ g * highWeight g e := by
  unfold edgeWeight lowWeight highWeight
  rw [pow_split g e.1, pow_split g e.2, Nat.mul_add]
  omega

theorem edgeWeight_shift (g n : Nat) (e : Nat × Nat) :
    edgeWeight (shiftEdge g n e) = lowWeight g e + 2 ^ (g + n) * highWeight g e := by
  unfold edgeWeight shiftEdge lowWeight highWeight
  rw [pow_shift, pow_shift, Nat.mul_add]
  omega

theorem lowTotal_cons (g : Nat) (e : Nat × Nat) (E : List (Nat × Nat)) :
    lowTotal g (e :: E) = lowWeight g e + lowTotal g E := by
  simp only [lowTotal, endpoints, List.flatMap_cons, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lowWeight]
  omega

theorem lowTotal_eq (g : Nat) (E : List (Nat × Nat)) :
    lowTotal g E = (E.map (lowWeight g)).sum := by
  induction E with
  | nil => rfl
  | cons e E ih => rw [lowTotal_cons, ih, List.map_cons, List.sum_cons]

/-! ## The inserted instance -/

/-- The internal edges `(g + p_j, g + p_{j+1})` of the block. -/
def internalEdges (g : Nat) (p : List Nat) : List (Nat × Nat) :=
  List.zipWith (fun u v => (g + u, g + v)) p p.tail

/-- Replace the edge `(a, b)` by a route through the block `p` inserted at the gap `g`. -/
def insertEdges (g : Nat) (p : List Nat) (a b : Nat) (rest : List (Nat × Nat)) :
    List (Nat × Nat) :=
  (shiftCol g p.length a, g + p.headD 0) :: (g + p.getLastD 0, shiftCol g p.length b) ::
    (rest.map (shiftEdge g p.length) ++ internalEdges g p)

/-- The target with the local target `U` of `n` new columns inserted at the gap `g`. -/
def insertTarget (g n U T : Nat) : Nat := T % 2 ^ g + 2 ^ g * (U + 2 ^ n * (T / 2 ^ g))

/-- The binary carry across the gap `g`: whether the selected weight below `g` reaches `2^g`. -/
def gapCarry (g : Nat) (edges : List (Nat × Nat)) (x : List Bool) : Bool :=
  decide (2 ^ g ≤ selectedSum x (edges.map (lowWeight g)))

/-- The solutions whose carry across the gap `g` is allowed. -/
def carryCount (edges : List (Nat × Nat)) (T g : Nat) (allow : Bool → Bool) : Nat :=
  (allBoolLists edges.length).countP
    (fun x => selectedSum x (edges.map edgeWeight) == T && allow (gapCarry g edges x))

theorem length_internalEdges (g : Nat) (p : List Nat) :
    (internalEdges g p).length = p.length - 1 := by
  simp only [internalEdges, List.length_zipWith, List.length_tail]
  omega

theorem internal_weights (g : Nat) (p : List Nat) :
    (internalEdges g p).map edgeWeight = (pathWeights p).map (fun w => 2 ^ g * w) := by
  unfold internalEdges pathWeights
  generalize p.tail = t
  induction p generalizing t with
  | nil => simp
  | cons u p ih =>
    cases t with
    | nil => simp
    | cons v t =>
      simp only [List.zipWith_cons_cons, List.map_cons, ih t, edgeWeight, Nat.pow_add,
        Nat.mul_add]

theorem selectedSum_mul_const (x : List Bool) (ws : List Nat) (k : Nat) :
    selectedSum x (ws.map (fun w => k * w)) = k * selectedSum x ws := by
  induction ws generalizing x with
  | nil => simp [selectedSum]
  | cons w ws ih =>
    cases x with
    | nil => simp [selectedSum]
    | cons b x =>
      simp only [List.map_cons, selectedSum_cons, ih x]
      rw [Nat.mul_add, Nat.mul_left_comm]

theorem selectedSum_split (g : Nat) (x : List Bool) (E : List (Nat × Nat)) :
    selectedSum x (E.map edgeWeight) =
      selectedSum x (E.map (lowWeight g)) + 2 ^ g * selectedSum x (E.map (highWeight g)) := by
  rw [List.map_congr_left (fun e _ => edgeWeight_split g e), selectedSum_map_add,
    selectedSum_map_mul]

theorem selectedSum_shift (g n : Nat) (x : List Bool) (E : List (Nat × Nat)) :
    selectedSum x ((E.map (shiftEdge g n)).map edgeWeight) =
      selectedSum x (E.map (lowWeight g)) +
        2 ^ (g + n) * selectedSum x (E.map (highWeight g)) := by
  have h : (E.map (shiftEdge g n)).map edgeWeight =
      E.map (fun e => lowWeight g e + 2 ^ (g + n) * highWeight g e) := by
    rw [List.map_map]
    exact List.map_congr_left (fun e _ => edgeWeight_shift g n e)
  rw [h, selectedSum_map_add, selectedSum_map_mul]

/-- The selected weight of the inserted instance, split at both ends of the block. -/
theorem insert_sum (g p₀ : Nat) (prest : List Nat) (a b : Nat) (rest : List (Nat × Nat))
    (q₀ qₙ : Bool) (xr y : List Bool) (hxr : xr.length = rest.length)
    (hy : y.length = prest.length) :
    selectedSum (q₀ :: qₙ :: (xr ++ y)) ((insertEdges g (p₀ :: prest) a b rest).map edgeWeight) =
      (selectedSum xr (rest.map (lowWeight g)) + q₀.toNat * lowPart g a +
          qₙ.toNat * lowPart g b) +
        2 ^ g * (portSum (p₀ :: prest) (q₀ :: (y ++ [qₙ])) +
          2 ^ (prest.length + 1) * (selectedSum xr (rest.map (highWeight g)) +
            q₀.toNat * highPart g a + qₙ.toNat * highPart g b)) := by
  unfold insertEdges
  simp only [List.map_cons, List.map_append, selectedSum_cons, List.length_cons, List.headD_cons]
  rw [selectedSum_append xr y _ _ (by simp [hxr]), portSum_eq p₀ prest y q₀ qₙ hy,
    internal_weights, selectedSum_mul_const, selectedSum_shift]
  simp only [edgeWeight, pow_shift, Nat.pow_add]
  generalize selectedSum xr (rest.map (lowWeight g)) = Lr
  generalize selectedSum xr (rest.map (highWeight g)) = Hr
  generalize selectedSum y (pathWeights (p₀ :: prest)) = Y
  generalize 2 ^ g = X
  generalize 2 ^ prest.length = Z
  grind

/-- The selected weight of the old instance, split at the gap. -/
theorem old_sum (g a b : Nat) (rest : List (Nat × Nat)) (xe : Bool) (xr : List Bool) :
    selectedSum (xe :: xr) (((a, b) :: rest).map edgeWeight) =
      (selectedSum xr (rest.map (lowWeight g)) + xe.toNat * lowPart g a +
          xe.toNat * lowPart g b) +
        2 ^ g * (selectedSum xr (rest.map (highWeight g)) + xe.toNat * highPart g a +
          xe.toNat * highPart g b) := by
  rw [List.map_cons, selectedSum_cons, selectedSum_split g xr rest]
  simp only [edgeWeight]
  rw [pow_split g a, pow_split g b]
  generalize selectedSum xr (rest.map (lowWeight g)) = Lr
  generalize selectedSum xr (rest.map (highWeight g)) = Hr
  generalize 2 ^ g = X
  grind

theorem old_low (g a b : Nat) (rest : List (Nat × Nat)) (xe : Bool) (xr : List Bool) :
    selectedSum (xe :: xr) (((a, b) :: rest).map (lowWeight g)) =
      selectedSum xr (rest.map (lowWeight g)) + xe.toNat * lowPart g a +
        xe.toNat * lowPart g b := by
  rw [List.map_cons, selectedSum_cons]
  simp only [lowWeight]
  rw [Nat.mul_add]
  omega

/-! ## Bounds -/

theorem portSum_le (p : List Nat) (q : List Bool) :
    portSum p q ≤ 2 * (p.map (fun v => 2 ^ v)).sum := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact Nat.zero_le _
    | cons q₀ q =>
      cases q with
      | nil => exact Nat.zero_le _
      | cons _ _ => exact Nat.zero_le _
  | cons a p ih =>
    cases q with
    | nil => exact Nat.zero_le _
    | cons q₀ q =>
      cases q with
      | nil => exact Nat.zero_le _
      | cons q₁ q =>
        simp only [portSum, List.map_cons, List.sum_cons]
        have := ih (q₁ :: q)
        have h2 : (q₀.toNat + q₁.toNat) * 2 ^ a ≤ 2 * 2 ^ a := by
          apply Nat.mul_le_mul_right
          cases q₀ <;> cases q₁ <;> decide
        omega

/-- The selected weight inside a block, with an incoming carry, is below `2^{n+1}`. -/
theorem portSum_lt (p : List Nat) (hp : p.Perm (List.range p.length)) (q : List Bool) :
    portSum p q + 1 < 2 ^ (p.length + 1) := by
  have h1 := portSum_le p q
  have h2 : (p.map (fun v => 2 ^ v)).sum = ((List.range p.length).map (fun v => 2 ^ v)).sum :=
    (hp.map _).sum_nat
  have h3 : ((List.range p.length).map (fun v => 2 ^ v)).sum + 1 = 2 ^ p.length :=
    sum_range_pow p.length
  rw [Nat.pow_succ]
  omega

theorem alternatingTarget_lt (s : Bool) (n : Nat) : alternatingTarget s n < 2 ^ n := by
  have h1 : alternatingTarget s n ≤ ((List.range n).map (fun v => 2 ^ v)).sum := by
    unfold alternatingTarget
    apply sum_map_le
    intro i _
    cases (s ^^ (i % 2 == 1)) <;> simp
  have h2 : ((List.range n).map (fun v => 2 ^ v)).sum + 1 = 2 ^ n := sum_range_pow n
  omega

/-! ## The count at one boundary setting -/

/-- **One boundary setting.** With the outer selection fixed, the low part `A` and the high part
`B` of the rest are fixed. The inner words completing the inserted instance are then counted by
the block table at the unique carries determined by `A` and `B`. The condition `R` on the
terminal bits is arbitrary: `r = l` for one path, two equations for two paths. -/
theorem core_count (g n A B TL TH U : Nat) (R : Prop) [Decidable R] (allow : Bool → Bool)
    (ys : List (List Bool)) (P₀ : List Bool → Nat)
    (hA : A < 2 ^ (g + 1)) (hTL : TL < 2 ^ g) (hU : U < 2 ^ n)
    (hP : ∀ y ∈ ys, P₀ y + 1 < 2 ^ (n + 1))
    (hblock : ∀ c d : Bool, ys.countP (fun y => c.toNat + P₀ y == U + 2 ^ n * d.toNat) =
      if d = c ∧ R ∧ allow c = true then 1 else 0) :
    ys.countP (fun y => A + 2 ^ g * (P₀ y + 2 ^ n * B) == TL + 2 ^ g * (U + 2 ^ n * TH)) =
      if R ∧ A + 2 ^ g * B = TL + 2 ^ g * TH ∧ allow (decide (2 ^ g ≤ A)) = true
      then 1 else 0 := by
  have hX : 0 < 2 ^ g := Nat.pow_pos (by decide)
  have hsplit : ∀ y ∈ ys, (A + 2 ^ g * (P₀ y + 2 ^ n * B) = TL + 2 ^ g * (U + 2 ^ n * TH)) ↔
      ∃ c d : Bool, A = TL + 2 ^ g * c.toNat ∧ c.toNat + P₀ y = U + 2 ^ n * d.toNat ∧
        d.toNat + B = TH := by
    intro y hy
    rw [split_gap g A (P₀ y + 2 ^ n * B) TL (U + 2 ^ n * TH) hTL hA]
    constructor
    · rintro ⟨c, h1, h2⟩
      have h2' : (c.toNat + P₀ y) + 2 ^ n * B = U + 2 ^ n * TH := by omega
      have hc : c.toNat + P₀ y < 2 ^ (n + 1) := by
        have := hP y hy
        cases c <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
      obtain ⟨d, h3, h4⟩ := (split_gap n (c.toNat + P₀ y) B U TH hU hc).mp h2'
      exact ⟨c, d, h1, h3, h4⟩
    · rintro ⟨c, d, h1, h3, h4⟩
      refine ⟨c, h1, ?_⟩
      have : (c.toNat + P₀ y) + 2 ^ n * B = U + 2 ^ n * TH := by
        rw [h3, ← h4, Nat.mul_add]
        omega
      omega
  by_cases hc : ∃ c : Bool, A = TL + 2 ^ g * c.toNat
  · obtain ⟨c₀, hc₀⟩ := hc
    have hdec : decide (2 ^ g ≤ A) = c₀ := by
      cases c₀ <;>
        simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
          Nat.add_zero] at hc₀ <;>
        simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le] <;> omega
    by_cases hd : ∃ d : Bool, d.toNat + B = TH
    · obtain ⟨d₀, hd₀⟩ := hd
      have hcongr : ys.countP (fun y => A + 2 ^ g * (P₀ y + 2 ^ n * B) ==
            TL + 2 ^ g * (U + 2 ^ n * TH)) =
          ys.countP (fun y => c₀.toNat + P₀ y == U + 2 ^ n * d₀.toNat) := by
        apply List.countP_congr
        intro y hy
        simp only [beq_iff_eq]
        rw [hsplit y hy]
        constructor
        · rintro ⟨c, d, h1, h3, h4⟩
          have e1 : c = c₀ := gap_carry_unique g TL A c c₀ h1 hc₀
          have e2 : d = d₀ := by
            cases d <;> cases d₀ <;>
              simp only [Bool.toNat_false, Bool.toNat_true] at h4 hd₀ <;> first | rfl | omega
          subst e1 e2
          exact h3
        · intro h3
          exact ⟨c₀, d₀, hc₀, h3, hd₀⟩
      rw [hcongr, hblock, hdec]
      have hiff : (A + 2 ^ g * B = TL + 2 ^ g * TH) ↔ d₀ = c₀ := by
        rw [hc₀]
        constructor
        · intro h
          have h' : c₀.toNat + B = TH := by
            apply Nat.eq_of_mul_eq_mul_left hX
            rw [Nat.mul_add]
            omega
          cases d₀ <;> cases c₀ <;>
            simp only [Bool.toNat_false, Bool.toNat_true] at h' hd₀ <;> first | rfl | omega
        · intro h
          subst h
          rw [← hd₀, Nat.mul_add]
          omega
      apply ite_cond_congr
      apply propext
      rw [hiff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, h1, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, h1, h3⟩
    · have h0 : ys.countP (fun y => A + 2 ^ g * (P₀ y + 2 ^ n * B) ==
          TL + 2 ^ g * (U + 2 ^ n * TH)) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy h
        simp only [beq_iff_eq] at h
        obtain ⟨c, d, _, _, h4⟩ := (hsplit y hy).mp h
        exact hd ⟨d, h4⟩
      rw [h0]
      have hno : ¬ (R ∧ A + 2 ^ g * B = TL + 2 ^ g * TH ∧
          allow (decide (2 ^ g ≤ A)) = true) := by
        rintro ⟨_, h, _⟩
        apply hd
        refine ⟨c₀, ?_⟩
        rw [hc₀] at h
        apply Nat.eq_of_mul_eq_mul_left hX
        rw [Nat.mul_add]
        omega
      split
      · rename_i h
        exact absurd h hno
      · rfl
  · have h0 : ys.countP (fun y => A + 2 ^ g * (P₀ y + 2 ^ n * B) ==
        TL + 2 ^ g * (U + 2 ^ n * TH)) = 0 := by
      rw [List.countP_eq_zero]
      intro y hy h
      simp only [beq_iff_eq] at h
      obtain ⟨c, d, h1, _, _⟩ := (hsplit y hy).mp h
      exact hc ⟨c, h1⟩
    rw [h0]
    have hno : ¬ (R ∧ A + 2 ^ g * B = TL + 2 ^ g * TH ∧
        allow (decide (2 ^ g ≤ A)) = true) := by
      rintro ⟨_, h, _⟩
      obtain ⟨c, h1, _⟩ := (split_gap g A B TL TH hTL hA).mp h
      exact hc ⟨c, h1⟩
    split
    · rename_i h
      exact absurd h hno
    · rfl

/-! ## The composition theorem -/

theorem sum_ite_eq_countP {α : Type} (l : List α) (P : α → Bool) :
    (l.map (fun x => if P x = true then 1 else 0)).sum = l.countP P := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    omega

/-- Summing the outer selections. If the count of inner completions is one exactly when the two
terminal bits agree and the old selection is good, the inserted count is the old count. -/
theorem collapse (m k : Nat) (F G : List Bool → Bool)
    (h : ∀ q₀ qₙ : Bool, ∀ xr ∈ allBoolLists m,
      (allBoolLists k).countP (fun y => F (q₀ :: qₙ :: (xr ++ y))) =
        if qₙ = q₀ ∧ G (q₀ :: xr) = true then 1 else 0) :
    (allBoolLists (m + k + 1 + 1)).countP F = (allBoolLists (m + 1)).countP G := by
  have hnew : ∀ q₀ qₙ : Bool, (allBoolLists (m + k)).countP (fun x => F (q₀ :: qₙ :: x)) =
      if qₙ = q₀ then (allBoolLists m).countP (fun xr => G (q₀ :: xr)) else 0 := by
    intro q₀ qₙ
    rw [countP_allBoolLists_add, List.map_congr_left (h q₀ qₙ)]
    by_cases hq : qₙ = q₀
    · simp only [hq, true_and, ↓reduceIte]
      exact sum_ite_eq_countP _ _
    · simp only [hq, false_and, ↓reduceIte]
      exact sum_map_zero _
  rw [countP_allBoolLists_succ (m + k + 1), countP_allBoolLists_succ (m + k),
    countP_allBoolLists_succ (m + k), countP_allBoolLists_succ m, hnew, hnew, hnew, hnew]
  simp

theorem length_insertEdges (g p₀ : Nat) (prest : List Nat) (a b : Nat)
    (rest : List (Nat × Nat)) :
    (insertEdges g (p₀ :: prest) a b rest).length = rest.length + prest.length + 1 + 1 := by
  simp only [insertEdges, List.length_cons, List.length_append, List.length_map,
    length_internalEdges]
  omega

/-- **One outer selection.** With the outer bits fixed, the inner words completing the inserted
instance number one if the terminal bits agree and the old selection is a solution with an
allowed carry, and zero otherwise. -/
theorem insert_point (g p₀ : Nat) (prest : List Nat) (U : Nat) (allow : Bool → Bool)
    (a b : Nat) (rest : List (Nat × Nat)) (T : Nat)
    (hp : (p₀ :: prest).Perm (List.range (prest.length + 1)))
    (hU : U < 2 ^ (prest.length + 1)) (hlow : lowTotal g ((a, b) :: rest) < 2 ^ (g + 1))
    (q₀ qₙ : Bool)
    (hblock : ∀ c d r : Bool,
      blockCount (p₀ :: prest) U c d q₀ r = if d = c ∧ r = q₀ ∧ allow c = true then 1 else 0)
    (xr : List Bool) (hxr : xr.length = rest.length) :
    (allBoolLists prest.length).countP (fun y =>
      selectedSum (q₀ :: qₙ :: (xr ++ y)) ((insertEdges g (p₀ :: prest) a b rest).map edgeWeight)
        == insertTarget g (prest.length + 1) U T) =
      if qₙ = q₀ ∧ (selectedSum (q₀ :: xr) (((a, b) :: rest).map edgeWeight) == T &&
        allow (gapCarry g ((a, b) :: rest) (q₀ :: xr))) = true then 1 else 0 := by
  have hTL : T % 2 ^ g < 2 ^ g := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hT := Nat.mod_add_div T (2 ^ g)
  rw [lowTotal_cons, lowTotal_eq] at hlow
  have hcongr : (allBoolLists prest.length).countP (fun y =>
      selectedSum (q₀ :: qₙ :: (xr ++ y)) ((insertEdges g (p₀ :: prest) a b rest).map edgeWeight)
        == insertTarget g (prest.length + 1) U T) =
      (allBoolLists prest.length).countP (fun y =>
        (selectedSum xr (rest.map (lowWeight g)) + q₀.toNat * lowPart g a +
            qₙ.toNat * lowPart g b) +
          2 ^ g * (portSum (p₀ :: prest) (q₀ :: (y ++ [qₙ])) +
            2 ^ (prest.length + 1) * (selectedSum xr (rest.map (highWeight g)) +
              q₀.toNat * highPart g a + qₙ.toNat * highPart g b)) ==
        T % 2 ^ g + 2 ^ g * (U + 2 ^ (prest.length + 1) * (T / 2 ^ g))) := by
    apply List.countP_congr
    intro y hy
    rw [mem_allBoolLists] at hy
    rw [insert_sum g p₀ prest a b rest q₀ qₙ xr y hxr hy]
    rfl
  have hA : selectedSum xr (rest.map (lowWeight g)) + q₀.toNat * lowPart g a +
      qₙ.toNat * lowPart g b < 2 ^ (g + 1) := by
    have h1 := selectedSum_le xr (rest.map (lowWeight g))
    have h2 : q₀.toNat * lowPart g a ≤ lowPart g a := by cases q₀ <;> simp
    have h3 : qₙ.toNat * lowPart g b ≤ lowPart g b := by cases qₙ <;> simp
    simp only [lowWeight] at hlow
    omega
  have hP : ∀ y ∈ allBoolLists prest.length,
      portSum (p₀ :: prest) (q₀ :: (y ++ [qₙ])) + 1 < 2 ^ (prest.length + 1 + 1) :=
    fun y _ => portSum_lt (p₀ :: prest) hp _
  have hblock' : ∀ c d : Bool, (allBoolLists prest.length).countP (fun y =>
      c.toNat + portSum (p₀ :: prest) (q₀ :: (y ++ [qₙ])) ==
        U + 2 ^ (prest.length + 1) * d.toNat) =
      if d = c ∧ qₙ = q₀ ∧ allow c = true then 1 else 0 := by
    intro c d
    have := hblock c d qₙ
    unfold blockCount blockAccepts at this
    simp only [List.length_cons, Nat.add_sub_cancel] at this
    exact this
  rw [hcongr, core_count g (prest.length + 1) _ _ _ _ U (qₙ = q₀) allow _ _ hA hTL hU hP hblock']
  apply ite_cond_congr
  apply propext
  constructor
  · rintro ⟨hq, h1, h2⟩
    subst hq
    refine ⟨rfl, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq, old_sum g, gapCarry, old_low]
    refine ⟨?_, h2⟩
    omega
  · rintro ⟨hq, h⟩
    subst hq
    rw [Bool.and_eq_true, beq_iff_eq, old_sum g, gapCarry, old_low] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨rfl, ?_, h2⟩
    omega

/-- **Inserting a block.** If the block accepts exactly the boundary settings `(c, l, c, l)`
with an allowed carry `c`, each with one completion, the inserted instance has as many
solutions as the old instance has solutions with an allowed carry across the gap. -/
theorem insert_count (g : Nat) (p : List Nat) (U : Nat) (allow : Bool → Bool) (a b : Nat)
    (rest : List (Nat × Nat)) (T : Nat) (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
    (hU : U < 2 ^ p.length) (hlow : lowTotal g ((a, b) :: rest) < 2 ^ (g + 1))
    (hblock : ∀ c d l r : Bool,
      blockCount p U c d l r = if d = c ∧ r = l ∧ allow c = true then 1 else 0) :
    solutionCount (insertEdges g p a b rest) (insertTarget g p.length U T) =
      carryCount ((a, b) :: rest) T g allow := by
  obtain ⟨p₀, prest, rfl⟩ : ∃ p₀ prest, p = p₀ :: prest := by
    cases p with
    | nil => exact absurd rfl hne
    | cons p₀ prest => exact ⟨p₀, prest, rfl⟩
  unfold solutionCount carryCount
  rw [length_insertEdges, show ((a, b) :: rest).length = rest.length + 1 from rfl,
    show (p₀ :: prest).length = prest.length + 1 from rfl]
  exact collapse rest.length prest.length _ _ (fun q₀ qₙ xr hxr =>
    insert_point g p₀ prest U allow a b rest T hp hU hlow q₀ qₙ (fun c d r => hblock c d q₀ r) xr
      ((mem_allBoolLists _ _).mp hxr))

/-- **Transparent insertion preserves the count.** -/
theorem transparent_insert (g : Nat) (p : List Nat) (s : Bool) (a b : Nat)
    (rest : List (Nat × Nat)) (T : Nat) (hT : Transparent p)
    (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
    (hlow : lowTotal g ((a, b) :: rest) < 2 ^ (g + 1)) :
    solutionCount (insertEdges g p a b rest)
        (insertTarget g p.length (alternatingTarget s p.length) T) =
      solutionCount ((a, b) :: rest) T := by
  rw [insert_count g p _ (fun _ => true) a b rest T hp hne (alternatingTarget_lt s _) hlow]
  · unfold carryCount solutionCount
    apply List.countP_congr
    intro x _
    simp
  · intro c d l r
    rw [hT s c d l r]
    simp

/-- **A pin keeps exactly the solutions with the pinned carry.** In phase `s`, a pin with carry
`k` leaves the solutions whose carry across the gap is `k ^^ s`. -/
theorem pin_insert (g : Nat) (p : List Nat) (k s : Bool) (a b : Nat)
    (rest : List (Nat × Nat)) (T : Nat) (hP : Pin p k)
    (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
    (hlow : lowTotal g ((a, b) :: rest) < 2 ^ (g + 1)) :
    solutionCount (insertEdges g p a b rest)
        (insertTarget g p.length (alternatingTarget s p.length) T) =
      carryCount ((a, b) :: rest) T g (fun c => c == (k ^^ s)) := by
  rw [insert_count g p _ (fun c => c == (k ^^ s)) a b rest T hp hne (alternatingTarget_lt s _)
    hlow]
  intro c d l r
  rw [hP s c d l r]
  simp

/-! ## Degrees after an insertion -/

/-- The consecutive pairs of a path. -/
def internalPairs (p : List Nat) : List (Nat × Nat) := List.zipWith (fun u v => (u, v)) p p.tail

theorem internalEdges_eq (g : Nat) (p : List Nat) :
    internalEdges g p = (internalPairs p).map (fun e => (g + e.1, g + e.2)) := by
  unfold internalEdges internalPairs
  rw [List.map_zipWith]

theorem endpoints_map (f : Nat → Nat) (E : List (Nat × Nat)) :
    endpoints (E.map (fun e => (f e.1, f e.2))) = (endpoints E).map f := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    unfold endpoints at ih ⊢
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih, List.map_append]
    rfl

theorem count_map_of_iff (f : Nat → Nat) (l : List Nat) (v w : Nat)
    (h : ∀ x, f x = v ↔ x = w) : (l.map f).count v = l.count w := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    by_cases hx : x = w
    · subst hx
      have hf : f x = v := (h x).mpr rfl
      simp [hf]
    · have hf : f x ≠ v := fun e => hx ((h x).mp e)
      simp [hx, hf]

theorem count_map_of_ne (f : Nat → Nat) (l : List Nat) (v : Nat) (h : ∀ x, f x ≠ v) :
    (l.map f).count v = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.count_cons, ih]
    simp [h x]

/-- **Each column of a path is an endpoint twice**, counting the two terminal attachments. -/
theorem path_ends_count (p : List Nat) (hne : p ≠ []) (j : Nat) :
    (p.headD 0 :: p.getLastD 0 :: endpoints (internalPairs p)).count j = 2 * p.count j := by
  induction p with
  | nil => exact absurd rfl hne
  | cons x t ih =>
    cases t with
    | nil =>
      have hl : [x].getLastD 0 = x := rfl
      simp only [List.headD_cons, hl, internalPairs, List.tail_cons,
        List.zipWith_nil_right, endpoints, List.flatMap_nil, List.count_cons, List.count_nil]
      omega
    | cons y t =>
      have step := ih (by simp)
      have hpairs : internalPairs (x :: y :: t) = (x, y) :: internalPairs (y :: t) := by
        simp [internalPairs, List.zipWith_cons_cons]
      have hlast : (x :: y :: t).getLastD 0 = (y :: t).getLastD 0 := by
        simp
      rw [hpairs, hlast]
      simp only [List.headD_cons] at step ⊢
      simp only [endpoints, List.flatMap_cons, List.cons_append, List.nil_append] at step ⊢
      simp only [List.count_cons] at step ⊢
      omega

/-- **The insertion keeps degrees at most two**, so insertions can be repeated. -/
theorem insert_degree (g : Nat) (p : List Nat) (a b : Nat) (rest : List (Nat × Nat))
    (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
    (hdeg : ∀ v, (endpoints ((a, b) :: rest)).count v ≤ 2) :
    ∀ v, (endpoints (insertEdges g p a b rest)).count v ≤ 2 := by
  intro v
  have hsplit : (endpoints (insertEdges g p a b rest)).count v =
      ((endpoints ((a, b) :: rest)).map (shiftCol g p.length)).count v +
        ((p.headD 0 :: p.getLastD 0 :: endpoints (internalPairs p)).map (g + ·)).count v := by
    have h1 : rest.map (shiftEdge g p.length) =
        rest.map (fun e => (shiftCol g p.length e.1, shiftCol g p.length e.2)) := rfl
    have h2 : endpoints (insertEdges g p a b rest) =
        [shiftCol g p.length a, g + p.headD 0, g + p.getLastD 0, shiftCol g p.length b] ++
          (endpoints (rest.map (shiftEdge g p.length)) ++ endpoints (internalEdges g p)) := by
      simp only [insertEdges, endpoints, List.flatMap_cons, List.flatMap_append]
      rfl
    have h3 : endpoints ((a, b) :: rest) = a :: b :: endpoints rest := by
      simp only [endpoints, List.flatMap_cons]
      rfl
    rw [h2, h1, internalEdges_eq, endpoints_map (shiftCol g p.length) rest,
      endpoints_map (fun x => g + x) (internalPairs p), h3]
    simp only [List.map_cons, List.count_append, List.count_cons, List.count_nil]
    omega
  rw [hsplit]
  have hmem : ∀ j, p.count j = if j < p.length then 1 else 0 := fun j => by
    rw [hp.count_eq j, List.count_range]
  have hblock : ∀ j, (p.headD 0 :: p.getLastD 0 :: endpoints (internalPairs p)).count j =
      2 * (if j < p.length then 1 else 0) := fun j => by
    rw [path_ends_count p hne j, hmem j]
  by_cases h1 : v < g
  · rw [count_map_of_iff _ _ v v (fun x => by unfold shiftCol; split <;> omega),
      count_map_of_ne _ _ v (fun x => by omega)]
    exact hdeg v
  · by_cases h2 : v < g + p.length
    · rw [count_map_of_ne _ _ v (fun x => by unfold shiftCol; split <;> omega),
        count_map_of_iff _ _ v (v - g) (fun x => by omega), hblock]
      split <;> omega
    · rw [count_map_of_iff _ _ v (v - p.length) (fun x => by unfold shiftCol; split <;> omega),
        count_map_of_iff _ _ v (v - g) (fun x => by omega), hblock]
      have := hdeg (v - p.length)
      split <;> omega

/-- With degrees at most two, the low-weight hypothesis holds at every gap. -/
theorem lowTotal_lt (g : Nat) (edges : List (Nat × Nat))
    (hdeg : ∀ v, (endpoints edges).count v ≤ 2) : lowTotal g edges < 2 ^ (g + 1) := by
  have := lowTotal_le g edges hdeg
  omega

end Instances

end OpenNotebook
