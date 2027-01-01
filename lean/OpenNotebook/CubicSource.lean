set_option autoImplicit false
set_option warningAsError true

/-!
# A parsimonious cubic source with `12C` triples (Note 13)

A positive exact-one formula is a list of `C` triples; `E(x, y, z)` holds when `x + y + z = 1`
over the integers, so repeated slots count with multiplicity. Occurrence position `p = 3j + k`
is slot `k` of triple `j`, and `var F p` is its variable. The source begins with `E(F, F, T)`,
and `T` occurs only there, at position `2`.

The cubic formula has a copy `x_p` of every position (variable `p`), two variables
`a_p = 3C + 2p`, `b_p = 3C + 2p + 1` per position, and `z_j, w_j, t_j` (`9C + 3(j-1) + 0, 1, 2`)
for `j = 1, …, C`; `t_0` is the copy `x_2` of `T`. Its triples are the `C` retained triples on
the copies, `E(x_p, a_p, b_p)` and `E(x_{p⁺}, a_p, b_p)` for every position, where `p⁺` is the
next position of the same variable cyclically (for `p = 2` the second one uses `t_C`), and the
five triples of the note for every retained triple.

`cubic_parsimonious` proves that the satisfying assignments of the source and of the cubic
formula correspond one to one: restriction to the first copy of each variable and the canonical
extension of the note are inverse maps.
-/

namespace OpenNotebook.CubicSource

abbrev Triple := Nat × Nat × Nat

def Holds (σ : Nat → Bool) (c : Triple) : Prop :=
  (σ c.1).toNat + (σ c.2.1).toNat + (σ c.2.2).toNat = 1

def Sat (σ : Nat → Bool) (F : List Triple) : Prop := ∀ c ∈ F, Holds σ c

section Construction

variable (F : List Triple)

def slot (c : Triple) (k : Nat) : Nat := if k = 0 then c.1 else if k = 1 then c.2.1 else c.2.2

/-- The variable at occurrence position `p`. -/
def var (p : Nat) : Nat := slot (F.getD (p / 3) (0, 0, 0)) (p % 3)

/-- The positions of variable `v`, in increasing order. -/
def positions (v : Nat) : List Nat := (List.range (3 * F.length)).filter (fun q => var F q == v)

/-- The next position of the same variable, cyclically. -/
def succ (p : Nat) : Nat :=
  (positions F (var F p)).getD
    (((positions F (var F p)).idxOf p + 1) % (positions F (var F p)).length) p

/-- The first position of variable `v`. -/
def first (v : Nat) : Nat := (positions F v).getD 0 0

def A (p : Nat) : Nat := 3 * F.length + 2 * p
def B (p : Nat) : Nat := 3 * F.length + 2 * p + 1
def Z (i : Nat) : Nat := 9 * F.length + 3 * i
def W (i : Nat) : Nat := 9 * F.length + 3 * i + 1

/-- The chain variable `t_i`; `t_0` is the copy at position `2`. -/
def tv (i : Nat) : Nat := if i = 0 then 2 else 9 * F.length + 3 * i - 1

def retained : List Triple := (List.range F.length).map fun j => (3 * j, 3 * j + 1, 3 * j + 2)

def equalities : List Triple := (List.range (3 * F.length)).flatMap fun p =>
  [(p, A F p, B F p), (if p = 2 then tv F F.length else succ F p, A F p, B F p)]

def chain : List Triple := (List.range F.length).flatMap fun i =>
  [(tv F i, Z F i, W F i), (tv F (i + 1), Z F i, W F i),
    (tv F (i + 1), A F (3 * i), B F (3 * i + 2)),
    (B F (3 * i), B F (3 * i + 1), Z F i), (A F (3 * i + 1), A F (3 * i + 2), W F i)]

/-- The cubic formula. -/
def cubic : List Triple := retained F ++ equalities F ++ chain F

end Construction

/-- The source begins with `E(F, F, T)`, and `T` occurs only at position `2`. -/
structure Source (F : List Triple) : Prop where
  ne : F ≠ []
  pair : var F 0 = var F 1
  single : ∀ p, p < 3 * F.length → var F p = var F 2 → p = 2

/-! ## The source in terms of positions -/

theorem var_three (F : List Triple) (j : Nat) (hj : j < F.length) :
    F[j] = (var F (3 * j), var F (3 * j + 1), var F (3 * j + 2)) := by
  simp only [var, slot, show 3 * j / 3 = j by omega, show 3 * j % 3 = 0 by omega,
    show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega,
    show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]
  simp [List.getD_eq_getElem?_getD, hj]

theorem sat_iff (F : List Triple) (σ : Nat → Bool) :
    Sat σ F ↔ ∀ j, j < F.length → (σ (var F (3 * j))).toNat + (σ (var F (3 * j + 1))).toNat +
      (σ (var F (3 * j + 2))).toNat = 1 := by
  constructor
  · intro h j hj
    have := h _ (List.getElem_mem hj)
    rw [var_three F j hj] at this
    exact this
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    rw [var_three F j hj]
    exact h j hj

/-! ## Positions and successors -/

section Positions

variable (F : List Triple)

theorem mem_positions (v q : Nat) : q ∈ positions F v ↔ q < 3 * F.length ∧ var F q = v := by
  simp [positions]

theorem nodup_positions (v : Nat) : (positions F v).Nodup :=
  List.nodup_range.filter _

theorem getD_pos (l : List Nat) (i d : Nat) (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem succ_mem (p : Nat) (hp : p < 3 * F.length) : succ F p ∈ positions F (var F p) := by
  have hmem : p ∈ positions F (var F p) := (mem_positions F _ _).2 ⟨hp, rfl⟩
  have hpos : 0 < (positions F (var F p)).length := List.length_pos_of_mem hmem
  unfold succ
  rw [getD_pos _ _ _ (Nat.mod_lt _ hpos)]
  exact List.getElem_mem _

theorem succ_lt (p : Nat) (hp : p < 3 * F.length) : succ F p < 3 * F.length :=
  ((mem_positions F _ _).1 (succ_mem F p hp)).1

theorem var_succ (p : Nat) (hp : p < 3 * F.length) : var F (succ F p) = var F p :=
  ((mem_positions F _ _).1 (succ_mem F p hp)).2

theorem first_mem (v : Nat) (hv : ∃ p, p < 3 * F.length ∧ var F p = v) :
    first F v ∈ positions F v := by
  obtain ⟨p, hp, rfl⟩ := hv
  have hmem : p ∈ positions F (var F p) := (mem_positions F _ _).2 ⟨hp, rfl⟩
  have hpos : 0 < (positions F (var F p)).length := List.length_pos_of_mem hmem
  unfold first
  rw [getD_pos _ _ _ hpos]
  exact List.getElem_mem _

/-- A function constant along successors is constant on the positions of every variable. -/
theorem cycle_const (τ : Nat → Bool) (h : ∀ p, p < 3 * F.length → τ (succ F p) = τ p)
    (p : Nat) (hp : p < 3 * F.length) : τ p = τ (first F (var F p)) := by
  let P := positions F (var F p)
  have hnd : P.Nodup := nodup_positions F _
  have hmem : p ∈ P := (mem_positions F _ _).2 ⟨hp, rfl⟩
  have hpos : 0 < P.length := List.length_pos_of_mem hmem
  have step : ∀ k (hk : k + 1 < P.length), P[k + 1] = succ F P[k] := by
    intro k hk
    have hv : var F P[k] = var F p := ((mem_positions F _ _).1 (List.getElem_mem (l := P) _)).2
    have hi : P.idxOf P[k] = k := hnd.idxOf_getElem k (by omega)
    show P[k + 1] = (positions F (var F P[k])).getD
      (((positions F (var F P[k])).idxOf P[k] + 1) % (positions F (var F P[k])).length) P[k]
    rw [hv]
    show P[k + 1] = P.getD ((P.idxOf P[k] + 1) % P.length) P[k]
    rw [hi, Nat.mod_eq_of_lt hk, getD_pos _ _ _ hk]
  have all : ∀ k (hk : k < P.length), τ P[k] = τ P[0] := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [step k hk, h _ ((mem_positions F _ _).1 (List.getElem_mem (l := P) _)).1]
      exact ih (by omega)
  have hlt : P.idxOf p < P.length := List.idxOf_lt_length_of_mem hmem
  have hget : P[P.idxOf p] = p := List.getElem_idxOf hlt
  have := all _ hlt
  rw [hget] at this
  rw [this]
  show τ P[0] = τ (P.getD 0 0)
  rw [getD_pos _ _ _ hpos]

end Positions

/-! ## The canonical extension -/

section Canonical

variable (F : List Triple) (σ : Nat → Bool)

/-- `a_p` in the unique solution: `0`, `x_3`, `1 - x_3` at the three slots of its triple. -/
def aVal (p : Nat) : Bool :=
  if p % 3 = 0 then false else if p % 3 = 1 then σ (var F (3 * (p / 3) + 2))
  else !σ (var F (3 * (p / 3) + 2))

/-- `b_p` in the unique solution: `1 - x_1`, `x_1`, `0` at the three slots of its triple. -/
def bVal (p : Nat) : Bool :=
  if p % 3 = 0 then !σ (var F (3 * (p / 3))) else if p % 3 = 1 then σ (var F (3 * (p / 3)))
  else false

/-- The assignment of the cubic formula determined by a source assignment. -/
def canon (v : Nat) : Bool :=
  if v < 3 * F.length then σ (var F v)
  else if v < 9 * F.length then
    (if (v - 3 * F.length) % 2 = 0 then aVal F σ ((v - 3 * F.length) / 2)
      else bVal F σ ((v - 3 * F.length) / 2))
  else decide ((v - 9 * F.length) % 3 = 2)

theorem canon_x (p : Nat) (hp : p < 3 * F.length) : canon F σ p = σ (var F p) := by
  simp [canon, hp]

theorem canon_A (p : Nat) (hp : p < 3 * F.length) : canon F σ (A F p) = aVal F σ p := by
  unfold canon A
  simp only [show ¬ 3 * F.length + 2 * p < 3 * F.length by omega,
    show 3 * F.length + 2 * p < 9 * F.length by omega, ↓reduceIte,
    show (3 * F.length + 2 * p - 3 * F.length) % 2 = 0 by omega,
    show (3 * F.length + 2 * p - 3 * F.length) / 2 = p by omega]

theorem canon_B (p : Nat) (hp : p < 3 * F.length) : canon F σ (B F p) = bVal F σ p := by
  unfold canon B
  simp only [show ¬ 3 * F.length + 2 * p + 1 < 3 * F.length by omega,
    show 3 * F.length + 2 * p + 1 < 9 * F.length by omega, ↓reduceIte,
    show (3 * F.length + 2 * p + 1 - 3 * F.length) % 2 = 1 by omega,
    show (3 * F.length + 2 * p + 1 - 3 * F.length) / 2 = p by omega, Nat.one_ne_zero]

theorem canon_Z (i : Nat) : canon F σ (Z F i) = false := by
  unfold canon Z
  simp only [show ¬ 9 * F.length + 3 * i < 3 * F.length by omega,
    show ¬ 9 * F.length + 3 * i < 9 * F.length by omega, ↓reduceIte]
  simp only [decide_eq_false_iff_not]
  omega

theorem canon_W (i : Nat) : canon F σ (W F i) = false := by
  unfold canon W
  simp only [show ¬ 9 * F.length + 3 * i + 1 < 3 * F.length by omega,
    show ¬ 9 * F.length + 3 * i + 1 < 9 * F.length by omega, ↓reduceIte]
  simp only [decide_eq_false_iff_not]
  omega

theorem canon_t (i : Nat) (hi : i ≠ 0) : canon F σ (tv F i) = true := by
  unfold canon tv
  simp only [hi, ↓reduceIte, show ¬ 9 * F.length + 3 * i - 1 < 3 * F.length by omega,
    show ¬ 9 * F.length + 3 * i - 1 < 9 * F.length by omega]
  simp only [decide_eq_true_eq]
  omega

end Canonical

theorem toNat_not (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> rfl

/-- The canonical extension of a satisfying source assignment satisfies the cubic formula. -/
theorem canon_sat (F : List Triple) (hF : Source F) (σ : Nat → Bool) (h : Sat σ F) :
    Sat (canon F σ) (cubic F) := by
  have hC : 0 < F.length := List.length_pos_iff.mpr hF.ne
  have hs := (sat_iff F σ).1 h
  -- `σ T = 1`
  have hT : σ (var F 2) = true := by
    have := hs 0 hC
    simp only [Nat.mul_zero, Nat.zero_add] at this
    rw [← hF.pair] at this
    cases h0 : σ (var F 0) <;> cases h2 : σ (var F 2) <;> simp_all
  have ht : ∀ i, canon F σ (tv F i) = true := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [show tv F 0 = 2 by simp [tv], canon_x F σ 2 (by omega)]
      exact hT
    · exact canon_t F σ i hi
  -- the first equality triple at every position
  have eq1 : ∀ p, p < 3 * F.length →
      (σ (var F p)).toNat + (aVal F σ p).toNat + (bVal F σ p).toNat = 1 := by
    intro p hp
    have hj : p / 3 < F.length := by omega
    have := hs (p / 3) hj
    unfold aVal bVal
    have : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · simp only [h0, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
      rw [show p = 3 * (p / 3) by omega, show 3 * (p / 3) / 3 = p / 3 by omega]
      rw [Nat.add_comm]
      exact toNat_not _
    · simp only [h1, Nat.one_ne_zero, ↓reduceIte]
      rw [show p = 3 * (p / 3) + 1 by omega, show (3 * (p / 3) + 1) / 3 = p / 3 by omega]
      omega
    · simp only [h2, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte,
        Bool.toNat_false, Nat.add_zero]
      rw [show p = 3 * (p / 3) + 2 by omega, show (3 * (p / 3) + 2) / 3 = p / 3 by omega]
      rw [Nat.add_comm]
      exact toNat_not _
  intro c hc
  simp only [cubic, List.mem_append, retained, equalities, chain, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (⟨j, hj, rfl⟩ | ⟨p, hp, hc⟩) | ⟨i, hi, hc⟩
  · unfold Holds
    simp only
    rw [canon_x F σ _ (by omega), canon_x F σ _ (by omega), canon_x F σ _ (by omega)]
    exact hs j hj
  · rcases hc with rfl | rfl
    · unfold Holds
      simp only
      rw [canon_x F σ p hp, canon_A F σ p hp, canon_B F σ p hp]
      exact eq1 p hp
    · unfold Holds
      simp only
      rw [canon_A F σ p hp, canon_B F σ p hp]
      by_cases h2 : p = 2
      · subst h2
        simp only [↓reduceIte, ht]
        simp [aVal, bVal, hT]
      · simp only [h2, ↓reduceIte]
        rw [canon_x F σ _ (succ_lt F p hp), var_succ F p hp]
        exact eq1 p hp
  · have h3 : ∀ k, k < 3 → 3 * i + k < 3 * F.length := by intro k hk; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> unfold Holds <;> simp only
    · rw [ht, canon_Z, canon_W]; rfl
    · rw [ht, canon_Z, canon_W]; rfl
    · rw [ht, canon_A F σ (3 * i) (by omega), canon_B F σ _ (h3 2 (by omega))]
      simp [aVal, bVal]
    · rw [canon_B F σ (3 * i) (by omega), canon_B F σ _ (h3 1 (by omega)), canon_Z]
      simp only [bVal, show 3 * i % 3 = 0 by omega, show (3 * i + 1) % 3 = 1 by omega,
        ↓reduceIte, show 3 * i / 3 = i by omega, show (3 * i + 1) / 3 = i by omega,
        Nat.one_ne_zero, Bool.toNat_false, Nat.add_zero]
      exact toNat_not _
    · rw [canon_A F σ _ (h3 1 (by omega)), canon_A F σ _ (h3 2 (by omega)), canon_W]
      simp only [aVal, show (3 * i + 1) % 3 = 1 by omega, show (3 * i + 2) % 3 = 2 by omega,
        ↓reduceIte, show (3 * i + 1) / 3 = i by omega, show (3 * i + 2) / 3 = i by omega,
        Nat.one_ne_zero, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
        Bool.toNat_false, Nat.add_zero]
      rw [Nat.add_comm]
      exact toNat_not _

/-! ## Solutions of the cubic formula -/

theorem bool_eq (a b : Bool) (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

section Solutions

variable (F : List Triple)

theorem mem_eq1 (p : Nat) (hp : p < 3 * F.length) : (p, A F p, B F p) ∈ cubic F := by
  simp only [cubic, List.mem_append, equalities, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨p, hp, by simp⟩)

theorem mem_eq2 (p : Nat) (hp : p < 3 * F.length) :
    (if p = 2 then tv F F.length else succ F p, A F p, B F p) ∈ cubic F := by
  simp only [cubic, List.mem_append, equalities, List.mem_flatMap, List.mem_range]
  exact Or.inl (Or.inr ⟨p, hp, by simp⟩)

theorem mem_retained (j : Nat) (hj : j < F.length) : (3 * j, 3 * j + 1, 3 * j + 2) ∈ cubic F := by
  simp only [cubic, List.mem_append, retained, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl ⟨j, hj, rfl⟩)

theorem mem_chain (i : Nat) (hi : i < F.length) (c : Triple)
    (hc : c ∈ [(tv F i, Z F i, W F i), (tv F (i + 1), Z F i, W F i),
      (tv F (i + 1), A F (3 * i), B F (3 * i + 2)),
      (B F (3 * i), B F (3 * i + 1), Z F i), (A F (3 * i + 1), A F (3 * i + 2), W F i)]) :
    c ∈ cubic F := by
  simp only [cubic, List.mem_append, chain, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨i, hi, hc⟩

/-- Every solution of the cubic formula is the canonical extension of the values of the first
copies. -/
theorem sat_canon (hF : Source F) (τ : Nat → Bool) (h : Sat τ (cubic F)) :
    ∀ v, v < 12 * F.length → τ v = canon F (fun x => τ (first F x)) v := by
  have hC : 0 < F.length := List.length_pos_iff.mpr hF.ne
  let σ := fun x => τ (first F x)
  -- copies of the same variable are equal
  have hsucc : ∀ p, p < 3 * F.length → τ (succ F p) = τ p := by
    intro p hp
    by_cases h2 : p = 2
    · subst h2
      have := hF.single _ (succ_lt F 2 hp) (var_succ F 2 hp)
      rw [this]
    · have e1 := h _ (mem_eq1 F p hp)
      have e2 := h _ (mem_eq2 F p hp)
      simp only [h2, ↓reduceIte, Holds] at e1 e2
      exact bool_eq _ _ (by omega)
  have hx : ∀ p, p < 3 * F.length → τ p = σ (var F p) := fun p hp =>
    cycle_const F τ hsucc p hp
  -- `x_2 = 1`
  have hT : τ 2 = true := by
    have := h _ (mem_retained F 0 hC)
    simp only [Holds, Nat.mul_zero, Nat.zero_add] at this
    rw [hx 0 (by omega), hx 1 (by omega), hF.pair] at this
    cases h0 : σ (var F 1) <;> cases h2 : τ 2 <;> simp_all
  -- the chain
  have hchain : ∀ i, i ≤ F.length → τ (tv F i) = true := by
    intro i
    induction i with
    | zero => intro _; simpa [tv] using hT
    | succ i ih =>
      intro hi
      have c1 := h (tv F i, Z F i, W F i) (mem_chain F i (by omega) _ (by simp))
      have c2 := h (tv F (i + 1), Z F i, W F i) (mem_chain F i (by omega) _ (by simp))
      simp only [Holds, ih (by omega)] at c1 c2
      cases hz : τ (Z F i) <;> cases hw : τ (W F i) <;> cases ht : τ (tv F (i + 1)) <;>
        simp_all
  have hzw : ∀ i, i < F.length → τ (Z F i) = false ∧ τ (W F i) = false := by
    intro i hi
    have c1 := h _ (mem_chain F i hi (tv F i, Z F i, W F i) (by simp))
    simp only [Holds, hchain i (by omega)] at c1
    cases hz : τ (Z F i) <;> cases hw : τ (W F i) <;> simp_all
  -- the auxiliaries of every retained triple
  have hab : ∀ i, i < F.length →
      τ (A F (3 * i)) = false ∧ τ (B F (3 * i + 2)) = false ∧
      τ (B F (3 * i)) = !σ (var F (3 * i)) ∧ τ (B F (3 * i + 1)) = σ (var F (3 * i)) ∧
      τ (A F (3 * i + 2)) = !σ (var F (3 * i + 2)) ∧
      τ (A F (3 * i + 1)) = σ (var F (3 * i + 2)) := by
    intro i hi
    obtain ⟨hz, hw⟩ := hzw i hi
    have c3 := h _ (mem_chain F i hi (tv F (i + 1), A F (3 * i), B F (3 * i + 2)) (by simp))
    have c4 := h _ (mem_chain F i hi (B F (3 * i), B F (3 * i + 1), Z F i) (by simp))
    have c5 := h _ (mem_chain F i hi (A F (3 * i + 1), A F (3 * i + 2), W F i) (by simp))
    have e0 := h _ (mem_eq1 F (3 * i) (by omega))
    have e2 := h _ (mem_eq1 F (3 * i + 2) (by omega))
    simp only [Holds, hchain (i + 1) (by omega), hz, hw] at c3 c4 c5 e0 e2
    rw [hx _ (by omega)] at e0 e2
    cases h1 : σ (var F (3 * i)) <;> cases h3 : σ (var F (3 * i + 2)) <;>
      cases a0 : τ (A F (3 * i)) <;> cases b2 : τ (B F (3 * i + 2)) <;>
      cases b0 : τ (B F (3 * i)) <;> cases b1 : τ (B F (3 * i + 1)) <;>
      cases a2 : τ (A F (3 * i + 2)) <;> cases a1 : τ (A F (3 * i + 1)) <;> simp_all
  intro v hv
  by_cases h1 : v < 3 * F.length
  · rw [canon_x F σ v h1]
    exact hx v h1
  · by_cases h2 : v < 9 * F.length
    · obtain ⟨p, hp, hv' | hv'⟩ : ∃ p, p < 3 * F.length ∧ (v = A F p ∨ v = B F p) :=
        ⟨(v - 3 * F.length) / 2, by omega, by unfold A B; omega⟩
      · subst hv'
        rw [canon_A F σ p hp]
        obtain ⟨q, k, hk, rfl⟩ : ∃ q k, k < 3 ∧ p = 3 * q + k := ⟨p / 3, p % 3, by omega, by omega⟩
        obtain ⟨a0, -, -, -, a2, a1⟩ := hab q (by omega)
        unfold aVal
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simp only [Nat.add_zero, show 3 * q % 3 = 0 by omega, ↓reduceIte]
          exact a0
        · simp only [show (3 * q + 1) % 3 = 1 by omega, Nat.one_ne_zero, ↓reduceIte,
            show (3 * q + 1) / 3 = q by omega]
          exact a1
        · simp only [show (3 * q + 2) % 3 = 2 by omega, show (2 : Nat) ≠ 0 by omega,
            show (2 : Nat) ≠ 1 by omega, ↓reduceIte, show (3 * q + 2) / 3 = q by omega]
          exact a2
      · subst hv'
        rw [canon_B F σ p hp]
        obtain ⟨q, k, hk, rfl⟩ : ∃ q k, k < 3 ∧ p = 3 * q + k := ⟨p / 3, p % 3, by omega, by omega⟩
        obtain ⟨-, b2, b0, b1, -, -⟩ := hab q (by omega)
        unfold bVal
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simp only [Nat.add_zero, show 3 * q % 3 = 0 by omega, ↓reduceIte,
            show 3 * q / 3 = q by omega]
          exact b0
        · simp only [show (3 * q + 1) % 3 = 1 by omega, Nat.one_ne_zero, ↓reduceIte,
            show (3 * q + 1) / 3 = q by omega]
          exact b1
        · simp only [show (3 * q + 2) % 3 = 2 by omega, show (2 : Nat) ≠ 0 by omega,
            show (2 : Nat) ≠ 1 by omega, ↓reduceIte]
          exact b2
    · have hi : (v - 9 * F.length) / 3 < F.length := by omega
      have key : v = Z F ((v - 9 * F.length) / 3) ∨ v = W F ((v - 9 * F.length) / 3) ∨
          v = tv F ((v - 9 * F.length) / 3 + 1) := by
        unfold Z W tv
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        omega
      rcases key with hv' | hv' | hv'
      · rw [hv', canon_Z]
        exact (hzw _ hi).1
      · rw [hv', canon_W]
        exact (hzw _ hi).2
      · rw [hv', canon_t F σ _ (by omega)]
        exact hchain _ (by omega)

/-- The first copies of a solution of the cubic formula satisfy the source. -/
theorem sat_first (hF : Source F) (τ : Nat → Bool) (h : Sat τ (cubic F)) :
    Sat (fun x => τ (first F x)) F := by
  have hC : 0 < F.length := List.length_pos_iff.mpr hF.ne
  have hc := sat_canon F hF τ h
  rw [sat_iff]
  intro j hj
  have := h _ (mem_retained F j hj)
  simp only [Holds] at this
  rw [hc _ (by omega), hc (3 * j + 1) (by omega), hc (3 * j + 2) (by omega),
    canon_x F _ _ (by omega), canon_x F _ (3 * j + 1) (by omega),
    canon_x F _ (3 * j + 2) (by omega)] at this
  exact this

end Solutions

/-! ## The bijection -/

section Bijection

variable (F : List Triple)

theorem cubic_vars (hF : Source F) :
    ∀ c ∈ cubic F, c.1 < 12 * F.length ∧ c.2.1 < 12 * F.length ∧ c.2.2 < 12 * F.length := by
  have hC : 0 < F.length := List.length_pos_iff.mpr hF.ne
  intro c hc
  simp only [cubic, List.mem_append, retained, equalities, chain, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (⟨j, hj, rfl⟩ | ⟨p, hp, hc⟩) | ⟨i, hi, hc⟩
  · dsimp only
    omega
  · rcases hc with rfl | rfl
    · dsimp only; unfold A B; omega
    · dsimp only
      refine ⟨?_, by unfold A; omega, by unfold B; omega⟩
      split
      · unfold tv; simp only [show F.length ≠ 0 by omega, ↓reduceIte]; omega
      · have := succ_lt F p hp; omega
  · have htv : ∀ k, k ≤ F.length → tv F k < 12 * F.length := by
      intro k hk; unfold tv; split <;> omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> simp only [A, B, Z, W] <;>
      refine ⟨?_, ?_, ?_⟩ <;> first | omega | exact htv _ (by omega)

/-- Two source assignments that agree on the variables of the source have the same
extension. -/
theorem canon_congr (σ₁ σ₂ : Nat → Bool)
    (h : ∀ q, q < 3 * F.length → σ₁ (var F q) = σ₂ (var F q)) (v : Nat) :
    canon F σ₁ v = canon F σ₂ v := by
  unfold canon aVal bVal
  by_cases h1 : v < 3 * F.length
  · simp only [h1, ↓reduceIte, h v h1]
  · by_cases h2 : v < 9 * F.length
    · simp only [h1, h2, ↓reduceIte]
      rw [h (3 * ((v - 3 * F.length) / 2 / 3) + 2) (by omega),
        h (3 * ((v - 3 * F.length) / 2 / 3)) (by omega)]
    · simp only [h1, h2, ↓reduceIte]

/-- Extend an assignment of `Fin n` by `false`. -/
def ext {n : Nat} (σ : Fin n → Bool) (x : Nat) : Bool := if h : x < n then σ ⟨x, h⟩ else false

theorem ext_lt {n : Nat} (σ : Fin n → Bool) (x : Nat) (h : x < n) : ext σ x = σ ⟨x, h⟩ := by
  simp [ext, h]

theorem sat_congr (G : List Triple) (m : Nat)
    (hG : ∀ c ∈ G, c.1 < m ∧ c.2.1 < m ∧ c.2.2 < m) (σ τ : Nat → Bool)
    (h : ∀ x, x < m → σ x = τ x) (hs : Sat σ G) : Sat τ G := by
  intro c hc
  obtain ⟨h1, h2, h3⟩ := hG c hc
  have := hs c hc
  unfold Holds at this ⊢
  rw [← h _ h1, ← h _ h2, ← h _ h3]
  exact this

/-- The satisfying assignments of the source on its `n` variables. -/
abbrev SourceSolutions (n : Nat) := {σ : Fin n → Bool // Sat (ext σ) F}

/-- The satisfying assignments of the cubic formula. -/
abbrev CubicSolutions := {τ : Fin (12 * F.length) → Bool // Sat (ext τ) (cubic F)}

/-- **Parsimony of the cubic source.** For a source on the variables `0, …, n - 1`, all of which
occur, restriction to the first copies and the canonical extension are inverse bijections. -/
theorem cubic_parsimonious (hF : Source F) (n : Nat)
    (hvars : ∀ p, p < 3 * F.length → var F p < n)
    (hused : ∀ v, v < n → ∃ p, p < 3 * F.length ∧ var F p = v) :
    ∃ (encode : SourceSolutions F n → CubicSolutions F)
      (decode : CubicSolutions F → SourceSolutions F n),
      (∀ σ, decode (encode σ) = σ) ∧ (∀ τ, encode (decode τ) = τ) := by
  have hC : 0 < F.length := List.length_pos_iff.mpr hF.ne
  have hsrc : ∀ c ∈ F, c.1 < n ∧ c.2.1 < n ∧ c.2.2 < n := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    rw [var_three F j hj]
    exact ⟨hvars _ (by omega), hvars _ (by omega), hvars _ (by omega)⟩
  have hfirst : ∀ v, v < n → first F v < 3 * F.length ∧ var F (first F v) = v := fun v hv =>
    (mem_positions F _ _).1 (first_mem F v (hused v hv))
  -- encoding
  have enc : ∀ σ : SourceSolutions F n,
      Sat (ext (fun v : Fin (12 * F.length) => canon F (ext σ.val) v.val)) (cubic F) := by
    intro σ
    refine sat_congr _ _ (cubic_vars F hF) (canon F (ext σ.val)) _ (fun x hx => ?_)
      (canon_sat F hF _ σ.property)
    rw [ext_lt _ _ hx]
  -- decoding
  have dec : ∀ τ : CubicSolutions F,
      Sat (ext (fun v : Fin n => ext τ.val (first F v.val))) F := by
    intro τ
    refine sat_congr _ _ hsrc (fun x => ext τ.val (first F x)) _ (fun x hx => ?_)
      (sat_first F hF _ τ.property)
    rw [ext_lt _ _ hx]
  refine ⟨fun σ => ⟨_, enc σ⟩, fun τ => ⟨_, dec τ⟩, ?_, ?_⟩
  · intro σ
    apply Subtype.ext
    funext v
    obtain ⟨h1, h2⟩ := hfirst v.val v.isLt
    show ext (fun v : Fin (12 * F.length) => canon F (ext σ.val) v.val) (first F v.val) = σ.val v
    rw [ext_lt _ _ (by omega)]
    show canon F (ext σ.val) (first F v.val) = σ.val v
    rw [canon_x F _ _ h1, h2, ext_lt _ _ v.isLt]
  · intro τ
    apply Subtype.ext
    funext v
    show canon F (ext (fun v : Fin n => ext τ.val (first F v.val))) v.val = τ.val v
    have := sat_canon F hF (ext τ.val) τ.property v.val v.isLt
    rw [ext_lt _ _ v.isLt] at this
    rw [this]
    apply canon_congr
    intro q hq
    rw [ext_lt _ _ (hvars q hq)]

end Bijection

/-! ## Size and simplicity -/

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x, (f x).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, h, List.length_cons]
    rw [Nat.mul_succ, Nat.add_comm]

/-- The cubic formula has `12 C` triples. -/
theorem length_cubic (F : List Triple) : (cubic F).length = 12 * F.length := by
  simp only [cubic, retained, equalities, chain, List.length_append, List.length_map,
    List.length_range]
  rw [length_flatMap_const _ _ 2 (fun _ => rfl), length_flatMap_const _ _ 5 (fun _ => rfl),
    List.length_range, List.length_range]
  omega

/-- Every triple of the cubic formula has three distinct variables. -/
theorem cubic_distinct (F : List Triple) (hF : Source F) :
    ∀ c ∈ cubic F, c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2 := by
  have hC : 0 < F.length := List.length_pos_iff.mpr hF.ne
  have htv : ∀ k, tv F k = 2 ∨ (9 * F.length ≤ tv F k ∧ (tv F k - 9 * F.length) % 3 = 2) := by
    intro k; unfold tv; split
    · exact Or.inl rfl
    · right; omega
  intro c hc
  simp only [cubic, List.mem_append, retained, equalities, chain, List.mem_map, List.mem_range,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (⟨j, hj, rfl⟩ | ⟨p, hp, hc⟩) | ⟨i, hi, hc⟩
  · dsimp only
    omega
  · rcases hc with rfl | rfl
    · dsimp only; simp only [A, B]; omega
    · dsimp only
      simp only [A, B]
      split
      · have := htv F.length
        omega
      · have := succ_lt F p hp
        omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> simp only [A, B, Z, W]
    · have := htv i; omega
    · have := htv (i + 1); omega
    · have := htv (i + 1); omega
    · omega
    · omega

end OpenNotebook.CubicSource
