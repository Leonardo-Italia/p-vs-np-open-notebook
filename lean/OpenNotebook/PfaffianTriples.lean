import OpenNotebook.TripleObstruction

set_option autoImplicit false
set_option warningAsError true

/-!
# From principal Pfaffians to directions (Note 13, *A necessary condition on triples*)

Over a field of characteristic two the Pfaffian of an alternating matrix is its perfect-matching
sum, and its expansion along the first vertex has no signs. Let `K` be a symmetric matrix on the
24 ports `2i, 2i+1` of the twelve pins, `i < 12`, and suppose its principal Pfaffians on the ports
of every set `S` of at most three pins equal the table `F`: zero on singletons and pairs, one on
permitted triples, zero on forbidden triples (the empty Pfaffian is one).

* `factor2`: a two-by-two matrix of determinant zero is a product `v wᵀ`;
* `triple_formula`: with zero diagonal blocks and rank-one blocks `K_{ij} = v_{ij} v_{ji}ᵀ`, the
  Pfaffian on three pins is `det[v_{ij}, v_{ik}] · det[v_{ji}, v_{jk}] · det[v_{ki}, v_{kj}]`;
* `det_zero_iff`: for nonzero vectors the determinant vanishes exactly when the projective
  directions agree;
* `no_pfaffian_table`: no such `K` exists, over any field of characteristic two. The directions at
  the centers would contradict `TripleObstruction.no_directions`.

The reduction of the claimed single Pfaffian to these principal Pfaffians, with the reference set
`P`, the square-free coefficients and the path-exchange identity, is not formalized here.
-/

namespace OpenNotebook.PfaffianTriples

open OpenNotebook OpenNotebook.TripleObstruction Lean.Grind

variable {F : Type} [Field F] [IsCharP F 2]

/-- The Pfaffian on four vertices in characteristic two. -/
def pf4 (K : Nat → Nat → F) (a b c d : Nat) : F := K a b * K c d + K a c * K b d + K a d * K b c

/-- The Pfaffian on six vertices in characteristic two, expanded along the first vertex. -/
def pf6 (K : Nat → Nat → F) (a b c d e f : Nat) : F :=
  K a b * pf4 K c d e f + K a c * pf4 K b d e f + K a d * pf4 K b c e f +
    K a e * pf4 K b c d f + K a f * pf4 K b c d e

/-- The principal Pfaffians on the ports of one, two and three pins. -/
def pfOne (K : Nat → Nat → F) (i : Nat) : F := K (2 * i) (2 * i + 1)
def pfTwo (K : Nat → Nat → F) (i j : Nat) : F := pf4 K (2 * i) (2 * i + 1) (2 * j) (2 * j + 1)
def pfThree (K : Nat → Nat → F) (i j k : Nat) : F :=
  pf6 K (2 * i) (2 * i + 1) (2 * j) (2 * j + 1) (2 * k) (2 * k + 1)

/-- The determinant of two vectors in characteristic two. -/
def det (v w : F × F) : F := v.1 * w.2 + v.2 * w.1

theorem mul_eq_zero' (a b : F) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    grind

/-- A two-by-two matrix `[[a, b], [c, d]]` of determinant zero is `v wᵀ`. -/
theorem factor2 (a b c d : F) (h : a * d + b * c = 0) :
    ∃ v w : F × F, a = v.1 * w.1 ∧ b = v.1 * w.2 ∧ c = v.2 * w.1 ∧ d = v.2 * w.2 := by
  by_cases ha : a = 0
  · have hbc : b * c = 0 := by
      subst ha
      grind
    rcases mul_eq_zero' b c hbc with hb | hc
    · exact ⟨(0, 1), (c, d), by grind, by grind, by grind, by grind⟩
    · exact ⟨(b, d), (0, 1), by grind, by grind, by grind, by grind⟩
  · refine ⟨(a, c), (1, b * a⁻¹), by grind, by grind, by grind, ?_⟩
    show d = c * (b * a⁻¹)
    grind

/-- **The triple formula.** With zero diagonal blocks and blocks `K_{ij} = v_{ij} v_{ji}ᵀ`, the
Pfaffian on the ports of three pins is the product of the three determinants at the centers. -/
theorem triple_formula (K : Nat → Nat → F) (vec : Nat → Nat → F × F) (i j k : Nat)
    (hi : K (2 * i) (2 * i + 1) = 0) (hj : K (2 * j) (2 * j + 1) = 0)
    (hk : K (2 * k) (2 * k + 1) = 0)
    (hb : ∀ x y, (x = i ∧ y = j) ∨ (x = i ∧ y = k) ∨ (x = j ∧ y = k) →
      K (2 * x) (2 * y) = (vec x y).1 * (vec y x).1 ∧
      K (2 * x) (2 * y + 1) = (vec x y).1 * (vec y x).2 ∧
      K (2 * x + 1) (2 * y) = (vec x y).2 * (vec y x).1 ∧
      K (2 * x + 1) (2 * y + 1) = (vec x y).2 * (vec y x).2) :
    pfThree K i j k = det (vec i j) (vec i k) * det (vec j i) (vec j k) * det (vec k i) (vec k j) := by
  obtain ⟨a1, a2, a3, a4⟩ := hb i j (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨b1, b2, b3, b4⟩ := hb i k (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨c1, c2, c3, c4⟩ := hb j k (Or.inr (Or.inr ⟨rfl, rfl⟩))
  unfold pfThree pf6 pf4 det
  rw [hi, hj, hk, a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]
  grind

/-- The projective direction of a vector: `(0, 1)` or `(1, y/x)`. -/
noncomputable def proj (v : F × F) : F × F := by
  classical
  exact if v.1 = 0 then (0, 1) else (1, v.2 * v.1⁻¹)

theorem det_zero_of_left (v w : F × F) (hv : v = (0, 0)) : det v w = 0 := by
  subst hv
  unfold det
  grind

theorem det_zero_of_right (v w : F × F) (hw : w = (0, 0)) : det v w = 0 := by
  subst hw
  unfold det
  grind

/-- For nonzero vectors the determinant vanishes exactly when the directions agree. -/
theorem det_zero_iff (v w : F × F) (hv : v ≠ (0, 0)) (hw : w ≠ (0, 0)) :
    det v w = 0 ↔ proj v = proj w := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  have hv' : ¬ (v1 = 0 ∧ v2 = 0) := fun h => hv (by rw [h.1, h.2])
  have hw' : ¬ (w1 = 0 ∧ w2 = 0) := fun h => hw (by rw [h.1, h.2])
  unfold det proj
  simp only
  by_cases h1 : v1 = 0 <;> by_cases h2 : w1 = 0
  · simp only [h1, h2, ↓reduceIte, iff_true]
    grind
  · simp only [h1, h2, ↓reduceIte]
    have hv2 : v2 ≠ 0 := fun h => hv' ⟨h1, h⟩
    constructor
    · intro h
      exfalso
      have : v2 * w1 = 0 := by subst h1; grind
      rcases mul_eq_zero' v2 w1 this with h' | h'
      · exact hv2 h'
      · exact h2 h'
    · intro h
      exfalso
      have := congrArg Prod.fst h
      simp only at this
      exact Field.zero_ne_one this
  · simp only [h1, h2, ↓reduceIte]
    have hw2 : w2 ≠ 0 := fun h => hw' ⟨h2, h⟩
    constructor
    · intro h
      exfalso
      have : v1 * w2 = 0 := by subst h2; grind
      rcases mul_eq_zero' v1 w2 this with h' | h'
      · exact h1 h'
      · exact hw2 h'
    · intro h
      exfalso
      have := congrArg Prod.fst h
      simp only at this
      exact Field.zero_ne_one this.symm
  · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq, true_and]
    constructor
    · intro h
      grind
    · intro h
      grind

theorem exists_partner : ∀ x, x < 12 → ∀ y, y < 12 → x ≠ y →
    ∃ z, z < 12 ∧ z ≠ x ∧ z ≠ y ∧ group z = group x := by
  decide

/-- **No alternating matrix realizes the table on at most three pins.** Over any field of
characteristic two there is no symmetric `K` whose principal Pfaffians on the ports of one, two
and three pins are zero, zero, and one or zero according as the triple is permitted or
forbidden. -/
theorem no_pfaffian_table (K : Nat → Nat → F) (hsymm : ∀ a b, K a b = K b a)
    (h1 : ∀ i, i < 12 → pfOne K i = 0)
    (h2 : ∀ i j, i < 12 → j < 12 → i ≠ j → pfTwo K i j = 0)
    (h3 : ∀ i j k, i < 12 → j < 12 → k < 12 → i ≠ j → i ≠ k → j ≠ k →
      pfThree K i j k = if Forbidden i j k then 0 else 1) : False := by
  classical
  -- the blocks `K_{ij}`, `i < j`, have determinant zero, hence factor
  have hdet : ∀ i j, i < 12 → j < 12 → i ≠ j →
      K (2 * i) (2 * j) * K (2 * i + 1) (2 * j + 1) +
        K (2 * i) (2 * j + 1) * K (2 * i + 1) (2 * j) = 0 := by
    intro i j hi hj hij
    have e := h2 i j hi hj hij
    unfold pfTwo pf4 at e
    have a := h1 i hi
    have b := h1 j hj
    unfold pfOne at a b
    rw [a, b] at e
    grind
  let fac : Nat → Nat → (F × F) × (F × F) := fun i j =>
    if h : i < 12 ∧ j < 12 ∧ i ≠ j then
      ⟨Classical.choose (factor2 _ _ _ _ (hdet i j h.1 h.2.1 h.2.2)),
        Classical.choose (Classical.choose_spec (factor2 _ _ _ _ (hdet i j h.1 h.2.1 h.2.2)))⟩
    else ((0, 0), (0, 0))
  have hfac : ∀ i j, i < 12 → j < 12 → i ≠ j →
      K (2 * i) (2 * j) = (fac i j).1.1 * (fac i j).2.1 ∧
      K (2 * i) (2 * j + 1) = (fac i j).1.1 * (fac i j).2.2 ∧
      K (2 * i + 1) (2 * j) = (fac i j).1.2 * (fac i j).2.1 ∧
      K (2 * i + 1) (2 * j + 1) = (fac i j).1.2 * (fac i j).2.2 := by
    intro i j hi hj hij
    have h : i < 12 ∧ j < 12 ∧ i ≠ j := ⟨hi, hj, hij⟩
    simp only [fac, h, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (factor2 _ _ _ _ (hdet i j hi hj hij)))
  -- the vectors `v_{ij}`: from the factorization of `K_{ij}` for `i < j`, of `K_{ji}` otherwise
  let vec : Nat → Nat → F × F := fun x y => if x < y then (fac x y).1 else (fac y x).2
  have hblock : ∀ x y, x < 12 → y < 12 → x ≠ y →
      K (2 * x) (2 * y) = (vec x y).1 * (vec y x).1 ∧
      K (2 * x) (2 * y + 1) = (vec x y).1 * (vec y x).2 ∧
      K (2 * x + 1) (2 * y) = (vec x y).2 * (vec y x).1 ∧
      K (2 * x + 1) (2 * y + 1) = (vec x y).2 * (vec y x).2 := by
    intro x y hx hy hxy
    by_cases hlt : x < y
    · have hnlt : ¬ y < x := by omega
      simp only [vec, hlt, hnlt, ↓reduceIte]
      exact hfac x y hx hy hxy
    · have hgt : y < x := by omega
      simp only [vec, hlt, hgt, ↓reduceIte]
      obtain ⟨e1, e2, e3, e4⟩ := hfac y x hy hx (Ne.symm hxy)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsymm, e1]; grind
      · rw [hsymm, e3]; grind
      · rw [hsymm, e2]; grind
      · rw [hsymm, e4]; grind
  have hone : ∀ i, i < 12 → K (2 * i) (2 * i + 1) = 0 := fun i hi => h1 i hi
  have htriple : ∀ i j k, i < 12 → j < 12 → k < 12 → i ≠ j → i ≠ k → j ≠ k →
      pfThree K i j k =
        det (vec i j) (vec i k) * det (vec j i) (vec j k) * det (vec k i) (vec k j) := by
    intro i j k hi hj hk hij hik hjk
    apply triple_formula K vec i j k (hone i hi) (hone j hj) (hone k hk)
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hblock _ _ hi hj hij
    · exact hblock _ _ hi hk hik
    · exact hblock _ _ hj hk hjk
  -- at a permitted triple all three determinants are nonzero
  have hperm_det : ∀ i j k, i < 12 → j < 12 → k < 12 → i ≠ j → i ≠ k → j ≠ k →
      ¬ Forbidden i j k → det (vec i j) (vec i k) ≠ 0 := by
    intro i j k hi hj hk hij hik hjk hf h0
    have e := h3 i j k hi hj hk hij hik hjk
    rw [htriple i j k hi hj hk hij hik hjk, h0] at e
    simp only [hf, ↓reduceIte] at e
    have : (0 : F) = 1 := by grind
    exact Field.zero_ne_one this
  -- every vector `v_{xy}` is nonzero
  have hnz : ∀ x y, x < 12 → y < 12 → x ≠ y → vec x y ≠ (0, 0) := by
    intro x y hx hy hxy h0
    obtain ⟨z, hz, hzx, hzy, hg⟩ := exists_partner x hx y hy hxy
    have hf : ¬ Forbidden x y z := fun h => h.2.2 hg.symm
    exact hperm_det x y z hx hy hz hxy (Ne.symm hzx) (Ne.symm hzy) hf
      (det_zero_of_left _ _ h0)
  let dir : Nat → Nat → F × F := fun x y => proj (vec x y)
  apply no_directions dir
  · intro i j k hi hj hk hij hik hjk hf heq
    have hd := hperm_det i j k hi hj hk hij hik hjk hf
    exact hd ((det_zero_iff _ _ (hnz i j hi hj hij) (hnz i k hi hk hik)).2 heq)
  · intro a ha b hb c hc
    have hla : a < 12 ∧ group a = 0 := by
      simp only [G0, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> decide
    have hlb : b < 12 ∧ group b = 1 := by
      simp only [G1, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> decide
    have hlc : c < 12 ∧ group c = 2 := by
      simp only [G2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> decide
    have hab : a ≠ b := fun h => by subst h; omega
    have hac : a ≠ c := fun h => by subst h; omega
    have hbc : b ≠ c := fun h => by subst h; omega
    have hf : Forbidden a b c := ⟨by omega, by omega, by omega⟩
    have e := h3 a b c hla.1 hlb.1 hlc.1 hab hac hbc
    rw [htriple a b c hla.1 hlb.1 hlc.1 hab hac hbc] at e
    simp only [hf, ↓reduceIte] at e
    rcases mul_eq_zero' _ _ e with e' | e'
    · rcases mul_eq_zero' _ _ e' with e'' | e''
      · left
        exact (det_zero_iff _ _ (hnz a b hla.1 hlb.1 hab) (hnz a c hla.1 hlc.1 hac)).1 e''
      · right; left
        exact (det_zero_iff _ _ (hnz b a hlb.1 hla.1 (Ne.symm hab))
          (hnz b c hlb.1 hlc.1 hbc)).1 e''
    · right; right
      exact (det_zero_iff _ _ (hnz c a hlc.1 hla.1 (Ne.symm hac))
        (hnz c b hlc.1 hlb.1 (Ne.symm hbc))).1 e'

end OpenNotebook.PfaffianTriples
