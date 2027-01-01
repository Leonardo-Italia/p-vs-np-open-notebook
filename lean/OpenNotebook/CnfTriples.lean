import OpenNotebook.CubicDegree

set_option autoImplicit false
set_option warningAsError true

/-!
# Signed CNF as positive exact-one triples (Note 13, *Positive triples*)

A signed CNF on the variables `0, …, n - 1` is a list of clauses; literal `(x, s)` is true when `x`
has value `s`. The positive formula has the variables `F = 0`, `T = 1`, `x_k = 2 + 2k`, its
companion `x̄_k = 3 + 2k`, and nine private variables `u₁, u₂, u₃, z₁, z₂, z₃, w₂₁, w₃₁, w₃₂`
(`gbase n j + 0, …, 8`) for clause `j`. Its triples are `E(F, F, T)`, `E(x_k, x̄_k, F)` for every
input and, for every clause padded to `L₁ ∨ L₂ ∨ L₃` by repeating its last literal,
`E(u₁, u₂, u₃)`, `E(uᵢ, L̄ᵢ, zᵢ)` and `E(uᵢ, Lⱼ, wᵢⱼ)` for `j < i`; a positive literal `x` is the
variable `x` and a negative one `¬x` is its companion `x̄`.

For clauses that are nonempty, have at most three literals and use the variables below `n`:
* `length_positive`: the formula has `C = 1 + n + 7m` triples;
* `positive_source`: it begins with `E(F, F, T)` and `T` occurs only there, and `sat_T` forces `T`;
* `positive_parsimonious`: its satisfying assignments correspond one to one to the models of the
  CNF (`u` indicates the first true literal, and every slack is forced);
* `cnf_cubic_parsimonious`: composed with the cubic source of `CubicSource`, the models of the CNF
  correspond one to one to the solutions of a cubic formula with `12C` triples in which every
  variable occurs exactly three times (`cnf_cubic_degree`).
-/

namespace OpenNotebook.CnfTriples

open OpenNotebook.CubicSource

/-- A literal `(x, s)` is true when `x` has value `s`. -/
abbrev Lit := Nat × Bool

def litTruth (a : Nat → Bool) (l : Lit) : Bool := if l.2 then a l.1 else !a l.1

def ClauseSat (a : Nat → Bool) (c : List Lit) : Prop := ∃ l ∈ c, litTruth a l = true

def CnfSat (a : Nat → Bool) (Φ : List (List Lit)) : Prop := ∀ c ∈ Φ, ClauseSat a c

/-- The positive variable of a literal, and that of its complement. -/
def litVar (l : Lit) : Nat := if l.2 then 2 + 2 * l.1 else 3 + 2 * l.1
def compVar (l : Lit) : Nat := if l.2 then 3 + 2 * l.1 else 2 + 2 * l.1

/-- Literal `i` of the clause padded to length three by repeating its last literal. -/
def padLit (c : List Lit) (i : Nat) : Lit := c.getD i (c.getD (c.length - 1) (0, true))

/-- The first of the nine private variables of clause `j`. -/
def gbase (n j : Nat) : Nat := 2 + 2 * n + 9 * j

/-- The seven triples of clause `j`. -/
def clauseTriples (n j : Nat) (c : List Lit) : List Triple :=
  [(gbase n j, gbase n j + 1, gbase n j + 2),
    (gbase n j, compVar (padLit c 0), gbase n j + 3),
    (gbase n j + 1, compVar (padLit c 1), gbase n j + 4),
    (gbase n j + 2, compVar (padLit c 2), gbase n j + 5),
    (gbase n j + 1, litVar (padLit c 0), gbase n j + 6),
    (gbase n j + 2, litVar (padLit c 0), gbase n j + 7),
    (gbase n j + 2, litVar (padLit c 1), gbase n j + 8)]

def inputTriples (n : Nat) : List Triple := (List.range n).map fun k => (2 + 2 * k, 3 + 2 * k, 0)

def clauseList (n : Nat) (Φ : List (List Lit)) : List Triple :=
  (List.range Φ.length).flatMap fun j => clauseTriples n j (Φ.getD j [])

/-- The positive exact-one formula of a signed CNF on `n` variables. -/
def positive (n : Nat) (Φ : List (List Lit)) : List Triple :=
  (0, 0, 1) :: (inputTriples n ++ clauseList n Φ)

/-- The number of variables of the positive formula. -/
def nvars (n : Nat) (Φ : List (List Lit)) : Nat := 2 + 2 * n + 9 * Φ.length

/-- Clauses are nonempty, have at most three literals, and use the variables below `n`. -/
def WellFormed (n : Nat) (Φ : List (List Lit)) : Prop :=
  ∀ c ∈ Φ, c ≠ [] ∧ c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < n

/-! ## Size and membership -/

theorem length_positive (n : Nat) (Φ : List (List Lit)) :
    (positive n Φ).length = 1 + n + 7 * Φ.length := by
  have h : (clauseList n Φ).length = 7 * Φ.length := by
    unfold clauseList
    rw [length_flatMap_const _ _ 7 (fun _ => rfl), List.length_range]
  simp only [positive, List.length_cons, List.length_append, inputTriples, List.length_map,
    List.length_range, h]
  omega

theorem mem_input {n : Nat} {c : Triple} (h : c ∈ inputTriples n) :
    ∃ k, k < n ∧ c = (2 + 2 * k, 3 + 2 * k, 0) := by
  simp only [inputTriples, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, rfl⟩

theorem mem_clauseList {n : Nat} {Φ : List (List Lit)} {c : Triple} (h : c ∈ clauseList n Φ) :
    ∃ j, j < Φ.length ∧ c ∈ clauseTriples n j (Φ.getD j []) := by
  simp only [clauseList, List.mem_flatMap, List.mem_range] at h
  obtain ⟨j, hj, hc⟩ := h
  exact ⟨j, hj, hc⟩

theorem input_mem (n : Nat) (Φ : List (List Lit)) (k : Nat) (hk : k < n) :
    (2 + 2 * k, 3 + 2 * k, 0) ∈ positive n Φ := by
  simp only [positive, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inl (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

theorem clause_mem (n : Nat) (Φ : List (List Lit)) (j : Nat) (hj : j < Φ.length) (c : Triple)
    (hc : c ∈ clauseTriples n j (Φ.getD j [])) : c ∈ positive n Φ := by
  simp only [positive, List.mem_cons, List.mem_append]
  exact Or.inr (Or.inr (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hc⟩))

theorem getD_mem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem getD_eq {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-! ## Padding -/

theorem pad_mem (c : List Lit) (i : Nat) (hc : c ≠ []) : padLit c i ∈ c := by
  have hpos : 0 < c.length := List.length_pos_iff.mpr hc
  unfold padLit
  by_cases hi : i < c.length
  · exact getD_mem _ _ _ hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact getD_mem _ _ _ (by omega)

/-- A clause of at most three literals is satisfied exactly when one of its padded literals is. -/
theorem pad_sat (a : Nat → Bool) (c : List Lit) (hc : c ≠ []) (hlen : c.length ≤ 3) :
    ClauseSat a c ↔
      (litTruth a (padLit c 0) || litTruth a (padLit c 1) || litTruth a (padLit c 2)) = true := by
  constructor
  · rintro ⟨l, hl, ht⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hp : padLit c i = c[i] := getD_eq _ _ _ hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp [hp, ht]
    · simp [hp, ht]
    · simp [hp, ht]
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact ⟨_, pad_mem c 0 hc, h⟩
    · exact ⟨_, pad_mem c 1 hc, h⟩
    · exact ⟨_, pad_mem c 2 hc, h⟩

/-! ## The clause gadget -/

theorem one3_iff (x y z : Bool) :
    x.toNat + y.toNat + z.toNat = 1 ↔ (z = (!x && !y) ∧ (x && y) = false) := by
  cases x <;> cases y <;> cases z <;> decide

/-- The seven triples force `u` to indicate the first true literal. -/
theorem gadget_core : ∀ t₀ t₁ t₂ u₁ u₂ u₃ : Bool,
    u₁.toNat + u₂.toNat + u₃.toNat = 1 → (u₁ && !t₀) = false → (u₂ && !t₁) = false →
    (u₃ && !t₂) = false → (u₂ && t₀) = false → (u₃ && t₀) = false → (u₃ && t₁) = false →
    (t₀ || t₁ || t₂) = true ∧ u₁ = t₀ ∧ u₂ = (!t₀ && t₁) ∧ u₃ = (!t₀ && !t₁ && t₂) := by
  decide

/-- The values of the nine private variables of a clause with padded literal values `t₀, t₁, t₂`. -/
def gadgetVal (t₀ t₁ t₂ : Bool) (r : Nat) : Bool :=
  if r = 0 then t₀ else if r = 1 then (!t₀ && t₁) else if r = 2 then (!t₀ && !t₁ && t₂)
  else if r = 3 then (!t₀ && t₀) else if r = 4 then (!(!t₀ && t₁) && t₁)
  else if r = 5 then (!(!t₀ && !t₁ && t₂) && t₂) else if r = 6 then (!(!t₀ && t₁) && !t₀)
  else if r = 7 then (!(!t₀ && !t₁ && t₂) && !t₀) else (!(!t₀ && !t₁ && t₂) && !t₁)

/-- The canonical values satisfy the seven triples of a satisfied clause. -/
theorem gadget_holds : ∀ t₀ t₁ t₂ : Bool, (t₀ || t₁ || t₂) = true →
    (gadgetVal t₀ t₁ t₂ 0).toNat + (gadgetVal t₀ t₁ t₂ 1).toNat + (gadgetVal t₀ t₁ t₂ 2).toNat = 1 ∧
    (gadgetVal t₀ t₁ t₂ 0).toNat + (!t₀).toNat + (gadgetVal t₀ t₁ t₂ 3).toNat = 1 ∧
    (gadgetVal t₀ t₁ t₂ 1).toNat + (!t₁).toNat + (gadgetVal t₀ t₁ t₂ 4).toNat = 1 ∧
    (gadgetVal t₀ t₁ t₂ 2).toNat + (!t₂).toNat + (gadgetVal t₀ t₁ t₂ 5).toNat = 1 ∧
    (gadgetVal t₀ t₁ t₂ 1).toNat + t₀.toNat + (gadgetVal t₀ t₁ t₂ 6).toNat = 1 ∧
    (gadgetVal t₀ t₁ t₂ 2).toNat + t₀.toNat + (gadgetVal t₀ t₁ t₂ 7).toNat = 1 ∧
    (gadgetVal t₀ t₁ t₂ 2).toNat + t₁.toNat + (gadgetVal t₀ t₁ t₂ 8).toNat = 1 := by
  decide

/-! ## The canonical extension of a model -/

/-- The value of padded literal `i` of clause `j`. -/
def tval (Φ : List (List Lit)) (a : Nat → Bool) (j i : Nat) : Bool :=
  litTruth a (padLit (Φ.getD j []) i)

/-- The canonical assignment of the positive formula extending the assignment `a` of the inputs. -/
def canonP (n : Nat) (Φ : List (List Lit)) (a : Nat → Bool) (v : Nat) : Bool :=
  if v = 0 then false else if v = 1 then true
  else if v < 2 + 2 * n then (if v % 2 = 0 then a ((v - 2) / 2) else !a ((v - 2) / 2))
  else gadgetVal (tval Φ a ((v - (2 + 2 * n)) / 9) 0) (tval Φ a ((v - (2 + 2 * n)) / 9) 1)
    (tval Φ a ((v - (2 + 2 * n)) / 9) 2) ((v - (2 + 2 * n)) % 9)

section Canonical

variable (n : Nat) (Φ : List (List Lit)) (a : Nat → Bool)

theorem canonP_zero : canonP n Φ a 0 = false := by simp [canonP]

theorem canonP_one : canonP n Φ a 1 = true := by simp [canonP]

theorem canonP_x (k : Nat) (hk : k < n) : canonP n Φ a (2 + 2 * k) = a k := by
  unfold canonP
  simp only [show 2 + 2 * k ≠ 0 by omega, show 2 + 2 * k ≠ 1 by omega,
    show 2 + 2 * k < 2 + 2 * n by omega, show (2 + 2 * k) % 2 = 0 by omega,
    show (2 + 2 * k - 2) / 2 = k by omega, ↓reduceIte]

theorem canonP_xbar (k : Nat) (hk : k < n) : canonP n Φ a (3 + 2 * k) = !a k := by
  unfold canonP
  simp only [show 3 + 2 * k ≠ 0 by omega, show 3 + 2 * k ≠ 1 by omega,
    show 3 + 2 * k < 2 + 2 * n by omega, show (3 + 2 * k) % 2 = 1 by omega,
    show (3 + 2 * k - 2) / 2 = k by omega, ↓reduceIte, Nat.one_ne_zero]

theorem canonP_lit (l : Lit) (hl : l.1 < n) :
    canonP n Φ a (litVar l) = litTruth a l ∧ canonP n Φ a (compVar l) = !litTruth a l := by
  obtain ⟨k, s⟩ := l
  cases s
  · simp [litVar, compVar, litTruth, canonP_x n Φ a k hl, canonP_xbar n Φ a k hl]
  · simp [litVar, compVar, litTruth, canonP_x n Φ a k hl, canonP_xbar n Φ a k hl]

theorem canonP_g (j r : Nat) (hr : r < 9) :
    canonP n Φ a (gbase n j + r) = gadgetVal (tval Φ a j 0) (tval Φ a j 1) (tval Φ a j 2) r := by
  unfold canonP gbase
  simp only [show 2 + 2 * n + 9 * j + r ≠ 0 by omega, show 2 + 2 * n + 9 * j + r ≠ 1 by omega,
    show ¬ (2 + 2 * n + 9 * j + r < 2 + 2 * n) by omega,
    show (2 + 2 * n + 9 * j + r - (2 + 2 * n)) / 9 = j by omega,
    show (2 + 2 * n + 9 * j + r - (2 + 2 * n)) % 9 = r by omega, ↓reduceIte]

theorem canonP_g0 (j : Nat) :
    canonP n Φ a (gbase n j) = gadgetVal (tval Φ a j 0) (tval Φ a j 1) (tval Φ a j 2) 0 :=
  canonP_g n Φ a j 0 (by omega)

end Canonical

/-- The canonical extension of a model satisfies the positive formula. -/
theorem canon_sat (n : Nat) (Φ : List (List Lit)) (hΦ : WellFormed n Φ) (a : Nat → Bool)
    (ha : CnfSat a Φ) : Sat (canonP n Φ a) (positive n Φ) := by
  intro c hc
  simp only [positive, List.mem_cons, List.mem_append] at hc
  rcases hc with rfl | hc | hc
  · unfold Holds
    rw [canonP_zero, canonP_one]
    rfl
  · obtain ⟨k, hk, rfl⟩ := mem_input hc
    unfold Holds
    dsimp only
    rw [canonP_x n Φ a k hk, canonP_xbar n Φ a k hk, canonP_zero]
    cases a k <;> rfl
  · obtain ⟨j, hj, hc⟩ := mem_clauseList hc
    have hcl : Φ.getD j [] ∈ Φ := getD_mem _ _ _ hj
    obtain ⟨hne, hlen, hvar⟩ := hΦ _ hcl
    have hs := (pad_sat a _ hne hlen).1 (ha _ hcl)
    have hl : ∀ i, canonP n Φ a (litVar (padLit (Φ.getD j []) i)) = tval Φ a j i ∧
        canonP n Φ a (compVar (padLit (Φ.getD j []) i)) = !tval Φ a j i :=
      fun i => canonP_lit n Φ a _ (hvar _ (pad_mem _ i hne))
    obtain ⟨G1, G2, G3, G4, G5, G6, G7⟩ := gadget_holds _ _ _ hs
    simp only [clauseTriples, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Holds <;> dsimp only
    · rw [canonP_g0, canonP_g n Φ a j 1 (by omega), canonP_g n Φ a j 2 (by omega)]
      exact G1
    · rw [canonP_g0, (hl 0).2, canonP_g n Φ a j 3 (by omega)]
      exact G2
    · rw [canonP_g n Φ a j 1 (by omega), (hl 1).2, canonP_g n Φ a j 4 (by omega)]
      exact G3
    · rw [canonP_g n Φ a j 2 (by omega), (hl 2).2, canonP_g n Φ a j 5 (by omega)]
      exact G4
    · rw [canonP_g n Φ a j 1 (by omega), (hl 0).1, canonP_g n Φ a j 6 (by omega)]
      exact G5
    · rw [canonP_g n Φ a j 2 (by omega), (hl 0).1, canonP_g n Φ a j 7 (by omega)]
      exact G6
    · rw [canonP_g n Φ a j 2 (by omega), (hl 1).1, canonP_g n Φ a j 8 (by omega)]
      exact G7

/-! ## Solutions are canonical -/

/-- The input values of an assignment of the positive formula. -/
def xval (τ : Nat → Bool) (k : Nat) : Bool := τ (2 + 2 * k)

theorem holds_FFT (x y : Bool) (h : x.toNat + x.toNat + y.toNat = 1) : x = false ∧ y = true := by
  revert h
  cases x <;> cases y <;> decide

theorem holds_pair (x y : Bool) (h : x.toNat + y.toNat + false.toNat = 1) : y = !x := by
  revert h
  cases x <;> cases y <;> decide

section Forward

variable {n : Nat} {Φ : List (List Lit)} {τ : Nat → Bool}

/-- `T` is forced to one and `F` to zero. -/
theorem sat_FT (hτ : Sat τ (positive n Φ)) : τ 0 = false ∧ τ 1 = true :=
  holds_FFT _ _ (hτ _ (List.mem_cons_self ..))

theorem sat_T (hτ : Sat τ (positive n Φ)) : τ 1 = true := (sat_FT hτ).2

theorem sat_xbar (hτ : Sat τ (positive n Φ)) (k : Nat) (hk : k < n) :
    τ (3 + 2 * k) = !τ (2 + 2 * k) := by
  have h := hτ _ (input_mem n Φ k hk)
  unfold Holds at h
  dsimp only at h
  rw [(sat_FT hτ).1] at h
  exact holds_pair _ _ h

theorem sat_lit (hτ : Sat τ (positive n Φ)) (l : Lit) (hl : l.1 < n) :
    τ (litVar l) = litTruth (xval τ) l ∧ τ (compVar l) = !litTruth (xval τ) l := by
  obtain ⟨k, s⟩ := l
  have hx := sat_xbar hτ k hl
  cases s
  · simp [litVar, compVar, litTruth, xval, hx]
  · simp [litVar, compVar, litTruth, xval, hx]

/-- The seven triples of a clause force its satisfaction and the values of its private variables. -/
theorem clause_forced (hΦ : WellFormed n Φ) (hτ : Sat τ (positive n Φ)) (j : Nat)
    (hj : j < Φ.length) :
    (tval Φ (xval τ) j 0 || tval Φ (xval τ) j 1 || tval Φ (xval τ) j 2) = true ∧
    ∀ r, r < 9 → τ (gbase n j + r) =
      gadgetVal (tval Φ (xval τ) j 0) (tval Φ (xval τ) j 1) (tval Φ (xval τ) j 2) r := by
  have hcl : Φ.getD j [] ∈ Φ := getD_mem _ _ _ hj
  obtain ⟨hne, -, hvar⟩ := hΦ _ hcl
  have hl : ∀ i, τ (litVar (padLit (Φ.getD j []) i)) = tval Φ (xval τ) j i ∧
      τ (compVar (padLit (Φ.getD j []) i)) = !tval Φ (xval τ) j i :=
    fun i => sat_lit hτ _ (hvar _ (pad_mem _ i hne))
  have H : ∀ c ∈ clauseTriples n j (Φ.getD j []), Holds τ c :=
    fun c hc => hτ c (clause_mem n Φ j hj c hc)
  have h1 := H (gbase n j, gbase n j + 1, gbase n j + 2)
    (by simp only [clauseTriples, List.mem_cons, true_or])
  have h2 := H (gbase n j, compVar (padLit (Φ.getD j []) 0), gbase n j + 3)
    (by simp only [clauseTriples, List.mem_cons, true_or, or_true])
  have h3 := H (gbase n j + 1, compVar (padLit (Φ.getD j []) 1), gbase n j + 4)
    (by simp only [clauseTriples, List.mem_cons, true_or, or_true])
  have h4 := H (gbase n j + 2, compVar (padLit (Φ.getD j []) 2), gbase n j + 5)
    (by simp only [clauseTriples, List.mem_cons, true_or, or_true])
  have h5 := H (gbase n j + 1, litVar (padLit (Φ.getD j []) 0), gbase n j + 6)
    (by simp only [clauseTriples, List.mem_cons, true_or, or_true])
  have h6 := H (gbase n j + 2, litVar (padLit (Φ.getD j []) 0), gbase n j + 7)
    (by simp only [clauseTriples, List.mem_cons, true_or, or_true])
  have h7 := H (gbase n j + 2, litVar (padLit (Φ.getD j []) 1), gbase n j + 8)
    (by simp only [clauseTriples, List.mem_cons, true_or, or_true])
  unfold Holds at h1 h2 h3 h4 h5 h6 h7
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  rw [(hl 0).2] at h2
  rw [(hl 1).2] at h3
  rw [(hl 2).2] at h4
  rw [(hl 0).1] at h5 h6
  rw [(hl 1).1] at h7
  generalize tval Φ (xval τ) j 0 = t₀ at *
  generalize tval Φ (xval τ) j 1 = t₁ at *
  generalize tval Φ (xval τ) j 2 = t₂ at *
  obtain ⟨e3, c2⟩ := (one3_iff _ _ _).1 h2
  obtain ⟨e4, c3⟩ := (one3_iff _ _ _).1 h3
  obtain ⟨e5, c4⟩ := (one3_iff _ _ _).1 h4
  obtain ⟨e6, c5⟩ := (one3_iff _ _ _).1 h5
  obtain ⟨e7, c6⟩ := (one3_iff _ _ _).1 h6
  obtain ⟨e8, c7⟩ := (one3_iff _ _ _).1 h7
  obtain ⟨hs, u1, u2, u3⟩ := gadget_core _ _ _ _ _ _ h1 c2 c3 c4 c5 c6 c7
  refine ⟨hs, fun r hr => ?_⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [gadgetVal] using u1
  · simpa [gadgetVal] using u2
  · simpa [gadgetVal] using u3
  · simp [gadgetVal, e3, u1]
  · simp [gadgetVal, e4, u2]
  · simp [gadgetVal, e5, u3]
  · simp [gadgetVal, e6, u2]
  · simp [gadgetVal, e7, u3]
  · simp [gadgetVal, e8, u3]

/-- Every solution of the positive formula is the canonical extension of its input values. -/
theorem sat_canon (hΦ : WellFormed n Φ) (hτ : Sat τ (positive n Φ)) (v : Nat)
    (hv : v < nvars n Φ) : τ v = canonP n Φ (xval τ) v := by
  by_cases h0 : v = 0
  · subst h0
    rw [canonP_zero, (sat_FT hτ).1]
  by_cases h1 : v = 1
  · subst h1
    rw [canonP_one, (sat_FT hτ).2]
  by_cases hx : v < 2 + 2 * n
  · rcases (by omega : v = 2 + 2 * ((v - 2) / 2) ∨ v = 3 + 2 * ((v - 2) / 2)) with he | he
    · rw [he, canonP_x n Φ _ _ (by omega)]
      rfl
    · rw [he, canonP_xbar n Φ _ _ (by omega), sat_xbar hτ _ (by omega)]
      rfl
  · obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 9 ∧ v = gbase n j + r :=
      ⟨(v - (2 + 2 * n)) / 9, (v - (2 + 2 * n)) % 9, by omega, by unfold gbase; omega⟩
    have hj : j < Φ.length := by unfold nvars at hv; unfold gbase at hv; omega
    rw [canonP_g n Φ _ j r hr]
    exact (clause_forced hΦ hτ j hj).2 r hr

/-- The input values of a solution form a model of the CNF. -/
theorem sat_cnf (hΦ : WellFormed n Φ) (hτ : Sat τ (positive n Φ)) : CnfSat (xval τ) Φ := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨hne, hlen, -⟩ := hΦ _ hc
  have hs := (clause_forced hΦ hτ j hj).1
  unfold tval at hs
  rw [getD_eq _ _ _ hj] at hs
  exact (pad_sat _ _ hne hlen).2 hs

end Forward

/-! ## Parsimony -/

theorem positive_vars (n : Nat) (Φ : List (List Lit)) (hΦ : WellFormed n Φ) :
    ∀ c ∈ positive n Φ, c.1 < nvars n Φ ∧ c.2.1 < nvars n Φ ∧ c.2.2 < nvars n Φ := by
  intro c hc
  unfold nvars
  simp only [positive, List.mem_cons, List.mem_append] at hc
  rcases hc with rfl | hc | hc
  · dsimp only
    omega
  · obtain ⟨k, hk, rfl⟩ := mem_input hc
    dsimp only
    omega
  · obtain ⟨j, hj, hc⟩ := mem_clauseList hc
    obtain ⟨hne, -, hvar⟩ := hΦ _ (getD_mem Φ j [] hj)
    have hl : ∀ i, litVar (padLit (Φ.getD j []) i) < 2 + 2 * n ∧
        compVar (padLit (Φ.getD j []) i) < 2 + 2 * n := by
      intro i
      have := hvar _ (pad_mem _ i hne)
      unfold litVar compVar
      split <;> omega
    have hg : 9 * j + 9 ≤ 9 * Φ.length := by omega
    simp only [clauseTriples, List.mem_cons, List.mem_nil_iff, or_false] at hc
    unfold gbase at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
    all_goals first
      | omega
      | exact ⟨by omega, by have := (hl 0).2; omega, by omega⟩
      | exact ⟨by omega, by have := (hl 1).2; omega, by omega⟩
      | exact ⟨by omega, by have := (hl 2).2; omega, by omega⟩
      | exact ⟨by omega, by have := (hl 0).1; omega, by omega⟩
      | exact ⟨by omega, by have := (hl 1).1; omega, by omega⟩

/-- The assignments of `Fin n` that satisfy the CNF. -/
abbrev Models (n : Nat) (Φ : List (List Lit)) := {σ : Fin n → Bool // CnfSat (ext σ) Φ}

/-- The satisfying assignments of the positive formula. -/
abbrev PositiveSolutions (n : Nat) (Φ : List (List Lit)) :=
  {τ : Fin (nvars n Φ) → Bool // Sat (ext τ) (positive n Φ)}

theorem cnf_congr (n : Nat) (Φ : List (List Lit)) (hΦ : WellFormed n Φ) (a b : Nat → Bool)
    (h : ∀ k, k < n → a k = b k) (ha : CnfSat a Φ) : CnfSat b Φ := by
  intro c hc
  obtain ⟨l, hl, ht⟩ := ha c hc
  refine ⟨l, hl, ?_⟩
  have := h _ ((hΦ c hc).2.2 l hl)
  unfold litTruth at ht ⊢
  rw [← this]
  exact ht

theorem canonP_congr (n : Nat) (Φ : List (List Lit)) (hΦ : WellFormed n Φ) (a b : Nat → Bool)
    (h : ∀ k, k < n → a k = b k) (v : Nat) (hv : v < nvars n Φ) :
    canonP n Φ a v = canonP n Φ b v := by
  by_cases hx : v < 2 + 2 * n
  · unfold canonP
    simp only [hx, ↓reduceIte]
    split
    · rfl
    · split
      · rfl
      · rw [h _ (by omega)]
  · obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 9 ∧ v = gbase n j + r :=
      ⟨(v - (2 + 2 * n)) / 9, (v - (2 + 2 * n)) % 9, by omega, by unfold gbase; omega⟩
    have hj : j < Φ.length := by unfold nvars at hv; unfold gbase at hv; omega
    obtain ⟨hne, -, hvar⟩ := hΦ _ (getD_mem Φ j [] hj)
    have ht : ∀ i, tval Φ a j i = tval Φ b j i := by
      intro i
      unfold tval litTruth
      rw [h _ (hvar _ (pad_mem _ i hne))]
    rw [canonP_g n Φ a j r hr, canonP_g n Φ b j r hr, ht 0, ht 1, ht 2]

/-- **Parsimony of the positive translation.** For a CNF whose clauses are nonempty, have at most
three literals and use the variables below `n`, restriction to `x_0, …, x_{n-1}` and the canonical
extension are inverse bijections between its models and the solutions of the positive formula. -/
theorem positive_parsimonious (n : Nat) (Φ : List (List Lit)) (hΦ : WellFormed n Φ) :
    ∃ (encode : Models n Φ → PositiveSolutions n Φ) (decode : PositiveSolutions n Φ → Models n Φ),
      (∀ σ, decode (encode σ) = σ) ∧ (∀ τ, encode (decode τ) = τ) := by
  have enc : ∀ σ : Models n Φ,
      Sat (ext (fun v : Fin (nvars n Φ) => canonP n Φ (ext σ.val) v.val)) (positive n Φ) := by
    intro σ
    refine sat_congr _ _ (positive_vars n Φ hΦ) (canonP n Φ (ext σ.val)) _ (fun x hx => ?_)
      (canon_sat n Φ hΦ _ σ.property)
    rw [ext_lt _ _ hx]
  have dec : ∀ τ : PositiveSolutions n Φ,
      CnfSat (ext (fun k : Fin n => ext τ.val (2 + 2 * k.val))) Φ := by
    intro τ
    refine cnf_congr n Φ hΦ (xval (ext τ.val)) _ (fun k hk => ?_) (sat_cnf hΦ τ.property)
    rw [ext_lt _ _ hk]
    rfl
  refine ⟨fun σ => ⟨_, enc σ⟩, fun τ => ⟨_, dec τ⟩, ?_, ?_⟩
  · intro σ
    apply Subtype.ext
    funext k
    show ext (fun v : Fin (nvars n Φ) => canonP n Φ (ext σ.val) v.val) (2 + 2 * k.val) = σ.val k
    rw [ext_lt _ _ (by unfold nvars; omega)]
    show canonP n Φ (ext σ.val) (2 + 2 * k.val) = σ.val k
    rw [canonP_x n Φ _ _ k.isLt, ext_lt _ _ k.isLt]
  · intro τ
    apply Subtype.ext
    funext v
    show canonP n Φ (ext (fun k : Fin n => ext τ.val (2 + 2 * k.val))) v.val = τ.val v
    have := sat_canon hΦ τ.property v.val v.isLt
    rw [ext_lt _ _ v.isLt] at this
    rw [this]
    apply canonP_congr n Φ hΦ _ _ _ _ v.isLt
    intro k hk
    rw [ext_lt _ _ hk]
    rfl

/-! ## The positive formula as a cubic source -/

theorem litVar_ge (l : Lit) : 2 ≤ litVar l ∧ 2 ≤ compVar l := by
  unfold litVar compVar
  constructor <;> split <;> omega

/-- Outside the first triple no slot holds `T`. -/
theorem tail_ne_one (n : Nat) (Φ : List (List Lit)) (c : Triple)
    (hc : c ∈ inputTriples n ++ clauseList n Φ) : c.1 ≠ 1 ∧ c.2.1 ≠ 1 ∧ c.2.2 ≠ 1 := by
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨k, -, rfl⟩ := mem_input hc
    dsimp only
    omega
  · obtain ⟨j, -, hc⟩ := mem_clauseList hc
    have hl : ∀ i, 2 ≤ litVar (padLit (Φ.getD j []) i) ∧ 2 ≤ compVar (padLit (Φ.getD j []) i) :=
      fun i => litVar_ge _
    simp only [clauseTriples, List.mem_cons, List.mem_nil_iff, or_false] at hc
    unfold gbase at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
    all_goals first
      | omega
      | exact ⟨by omega, by have := (hl 0).2; omega, by omega⟩
      | exact ⟨by omega, by have := (hl 1).2; omega, by omega⟩
      | exact ⟨by omega, by have := (hl 2).2; omega, by omega⟩
      | exact ⟨by omega, by have := (hl 0).1; omega, by omega⟩
      | exact ⟨by omega, by have := (hl 1).1; omega, by omega⟩

theorem slot_mem (c : Triple) (k : Nat) : slot c k = c.1 ∨ slot c k = c.2.1 ∨ slot c k = c.2.2 := by
  unfold slot
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- The positive formula begins with `E(F, F, T)` and `T` occurs only there. -/
theorem positive_source (n : Nat) (Φ : List (List Lit)) : Source (positive n Φ) where
  ne := List.cons_ne_nil _ _
  pair := by simp [var, slot, positive]
  single := by
    intro p hp h
    have h2 : var (positive n Φ) 2 = 1 := by simp [var, slot, positive]
    rw [h2] at h
    unfold var at h
    rcases (by omega : p / 3 = 0 ∨ 0 < p / 3) with hq | hq
    · rw [hq] at h
      simp only [positive, List.getD_cons_zero, slot] at h
      split at h
      · omega
      · split at h
        · omega
        · omega
    · obtain ⟨q, hq'⟩ : ∃ q, p / 3 = q + 1 := ⟨p / 3 - 1, by omega⟩
      rw [hq'] at h
      have hlen : q < (inputTriples n ++ clauseList n Φ).length := by
        have : (positive n Φ).length = (inputTriples n ++ clauseList n Φ).length + 1 := rfl
        omega
      simp only [positive, List.getD_cons_succ] at h
      have hm := getD_mem _ q (0, 0, 0) hlen
      obtain ⟨e1, e2, e3⟩ := tail_ne_one n Φ _ hm
      rcases slot_mem ((inputTriples n ++ clauseList n Φ).getD q (0, 0, 0)) (p % 3) with
        e | e | e <;> rw [e] at h
      · exact absurd h e1
      · exact absurd h e2
      · exact absurd h e3

/-- Every slot of the positive formula holds a variable below `nvars n Φ`. -/
theorem positive_var_lt (n : Nat) (Φ : List (List Lit)) (hΦ : WellFormed n Φ) (p : Nat)
    (hp : p < 3 * (positive n Φ).length) : var (positive n Φ) p < nvars n Φ := by
  have hm := getD_mem (positive n Φ) (p / 3) (0, 0, 0) (by omega)
  obtain ⟨e1, e2, e3⟩ := positive_vars n Φ hΦ _ hm
  unfold var
  rcases slot_mem ((positive n Φ).getD (p / 3) (0, 0, 0)) (p % 3) with e | e | e <;> rw [e]
  · exact e1
  · exact e2
  · exact e3

theorem occurs_of_mem (F : List Triple) (c : Triple) (hc : c ∈ F) (v : Nat)
    (hv : c.1 = v ∨ c.2.1 = v ∨ c.2.2 = v) : ∃ p, p < 3 * F.length ∧ var F p = v := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  rw [var_three F j hj] at hv
  dsimp only at hv
  rcases hv with h | h | h
  · exact ⟨3 * j, by omega, h⟩
  · exact ⟨3 * j + 1, by omega, h⟩
  · exact ⟨3 * j + 2, by omega, h⟩

/-- Every variable below `nvars n Φ` occurs in the positive formula. -/
theorem positive_used (n : Nat) (Φ : List (List Lit)) (v : Nat) (hv : v < nvars n Φ) :
    ∃ p, p < 3 * (positive n Φ).length ∧ var (positive n Φ) p = v := by
  have hFT : (0, 0, 1) ∈ positive n Φ := List.mem_cons_self ..
  by_cases h0 : v = 0
  · exact occurs_of_mem _ _ hFT v (Or.inl h0.symm)
  by_cases h1 : v = 1
  · exact occurs_of_mem _ _ hFT v (Or.inr (Or.inr h1.symm))
  by_cases hx : v < 2 + 2 * n
  · rcases (by omega : v = 2 + 2 * ((v - 2) / 2) ∨ v = 3 + 2 * ((v - 2) / 2)) with he | he
    · exact occurs_of_mem _ _ (input_mem n Φ ((v - 2) / 2) (by omega)) v (Or.inl he.symm)
    · exact occurs_of_mem _ _ (input_mem n Φ ((v - 2) / 2) (by omega)) v (Or.inr (Or.inl he.symm))
  · obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 9 ∧ v = gbase n j + r :=
      ⟨(v - (2 + 2 * n)) / 9, (v - (2 + 2 * n)) % 9, by omega, by unfold gbase; omega⟩
    have hj : j < Φ.length := by unfold nvars at hv; unfold gbase at hv; omega
    have M := fun c hc => occurs_of_mem _ c (clause_mem n Φ j hj c hc) (gbase n j + r)
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact M (gbase n j, gbase n j + 1, gbase n j + 2)
        (by simp only [clauseTriples, List.mem_cons, true_or]) (Or.inl rfl)
    · exact M (gbase n j, gbase n j + 1, gbase n j + 2)
        (by simp only [clauseTriples, List.mem_cons, true_or]) (Or.inr (Or.inl rfl))
    · exact M (gbase n j, gbase n j + 1, gbase n j + 2)
        (by simp only [clauseTriples, List.mem_cons, true_or]) (Or.inr (Or.inr rfl))
    · exact M (gbase n j, compVar (padLit (Φ.getD j []) 0), gbase n j + 3)
        (by simp only [clauseTriples, List.mem_cons, true_or, or_true]) (Or.inr (Or.inr rfl))
    · exact M (gbase n j + 1, compVar (padLit (Φ.getD j []) 1), gbase n j + 4)
        (by simp only [clauseTriples, List.mem_cons, true_or, or_true]) (Or.inr (Or.inr rfl))
    · exact M (gbase n j + 2, compVar (padLit (Φ.getD j []) 2), gbase n j + 5)
        (by simp only [clauseTriples, List.mem_cons, true_or, or_true]) (Or.inr (Or.inr rfl))
    · exact M (gbase n j + 1, litVar (padLit (Φ.getD j []) 0), gbase n j + 6)
        (by simp only [clauseTriples, List.mem_cons, true_or, or_true]) (Or.inr (Or.inr rfl))
    · exact M (gbase n j + 2, litVar (padLit (Φ.getD j []) 0), gbase n j + 7)
        (by simp only [clauseTriples, List.mem_cons, true_or, or_true]) (Or.inr (Or.inr rfl))
    · exact M (gbase n j + 2, litVar (padLit (Φ.getD j []) 1), gbase n j + 8)
        (by simp only [clauseTriples, List.mem_cons, true_or, or_true]) (Or.inr (Or.inr rfl))

/-- **From a CNF to a cubic formula.** For a CNF whose clauses are nonempty, have at most three
literals and use the variables below `n`, its models correspond one to one to the solutions of the
cubic formula built from its positive translation. -/
theorem cnf_cubic_parsimonious (n : Nat) (Φ : List (List Lit)) (hΦ : WellFormed n Φ) :
    ∃ (encode : Models n Φ → CubicSolutions (positive n Φ))
      (decode : CubicSolutions (positive n Φ) → Models n Φ),
      (∀ σ, decode (encode σ) = σ) ∧ (∀ τ, encode (decode τ) = τ) := by
  obtain ⟨e₁, d₁, h₁, h₁'⟩ := positive_parsimonious n Φ hΦ
  obtain ⟨e₂, d₂, h₂, h₂'⟩ := cubic_parsimonious (positive n Φ) (positive_source n Φ) (nvars n Φ)
    (positive_var_lt n Φ hΦ) (positive_used n Φ)
  exact ⟨fun σ => e₂ (e₁ σ), fun τ => d₁ (d₂ τ),
    fun σ => (congrArg d₁ (h₂ (e₁ σ))).trans (h₁ σ),
    fun τ => (congrArg e₂ (h₁' (d₂ τ))).trans (h₂' τ)⟩

/-- The cubic formula has `12C = 12(1 + n + 7m)` triples, and every one of its variables occurs
in exactly three slots. -/
theorem cnf_cubic_degree (n : Nat) (Φ : List (List Lit)) :
    (cubic (positive n Φ)).length = 12 * (1 + n + 7 * Φ.length) ∧
    ∀ v, v < 12 * (positive n Φ).length → degree (cubic (positive n Φ)) v = 3 := by
  refine ⟨by rw [length_cubic, length_positive], fun v hv => ?_⟩
  exact cubic_degree (positive n Φ) (positive_source n Φ) v hv

end OpenNotebook.CnfTriples
