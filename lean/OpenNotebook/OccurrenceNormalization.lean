import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# Occurrence normalization of positive Exact-One formulas (Note 01)

This module formalizes the normalization `D` of the Note 01 section *Three occurrences, one
connected attachment, and its exact projection*. A formula is a list of index triples; a row
`(a, b, c)` asks that exactly one of its three entries be true. Repeated entries are allowed.

* `pin_iff`: the private pin `E(t,p,q), E(t,q,r), E(t,r,p)` holds exactly for
  `(t,p,q,r) = (1,0,0,0)`.
* `link_iff`, `link_extension_counts`: a fresh pin with `E(x,a,p), E(y,a,q)` forces `x = y` and
  `a = 1 - x`; the extension counts for `(x,y) = (00,01,10,11)` are `(1,0,0,1)`.
* `normalize F` replaces slot `j = 3i + s` of row `i` by its own copy, the variable `j`, rebuilds
  row `i` as `(3i, 3i+1, 3i+2)`, and links each slot to the next slot of the same source variable
  (`nextSlot`) by a link gadget on five fresh variables.
* `normalize_sound`, `normalize_complete`, `restrict_ext`, `ext_restrict`: extension `ext` and
  restriction to one copy per variable `restrict` are mutually inverse between the satisfying
  assignments of `F` on its occurring variables and those of `normalize F` on its variables
  `0, …, size F - 1`.
* `normalize_distinct`: every row of `normalize F` has three distinct entries.
* `occ_normalize_le`, `occ_normalize_pos`, `normalize_range`: every variable of `normalize F`
  occurs at most three times, and the variables occurring are exactly those below `size F`.
* `normalize_length`, `links_length_le`: the normalized formula has `m + 5L` rows for `L ≤ 3m`
  links, where `m` is the number of source rows.

The running time of the construction and the incidence minor are not modelled.
-/

namespace OpenNotebook.OccurrenceNormalization

open OpenNotebook

abbrev Clause := Nat × Nat × Nat

/-- The positive exact-one constraint on one row. -/
def E (σ : Nat → Bool) (c : Clause) : Prop :=
  (σ c.1).toNat + (σ c.2.1).toNat + (σ c.2.2).toNat = 1

/-- Every row of the formula holds. -/
def Sat (σ : Nat → Bool) (F : List Clause) : Prop := ∀ c, c ∈ F → E σ c

theorem sat_nil (σ : Nat → Bool) : Sat σ [] := by
  intro c hc
  simp at hc

theorem sat_cons (σ : Nat → Bool) (c : Clause) (F : List Clause) :
    Sat σ (c :: F) ↔ E σ c ∧ Sat σ F := by
  constructor
  · intro h
    exact ⟨h c (List.mem_cons_self), fun d hd => h d (List.mem_cons_of_mem c hd)⟩
  · rintro ⟨h1, h2⟩ d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h1
    · exact h2 d hd

theorem sat_append (σ : Nat → Bool) (F G : List Clause) :
    Sat σ (F ++ G) ↔ Sat σ F ∧ Sat σ G := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left G hc), fun c hc => h c (List.mem_append_right F hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

/-! ## Pins and links -/

/-- The private pin on `t, p, q, r`. -/
def pinRows (t p q r : Nat) : List Clause := [(t, p, q), (t, q, r), (t, r, p)]

theorem pin_iff (σ : Nat → Bool) (t p q r : Nat) :
    Sat σ (pinRows t p q r) ↔ σ t = true ∧ σ p = false ∧ σ q = false ∧ σ r = false := by
  simp only [pinRows, sat_cons, sat_nil, E, and_true]
  generalize σ t = a
  generalize σ p = b
  generalize σ q = c
  generalize σ r = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- A link between `x` and `y`: a fresh pin on `b, b+1, b+2, b+3` and the rows
`E(x, a, p)`, `E(y, a, q)` with `a = b + 4`, `p = b + 1`, `q = b + 2`. -/
def linkRows (x y b : Nat) : List Clause :=
  pinRows b (b + 1) (b + 2) (b + 3) ++ [(x, b + 4, b + 1), (y, b + 4, b + 2)]

/-- The values forced by a satisfied link. -/
def LinkOK (τ : Nat → Bool) (x y b : Nat) : Prop :=
  τ b = true ∧ τ (b + 1) = false ∧ τ (b + 2) = false ∧ τ (b + 3) = false ∧
    τ (b + 4) = !τ x ∧ τ y = τ x

theorem link_iff (τ : Nat → Bool) (x y b : Nat) : Sat τ (linkRows x y b) ↔ LinkOK τ x y b := by
  simp only [linkRows, sat_append, pin_iff, sat_cons, sat_nil, E, LinkOK, and_true]
  generalize τ b = t
  generalize τ (b + 1) = p
  generalize τ (b + 2) = q
  generalize τ (b + 3) = r
  generalize τ (b + 4) = a
  generalize τ x = u
  generalize τ y = v
  cases t <;> cases p <;> cases q <;> cases r <;> cases a <;> cases u <;> cases v <;> decide

/-- The five local rows of a link as a Boolean test on `x, y` and the auxiliaries. -/
def linkLocal (x y t p q r a : Bool) : Bool :=
  (t.toNat + p.toNat + q.toNat == 1) && (t.toNat + q.toNat + r.toNat == 1) &&
    (t.toNat + r.toNat + p.toNat == 1) && (x.toNat + a.toNat + p.toNat == 1) &&
    (y.toNat + a.toNat + q.toNat == 1)

theorem link_iff_local (τ : Nat → Bool) (x y b : Nat) :
    Sat τ (linkRows x y b) ↔
      linkLocal (τ x) (τ y) (τ b) (τ (b + 1)) (τ (b + 2)) (τ (b + 3)) (τ (b + 4)) = true := by
  simp only [linkRows, pinRows, List.cons_append, List.nil_append, sat_cons, sat_nil, E,
    and_true, linkLocal]
  generalize τ b = t
  generalize τ (b + 1) = p
  generalize τ (b + 2) = q
  generalize τ (b + 3) = r
  generalize τ (b + 4) = a
  generalize τ x = u
  generalize τ y = v
  cases t <;> cases p <;> cases q <;> cases r <;> cases a <;> cases u <;> cases v <;> decide

/-- Number of assignments to the five auxiliaries completing a link at `(x, y)`. -/
def extensionCount (x y : Bool) : Nat :=
  (allBoolLists 5).countP (fun l => linkLocal x y (l.getD 0 false) (l.getD 1 false)
    (l.getD 2 false) (l.getD 3 false) (l.getD 4 false))

/-- The extension counts for `(x, y) = (00, 01, 10, 11)` are `(1, 0, 0, 1)`. -/
theorem link_extension_counts :
    (extensionCount false false, extensionCount false true, extensionCount true false,
      extensionCount true true) = (1, 0, 0, 1) := by
  decide

/-! ## Slots and the successor of a slot -/

/-- The source variable at slot `j = 3i + s` (slot `s` of row `i`). -/
def slotVar (F : List Clause) (j : Nat) : Nat :=
  if j % 3 = 0 then (F.getD (j / 3) (0, 0, 0)).1
  else if j % 3 = 1 then (F.getD (j / 3) (0, 0, 0)).2.1
  else (F.getD (j / 3) (0, 0, 0)).2.2

theorem slotVar_row (F : List Clause) (i : Nat) (h : i < F.length) :
    slotVar F (3 * i) = F[i].1 ∧ slotVar F (3 * i + 1) = F[i].2.1 ∧
      slotVar F (3 * i + 2) = F[i].2.2 := by
  have g : F.getD i (0, 0, 0) = F[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have a0 : (3 * i) % 3 = 0 := by omega
  have a1 : (3 * i + 1) % 3 = 1 := by omega
  have a2 : (3 * i + 2) % 3 = 2 := by omega
  have b0 : 3 * i / 3 = i := by omega
  have b1 : (3 * i + 1) / 3 = i := by omega
  have b2 : (3 * i + 2) / 3 = i := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [slotVar, a0, b0, g, ↓reduceIte]
  · simp only [slotVar, a1, b1, g, Nat.one_ne_zero, ↓reduceIte]
  · simp only [slotVar, a2, b2, g]
    rfl

/-- The variable `v` occurs at some slot of `F`. -/
def Occurs (F : List Clause) (v : Nat) : Prop := ∃ j, j < 3 * F.length ∧ slotVar F j = v

theorem occurs_iff (F : List Clause) (v : Nat) :
    Occurs F v ↔ ∃ c, c ∈ F ∧ (v = c.1 ∨ v = c.2.1 ∨ v = c.2.2) := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hi : j / 3 < F.length := by omega
    refine ⟨F[j / 3], List.getElem_mem hi, ?_⟩
    obtain ⟨e0, e1, e2⟩ := slotVar_row F (j / 3) hi
    have : j = 3 * (j / 3) ∨ j = 3 * (j / 3) + 1 ∨ j = 3 * (j / 3) + 2 := by omega
    rcases this with h | h | h
    · exact Or.inl ((congrArg (slotVar F) h).trans e0)
    · exact Or.inr (Or.inl ((congrArg (slotVar F) h).trans e1))
    · exact Or.inr (Or.inr ((congrArg (slotVar F) h).trans e2))
  · rintro ⟨c, hc, hv⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨e0, e1, e2⟩ := slotVar_row F i hi
    rcases hv with rfl | rfl | rfl
    · exact ⟨3 * i, by omega, e0⟩
    · exact ⟨3 * i + 1, by omega, e1⟩
    · exact ⟨3 * i + 2, by omega, e2⟩

/-- The first `i` in `[j, j + n)` with `p i`. -/
def findFrom (p : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | j, n + 1 => if p j then some j else findFrom p (j + 1) n

theorem findFrom_some (p : Nat → Bool) : ∀ (n j i : Nat), findFrom p j n = some i →
    j ≤ i ∧ i < j + n ∧ p i = true ∧ ∀ k, j ≤ k → k < i → p k = false
  | 0, j, i, h => by simp [findFrom] at h
  | n + 1, j, i, h => by
    cases hpj : p j with
    | true =>
      simp only [findFrom, hpj, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl _, by omega, hpj, fun k hk1 hk2 => absurd hk2 (by omega)⟩
    | false =>
      simp only [findFrom, hpj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3, h4⟩ := findFrom_some p n (j + 1) i h
      refine ⟨by omega, by omega, h3, fun k hk1 hk2 => ?_⟩
      by_cases hk : k = j
      · rw [hk]; exact hpj
      · exact h4 k (by omega) hk2

theorem findFrom_exists (p : Nat → Bool) : ∀ (n j i : Nat), j ≤ i → i < j + n → p i = true →
    ∃ i', findFrom p j n = some i' ∧ i' ≤ i
  | 0, _, _, _, h2, _ => absurd h2 (by omega)
  | n + 1, j, i, h1, h2, h3 => by
    cases hpj : p j with
    | true => exact ⟨j, by simp only [findFrom, hpj, ↓reduceIte], h1⟩
    | false =>
      have hne : i ≠ j := by
        intro h
        rw [h, hpj] at h3
        exact Bool.false_ne_true h3
      obtain ⟨i', h', hle⟩ := findFrom_exists p n (j + 1) i (by omega) (by omega) h3
      exact ⟨i', by simp only [findFrom, hpj, Bool.false_eq_true, ↓reduceIte, h'], hle⟩

/-- The next slot after `j` carrying the same source variable. -/
def nextSlot (F : List Clause) (j : Nat) : Option Nat :=
  findFrom (fun i => slotVar F i == slotVar F j) (j + 1) (3 * F.length - (j + 1))

theorem nextSlot_some (F : List Clause) (j i : Nat) (h : nextSlot F j = some i) :
    j < i ∧ i < 3 * F.length ∧ slotVar F i = slotVar F j ∧
      ∀ k, j < k → k < i → slotVar F k ≠ slotVar F j := by
  obtain ⟨h1, h2, h3, h4⟩ := findFrom_some _ _ _ _ h
  refine ⟨by omega, by omega, by simpa using h3, fun k hk1 hk2 => ?_⟩
  have := h4 k (by omega) hk2
  simpa using this

theorem nextSlot_exists (F : List Clause) (j i : Nat) (hji : j < i) (hi : i < 3 * F.length)
    (hv : slotVar F i = slotVar F j) : ∃ i', nextSlot F j = some i' ∧ i' ≤ i :=
  findFrom_exists _ _ _ _ (by omega) (by omega) (by simp [hv])

theorem nextSlot_inj (F : List Clause) (j₁ j₂ i : Nat) (h₁ : nextSlot F j₁ = some i)
    (h₂ : nextSlot F j₂ = some i) : j₁ = j₂ := by
  obtain ⟨a1, _, a3, a4⟩ := nextSlot_some F j₁ i h₁
  obtain ⟨b1, _, b3, b4⟩ := nextSlot_some F j₂ i h₂
  rcases Nat.lt_trichotomy j₁ j₂ with h | h | h
  · exact absurd (by rw [← b3, a3]) (a4 j₂ h b1)
  · exact h
  · exact absurd (by rw [← a3, b3]) (b4 j₁ h a1)

/-- The links: each slot paired with the next slot of the same variable, in slot order. -/
def links (F : List Clause) : List (Nat × Nat) :=
  (List.range (3 * F.length)).filterMap (fun j => (nextSlot F j).map (fun i => (j, i)))

theorem mem_links (F : List Clause) (x y : Nat) :
    (x, y) ∈ links F ↔ x < 3 * F.length ∧ nextSlot F x = some y := by
  simp only [links, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, i, hi, rfl, rfl⟩
    exact ⟨hj, hi⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, rfl, rfl⟩

theorem links_spec (F : List Clause) (p : Nat × Nat) (hp : p ∈ links F) :
    p.1 < p.2 ∧ p.2 < 3 * F.length ∧ slotVar F p.2 = slotVar F p.1 := by
  obtain ⟨_, h⟩ := (mem_links F p.1 p.2).mp hp
  obtain ⟨a1, a2, a3, _⟩ := nextSlot_some F p.1 p.2 h
  exact ⟨a1, a2, a3⟩

theorem links_pairwise (F : List Clause) : (links F).Pairwise (fun p q => p.1 < q.1) := by
  apply List.pairwise_lt_range.filterMap
  intro a a' h b hb b' hb'
  obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨i', _, rfl⟩ := Option.map_eq_some_iff.mp hb'
  exact h

theorem links_nodup (F : List Clause) : (links F).Nodup :=
  (links_pairwise F).imp (fun h heq => by subst heq; exact Nat.lt_irrefl _ h)

theorem links_length_le (F : List Clause) : (links F).length ≤ 3 * F.length := by
  have := List.length_filterMap_le (fun j => (nextSlot F j).map (fun i => (j, i)))
    (List.range (3 * F.length))
  simpa [links] using this

/-! ## The normalized formula -/

/-- The rebuilt source rows: row `i` on the copies `3i, 3i+1, 3i+2`. -/
def rebuilt : Nat → List Clause
  | 0 => []
  | m + 1 => rebuilt m ++ [(3 * m, 3 * m + 1, 3 * m + 2)]

/-- Link gadgets on consecutive blocks of five fresh variables starting at `b`. -/
def gadgets : Nat → List (Nat × Nat) → List Clause
  | _, [] => []
  | b, (x, y) :: L => linkRows x y b ++ gadgets (b + 5) L

/-- The normalization `D(F)`. -/
def normalize (F : List Clause) : List Clause :=
  rebuilt F.length ++ gadgets (3 * F.length) (links F)

/-- Number of variables of `D(F)`: the copies and five auxiliaries per link. -/
def size (F : List Clause) : Nat := 3 * F.length + 5 * (links F).length

theorem sat_rebuilt_iff (τ : Nat → Bool) (m : Nat) :
    Sat τ (rebuilt m) ↔ ∀ i, i < m → E τ (3 * i, 3 * i + 1, 3 * i + 2) := by
  induction m with
  | zero => simp only [rebuilt, Nat.not_lt_zero, false_implies, implies_true, iff_true]; exact sat_nil τ
  | succ m ih =>
    rw [rebuilt, sat_append, ih, sat_cons]
    constructor
    · rintro ⟨h1, h2, _⟩ i hi
      by_cases h : i < m
      · exact h1 i h
      · have : i = m := by omega
        subst this
        exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h m (by omega), sat_nil τ⟩

theorem gadgets_sat_of (τ : Nat → Bool) : ∀ (L : List (Nat × Nat)) (b : Nat),
    (∀ k (h : k < L.length), LinkOK τ L[k].1 L[k].2 (b + 5 * k)) → Sat τ (gadgets b L)
  | [], _, _ => sat_nil τ
  | (x, y) :: L, b, h => by
    rw [gadgets, sat_append, link_iff]
    refine ⟨h 0 (by simp), gadgets_sat_of τ L (b + 5) (fun k hk => ?_)⟩
    have := h (k + 1) (by simp [hk])
    rw [show b + 5 * (k + 1) = b + 5 + 5 * k by omega] at this
    simpa using this

theorem gadgets_sat (τ : Nat → Bool) : ∀ (L : List (Nat × Nat)) (b : Nat),
    Sat τ (gadgets b L) → ∀ k (h : k < L.length), LinkOK τ L[k].1 L[k].2 (b + 5 * k)
  | [], _, _, k, h => absurd h (by simp)
  | (x, y) :: L, b, hs, k, hk => by
    rw [gadgets, sat_append, link_iff] at hs
    cases k with
    | zero => simpa using hs.1
    | succ k =>
      have := gadgets_sat τ L (b + 5) hs.2 k (by simpa using hk)
      rw [show b + 5 + 5 * k = b + 5 * (k + 1) by omega] at this
      simpa using this

theorem gadgets_sat_mem (τ : Nat → Bool) (L : List (Nat × Nat)) (b : Nat)
    (hs : Sat τ (gadgets b L)) (p : Nat × Nat) (hp : p ∈ L) : τ p.2 = τ p.1 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  exact (gadgets_sat τ L b hs k hk).2.2.2.2.2

/-! ## Extension and restriction -/

/-- The first slot of `v` (or `0` if `v` does not occur). -/
def firstSlot (F : List Clause) (v : Nat) : Nat :=
  (findFrom (fun j => slotVar F j == v) 0 (3 * F.length)).getD 0

theorem firstSlot_spec (F : List Clause) (v : Nat) (h : Occurs F v) :
    firstSlot F v < 3 * F.length ∧ slotVar F (firstSlot F v) = v := by
  obtain ⟨j, hj, hv⟩ := h
  obtain ⟨i, hi, _⟩ := findFrom_exists (fun j => slotVar F j == v) (3 * F.length) 0 j
    (Nat.zero_le _) (by omega) (by simp [hv])
  obtain ⟨_, h2, h3, _⟩ := findFrom_some _ _ _ _ hi
  simp only [firstSlot, hi, Option.getD_some]
  exact ⟨by omega, by simpa using h3⟩

/-- Extension of a source assignment to `D(F)`. -/
def ext (F : List Clause) (σ : Nat → Bool) (w : Nat) : Bool :=
  if w < 3 * F.length then σ (slotVar F w)
  else if (w - 3 * F.length) % 5 = 0 then true
  else if (w - 3 * F.length) % 5 = 4 then
    !σ (slotVar F ((links F).getD ((w - 3 * F.length) / 5) (0, 0)).1)
  else false

/-- Restriction to one copy per variable: the first slot. -/
def restrict (F : List Clause) (τ : Nat → Bool) (v : Nat) : Bool := τ (firstSlot F v)

theorem ext_copy (F : List Clause) (σ : Nat → Bool) (w : Nat) (hw : w < 3 * F.length) :
    ext F σ w = σ (slotVar F w) := by
  simp only [ext, hw, ↓reduceIte]

theorem ext_gadget (F : List Clause) (σ : Nat → Bool) (k o : Nat) (ho : o < 5) :
    ext F σ (3 * F.length + 5 * k + o) =
      if o = 0 then true else if o = 4 then !σ (slotVar F ((links F).getD k (0, 0)).1)
      else false := by
  have h1 : ¬ (3 * F.length + 5 * k + o < 3 * F.length) := by omega
  have h2 : (3 * F.length + 5 * k + o - 3 * F.length) % 5 = o := by omega
  have h3 : (3 * F.length + 5 * k + o - 3 * F.length) / 5 = k := by omega
  simp only [ext, h1, h2, h3, ↓reduceIte]

theorem links_getD (F : List Clause) (k : Nat) (hk : k < (links F).length) :
    (links F).getD k (0, 0) = (links F)[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- Satisfying assignments of `F` extend to satisfying assignments of `D(F)`. -/
theorem normalize_sound (F : List Clause) (σ : Nat → Bool) (h : Sat σ F) :
    Sat (ext F σ) (normalize F) := by
  rw [normalize, sat_append]
  constructor
  · rw [sat_rebuilt_iff]
    intro i hi
    have hrow := h F[i] (List.getElem_mem hi)
    obtain ⟨e0, e1, e2⟩ := slotVar_row F i hi
    simp only [E, ext_copy F σ _ (show 3 * i < 3 * F.length by omega),
      ext_copy F σ _ (show 3 * i + 1 < 3 * F.length by omega),
      ext_copy F σ _ (show 3 * i + 2 < 3 * F.length by omega), e0, e1, e2]
    exact hrow
  · apply gadgets_sat_of
    intro k hk
    obtain ⟨a1, a2, a3⟩ := links_spec F _ (List.getElem_mem hk)
    have g := links_getD F k hk
    have t0 := ext_gadget F σ k 0 (by omega)
    have t1 := ext_gadget F σ k 1 (by omega)
    have t2 := ext_gadget F σ k 2 (by omega)
    have t3 := ext_gadget F σ k 3 (by omega)
    have t4 := ext_gadget F σ k 4 (by omega)
    simp (config := { decide := true }) only [Nat.add_zero, ↓reduceIte, g] at t0 t1 t2 t3 t4
    refine ⟨t0, t1, t2, t3, ?_, ?_⟩
    · rw [t4, ext_copy F σ _ (by omega)]
    · rw [ext_copy F σ _ a2, ext_copy F σ _ (by omega), a3]

/-- In a model of `D(F)` all copies of one source variable agree. -/
theorem copies_agree (F : List Clause) (τ : Nat → Bool) (h : Sat τ (normalize F)) :
    ∀ (n d j : Nat), d ≤ n → j + d < 3 * F.length → slotVar F (j + d) = slotVar F j →
      τ (j + d) = τ j := by
  have hl : ∀ p, p ∈ links F → τ p.2 = τ p.1 :=
    gadgets_sat_mem τ (links F) _ ((sat_append τ _ _).mp h).2
  intro n
  induction n with
  | zero =>
    intro d j hd _ _
    rw [show d = 0 by omega, Nat.add_zero]
  | succ n ih =>
    intro d j hd hj hv
    by_cases hd0 : d = 0
    · rw [hd0, Nat.add_zero]
    obtain ⟨i, hi, hle⟩ := nextSlot_exists F j (j + d) (by omega) hj hv
    obtain ⟨b1, b2, b3, _⟩ := nextSlot_some F j i hi
    have step : τ i = τ j := hl (j, i) ((mem_links F j i).mpr ⟨by omega, hi⟩)
    have rest := ih (j + d - i) i (by omega) (by omega)
      (by rw [show i + (j + d - i) = j + d by omega, hv, b3])
    rw [show i + (j + d - i) = j + d by omega] at rest
    rw [rest, step]

theorem copies_eq (F : List Clause) (τ : Nat → Bool) (h : Sat τ (normalize F)) (j j' : Nat)
    (hj : j < 3 * F.length) (hj' : j' < 3 * F.length) (hv : slotVar F j = slotVar F j') :
    τ j = τ j' := by
  rcases Nat.le_total j j' with hle | hle
  · have := copies_agree F τ h (j' - j) (j' - j) j (Nat.le_refl _) (by omega)
      (by rw [show j + (j' - j) = j' by omega, hv])
    rw [show j + (j' - j) = j' by omega] at this
    exact this.symm
  · have := copies_agree F τ h (j - j') (j - j') j' (Nat.le_refl _) (by omega)
      (by rw [show j' + (j - j') = j by omega, hv])
    rw [show j' + (j - j') = j by omega] at this
    exact this

theorem restrict_copy (F : List Clause) (τ : Nat → Bool) (h : Sat τ (normalize F)) (j : Nat)
    (hj : j < 3 * F.length) : restrict F τ (slotVar F j) = τ j := by
  obtain ⟨h1, h2⟩ := firstSlot_spec F (slotVar F j) ⟨j, hj, rfl⟩
  exact copies_eq F τ h _ _ h1 hj h2

/-- Models of `D(F)` restrict to models of `F`. -/
theorem normalize_complete (F : List Clause) (τ : Nat → Bool) (h : Sat τ (normalize F)) :
    Sat (restrict F τ) F := by
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hrow := (sat_rebuilt_iff τ F.length).mp ((sat_append τ _ _).mp h).1 i hi
  obtain ⟨e0, e1, e2⟩ := slotVar_row F i hi
  have r0 := restrict_copy F τ h (3 * i) (by omega)
  have r1 := restrict_copy F τ h (3 * i + 1) (by omega)
  have r2 := restrict_copy F τ h (3 * i + 2) (by omega)
  rw [e0] at r0
  rw [e1] at r1
  rw [e2] at r2
  simp only [E, r0, r1, r2]
  exact hrow

/-- Restricting an extension returns the source assignment on every occurring variable. -/
theorem restrict_ext (F : List Clause) (σ : Nat → Bool) (v : Nat) (hv : Occurs F v) :
    restrict F (ext F σ) v = σ v := by
  obtain ⟨h1, h2⟩ := firstSlot_spec F v hv
  simp only [restrict, ext_copy F σ _ h1, h2]

/-- Extending a restriction returns the model of `D(F)` on every variable below `size F`. -/
theorem ext_restrict (F : List Clause) (τ : Nat → Bool) (h : Sat τ (normalize F)) (w : Nat)
    (hw : w < size F) : ext F (restrict F τ) w = τ w := by
  by_cases hw3 : w < 3 * F.length
  · rw [ext_copy F _ w hw3, restrict_copy F τ h w hw3]
  · obtain ⟨k, o, ho, rfl⟩ : ∃ k o, o < 5 ∧ w = 3 * F.length + 5 * k + o :=
      ⟨(w - 3 * F.length) / 5, (w - 3 * F.length) % 5, by omega, by omega⟩
    have hk : k < (links F).length := by simp only [size] at hw; omega
    obtain ⟨c0, c1, c2, c3, c4, _⟩ := gadgets_sat τ (links F) _ ((sat_append τ _ _).mp h).2 k hk
    obtain ⟨a1, a2, _⟩ := links_spec F _ (List.getElem_mem hk)
    rw [ext_gadget F _ k o ho, links_getD F k hk]
    rcases (by omega : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using c0.symm
    · simpa using c1.symm
    · simpa using c2.symm
    · simpa using c3.symm
    · simp (config := { decide := true }) only [↓reduceIte]
      rw [restrict_copy F τ h _ (by omega), c4]

/-- Restriction and extension are mutually inverse between the models of `F` on its occurring
variables and the models of `D(F)` on the variables below `size F`. -/
theorem normalize_parsimonious (F : List Clause) :
    (∀ σ, Sat σ F → Sat (ext F σ) (normalize F) ∧
      ∀ v, Occurs F v → restrict F (ext F σ) v = σ v) ∧
    (∀ τ, Sat τ (normalize F) → Sat (restrict F τ) F ∧
      ∀ w, w < size F → ext F (restrict F τ) w = τ w) :=
  ⟨fun σ h => ⟨normalize_sound F σ h, fun v hv => restrict_ext F σ v hv⟩,
    fun τ h => ⟨normalize_complete F τ h, fun w hw => ext_restrict F τ h w hw⟩⟩

/-! ## Shape of the normalized formula -/

/-- The three entries of a row are pairwise distinct. -/
def Distinct (c : Clause) : Prop := c.1 ≠ c.2.1 ∧ c.1 ≠ c.2.2 ∧ c.2.1 ≠ c.2.2

theorem mem_rebuilt (m : Nat) (c : Clause) (hc : c ∈ rebuilt m) :
    ∃ i, i < m ∧ c = (3 * i, 3 * i + 1, 3 * i + 2) := by
  induction m with
  | zero => simp [rebuilt] at hc
  | succ m ih =>
    rw [rebuilt, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · obtain ⟨i, hi, rfl⟩ := ih hc
      exact ⟨i, by omega, rfl⟩
    · exact ⟨m, by omega, rfl⟩

theorem gadgets_distinct : ∀ (L : List (Nat × Nat)) (b : Nat),
    (∀ p, p ∈ L → p.1 < b ∧ p.2 < b) → ∀ c, c ∈ gadgets b L → Distinct c
  | [], _, _, c, hc => by simp [gadgets] at hc
  | (x, y) :: L, b, hL, c, hc => by
    rw [gadgets, List.mem_append] at hc
    rcases hc with hc | hc
    · have hx := (hL (x, y) List.mem_cons_self).1
      have hy := (hL (x, y) List.mem_cons_self).2
      simp only [linkRows, pinRows, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      simp only at hx hy
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
    · exact gadgets_distinct L (b + 5)
        (fun p hp => by
          have := hL p (List.mem_cons_of_mem _ hp)
          exact ⟨by omega, by omega⟩) c hc

theorem links_bound (F : List Clause) (p : Nat × Nat) (hp : p ∈ links F) :
    p.1 < 3 * F.length ∧ p.2 < 3 * F.length := by
  obtain ⟨a1, a2, _⟩ := links_spec F p hp
  exact ⟨by omega, a2⟩

/-- Every row of `D(F)` has three distinct entries. -/
theorem normalize_distinct (F : List Clause) (c : Clause) (hc : c ∈ normalize F) : Distinct c := by
  rw [normalize, List.mem_append] at hc
  rcases hc with hc | hc
  · obtain ⟨i, _, rfl⟩ := mem_rebuilt F.length c hc
    exact ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
  · exact gadgets_distinct (links F) _ (links_bound F) c hc

theorem length_rebuilt (m : Nat) : (rebuilt m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [rebuilt, ih]

theorem length_gadgets : ∀ (L : List (Nat × Nat)) (b : Nat), (gadgets b L).length = 5 * L.length
  | [], _ => rfl
  | (x, y) :: L, b => by
    rw [gadgets, List.length_append, length_gadgets L (b + 5)]
    simp [linkRows, pinRows]
    omega

/-- `D(F)` has `m + 5L` rows, with `L ≤ 3m` links (`links_length_le`). -/
theorem normalize_length (F : List Clause) :
    (normalize F).length = F.length + 5 * (links F).length := by
  rw [normalize, List.length_append, length_rebuilt, length_gadgets]

/-! ## Occurrence counts -/

/-- Indicator of a decidable proposition. -/
def ind (P : Prop) [Decidable P] : Nat := if P then 1 else 0

/-- Number of slots of `c` holding `w`. -/
def cnt (w : Nat) (c : Clause) : Nat := ind (c.1 = w) + ind (c.2.1 = w) + ind (c.2.2 = w)

/-- Number of slots of the formula holding `w`, counted with multiplicity. -/
def occ (w : Nat) (F : List Clause) : Nat := (F.map (cnt w)).sum

theorem ind_pos {P : Prop} [Decidable P] (h : P) : ind P = 1 := by simp [ind, h]

theorem ind_neg {P : Prop} [Decidable P] (h : ¬P) : ind P = 0 := by simp [ind, h]

theorem occ_append (w : Nat) (F G : List Clause) : occ w (F ++ G) = occ w F + occ w G := by
  simp [occ]

theorem occ_rebuilt (w m : Nat) : occ w (rebuilt m) = ind (w < 3 * m) := by
  induction m with
  | zero => simp [occ, rebuilt, ind]
  | succ m ih =>
    rw [rebuilt, occ_append, ih]
    simp only [occ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cnt, ind]
    repeat' split
    all_goals omega

theorem occ_linkRows (w x y b : Nat) : occ w (linkRows x y b) =
    3 * ind (b = w) + 3 * ind (b + 1 = w) + 3 * ind (b + 2 = w) + 2 * ind (b + 3 = w) +
      2 * ind (b + 4 = w) + ind (x = w) + ind (y = w) := by
  simp only [linkRows, pinRows, List.cons_append, List.nil_append, occ, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, cnt]
  omega

theorem occ_gadgets_low : ∀ (L : List (Nat × Nat)) (b w : Nat), w < b →
    occ w (gadgets b L) = L.countP (fun p => p.1 = w) + L.countP (fun p => p.2 = w)
  | [], _, _, _ => by simp [gadgets, occ]
  | (x, y) :: L, b, w, hw => by
    rw [gadgets, occ_append, occ_linkRows, occ_gadgets_low L (b + 5) w (by omega)]
    rw [ind_neg (show b ≠ w by omega), ind_neg (show b + 1 ≠ w by omega),
      ind_neg (show b + 2 ≠ w by omega), ind_neg (show b + 3 ≠ w by omega),
      ind_neg (show b + 4 ≠ w by omega)]
    simp only [List.countP_cons, decide_eq_true_eq, ind]
    omega

/-- Occurrences of the five auxiliaries of one link: `t, p, q` three times, `r, a` twice. -/
def pinCount (o : Nat) : Nat := if o < 3 then 3 else 2

theorem occ_gadgets_high : ∀ (L : List (Nat × Nat)) (b w : Nat),
    (∀ p, p ∈ L → p.1 < b ∧ p.2 < b) → b ≤ w →
    occ w (gadgets b L) = if w < b + 5 * L.length then pinCount ((w - b) % 5) else 0
  | [], b, w, _, hbw => by
    simp only [gadgets, occ, List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero,
      Nat.add_zero, show ¬ w < b by omega, ↓reduceIte]
  | (x, y) :: L, b, w, hL, hbw => by
    have hx := (hL (x, y) List.mem_cons_self).1
    have hy := (hL (x, y) List.mem_cons_self).2
    simp only at hx hy
    have hL' : ∀ p, p ∈ L → p.1 < b + 5 ∧ p.2 < b + 5 := fun p hp => by
      have := hL p (List.mem_cons_of_mem _ hp)
      exact ⟨by omega, by omega⟩
    rw [gadgets, occ_append, occ_linkRows, ind_neg (show x ≠ w by omega),
      ind_neg (show y ≠ w by omega), List.length_cons]
    by_cases hw : w < b + 5
    · rw [occ_gadgets_low L (b + 5) w hw]
      have c1 : L.countP (fun p => p.1 = w) = 0 := List.countP_eq_zero.mpr (fun p hp => by
        have := hL p (List.mem_cons_of_mem _ hp)
        simp only [decide_eq_true_eq]
        omega)
      have c2 : L.countP (fun p => p.2 = w) = 0 := List.countP_eq_zero.mpr (fun p hp => by
        have := hL p (List.mem_cons_of_mem _ hp)
        simp only [decide_eq_true_eq]
        omega)
      rw [c1, c2, Nat.mod_eq_of_lt (show w - b < 5 by omega)]
      simp only [show w < b + 5 * (L.length + 1) by omega, ↓reduceIte, ind, pinCount]
      repeat' split
      all_goals omega
    · rw [occ_gadgets_high L (b + 5) w hL' (by omega)]
      rw [ind_neg (show b ≠ w by omega), ind_neg (show b + 1 ≠ w by omega),
        ind_neg (show b + 2 ≠ w by omega), ind_neg (show b + 3 ≠ w by omega),
        ind_neg (show b + 4 ≠ w by omega)]
      rw [show (w - (b + 5)) % 5 = (w - b) % 5 by omega]
      by_cases hw' : w < b + 5 * (L.length + 1)
      · simp only [show w < b + 5 + 5 * L.length by omega, hw', ↓reduceIte]
        omega
      · simp only [show ¬ w < b + 5 + 5 * L.length by omega, hw', ↓reduceIte]

/-- Exact occurrence counts in `D(F)`: a copy occurs in its rebuilt row and in at most one link at
each side; the auxiliaries of a link occur `3, 3, 3, 2, 2` times. -/
theorem occ_normalize (F : List Clause) (w : Nat) : occ w (normalize F) =
    if w < 3 * F.length then
      1 + (links F).countP (fun p => p.1 = w) + (links F).countP (fun p => p.2 = w)
    else if w < size F then pinCount ((w - 3 * F.length) % 5) else 0 := by
  rw [normalize, occ_append, occ_rebuilt]
  by_cases hw : w < 3 * F.length
  · rw [occ_gadgets_low (links F) _ w hw, ind_pos hw]
    simp only [hw, ↓reduceIte]
    omega
  · rw [occ_gadgets_high (links F) _ w (links_bound F) (by omega), ind_neg hw]
    simp only [hw, ↓reduceIte, size, Nat.zero_add]
    rfl

theorem countP_fst_le (F : List Clause) (w : Nat) :
    (links F).countP (fun p => p.1 = w) ≤ 1 := by
  apply countP_le_one_of_unique _ _ (links_nodup F)
  intro a b ha hb pa pb
  simp only [decide_eq_true_eq] at pa pb
  have h1 := ((mem_links F a.1 a.2).mp ha).2
  have h2 := ((mem_links F b.1 b.2).mp hb).2
  rw [pa, ← pb, h2] at h1
  exact Prod.ext (by omega) (Option.some.inj h1).symm

theorem countP_snd_le (F : List Clause) (w : Nat) :
    (links F).countP (fun p => p.2 = w) ≤ 1 := by
  apply countP_le_one_of_unique _ _ (links_nodup F)
  intro a b ha hb pa pb
  simp only [decide_eq_true_eq] at pa pb
  have h1 := ((mem_links F a.1 a.2).mp ha).2
  have h2 := ((mem_links F b.1 b.2).mp hb).2
  rw [pa] at h1
  rw [pb] at h2
  exact Prod.ext (nextSlot_inj F _ _ _ h1 h2) (by omega)

/-- Every variable occurs at most three times in `D(F)`. -/
theorem occ_normalize_le (F : List Clause) (w : Nat) : occ w (normalize F) ≤ 3 := by
  rw [occ_normalize]
  have := countP_fst_le F w
  have := countP_snd_le F w
  split
  · omega
  · split
    · simp only [pinCount]; split <;> omega
    · omega

/-- The variables occurring in `D(F)` are exactly those below `size F`. -/
theorem occ_normalize_pos (F : List Clause) (w : Nat) :
    0 < occ w (normalize F) ↔ w < size F := by
  rw [occ_normalize]
  split
  · exact ⟨fun _ => by simp only [size]; omega, fun _ => by omega⟩
  · split
    · rename_i h
      simp only [pinCount]
      constructor
      · intro _; exact h
      · intro _; split <;> omega
    · rename_i h
      exact ⟨fun h' => absurd h' (Nat.lt_irrefl 0), fun h' => absurd h' h⟩

theorem occ_pos_of_mem (w : Nat) : ∀ (G : List Clause) (c : Clause), c ∈ G →
    (w = c.1 ∨ w = c.2.1 ∨ w = c.2.2) → 0 < occ w G
  | [], _, hc, _ => by simp at hc
  | d :: G, c, hc, hw => by
    simp only [occ, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.mp hc with rfl | hc
    · have : 0 < cnt w c := by
        rcases hw with rfl | rfl | rfl
        · rw [cnt, ind_pos (rfl : c.1 = c.1)]; omega
        · rw [cnt, ind_pos (rfl : c.2.1 = c.2.1)]; omega
        · rw [cnt, ind_pos (rfl : c.2.2 = c.2.2)]; omega
      omega
    · have := occ_pos_of_mem w G c hc hw
      simp only [occ] at this
      omega

/-- Every entry of every row of `D(F)` is below `size F`. -/
theorem normalize_range (F : List Clause) (c : Clause) (hc : c ∈ normalize F) :
    c.1 < size F ∧ c.2.1 < size F ∧ c.2.2 < size F :=
  ⟨(occ_normalize_pos F _).mp (occ_pos_of_mem _ _ c hc (Or.inl rfl)),
    (occ_normalize_pos F _).mp (occ_pos_of_mem _ _ c hc (Or.inr (Or.inl rfl))),
    (occ_normalize_pos F _).mp (occ_pos_of_mem _ _ c hc (Or.inr (Or.inr rfl)))⟩

end OpenNotebook.OccurrenceNormalization
