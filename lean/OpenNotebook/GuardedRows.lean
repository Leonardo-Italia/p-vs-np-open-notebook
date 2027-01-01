set_option autoImplicit false
set_option warningAsError true

/-!
# The guarded equations and their physical rows (Note 13, *Start from the guarded equations*)

Along the shared pairs `i = 1, …, q - 1` the guarded system has the selector `s_i`, the guard
variable `h_i` and the incoming selector `a_i`, with `d_i = s_i + h_i` and `d_0 = s_0`. The parity
row gives `d_i = 1 + a_i + d_{i-1}` over `𝔽₂`, and the guards are `s_i ⇒ ¬a_i`, `h_i ⇒ a_i`.
With `c = d_{i-1}` and `b = s_i`:

* `guard_row`: the guarded conditions hold exactly on the rows `(a, c, b, d) = 0011, 0100, 1000,
  1101`, with `h = a d`; the summands of `d` are disjoint;
* `physical_row`: the physical equations `a + x + c = 1 + 2e` and `x + b + e = 2d` over the
  integers have exactly these rows, with the unique carries `x = d`, `e = a c`;
* `top_row`: parity `u + v + d = 1` over `𝔽₂` with the guard `¬(u ∧ v)` is the integer equation
  `u + v + d = 1`;
* `guarded_chain_iff`, `physical_chain_iff`: along the whole chain both systems have exactly one
  solution for given incoming selectors and `s_0`, and the two solutions carry the same data
  `b = s`, `d = s + h` (`chain_correspondence`); in particular `h` is determined by `s`.
-/

namespace OpenNotebook.GuardedRows

/-- The four rows `(a, c, b, d)`. -/
def Row (a c b d : Bool) : Prop :=
  (a = false ∧ c = false ∧ b = true ∧ d = true) ∨ (a = false ∧ c = true ∧ b = false ∧ d = false) ∨
  (a = true ∧ c = false ∧ b = false ∧ d = false) ∨ (a = true ∧ c = true ∧ b = false ∧ d = true)

instance (a c b d : Bool) : Decidable (Row a c b d) := by unfold Row; infer_instance

/-- The guarded conditions at one pair: the guards, and the parity row
`s + h = 1 + a + c` over `𝔽₂`. -/
def GuardRow (a c s h : Bool) : Prop :=
  (s = true → a = false) ∧ (h = true → a = true) ∧ (s ^^ h) = !(a ^^ c)

instance (a c s h : Bool) : Decidable (GuardRow a c s h) := by unfold GuardRow; infer_instance

/-- The two physical equations at one pair. -/
def Physical (a c b d x e : Bool) : Prop :=
  a.toNat + x.toNat + c.toNat = 1 + 2 * e.toNat ∧ x.toNat + b.toNat + e.toNat = 2 * d.toNat

instance (a c b d x e : Bool) : Decidable (Physical a c b d x e) := by
  unfold Physical; infer_instance

/-- The guarded conditions hold exactly on the four rows, with `h = a d`; the summands of `d` are
disjoint, so `d = s + h` also over the integers. -/
theorem guard_row : ∀ a c s h : Bool,
    GuardRow a c s h ↔ (Row a c s (s ^^ h) ∧ h = (a && (s ^^ h)) ∧
      s.toNat + h.toNat = (s ^^ h).toNat) := by
  decide

/-- The physical equations have exactly the four rows, with the carries `x = d` and `e = a c`. -/
theorem physical_row : ∀ a c b d x e : Bool,
    Physical a c b d x e ↔ (Row a c b d ∧ x = d ∧ e = (a && c)) := by
  decide

/-- At the top, parity and the last guard give the integer equation `u + v + d = 1`. -/
theorem top_row : ∀ u v d : Bool,
    ((u ^^ v ^^ d) = true ∧ (u && v) = false) ↔ u.toNat + v.toNat + d.toNat = 1 := by
  decide

/-- At one pair, the guarded values and the physical values determine each other:
`b = s`, `d = s + h`, `h = a d`, with unique carries. -/
theorem guard_physical : ∀ a c s h : Bool,
    GuardRow a c s h ↔ Physical a c s (s ^^ h) (s ^^ h) (a && c) ∧ h = (a && (s ^^ h)) := by
  decide

/-! ## The chain -/

/-- The forced values `d_i = 1 + a_i + d_{i-1}` with `d_0 = s_0`. -/
def dseq (a : Nat → Bool) (s₀ : Bool) : Nat → Bool
  | 0 => s₀
  | i + 1 => !(a (i + 1) ^^ dseq a s₀ i)

/-- The guarded system along the pairs `1, …, q - 1`. -/
def GuardedChain (q : Nat) (a : Nat → Bool) (s₀ : Bool) (s h : Nat → Bool) : Prop :=
  ∀ i, i + 1 < q → GuardRow (a (i + 1)) (if i = 0 then s₀ else (s i ^^ h i)) (s (i + 1)) (h (i + 1))

/-- The physical equations along the pairs `1, …, q - 1`, with `d_0 = s_0`. -/
def PhysicalChain (q : Nat) (a : Nat → Bool) (s₀ : Bool) (b d x e : Nat → Bool) : Prop :=
  ∀ i, i + 1 < q → Physical (a (i + 1)) (if i = 0 then s₀ else d i) (b (i + 1)) (d (i + 1))
    (x (i + 1)) (e (i + 1))

theorem row_d : ∀ a c s h : Bool, GuardRow a c s h → (s ^^ h) = !(a ^^ c) := by decide

theorem row_sh : ∀ a c s h : Bool, GuardRow a c s h →
    s = (!a && !(a ^^ c)) ∧ h = (a && !(a ^^ c)) := by decide

theorem row_sh_back : ∀ a c : Bool, GuardRow a c (!a && !(a ^^ c)) (a && !(a ^^ c)) := by decide

theorem phys_forced : ∀ a c b d x e : Bool, Physical a c b d x e →
    d = !(a ^^ c) ∧ b = (!a && !(a ^^ c)) ∧ x = !(a ^^ c) ∧ e = (a && c) := by decide

theorem phys_back : ∀ a c : Bool,
    Physical a c (!a && !(a ^^ c)) (!(a ^^ c)) (!(a ^^ c)) (a && c) := by decide

/-- **The guarded chain has exactly one solution**: `s_i = (1 + a_i) d_i` and `h_i = a_i d_i`. -/
theorem guarded_chain_iff (q : Nat) (a : Nat → Bool) (s₀ : Bool) (s h : Nat → Bool) :
    GuardedChain q a s₀ s h ↔ ∀ i, 1 ≤ i → i < q →
      s i = (!a i && dseq a s₀ i) ∧ h i = (a i && dseq a s₀ i) := by
  constructor
  · intro hc
    -- the chain values follow the recursion
    have hd : ∀ i, i + 1 < q → (s (i + 1) ^^ h (i + 1)) = dseq a s₀ (i + 1) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have := row_d _ _ _ _ (hc 0 hi)
        simp only [↓reduceIte] at this
        rw [this]
        rfl
      | succ k ih =>
        intro hi
        have := row_d _ _ _ _ (hc (k + 1) hi)
        simp only [Nat.add_one_ne_zero, ↓reduceIte] at this
        rw [this, ih (by omega)]
        rfl
    intro i h1 hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hr := row_sh _ _ _ _ (hc k hi)
    have e : (!(a (k + 1) ^^ (if k = 0 then s₀ else (s k ^^ h k)))) = dseq a s₀ (k + 1) := by
      cases k with
      | zero => rfl
      | succ j =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        rw [hd j (by omega)]
        rfl
    rw [e] at hr
    exact hr
  · intro hv i hi
    have h1 := hv (i + 1) (by omega) hi
    have e : (if i = 0 then s₀ else (s i ^^ h i)) = dseq a s₀ i := by
      cases i with
      | zero => rfl
      | succ j =>
        have h2 := hv (j + 1) (by omega) (by omega)
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        rw [h2.1, h2.2]
        cases a (j + 1) <;> cases dseq a s₀ (j + 1) <;> rfl
    rw [e, h1.1, h1.2]
    have := row_sh_back (a (i + 1)) (dseq a s₀ i)
    exact this

/-- **The physical chain has exactly one solution**, with the same data and unique carries. -/
theorem physical_chain_iff (q : Nat) (a : Nat → Bool) (s₀ : Bool) (b d x e : Nat → Bool) :
    PhysicalChain q a s₀ b d x e ↔ ∀ i, 1 ≤ i → i < q →
      d i = dseq a s₀ i ∧ b i = (!a i && dseq a s₀ i) ∧ x i = dseq a s₀ i ∧
        e i = (a i && dseq a s₀ (i - 1)) := by
  constructor
  · intro hc
    have hd : ∀ i, i + 1 < q → d (i + 1) = dseq a s₀ (i + 1) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have := (phys_forced _ _ _ _ _ _ (hc 0 hi)).1
        simp only [↓reduceIte] at this
        rw [this]
        rfl
      | succ k ih =>
        intro hi
        have := (phys_forced _ _ _ _ _ _ (hc (k + 1) hi)).1
        simp only [Nat.add_one_ne_zero, ↓reduceIte] at this
        rw [this, ih (by omega)]
        rfl
    intro i h1 hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hr := phys_forced _ _ _ _ _ _ (hc k hi)
    have e' : (if k = 0 then s₀ else d k) = dseq a s₀ k := by
      cases k with
      | zero => rfl
      | succ j =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        exact hd j (by omega)
    rw [e'] at hr
    exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩
  · intro hv i hi
    have h1 := hv (i + 1) (by omega) hi
    have e' : (if i = 0 then s₀ else d i) = dseq a s₀ i := by
      cases i with
      | zero => rfl
      | succ j =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        exact (hv (j + 1) (by omega) (by omega)).1
    rw [e', h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, Nat.add_sub_cancel]
    exact phys_back _ _

/-- **The correspondence.** A guarded solution `(s, h)` gives the physical solution with `b = s`
and `d = x = s + h`, and `h = a d` is determined by `s` and the incoming selectors. -/
theorem chain_correspondence (q : Nat) (a : Nat → Bool) (s₀ : Bool) (s h : Nat → Bool)
    (hg : GuardedChain q a s₀ s h) :
    PhysicalChain q a s₀ s (fun i => s i ^^ h i) (fun i => s i ^^ h i)
      (fun i => a i && (if i = 1 then s₀ else (s (i - 1) ^^ h (i - 1)))) ∧
    ∀ i, 1 ≤ i → i < q → h i = (a i && (s i ^^ h i)) := by
  have hv := (guarded_chain_iff q a s₀ s h).1 hg
  have hsh : ∀ i, 1 ≤ i → i < q → (s i ^^ h i) = dseq a s₀ i := by
    intro i h1 hi
    rw [(hv i h1 hi).1, (hv i h1 hi).2]
    cases a i <;> cases dseq a s₀ i <;> rfl
  refine ⟨(physical_chain_iff q a s₀ _ _ _ _).2 fun i h1 hi => ?_, fun i h1 hi => ?_⟩
  · refine ⟨hsh i h1 hi, (hv i h1 hi).1, hsh i h1 hi, ?_⟩
    by_cases h' : i = 1
    · subst h'
      simp only [↓reduceIte]
      rfl
    · simp only [h', ↓reduceIte]
      rw [hsh (i - 1) (by omega) (by omega)]
  · rw [hsh i h1 hi]
    exact (hv i h1 hi).2

end OpenNotebook.GuardedRows
