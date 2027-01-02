import OpenNotebook.SignatureBound

set_option autoImplicit false
set_option warningAsError true

/-!
# The exchange property of matching signatures (Note 01)

This module proves the two properties of matching signatures used in the Note 01 section
*Source slack and a lower bound for matching signatures of a cycle run*, and closes the lower bound
of `SignatureBound` for actual matching signatures.

A graph on the vertices below `n` is a list of edges (`Simple`: endpoints below `n`, no loops). A
deletion set is a Boolean function `D`; `IsPM n E D M` says that the edges `M` of the graph cover
every vertex outside `D` exactly once and no vertex of `D`. `Feasible n E D` says that deleting
`D` leaves a perfect matching.

* `exchange`: for feasible `D, D'` and a vertex `e` in their symmetric difference there is a
  different vertex `f` in it such that `D` with `e` and `f` toggled is feasible. The proof follows
  the alternating path from `e` one edge at a time: either the path ends after one edge, or the
  witness matching of `D` is changed by one edge and the argument continues from the new end, with
  fewer edges outside the witness matching of `D'`.
* `pm_card`, `feasible_parity`: a perfect matching after deleting `D` has
  `2|M| + |D| = n`, so all feasible sets have the parity of `n`.
* `Signature`: the deletion signature of a graph whose terminals are the wires of `L` slots
  (distinct vertices, `Terminals`); internal vertices are arbitrary and never deleted.
* `signature_exchange`, `exchange_comp`: matching signatures, with any fixed complement of the
  wires, have the exchange property of `SignatureBound`.
* `matching_bound`: if the valid wire sets of a zero run on `L` slots are exactly the union of `T`
  matching signatures with fixed complements, then `L ≤ T`.
-/

namespace OpenNotebook.MatchingExchange

open OpenNotebook.SignatureBound

/-- An edge between two vertices. -/
abbrev Edge := Nat × Nat

/-- The number of edges of `M` at `v`. -/
def cov (M : List Edge) (v : Nat) : Nat := M.countP (fun p => decide (p.1 = v ∨ p.2 = v))

/-- A loopless graph on the vertices below `n`. -/
def Simple (n : Nat) (E : List Edge) : Prop := ∀ p, p ∈ E → p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2

/-- `M` is a perfect matching of the graph after deleting `D`. -/
def IsPM (n : Nat) (E : List Edge) (D : Nat → Bool) (M : List Edge) : Prop :=
  (∀ p, p ∈ M → p ∈ E) ∧ ∀ v, v < n → cov M v + (D v).toNat = 1

/-- Deleting `D` leaves a perfect matching. -/
def Feasible (n : Nat) (E : List Edge) (D : Nat → Bool) : Prop := ∃ M, IsPM n E D M

/-- Toggle one vertex of a deletion set. -/
def flip (D : Nat → Bool) (v : Nat) : Nat → Bool := fun x => if x = v then !D x else D x

theorem flip_self (D : Nat → Bool) (v : Nat) : flip D v v = !D v := by
  simp only [flip, ↓reduceIte]

theorem flip_ne (D : Nat → Bool) (v x : Nat) (h : x ≠ v) : flip D v x = D x := by
  simp only [flip, h, ↓reduceIte]

theorem flip_flip (D : Nat → Bool) (v : Nat) : flip (flip D v) v = D := by
  funext x
  by_cases h : x = v
  · subst h
    rw [flip_self, flip_self, Bool.not_not]
  · rw [flip_ne _ _ _ h, flip_ne _ _ _ h]

theorem flip_comm (D : Nat → Bool) (a b : Nat) : flip (flip D a) b = flip (flip D b) a := by
  funext x
  by_cases ha : x = a
  · by_cases hb : x = b
    · subst ha
      subst hb
      rfl
    · subst ha
      rw [flip_ne _ _ _ hb, flip_self, flip_self, flip_ne _ _ _ hb]
  · by_cases hb : x = b
    · subst hb
      rw [flip_self, flip_ne _ _ _ ha, flip_ne _ _ _ ha, flip_self]
    · rw [flip_ne _ _ _ hb, flip_ne _ _ _ ha, flip_ne _ _ _ ha, flip_ne _ _ _ hb]

theorem ite_one {c : Prop} [Decidable c] (h : c) : (if c then 1 else 0 : Nat) = 1 := by
  simp only [h, ↓reduceIte]

theorem ite_zero {c : Prop} [Decidable c] (h : ¬ c) : (if c then 1 else 0 : Nat) = 0 := by
  simp only [h, ↓reduceIte]

theorem cov_cons (p : Edge) (M : List Edge) (v : Nat) :
    cov (p :: M) v = cov M v + (if p.1 = v ∨ p.2 = v then 1 else 0) := by
  unfold cov
  rw [List.countP_cons]
  simp only [decide_eq_true_eq]

theorem cov_erase (M : List Edge) (p : Edge) (h : p ∈ M) (v : Nat) :
    cov M v = cov (M.erase p) v + (if p.1 = v ∨ p.2 = v then 1 else 0) := by
  rw [← cov_cons]
  unfold cov
  exact (List.perm_cons_erase h).countP_eq _

theorem cov_pos {M : List Edge} {p : Edge} {v : Nat} (hp : p ∈ M) (hv : p.1 = v ∨ p.2 = v) :
    0 < cov M v := by
  unfold cov
  exact List.countP_pos_iff.mpr ⟨p, hp, decide_eq_true hv⟩

theorem inc_of_cov {M : List Edge} {v : Nat} (h : cov M v = 1) :
    ∃ p, p ∈ M ∧ (p.1 = v ∨ p.2 = v) := by
  have h' : 0 < cov M v := by omega
  unfold cov at h'
  obtain ⟨p, hp, hq⟩ := List.countP_pos_iff.mp h'
  exact ⟨p, hp, of_decide_eq_true hq⟩

/-- Two edges of `M` at a vertex covered at most once are equal. -/
theorem uniq_of_cov {v : Nat} {p q : Edge} (hpv : p.1 = v ∨ p.2 = v) (hqv : q.1 = v ∨ q.2 = v) :
    ∀ {M : List Edge}, cov M v ≤ 1 → p ∈ M → q ∈ M → p = q
  | [], _, hp, _ => by simp at hp
  | x :: M, h, hp, hq => by
    rw [cov_cons] at h
    rcases List.mem_cons.mp hp with hpx | hp'
    · rcases List.mem_cons.mp hq with hqx | hq'
      · rw [hpx, hqx]
      · subst hpx
        have := cov_pos hq' hqv
        rw [ite_one hpv] at h
        omega
    · rcases List.mem_cons.mp hq with hqx | hq'
      · subst hqx
        have := cov_pos hp' hpv
        rw [ite_one hqv] at h
        omega
      · exact uniq_of_cov hpv hqv (by omega) hp' hq'

/-- An edge at `e` is `(e, u)` or `(u, e)`. -/
theorem pair_of {p : Edge} {e : Nat} (h : p.1 = e ∨ p.2 = e) : ∃ u, p = (e, u) ∨ p = (u, e) := by
  obtain ⟨a, b⟩ := p
  rcases h with h | h
  · simp only at h
    subst h
    exact ⟨b, Or.inl rfl⟩
  · simp only at h
    subst h
    exact ⟨a, Or.inr rfl⟩

theorem bool_of_cov {n : Nat} {E : List Edge} {D : Nat → Bool} {M : List Edge} (hM : IsPM n E D M)
    {v : Nat} (hv : v < n) (h : 0 < cov M v) : D v = false := by
  have := hM.2 v hv
  cases hD : D v
  · rfl
  · rw [hD, Bool.toNat_true] at this
    omega

theorem cov_of_false {n : Nat} {E : List Edge} {D : Nat → Bool} {M : List Edge} (hM : IsPM n E D M)
    {v : Nat} (hv : v < n) (h : D v = false) : cov M v = 1 := by
  have := hM.2 v hv
  rw [h, Bool.toNat_false] at this
  omega

theorem cov_of_true {n : Nat} {E : List Edge} {D : Nat → Bool} {M : List Edge} (hM : IsPM n E D M)
    {v : Nat} (hv : v < n) (h : D v = true) : cov M v = 0 := by
  have := hM.2 v hv
  rw [h, Bool.toNat_true] at this
  omega

/-- Removing an edge of a perfect matching deletes its two endpoints. -/
theorem pm_remove {n : Nat} {E : List Edge} (hE : Simple n E) {D : Nat → Bool} {M : List Edge}
    (hM : IsPM n E D M) {p : Edge} (hp : p ∈ M) :
    IsPM n E (flip (flip D p.1) p.2) (M.erase p) := by
  obtain ⟨h1, h2, h12⟩ := hE p (hM.1 p hp)
  have d1 := bool_of_cov hM h1 (cov_pos hp (Or.inl rfl))
  have d2 := bool_of_cov hM h2 (cov_pos hp (Or.inr rfl))
  refine ⟨fun q hq => hM.1 q (List.erase_sublist.subset hq), fun v hv => ?_⟩
  have hd := hM.2 v hv
  rw [cov_erase M p hp v] at hd
  by_cases hv1 : v = p.1
  · subst hv1
    rw [flip_ne _ _ _ h12, flip_self, d1, ite_one (Or.inl rfl)] at *
    rw [Bool.toNat_false] at hd
    rw [Bool.not_false, Bool.toNat_true]
    omega
  · by_cases hv2 : v = p.2
    · subst hv2
      rw [flip_self, flip_ne _ _ _ (Ne.symm h12), d2]
      rw [ite_one (Or.inr rfl), d2, Bool.toNat_false] at hd
      rw [Bool.not_false, Bool.toNat_true]
      omega
    · rw [flip_ne _ _ _ hv2, flip_ne _ _ _ hv1]
      rw [ite_zero (by omega)] at hd
      omega

/-- Adding an edge between two deleted vertices restores them. -/
theorem pm_add {n : Nat} {E : List Edge} (hE : Simple n E) {D : Nat → Bool} {M : List Edge}
    (hM : IsPM n E D M) {r : Edge} (hr : r ∈ E) (d1 : D r.1 = true) (d2 : D r.2 = true) :
    IsPM n E (flip (flip D r.1) r.2) (r :: M) := by
  obtain ⟨h1, h2, h12⟩ := hE r hr
  refine ⟨fun q hq => ?_, fun v hv => ?_⟩
  · rcases List.mem_cons.mp hq with hq | hq
    · rw [hq]
      exact hr
    · exact hM.1 q hq
  · have hd := hM.2 v hv
    rw [cov_cons]
    by_cases hv1 : v = r.1
    · subst hv1
      rw [flip_ne _ _ _ h12, flip_self, d1, ite_one (Or.inl rfl)]
      rw [d1, Bool.toNat_true] at hd
      rw [Bool.not_true, Bool.toNat_false]
      omega
    · by_cases hv2 : v = r.2
      · subst hv2
        rw [flip_self, flip_ne _ _ _ (Ne.symm h12), d2, ite_one (Or.inr rfl)]
        rw [d2, Bool.toNat_true] at hd
        rw [Bool.not_true, Bool.toNat_false]
        omega
      · rw [flip_ne _ _ _ hv2, flip_ne _ _ _ hv1, ite_zero (by omega)]
        omega

theorem pm_remove2 {n : Nat} {E : List Edge} (hE : Simple n E) {D : Nat → Bool} {M : List Edge}
    (hM : IsPM n E D M) {p : Edge} (hp : p ∈ M) {a b : Nat} (h : p = (a, b) ∨ p = (b, a)) :
    IsPM n E (flip (flip D a) b) (M.erase p) := by
  rcases h with h | h
  · have := pm_remove hE hM hp
    rw [h] at this ⊢
    exact this
  · have := pm_remove hE hM hp
    rw [h] at this ⊢
    rw [flip_comm]
    exact this

theorem pm_add2 {n : Nat} {E : List Edge} (hE : Simple n E) {D : Nat → Bool} {M : List Edge}
    (hM : IsPM n E D M) {r : Edge} (hr : r ∈ E) {a b : Nat} (h : r = (a, b) ∨ r = (b, a))
    (da : D a = true) (db : D b = true) : IsPM n E (flip (flip D a) b) (r :: M) := by
  rcases h with h | h
  · subst h
    exact pm_add hE hM hr da db
  · subst h
    rw [flip_comm]
    exact pm_add hE hM hr db da

theorem ends_lt {n : Nat} {E : List Edge} (hE : Simple n E) {p : Edge} (hp : p ∈ E) {a b : Nat}
    (h : p = (a, b) ∨ p = (b, a)) : a < n ∧ b < n ∧ a ≠ b := by
  obtain ⟨h1, h2, h12⟩ := hE p hp
  rcases h with h | h <;> subst h
  · exact ⟨h1, h2, h12⟩
  · exact ⟨h2, h1, Ne.symm h12⟩

theorem ends_inc {p : Edge} {a b : Nat} (h : p = (a, b) ∨ p = (b, a)) :
    (p.1 = a ∨ p.2 = a) ∧ (p.1 = b ∨ p.2 = b) ∧ ∀ v, (p.1 = v ∨ p.2 = v) → v = a ∨ v = b := by
  rcases h with h | h <;> subst h
  · exact ⟨Or.inl rfl, Or.inr rfl, fun v hv => by simp only at hv; omega⟩
  · exact ⟨Or.inr rfl, Or.inl rfl, fun v hv => by simp only at hv; omega⟩

/-- The edges of `M` that are not edges of `M'`. -/
def extra (M M' : List Edge) : Nat := M.countP (fun p => decide (p ∉ M'))

theorem extra_erase (M M' : List Edge) (p : Edge) (hp : p ∈ M) (hp' : p ∉ M') :
    extra (M.erase p) M' + 1 = extra M M' := by
  unfold extra
  rw [(List.perm_cons_erase hp).countP_eq, List.countP_cons]
  simp [hp']

theorem extra_cons (M M' : List Edge) (r : Edge) (hr : r ∈ M') :
    extra (r :: M) M' = extra M M' := by
  unfold extra
  rw [List.countP_cons]
  simp [hr]

/-- One step along the alternating path from `e`. -/
theorem exchange_step {n : Nat} {E : List Edge} (hE : Simple n E) {D' : Nat → Bool}
    {M' : List Edge} (hM' : IsPM n E D' M') {D : Nat → Bool} {M : List Edge} (hM : IsPM n E D M)
    (ih : ∀ (D₁ : Nat → Bool) (M₁ : List Edge), IsPM n E D₁ M₁ → extra M₁ M' < extra M M' →
      ∀ e, e < n → D₁ e ≠ D' e →
        ∃ f, f < n ∧ f ≠ e ∧ D₁ f ≠ D' f ∧ Feasible n E (flip (flip D₁ e) f))
    (e : Nat) (he : e < n) (hd : D e ≠ D' e) :
    ∃ f, f < n ∧ f ≠ e ∧ D f ≠ D' f ∧ Feasible n E (flip (flip D e) f) := by
  cases hDe : D e with
  | false =>
    have hD'e : D' e = true := by
      cases h : D' e
      · rw [hDe, h] at hd
        exact absurd rfl hd
      · rfl
    obtain ⟨p, hp, hpe⟩ := inc_of_cov (cov_of_false hM he hDe)
    obtain ⟨u, hu⟩ := pair_of hpe
    obtain ⟨_, hun, heu⟩ := ends_lt hE (hM.1 p hp) hu
    obtain ⟨_, hpu, _⟩ := ends_inc hu
    have hDu := bool_of_cov hM hun (cov_pos hp hpu)
    have hp' : p ∉ M' := fun h => by
      have := cov_pos h hpe
      have := cov_of_true hM' he hD'e
      omega
    have hM1 := pm_remove2 hE hM hp hu
    cases hD'u : D' u with
    | true => exact ⟨u, hun, Ne.symm heu, by rw [hDu, hD'u]; decide, ⟨_, hM1⟩⟩
    | false =>
      have hlt : extra (M.erase p) M' < extra M M' := by
        have := extra_erase M M' p hp hp'
        omega
      have hd1 : flip (flip D e) u u ≠ D' u := by
        rw [flip_self, flip_ne _ _ _ (Ne.symm heu), hDu, hD'u]
        decide
      obtain ⟨f, hf, hfu, hfd, hfF⟩ := ih _ _ hM1 hlt u hun hd1
      rw [flip_flip] at hfF
      have hfe : f ≠ e := fun h => by
        subst h
        apply hfd
        rw [flip_ne _ _ _ heu, flip_self, hDe, hD'e]
        rfl
      refine ⟨f, hf, hfe, ?_, hfF⟩
      rw [flip_ne _ _ _ hfu, flip_ne _ _ _ hfe] at hfd
      exact hfd
  | true =>
    have hD'e : D' e = false := by
      cases h : D' e
      · rfl
      · rw [hDe, h] at hd
        exact absurd rfl hd
    have hce := cov_of_true hM he hDe
    obtain ⟨r, hr, hre⟩ := inc_of_cov (cov_of_false hM' he hD'e)
    obtain ⟨u, hu⟩ := pair_of hre
    have hrE := hM'.1 r hr
    obtain ⟨_, hun, heu⟩ := ends_lt hE hrE hu
    obtain ⟨_, hru, hr_ends⟩ := ends_inc hu
    have hD'u := bool_of_cov hM' hun (cov_pos hr hru)
    cases hDu : D u with
    | true =>
      exact ⟨u, hun, Ne.symm heu, by rw [hDu, hD'u]; decide,
        ⟨_, pm_add2 hE hM hrE hu hDe hDu⟩⟩
    | false =>
      obtain ⟨q, hq, hqu⟩ := inc_of_cov (cov_of_false hM hun hDu)
      obtain ⟨w, hw⟩ := pair_of hqu
      have hqE := hM.1 q hq
      obtain ⟨_, hwn, huw⟩ := ends_lt hE hqE hw
      obtain ⟨_, hqw, hq_ends⟩ := ends_inc hw
      have hwe : w ≠ e := fun h => by
        subst h
        have := cov_pos hq hqw
        omega
      have hDw := bool_of_cov hM hwn (cov_pos hq hqw)
      have hq' : q ∉ M' := fun h => by
        have hle : cov M' u ≤ 1 := by
          have := hM'.2 u hun
          omega
        have hqr := uniq_of_cov hqu hru hle h hr
        rw [hqr] at hqw
        rcases hr_ends w hqw with h1 | h1
        · exact hwe h1
        · exact huw h1.symm
      have hM2 := pm_remove2 hE hM hq hw
      have hM3 : IsPM n E (flip (flip D e) w) (r :: M.erase q) := by
        have h4 := pm_add2 hE hM2 hrE hu
          (by rw [flip_ne _ _ _ (Ne.symm hwe), flip_ne _ _ _ heu, hDe])
          (by rw [flip_ne _ _ _ huw, flip_self, hDu]; rfl)
        rwa [flip_comm (flip (flip D u) w) e u, flip_comm D u w, flip_flip, flip_comm D w e] at h4
      cases hD'w : D' w with
      | true => exact ⟨w, hwn, hwe, by rw [hDw, hD'w]; decide, ⟨_, hM3⟩⟩
      | false =>
        have hlt : extra (r :: M.erase q) M' < extra M M' := by
          have := extra_erase M M' q hq hq'
          rw [extra_cons _ _ r hr]
          omega
        have hd1 : flip (flip D e) w w ≠ D' w := by
          rw [flip_self, flip_ne _ _ _ hwe, hDw, hD'w]
          decide
        obtain ⟨f, hf, hfw, hfd, hfF⟩ := ih _ _ hM3 hlt w hwn hd1
        rw [flip_flip] at hfF
        have hfe : f ≠ e := fun h => by
          subst h
          apply hfd
          rw [flip_ne _ _ _ (Ne.symm hwe), flip_self, hDe, hD'e]
          rfl
        refine ⟨f, hf, hfe, ?_, hfF⟩
        rw [flip_ne _ _ _ hfw, flip_ne _ _ _ hfe] at hfd
        exact hfd

/-- The exchange property of a matching signature: for feasible `D, D'` and `e` in their
symmetric difference there is another `f` in it with `D Δ {e, f}` feasible. -/
theorem exchange {n : Nat} {E : List Edge} (hE : Simple n E) {D D' : Nat → Bool}
    (hF : Feasible n E D) (hF' : Feasible n E D') {e : Nat} (he : e < n) (hd : D e ≠ D' e) :
    ∃ f, f < n ∧ f ≠ e ∧ D f ≠ D' f ∧ Feasible n E (flip (flip D e) f) := by
  obtain ⟨M, hM⟩ := hF
  obtain ⟨M', hM'⟩ := hF'
  have key : ∀ (k : Nat) (D₁ : Nat → Bool) (M₁ : List Edge), IsPM n E D₁ M₁ →
      extra M₁ M' < k → ∀ e, e < n → D₁ e ≠ D' e →
        ∃ f, f < n ∧ f ≠ e ∧ D₁ f ≠ D' f ∧ Feasible n E (flip (flip D₁ e) f) := by
    intro k
    induction k with
    | zero => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro D₁ M₁ hM₁ hk e he hd
      exact exchange_step hE hM' hM₁ (fun D₂ M₂ hM₂ hlt => ih D₂ M₂ hM₂ (by omega)) e he hd
  exact key _ D M hM (Nat.lt_succ_self _) e he hd

/-- The sum of `f v` over `v < n`. -/
def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => tot k f + f k

theorem tot_add (f g : Nat → Nat) : ∀ n, tot n (fun v => f v + g v) = tot n f + tot n g
  | 0 => rfl
  | k + 1 => by
    simp only [tot, tot_add f g k]
    omega

theorem tot_congr (f g : Nat → Nat) : ∀ n, (∀ v, v < n → f v = g v) → tot n f = tot n g
  | 0, _ => rfl
  | k + 1, h => by
    simp only [tot]
    rw [tot_congr f g k (fun v hv => h v (by omega)), h k (by omega)]

theorem tot_one : ∀ n, tot n (fun _ => 1) = n
  | 0 => rfl
  | k + 1 => by simp only [tot, tot_one k]

theorem tot_nil : ∀ n, tot n (cov []) = 0
  | 0 => rfl
  | k + 1 => by simp [tot, tot_nil k, cov]

theorem tot_inc (a b : Nat) (hab : a ≠ b) : ∀ n,
    tot n (fun v => if a = v ∨ b = v then 1 else 0) =
      (if a < n then 1 else 0) + (if b < n then 1 else 0)
  | 0 => by simp [tot]
  | k + 1 => by
    simp only [tot]
    rw [tot_inc a b hab k]
    repeat' split
    all_goals omega

/-- Handshake count: every edge has two endpoints below `n`. -/
theorem tot_cov (n : Nat) : ∀ (M : List Edge), (∀ p, p ∈ M → p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) →
    tot n (cov M) = 2 * M.length
  | [], _ => tot_nil n
  | p :: M, hM => by
    have h := hM p List.mem_cons_self
    have hc : cov (p :: M) = fun v => cov M v + (if p.1 = v ∨ p.2 = v then 1 else 0) :=
      funext (cov_cons p M)
    rw [hc, tot_add, tot_cov n M (fun q hq => hM q (List.mem_cons_of_mem _ hq)),
      tot_inc p.1 p.2 h.2.2 n]
    simp only [h.1, h.2.1, ↓reduceIte, List.length_cons]
    omega

/-- A perfect matching after deleting `D` has `2|M| + |D| = n`. -/
theorem pm_card {n : Nat} {E : List Edge} (hE : Simple n E) {D : Nat → Bool} {M : List Edge}
    (hM : IsPM n E D M) : 2 * M.length + tot n (fun v => (D v).toNat) = n := by
  have h1 : tot n (fun v => cov M v + (D v).toNat) = n := by
    rw [tot_congr _ (fun _ => 1) n (fun v hv => hM.2 v hv)]
    exact tot_one n
  rw [tot_add, tot_cov n M (fun p hp => hE p (hM.1 p hp))] at h1
  omega

/-- All feasible deletion sets have the parity of the number of vertices. -/
theorem feasible_parity {n : Nat} {E : List Edge} (hE : Simple n E) {D : Nat → Bool}
    (hF : Feasible n E D) : tot n (fun v => (D v).toNat) % 2 = n % 2 := by
  obtain ⟨M, hM⟩ := hF
  have := pm_card hE hM
  omega

/-! ## Signatures on the wires of a run -/

/-- The wires of the first `L` slots. -/
def wires (L : Nat) : List Wire := (List.range L).flatMap (fun i => [(i, false), (i, true)])

theorem mem_wires (L : Nat) (w : Wire) : w ∈ wires L ↔ w.1 < L := by
  obtain ⟨i, b⟩ := w
  simp only [wires, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_nil_iff, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> (subst h; exact ha)
  · intro h
    exact ⟨i, h, by cases b <;> simp⟩

/-- The terminals deleted by a wire set. -/
def deleted (L : Nat) (t : Wire → Nat) (A : Wires) (v : Nat) : Bool :=
  (wires L).any (fun w => bit A w && t w == v)

/-- The wires of the first `L` slots are distinct vertices below `n`. -/
def Terminals (n L : Nat) (t : Wire → Nat) : Prop :=
  (∀ w : Wire, w.1 < L → t w < n) ∧ ∀ w w' : Wire, w.1 < L → w'.1 < L → t w = t w' → w = w'

/-- The matching signature of a graph whose terminals are the wires of `L` slots. -/
def Signature (n : Nat) (E : List Edge) (L : Nat) (t : Wire → Nat) (A : Wires) : Prop :=
  (∀ i, L ≤ i → A i = (false, false)) ∧ Feasible n E (deleted L t A)

theorem deleted_iff (L : Nat) (t : Wire → Nat) (A : Wires) (v : Nat) :
    deleted L t A v = true ↔ ∃ w : Wire, w.1 < L ∧ bit A w = true ∧ t w = v := by
  simp only [deleted, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, mem_wires]

theorem deleted_term {n L : Nat} {t : Wire → Nat} (hT : Terminals n L t) (A : Wires) (w : Wire)
    (hw : w.1 < L) : deleted L t A (t w) = bit A w := by
  cases h : bit A w
  · cases hd : deleted L t A (t w)
    · rfl
    · obtain ⟨w', hw', h1, h2⟩ := (deleted_iff L t A (t w)).mp hd
      have := hT.2 w' w hw' hw h2
      subst this
      rw [h] at h1
      exact absurd h1 Bool.false_ne_true
  · exact (deleted_iff L t A (t w)).mpr ⟨w, hw, h, rfl⟩

theorem bit_toggle (A : Wires) (e w : Wire) :
    bit (toggle A e) w = if w = e then !bit A w else bit A w := by
  obtain ⟨i, b⟩ := w
  obtain ⟨j, c⟩ := e
  by_cases h : i = j
  · subst h
    cases b <;> cases c <;> simp [bit, toggle]
  · have h' : (i, b) ≠ (j, c) := fun hh => h (Prod.mk.inj hh).1
    simp only [h', ↓reduceIte, bit, toggle, h]

theorem deleted_toggle {n L : Nat} {t : Wire → Nat} (hT : Terminals n L t) (A : Wires) (e : Wire)
    (he : e.1 < L) : deleted L t (toggle A e) = flip (deleted L t A) (t e) := by
  funext v
  by_cases hv : v = t e
  · subst hv
    rw [flip_self, deleted_term hT _ e he, deleted_term hT _ e he, bit_toggle]
    simp only [↓reduceIte]
  · rw [flip_ne _ _ _ hv]
    unfold deleted
    congr 1
    funext w
    by_cases hw : t w = v
    · have hwe : w ≠ e := fun h => hv (by rw [← hw, h])
      rw [bit_toggle]
      simp only [hwe, ↓reduceIte]
    · rw [beq_false_of_ne hw, Bool.and_false, Bool.and_false]

/-- Matching signatures have the exchange property. -/
theorem signature_exchange {n L : Nat} {E : List Edge} {t : Wire → Nat} (hE : Simple n E)
    (hT : Terminals n L t) : Exchange L (Signature n E L t) := by
  intro A B hA hB e he hd
  obtain ⟨f', _, hfe, hfd, hF⟩ := exchange hE hA.2 hB.2 (hT.1 e he)
    (by rw [deleted_term hT A e he, deleted_term hT B e he]; exact hd)
  have hterm : ∃ f : Wire, f.1 < L ∧ t f = f' := by
    cases h1 : deleted L t A f'
    · cases h2 : deleted L t B f'
      · rw [h1, h2] at hfd
        exact absurd rfl hfd
      · obtain ⟨w, hw, _, hw'⟩ := (deleted_iff L t B f').mp h2
        exact ⟨w, hw, hw'⟩
    · obtain ⟨w, hw, _, hw'⟩ := (deleted_iff L t A f').mp h1
      exact ⟨w, hw, hw'⟩
  obtain ⟨f, hfL, rfl⟩ := hterm
  refine ⟨f, hfL, fun h => hfe (by rw [h]), ?_, ?_, ?_⟩
  · rw [deleted_term hT A f hfL, deleted_term hT B f hfL] at hfd
    exact hfd
  · intro i hi
    rw [toggle_ne _ _ _ (by omega), toggle_ne _ _ _ (by omega)]
    exact hA.1 i hi
  · rw [deleted_toggle hT _ f hfL, deleted_toggle hT _ e he]
    exact hF

/-- Complement the wires of `C`. -/
def comp (C A : Wires) : Wires := fun i => ((A i).1 ^^ (C i).1, (A i).2 ^^ (C i).2)

theorem bit_comp (C A : Wires) (w : Wire) : bit (comp C A) w = (bit A w ^^ bit C w) := by
  obtain ⟨i, b⟩ := w
  cases b <;> rfl

theorem comp_toggle (C A : Wires) (e : Wire) : comp C (toggle A e) = toggle (comp C A) e := by
  funext i
  obtain ⟨j, c⟩ := e
  by_cases h : i = j
  · subst h
    simp only [comp, toggle, ↓reduceIte]
    cases c <;> cases (A i).1 <;> cases (A i).2 <;> cases (C i).1 <;> cases (C i).2 <;> rfl
  · simp only [comp, toggle, h, ↓reduceIte]

theorem xor_ne (a b c : Bool) : (a ^^ c) ≠ (b ^^ c) ↔ a ≠ b := by
  cases a <;> cases b <;> cases c <;> decide

/-- A fixed complement of the wires preserves the exchange property. -/
theorem exchange_comp (L : Nat) (S : Wires → Prop) (C : Wires) (hx : Exchange L S) :
    Exchange L (fun A => S (comp C A)) := by
  intro A B hA hB e he hd
  obtain ⟨f, hf, hfe, hfd, hS⟩ := hx _ _ hA hB e he
    (by rw [bit_comp, bit_comp, xor_ne]; exact hd)
  refine ⟨f, hf, hfe, ?_, ?_⟩
  · rw [bit_comp, bit_comp, xor_ne] at hfd
    exact hfd
  · show S (comp C (toggle (toggle A e) f))
    rw [comp_toggle, comp_toggle]
    exact hS

/-- The lower bound of the note for matching signatures: if the valid wire sets of a zero run on
`L` slots are exactly the union of `T` matching signatures, each with a fixed complement of the
wires, then `L ≤ T`. -/
theorem matching_bound (L T : Nat) (n : Nat → Nat) (E : Nat → List Edge) (t : Nat → Wire → Nat)
    (C : Nat → Wires) (hE : ∀ k, k < T → Simple (n k) (E k))
    (hT : ∀ k, k < T → Terminals (n k) L (t k))
    (hU : ∀ A, (∃ j, Valid L j A) ↔ ∃ k, k < T ∧ Signature (n k) (E k) L (t k) (comp (C k) A)) :
    L ≤ T :=
  union_bound L T (fun k A => Signature (n k) (E k) L (t k) (comp (C k) A)) hU
    (fun k hk => exchange_comp L _ (C k) (signature_exchange (hE k hk) (hT k hk)))

end OpenNotebook.MatchingExchange
