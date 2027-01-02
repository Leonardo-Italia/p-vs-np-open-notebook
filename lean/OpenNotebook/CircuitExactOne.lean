set_option autoImplicit false
set_option warningAsError true

/-!
# Compiling AND/NOT circuits into exact-one relations (Note 04, *Black-box verifier*)

A circuit has `m` inputs and a list of gates; gate `k` computes signal `m + k` from earlier
signals, either `NOT a` or `a AND b`. The compilation uses the exact-one relation
`R(a, b, c) : a + b + c = 1` on Boolean variables, as in the note.

* Four constants `u, v, w, f` with `R(u, v, w)`, `R(u, w, f)`, `R(v, w, f)`; `consts_forced` proves
  that they force `u = v = f = 0` and `w = 1`.
* A complement `ā` for every signal with `R(a, ā, f)`.
* `NOT a` with output `z` is `R(a, z, f)`; `a AND b` uses fresh `u', v', w'` in
  `R(u', v', a)`, `R(w', z, ā)`, `R(v', z, b̄)`; `and_gadget` proves `z = a ∧ b` with unique
  internal values. In the Lean layout every gate owns three auxiliary variables; a `NOT` gate,
  which does not use them, pins them to zero by `R(u', v', w)` and `R(w', f, w)`.
* The first inputs are pinned to given bits and the output to one, by `R(a, f, u)` or
  `R(ā, f, u)`.

`sat_iff_canon` proves parsimony: an assignment satisfies every relation exactly when it is the
canonical assignment of its input bits, the pinned bits are the given ones, and the circuit
outputs one. So the satisfying assignments correspond to the witnesses, the values of the free
inputs with output one.
-/

namespace OpenNotebook.CircuitCompile

inductive Gate where
  | not (a : Nat)
  | and (a b : Nat)

instance : Inhabited Gate := ⟨.not 0⟩

structure Circuit where
  inputs : Nat
  gates : List Gate

/-- The number of signals: inputs and gate outputs. -/
def Circuit.size (C : Circuit) : Nat := C.inputs + C.gates.length

/-- Gate `k` reads only earlier signals. -/
def Circuit.WellFormed (C : Circuit) : Prop :=
  ∀ k, k < C.gates.length → match C.gates.getD k default with
    | .not a => a < C.inputs + k
    | .and a b => a < C.inputs + k ∧ b < C.inputs + k

/-- The value of signal `s` on the inputs `x`. -/
def value (C : Circuit) (x : Nat → Bool) (s : Nat) : Bool :=
  if s < C.inputs then x s
  else match C.gates.getD (s - C.inputs) default with
    | .not a => if _h : a < s then !value C x a else false
    | .and a b => if _h : a < s ∧ b < s then value C x a && value C x b else false
termination_by s
decreasing_by all_goals omega

theorem value_input (C : Circuit) (x : Nat → Bool) (s : Nat) (hs : s < C.inputs) :
    value C x s = x s := by
  rw [value]
  simp [hs]

theorem value_gate (C : Circuit) (x : Nat → Bool) (k : Nat) :
    value C x (C.inputs + k) = match C.gates.getD k default with
      | .not a => if a < C.inputs + k then !value C x a else false
      | .and a b => if a < C.inputs + k ∧ b < C.inputs + k then value C x a && value C x b
          else false := by
  rw [value]
  simp only [show ¬ C.inputs + k < C.inputs by omega, ↓reduceIte,
    show C.inputs + k - C.inputs = k by omega]
  cases C.gates.getD k default <;> simp

/-- The value depends only on the inputs. -/
theorem value_congr (C : Circuit) (x y : Nat → Bool) (h : ∀ i, i < C.inputs → x i = y i) :
    ∀ s, value C x s = value C y s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hs : s < C.inputs
    · rw [value_input C x s hs, value_input C y s hs, h s hs]
    · obtain ⟨k, rfl⟩ : ∃ k, s = C.inputs + k := ⟨s - C.inputs, by omega⟩
      rw [value_gate, value_gate]
      cases C.gates.getD k default with
      | not a =>
        by_cases ha : a < C.inputs + k
        · simp only [ha, ↓reduceIte, ih a ha]
        · simp [ha]
      | and a b =>
        by_cases hab : a < C.inputs + k ∧ b < C.inputs + k
        · simp only [hab, and_self, ↓reduceIte, ih a hab.1, ih b hab.2]
        · simp only [hab, ↓reduceIte]

/-! ## The relations -/

def sig (s : Nat) : Nat := 4 + 2 * s
def neg (s : Nat) : Nat := 5 + 2 * s
def aux (C : Circuit) (k j : Nat) : Nat := 4 + 2 * C.size + 3 * k + j

/-- The number of variables. -/
def nvars (C : Circuit) : Nat := 4 + 2 * C.size + 3 * C.gates.length

abbrev Clause := Nat × Nat × Nat

def gateClauses (C : Circuit) (k : Nat) : Gate → List Clause
  | .not a => [(sig a, sig (C.inputs + k), 3), (aux C k 0, aux C k 1, 2), (aux C k 2, 3, 2)]
  | .and a b => [(aux C k 0, aux C k 1, sig a), (aux C k 2, sig (C.inputs + k), neg a),
      (aux C k 1, sig (C.inputs + k), neg b)]

/-- The relations of the circuit `C`, with the first inputs pinned to `xs` and the output signal
`out` pinned to one. Variables `0, 1, 2, 3` are `u, v, w, f`. -/
def formula (C : Circuit) (xs : List Bool) (out : Nat) : List Clause :=
  [(0, 1, 2), (0, 2, 3), (1, 2, 3)] ++
  (List.range C.size).map (fun s => (sig s, neg s, 3)) ++
  (List.range C.gates.length).flatMap (fun k => gateClauses C k (C.gates.getD k default)) ++
  (List.range xs.length).map (fun i => (if xs.getD i false then sig i else neg i, 3, 0)) ++
  [(sig out, 3, 0)]

def Holds (σ : Nat → Bool) (c : Clause) : Prop :=
  (σ c.1).toNat + (σ c.2.1).toNat + (σ c.2.2).toNat = 1

def Sat (σ : Nat → Bool) (F : List Clause) : Prop := ∀ c ∈ F, Holds σ c

/-! ## Local facts -/

theorem consts_forced : ∀ u v w f : Bool, u.toNat + v.toNat + w.toNat = 1 →
    u.toNat + w.toNat + f.toNat = 1 → v.toNat + w.toNat + f.toNat = 1 →
    u = false ∧ v = false ∧ w = true ∧ f = false := by
  decide

/-- **The AND gadget.** -/
theorem and_gadget : ∀ A B u v w z : Bool, u.toNat + v.toNat + A.toNat = 1 →
    w.toNat + z.toNat + (!A).toNat = 1 → v.toNat + z.toNat + (!B).toNat = 1 →
    z = (A && B) ∧ u = (!A && !B) ∧ v = (!A && B) ∧ w = (A && !B) := by
  intro A B u v w z
  cases A <;> cases B <;> cases u <;> cases v <;> cases w <;> cases z <;> decide

theorem not_gadget : ∀ a z : Bool, a.toNat + z.toNat + (false).toNat = 1 → z = !a := by
  decide

theorem pin_gadget : ∀ a : Bool, a.toNat + (false).toNat + (false).toNat = 1 → a = true := by
  decide

theorem zero_gadget : ∀ a b : Bool, a.toNat + b.toNat + (true).toNat = 1 → a = false ∧ b = false := by
  decide

/-! ## The canonical assignment -/

/-- The auxiliary variable `j` of gate `k`. -/
def auxValue (C : Circuit) (x : Nat → Bool) (k j : Nat) : Bool :=
  match C.gates.getD k default with
  | .not _ => false
  | .and a b =>
    let A := value C x a
    let B := value C x b
    if j = 0 then (!A && !B) else if j = 1 then (!A && B) else (A && !B)

theorem auxValue_not (C : Circuit) (x : Nat → Bool) (k a : Nat)
    (hg : C.gates.getD k default = .not a) (j : Nat) : auxValue C x k j = false := by
  unfold auxValue
  rw [hg]

/-- The assignment determined by the inputs `x`. -/
def canon (C : Circuit) (x : Nat → Bool) (v : Nat) : Bool :=
  if v < 4 then v = 2
  else if v < 4 + 2 * C.size then
    (if (v - 4) % 2 = 0 then value C x ((v - 4) / 2) else !value C x ((v - 4) / 2))
  else auxValue C x ((v - 4 - 2 * C.size) / 3) ((v - 4 - 2 * C.size) % 3)

theorem canon_sig (C : Circuit) (x : Nat → Bool) (s : Nat) (hs : s < C.size) :
    canon C x (sig s) = value C x s := by
  unfold canon sig
  simp only [show ¬ 4 + 2 * s < 4 by omega, show 4 + 2 * s < 4 + 2 * C.size by omega,
    show (4 + 2 * s - 4) % 2 = 0 by omega, show (4 + 2 * s - 4) / 2 = s by omega, ↓reduceIte]

theorem canon_neg (C : Circuit) (x : Nat → Bool) (s : Nat) (hs : s < C.size) :
    canon C x (neg s) = !value C x s := by
  unfold canon neg
  simp only [show ¬ 5 + 2 * s < 4 by omega, show 5 + 2 * s < 4 + 2 * C.size by omega,
    show (5 + 2 * s - 4) % 2 = 1 by omega, show (5 + 2 * s - 4) / 2 = s by omega, ↓reduceIte]
  simp

theorem canon_aux (C : Circuit) (x : Nat → Bool) (k j : Nat) (hj : j < 3) :
    canon C x (aux C k j) = auxValue C x k j := by
  unfold canon aux
  simp only [show ¬ 4 + 2 * C.size + 3 * k + j < 4 by omega,
    show ¬ 4 + 2 * C.size + 3 * k + j < 4 + 2 * C.size by omega, ↓reduceIte,
    show (4 + 2 * C.size + 3 * k + j - 4 - 2 * C.size) / 3 = k by omega,
    show (4 + 2 * C.size + 3 * k + j - 4 - 2 * C.size) % 3 = j by omega]

/-! ## Satisfying assignments -/

section Sat

variable (C : Circuit) (xs : List Bool) (out : Nat) (σ : Nat → Bool)

theorem holds_const (h : Sat σ (formula C xs out)) :
    σ 0 = false ∧ σ 1 = false ∧ σ 2 = true ∧ σ 3 = false :=
  consts_forced _ _ _ _ (h (0, 1, 2) (by simp [formula])) (h (0, 2, 3) (by simp [formula]))
    (h (1, 2, 3) (by simp [formula]))

theorem holds_comp (h : Sat σ (formula C xs out)) (s : Nat) (hs : s < C.size) :
    Holds σ (sig s, neg s, 3) :=
  h _ (by simp only [formula, List.mem_append, List.mem_map, List.mem_range]; exact
    Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, rfl⟩))))

theorem holds_gate (h : Sat σ (formula C xs out)) (k : Nat) (hk : k < C.gates.length) :
    ∀ c ∈ gateClauses C k (C.gates.getD k default), Holds σ c := fun c hc =>
  h _ (by simp only [formula, List.mem_append, List.mem_flatMap, List.mem_range]; exact
    Or.inl (Or.inl (Or.inr ⟨k, hk, hc⟩)))

theorem holds_pin (h : Sat σ (formula C xs out)) (i : Nat) (hi : i < xs.length) :
    Holds σ (if xs.getD i false then sig i else neg i, 3, 0) :=
  h _ (by simp only [formula, List.mem_append, List.mem_map, List.mem_range]; exact
    Or.inl (Or.inr ⟨i, hi, rfl⟩))

theorem holds_out (h : Sat σ (formula C xs out)) : Holds σ (sig out, 3, 0) :=
  h (sig out, 3, 0) (by simp [formula])

theorem sat_neg (h : Sat σ (formula C xs out)) (s : Nat) (hs : s < C.size) :
    σ (neg s) = !σ (sig s) := by
  have hc := holds_comp C xs out σ h s hs
  unfold Holds at hc
  rw [(holds_const C xs out σ h).2.2.2] at hc
  exact not_gadget _ _ hc

/-- Every satisfying assignment follows the circuit. -/
theorem sat_value (hwf : C.WellFormed) (h : Sat σ (formula C xs out)) :
    ∀ s, s < C.size → σ (sig s) = value C (fun i => σ (sig i)) s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs
    by_cases hin : s < C.inputs
    · rw [value_input C _ s hin]
    · obtain ⟨k, rfl⟩ : ∃ k, s = C.inputs + k := ⟨s - C.inputs, by omega⟩
      have hk : k < C.gates.length := by unfold Circuit.size at hs; omega
      have hg := holds_gate C xs out σ h k hk
      have hw := hwf k hk
      obtain ⟨_, _, hw2, hf3⟩ := holds_const C xs out σ h
      rw [value_gate]
      revert hg hw
      cases C.gates.getD k default with
      | not a =>
        intro hg hw
        dsimp only at hw
        have c1 := hg (sig a, sig (C.inputs + k), 3) (by simp [gateClauses])
        unfold Holds at c1
        rw [hf3] at c1
        simp only [hw, ↓reduceIte, ← ih a hw (by unfold Circuit.size; omega)]
        exact not_gadget _ _ c1
      | and a b =>
        intro hg hw
        dsimp only at hw
        have c1 := hg (aux C k 0, aux C k 1, sig a) (by simp [gateClauses])
        have c2 := hg (aux C k 2, sig (C.inputs + k), neg a) (by simp [gateClauses])
        have c3 := hg (aux C k 1, sig (C.inputs + k), neg b) (by simp [gateClauses])
        unfold Holds at c1 c2 c3
        simp only at c1 c2 c3
        rw [sat_neg C xs out σ h a (by unfold Circuit.size; omega)] at c2
        rw [sat_neg C xs out σ h b (by unfold Circuit.size; omega)] at c3
        simp only [hw, and_self, ↓reduceIte, ← ih a hw.1 (by unfold Circuit.size; omega),
          ← ih b hw.2 (by unfold Circuit.size; omega)]
        exact (and_gadget _ _ _ _ _ _ c1 c2 c3).1

/-- Every satisfying assignment is the canonical assignment of its inputs. -/
theorem sat_canon (hwf : C.WellFormed) (h : Sat σ (formula C xs out)) :
    ∀ v, v < nvars C → σ v = canon C (fun i => σ (sig i)) v := by
  intro v hv
  obtain ⟨h0, h1, h2, h3⟩ := holds_const C xs out σ h
  have hval := sat_value C xs out σ hwf h
  by_cases hv4 : v < 4
  · unfold canon
    simp only [hv4, ↓reduceIte]
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]
  · by_cases hvs : v < 4 + 2 * C.size
    · obtain ⟨s, hs⟩ : ∃ s, v = sig s ∨ v = neg s := ⟨(v - 4) / 2, by unfold sig neg; omega⟩
      rcases hs with rfl | rfl
      · rw [canon_sig C _ s (by unfold sig at hvs; omega), hval s (by unfold sig at hvs; omega)]
      · rw [canon_neg C _ s (by unfold neg at hvs; omega), sat_neg C xs out σ h s
          (by unfold neg at hvs; omega), hval s (by unfold neg at hvs; omega)]
    · obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 3 ∧ v = aux C k j :=
        ⟨(v - 4 - 2 * C.size) / 3, (v - 4 - 2 * C.size) % 3, by omega, by unfold aux; omega⟩
      have hk : k < C.gates.length := by unfold nvars at hv; unfold aux at hv; omega
      rw [canon_aux C _ k j hj]
      have hg := holds_gate C xs out σ h k hk
      have hw := hwf k hk
      unfold auxValue
      revert hg hw
      cases C.gates.getD k default with
      | not a =>
        intro hg _
        have c2 := hg (aux C k 0, aux C k 1, 2) (by simp [gateClauses])
        have c3 := hg (aux C k 2, 3, 2) (by simp [gateClauses])
        unfold Holds at c2 c3
        simp only [h2, h3] at c2 c3
        have e1 := zero_gadget _ _ c2
        have e2 : σ (aux C k 2) = false := by simpa using c3
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact e1.1
        · exact e1.2
        · exact e2
      | and a b =>
        intro hg hw
        dsimp only at hw
        have c1 := hg (aux C k 0, aux C k 1, sig a) (by simp [gateClauses])
        have c2 := hg (aux C k 2, sig (C.inputs + k), neg a) (by simp [gateClauses])
        have c3 := hg (aux C k 1, sig (C.inputs + k), neg b) (by simp [gateClauses])
        unfold Holds at c1 c2 c3
        simp only at c1 c2 c3
        rw [sat_neg C xs out σ h a (by unfold Circuit.size; omega)] at c2
        rw [sat_neg C xs out σ h b (by unfold Circuit.size; omega)] at c3
        have g := and_gadget _ _ _ _ _ _ c1 c2 c3
        rw [hval a (by unfold Circuit.size; omega), hval b (by unfold Circuit.size; omega)] at g
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simpa using g.2.1
        · simpa using g.2.2.1
        · simpa using g.2.2.2

/-- The pinned inputs and the output of a satisfying assignment. -/
theorem sat_pins (h : Sat σ (formula C xs out)) (hxs : xs.length ≤ C.size) :
    (∀ i, i < xs.length → σ (sig i) = xs.getD i false) ∧ σ (sig out) = true := by
  obtain ⟨_, _, _, h3⟩ := holds_const C xs out σ h
  refine ⟨fun i hi => ?_, ?_⟩
  · have hp := holds_pin C xs out σ h i hi
    unfold Holds at hp
    rw [h3] at hp
    obtain ⟨h0', _, _, _⟩ := holds_const C xs out σ h
    cases hx : xs.getD i false
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, h0'] at hp
      have := pin_gadget _ hp
      rw [sat_neg C xs out σ h i (by omega)] at this
      simpa using this
    · simp only [hx, ↓reduceIte, h0'] at hp
      exact pin_gadget _ hp
  · have ho := holds_out C xs out σ h
    unfold Holds at ho
    obtain ⟨h0', _, _, _⟩ := holds_const C xs out σ h
    rw [h3, h0'] at ho
    exact pin_gadget _ ho

end Sat

/-- The canonical assignment satisfies every relation when its pinned inputs are the given bits
and the circuit outputs one. -/
theorem canon_sat (C : Circuit) (xs : List Bool) (out : Nat) (hwf : C.WellFormed)
    (hxs : xs.length ≤ C.inputs) (hout : out < C.size) (x : Nat → Bool)
    (hx : ∀ i, i < xs.length → x i = xs.getD i false) (hv : value C x out = true) :
    Sat (canon C x) (formula C xs out) := by
  have hsize : C.inputs ≤ C.size := by unfold Circuit.size; omega
  intro c hc
  simp only [formula, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((((rfl | rfl | rfl) | ⟨s, hs, rfl⟩) | ⟨k, hk, hc⟩) | ⟨i, hi, rfl⟩) | rfl)
  · unfold Holds; simp [canon]
  · unfold Holds; simp [canon]
  · unfold Holds; simp [canon]
  · unfold Holds
    simp only
    rw [canon_sig C x s hs, canon_neg C x s hs]
    unfold canon
    cases value C x s <;> simp
  · have hw := hwf k hk
    revert hc hw
    cases hg : C.gates.getD k default with
    | not a =>
      intro hc hw
      dsimp only at hw
      simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      have e3 : canon C x 3 = false := by unfold canon; simp
      have e2 : canon C x 2 = true := by unfold canon; simp
      rcases hc with rfl | rfl | rfl <;> unfold Holds <;> simp only
      · rw [canon_sig C x a (by unfold Circuit.size; omega), canon_sig C x (C.inputs + k)
          (by unfold Circuit.size; omega), e3, value_gate, hg]
        simp only [hw, ↓reduceIte]
        cases value C x a <;> rfl
      · rw [canon_aux C x k 0 (by omega), canon_aux C x k 1 (by omega), e2,
          auxValue_not C x k a hg, auxValue_not C x k a hg]
        rfl
      · rw [canon_aux C x k 2 (by omega), e3, e2, auxValue_not C x k a hg]
        rfl
    | and a b =>
      intro hc hw
      dsimp only at hw
      simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      have hz : canon C x (sig (C.inputs + k)) = (value C x a && value C x b) := by
        rw [canon_sig C x _ (by unfold Circuit.size; omega), value_gate, hg]
        simp [hw]
      rcases hc with rfl | rfl | rfl <;> unfold Holds <;> simp only
      · rw [canon_aux C x k 0 (by omega), canon_aux C x k 1 (by omega),
          canon_sig C x a (by unfold Circuit.size; omega)]
        simp only [auxValue, hg]
        cases value C x a <;> cases value C x b <;> rfl
      · rw [canon_aux C x k 2 (by omega), hz, canon_neg C x a (by unfold Circuit.size; omega)]
        simp only [auxValue, hg]
        cases value C x a <;> cases value C x b <;> rfl
      · rw [canon_aux C x k 1 (by omega), hz, canon_neg C x b (by unfold Circuit.size; omega)]
        simp only [auxValue, hg]
        cases value C x a <;> cases value C x b <;> rfl
  · unfold Holds
    have e3 : canon C x 3 = false := by unfold canon; simp
    have e0 : canon C x 0 = false := by unfold canon; simp
    simp only [e3, e0]
    cases hb : xs.getD i false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [canon_neg C x i (by omega), value_input C x i (by omega), hx i hi, hb]
      rfl
    · simp only [↓reduceIte]
      rw [canon_sig C x i (by omega), value_input C x i (by omega), hx i hi, hb]
      rfl
  · unfold Holds
    have e3 : canon C x 3 = false := by unfold canon; simp
    have e0 : canon C x 0 = false := by unfold canon; simp
    simp only [e3, e0]
    rw [canon_sig C x out hout, hv]
    rfl

/-- The variables of the formula are below `nvars`. -/
theorem formula_vars (C : Circuit) (xs : List Bool) (out : Nat) (hwf : C.WellFormed)
    (hxs : xs.length ≤ C.inputs) (hout : out < C.size) :
    ∀ c ∈ formula C xs out, c.1 < nvars C ∧ c.2.1 < nvars C ∧ c.2.2 < nvars C := by
  have hsize : C.inputs ≤ C.size := by unfold Circuit.size; omega
  intro c hc
  simp only [formula, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  unfold nvars
  rcases hc with (((((rfl | rfl | rfl) | ⟨s, hs, rfl⟩) | ⟨k, hk, hc⟩) | ⟨i, hi, rfl⟩) | rfl)
  · dsimp only
    omega
  · dsimp only
    omega
  · dsimp only
    omega
  · simp only [sig, neg]
    omega
  · have hw := hwf k hk
    revert hc hw
    cases C.gates.getD k default with
    | not a =>
      intro hc hw
      dsimp only at hw
      simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp only [sig, aux, Circuit.size] <;> omega
    | and a b =>
      intro hc hw
      dsimp only at hw
      simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp only [sig, neg, aux, Circuit.size] <;> omega
  · simp only
    split <;> simp only [sig, neg] <;> omega
  · simp only [sig]
    omega

/-- **Parsimony.** An assignment satisfies every relation exactly when, on the variables of the
formula, it is the canonical assignment of its input bits, its pinned inputs are the given bits
and the circuit outputs one. -/
theorem sat_iff_canon (C : Circuit) (xs : List Bool) (out : Nat) (hwf : C.WellFormed)
    (hxs : xs.length ≤ C.inputs) (hout : out < C.size) (σ : Nat → Bool) :
    Sat σ (formula C xs out) ↔
      (∀ v, v < nvars C → σ v = canon C (fun i => σ (sig i)) v) ∧
      (∀ i, i < xs.length → σ (sig i) = xs.getD i false) ∧
      value C (fun i => σ (sig i)) out = true := by
  have hsize : C.inputs ≤ C.size := by unfold Circuit.size; omega
  constructor
  · intro h
    obtain ⟨hp, ho⟩ := sat_pins C xs out σ h (by omega)
    refine ⟨sat_canon C xs out σ hwf h, hp, ?_⟩
    rw [← sat_value C xs out σ hwf h out hout]
    exact ho
  · rintro ⟨hc, hp, ho⟩
    have hsat := canon_sat C xs out hwf hxs hout (fun i => σ (sig i)) hp ho
    intro c hcF
    have := hsat c hcF
    obtain ⟨h1, h2, h3⟩ := formula_vars C xs out hwf hxs hout c hcF
    unfold Holds at this ⊢
    rw [hc _ h1, hc _ h2, hc _ h3]
    exact this

/-- The canonical assignment depends only on the inputs. -/
theorem canon_congr (C : Circuit) (x y : Nat → Bool) (h : ∀ i, i < C.inputs → x i = y i) :
    canon C x = canon C y := by
  have e : value C x = value C y := funext (value_congr C x y h)
  funext v
  unfold canon auxValue
  rw [e]

/-- Every variable below `nvars` occurs in a relation. -/
theorem formula_occurs (C : Circuit) (xs : List Bool) (out : Nat) (v : Nat) (hv : v < nvars C) :
    ∃ c ∈ formula C xs out, c.1 = v ∨ c.2.1 = v ∨ c.2.2 = v := by
  have mem_gate : ∀ k, k < C.gates.length → ∀ c ∈ gateClauses C k (C.gates.getD k default),
      c ∈ formula C xs out := by
    intro k hk c hc
    simp only [formula, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨k, hk, hc⟩))
  by_cases hv4 : v < 4
  · have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨(0, 1, 2), by simp [formula], Or.inl rfl⟩
    · exact ⟨(0, 1, 2), by simp [formula], Or.inr (Or.inl rfl)⟩
    · exact ⟨(0, 1, 2), by simp [formula], Or.inr (Or.inr rfl)⟩
    · exact ⟨(0, 2, 3), by simp [formula], Or.inr (Or.inr rfl)⟩
  · by_cases hvs : v < 4 + 2 * C.size
    · have hs : (v - 4) / 2 < C.size := by omega
      have hmem : (sig ((v - 4) / 2), neg ((v - 4) / 2), 3) ∈ formula C xs out := by
        simp only [formula, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hs, rfl⟩)))
      refine ⟨_, hmem, ?_⟩
      simp only [sig, neg]
      omega
    · obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 3 ∧ v = aux C k j :=
        ⟨(v - 4 - 2 * C.size) / 3, (v - 4 - 2 * C.size) % 3, by omega, by unfold aux; omega⟩
      have hk : k < C.gates.length := by unfold nvars aux at hv; omega
      have hg := mem_gate k hk
      revert hg
      cases C.gates.getD k default with
      | not a =>
        intro hg
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact ⟨(aux C k 0, aux C k 1, 2), hg (aux C k 0, aux C k 1, 2) (by simp [gateClauses]),
            Or.inl rfl⟩
        · exact ⟨(aux C k 0, aux C k 1, 2), hg (aux C k 0, aux C k 1, 2) (by simp [gateClauses]),
            Or.inr (Or.inl rfl)⟩
        · exact ⟨(aux C k 2, 3, 2), hg (aux C k 2, 3, 2) (by simp [gateClauses]), Or.inl rfl⟩
      | and a b =>
        intro hg
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact ⟨(aux C k 0, aux C k 1, sig a),
            hg (aux C k 0, aux C k 1, sig a) (by simp [gateClauses]), Or.inl rfl⟩
        · exact ⟨(aux C k 0, aux C k 1, sig a),
            hg (aux C k 0, aux C k 1, sig a) (by simp [gateClauses]), Or.inr (Or.inl rfl)⟩
        · exact ⟨(aux C k 2, sig (C.inputs + k), neg a),
            hg (aux C k 2, sig (C.inputs + k), neg a) (by simp [gateClauses]), Or.inl rfl⟩

/-- The number of relations. -/
theorem length_formula (C : Circuit) (xs : List Bool) (out : Nat) :
    (formula C xs out).length = 4 + C.size + 3 * C.gates.length + xs.length := by
  have hg : ∀ n, ((List.range n).flatMap
      (fun k => gateClauses C k (C.gates.getD k default))).length = 3 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases C.gates.getD n default <;> simp [gateClauses] <;> omega
  simp only [formula, List.length_append, List.length_map, List.length_range, hg,
    List.length_cons, List.length_nil]
  omega

end OpenNotebook.CircuitCompile
