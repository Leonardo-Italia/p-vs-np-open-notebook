import OpenNotebook.CnfTriples
import OpenNotebook.CircuitCycle

set_option autoImplicit false
set_option warningAsError true

/-!
# Circuits as signed CNF (Note 13, *Start of the cubic source*)

An AND/NOT circuit as in `CircuitExactOne` has its signals `0, …, size - 1` as the variables of a
signed CNF. Each gate output `z` is constrained to equal its function of its inputs:
`z = a ∧ b` by `(¬z ∨ a), (¬z ∨ b), (z ∨ ¬a ∨ ¬b)` and `z = ¬a` by the two clauses
`(z ∨ a), (¬z ∨ ¬a)`. Unit clauses pin the first inputs to given bits and require the output.

* `tseitin_parsimonious`: since all gate bits are forced by the inputs, the models correspond one
  to one to the witnesses, the values of the free inputs with output one;
* `circuit_cubic_parsimonious`: composed with the positive triples and the cubic source, the
  witnesses correspond one to one to the solutions of a cubic formula with
  `12(1 + size + 7m)` triples, `m ≤ 3g + |xs| + 1` (`tseitin_length`), in which every variable
  occurs exactly three times;
* `empty_clause`: an empty clause may be replaced by two conflicting units on a fresh variable,
  since both formulas then have no models.
-/

namespace OpenNotebook.CircuitCnf

open OpenNotebook.CnfTriples
open OpenNotebook.CubicSource (ext ext_lt cubic CubicSolutions degree length_cubic cubic_degree
  length_flatMap_const)
open OpenNotebook.CircuitCompile (Circuit Gate value value_input value_gate value_congr inputsOf
  freeBits Witnesses)

/-- The clauses that constrain the output `z` of a gate. -/
def gateCnf (z : Nat) : Gate → List (List Lit)
  | .not a => [[(z, true), (a, true)], [(z, false), (a, false)]]
  | .and a b => [[(z, false), (a, true)], [(z, false), (b, true)],
      [(z, true), (a, false), (b, false)]]

/-- The function a gate computes from the values `σ` of the signals. -/
def gateFn (σ : Nat → Bool) : Gate → Bool
  | .not a => !σ a
  | .and a b => σ a && σ b

/-- The signed CNF of the circuit `C`, with the first inputs pinned to `xs` and the output signal
`out` required. -/
def tseitin (C : Circuit) (xs : List Bool) (out : Nat) : List (List Lit) :=
  (List.range C.gates.length).flatMap (fun k => gateCnf (C.inputs + k) (C.gates.getD k default)) ++
  (List.range xs.length).map (fun i => [(i, xs.getD i false)]) ++ [[(out, true)]]

theorem unit_iff (σ : Nat → Bool) (i : Nat) (b : Bool) : ClauseSat σ [(i, b)] ↔ σ i = b := by
  unfold ClauseSat litTruth
  cases b <;> cases h : σ i <;> simp [h]

theorem lit_pos (σ : Nat → Bool) (x : Nat) : litTruth σ (x, true) = σ x := rfl

theorem lit_neg (σ : Nat → Bool) (x : Nat) : litTruth σ (x, false) = !σ x := rfl

theorem clause_two (σ : Nat → Bool) (l₁ l₂ : Lit) :
    ClauseSat σ [l₁, l₂] ↔ (litTruth σ l₁ || litTruth σ l₂) = true := by
  constructor
  · rintro ⟨l, hl, ht⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl <;> simp [ht]
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨l₁, by simp, h⟩
    · exact ⟨l₂, by simp, h⟩

theorem clause_three (σ : Nat → Bool) (l₁ l₂ l₃ : Lit) :
    ClauseSat σ [l₁, l₂, l₃] ↔ (litTruth σ l₁ || litTruth σ l₂ || litTruth σ l₃) = true := by
  constructor
  · rintro ⟨l, hl, ht⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [ht]
  · intro h
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact ⟨l₁, by simp, h⟩
    · exact ⟨l₂, by simp, h⟩
    · exact ⟨l₃, by simp, h⟩

theorem cnf_cons (σ : Nat → Bool) (c : List Lit) (Φ : List (List Lit)) :
    CnfSat σ (c :: Φ) ↔ ClauseSat σ c ∧ CnfSat σ Φ := by
  constructor
  · intro h
    exact ⟨h c (List.mem_cons_self ..), fun d hd => h d (List.mem_cons_of_mem _ hd)⟩
  · rintro ⟨h1, h2⟩ d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h1
    · exact h2 d hd

theorem cnf_nil (σ : Nat → Bool) : CnfSat σ [] ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => absurd h List.not_mem_nil⟩

theorem gateCnf_iff (σ : Nat → Bool) (z : Nat) (g : Gate) :
    CnfSat σ (gateCnf z g) ↔ σ z = gateFn σ g := by
  cases g with
  | not a =>
    simp only [gateCnf, gateFn, cnf_cons, cnf_nil, clause_two, lit_pos, lit_neg, and_true]
    cases σ z <;> cases σ a <;> decide
  | and a b =>
    simp only [gateCnf, gateFn, cnf_cons, cnf_nil, clause_two, clause_three, lit_pos, lit_neg,
      and_true]
    cases σ z <;> cases σ a <;> cases σ b <;> decide

/-- The CNF holds exactly when every gate output is its function, the pins hold and the output
is one. -/
theorem cnf_iff (C : Circuit) (xs : List Bool) (out : Nat) (σ : Nat → Bool) :
    CnfSat σ (tseitin C xs out) ↔
      (∀ k, k < C.gates.length → σ (C.inputs + k) = gateFn σ (C.gates.getD k default)) ∧
      (∀ i, i < xs.length → σ i = xs.getD i false) ∧ σ out = true := by
  constructor
  · intro h
    refine ⟨fun k hk => (gateCnf_iff _ _ _).1 (fun c hc => h c ?_), fun i hi => ?_, ?_⟩
    · simp only [tseitin, List.mem_append]
      exact Or.inl (Or.inl (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hc⟩))
    · refine (unit_iff _ _ _).1 (h _ ?_)
      simp only [tseitin, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
    · refine (unit_iff _ _ _).1 (h _ ?_)
      simp only [tseitin, List.mem_append]
      exact Or.inr (List.mem_singleton.2 rfl)
  · rintro ⟨h1, h2, h3⟩ c hc
    simp only [tseitin, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_singleton] at hc
    rcases hc with (⟨k, hk, hc⟩ | ⟨i, hi, rfl⟩) | rfl
    · exact (gateCnf_iff _ _ _).2 (h1 k hk) c hc
    · exact (unit_iff _ _ _).2 (h2 i hi)
    · exact (unit_iff _ _ _).2 h3

/-- The clauses are nonempty, have at most three literals and use the signals as variables. -/
theorem tseitin_wf (C : Circuit) (xs : List Bool) (out : Nat) (hwf : C.WellFormed)
    (hxs : xs.length ≤ C.inputs) (hout : out < C.size) :
    WellFormed C.size (tseitin C xs out) := by
  intro c hc
  simp only [tseitin, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_singleton] at hc
  unfold Circuit.size at hout ⊢
  rcases hc with (⟨k, hk, hc⟩ | ⟨i, hi, rfl⟩) | rfl
  · have hw := hwf k hk
    generalize C.gates.getD k default = gt at hw hc
    cases gt with
    | not a =>
      have ha : a < C.inputs + k := hw
      simp only [gateCnf, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl <;>
        refine ⟨List.cons_ne_nil _ _, by simp, fun l hl => ?_⟩ <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl <;>
        rcases hl with rfl | rfl <;> dsimp only <;> omega
    | and a b =>
      have hab : a < C.inputs + k ∧ b < C.inputs + k := hw
      simp only [gateCnf, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · refine ⟨List.cons_ne_nil _ _, by simp, fun l hl => ?_⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl <;> dsimp only <;> omega
      · refine ⟨List.cons_ne_nil _ _, by simp, fun l hl => ?_⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl <;> dsimp only <;> omega
      · refine ⟨List.cons_ne_nil _ _, by simp, fun l hl => ?_⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega
  · refine ⟨List.cons_ne_nil _ _, by simp, fun l hl => ?_⟩
    simp only [List.mem_singleton] at hl
    subst hl
    dsimp only
    omega
  · refine ⟨List.cons_ne_nil _ _, by simp, fun l hl => ?_⟩
    simp only [List.mem_singleton] at hl
    subst hl
    exact hout

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x, (f x).length ≤ k) : (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have := h x
    rw [Nat.mul_succ]
    omega

/-- The CNF has at most `3g + |xs| + 1` clauses. -/
theorem tseitin_length (C : Circuit) (xs : List Bool) (out : Nat) :
    (tseitin C xs out).length ≤ 3 * C.gates.length + xs.length + 1 := by
  have h := length_flatMap_le (List.range C.gates.length)
    (fun k => gateCnf (C.inputs + k) (C.gates.getD k default)) 3 (fun k => by
      cases C.gates.getD k default <;> simp [gateCnf])
  simp only [List.length_range] at h
  simp only [tseitin, List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil]
  omega

/-! ## Gate bits are forced -/

/-- An assignment in which every gate output is its function agrees with the values of the
circuit on its own inputs. -/
theorem consistent_value (C : Circuit) (hwf : C.WellFormed) (σ : Nat → Bool)
    (h : ∀ k, k < C.gates.length → σ (C.inputs + k) = gateFn σ (C.gates.getD k default)) :
    ∀ s, s < C.size → σ s = value C σ s := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs
    by_cases hin : s < C.inputs
    · rw [value_input C σ s hin]
    · obtain ⟨k, rfl⟩ : ∃ k, s = C.inputs + k := ⟨s - C.inputs, by omega⟩
      have hk : k < C.gates.length := by unfold Circuit.size at hs; omega
      have hw := hwf k hk
      rw [h k hk, value_gate]
      generalize C.gates.getD k default = gt at hw ⊢
      cases gt with
      | not a =>
        have ha : a < C.inputs + k := hw
        simp only [gateFn, ha, ↓reduceIte]
        rw [ih a ha (by omega)]
      | and a b =>
        have hab : a < C.inputs + k ∧ b < C.inputs + k := hw
        simp only [gateFn, hab, and_self, ↓reduceIte]
        rw [ih a hab.1 (by omega), ih b hab.2 (by omega)]

/-- The values of the circuit make every gate output its function. -/
theorem value_fn (C : Circuit) (hwf : C.WellFormed) (x : Nat → Bool) (k : Nat)
    (hk : k < C.gates.length) :
    value C x (C.inputs + k) = gateFn (value C x) (C.gates.getD k default) := by
  have hw := hwf k hk
  rw [value_gate]
  generalize C.gates.getD k default = gt at hw ⊢
  cases gt with
  | not a =>
    have ha : a < C.inputs + k := hw
    simp only [gateFn, ha, ↓reduceIte]
  | and a b =>
    have hab : a < C.inputs + k ∧ b < C.inputs + k := hw
    simp only [gateFn, hab, and_self, ↓reduceIte]

/-! ## Parsimony -/

/-- The free bits read from an assignment of the signals. -/
def freeOf (xs : List Bool) (σ : Nat → Bool) (j : Nat) : Bool := σ (xs.length + j)

theorem inputs_agree (C : Circuit) (xs : List Bool) (hxs : xs.length ≤ C.inputs)
    (σ : Nat → Bool) (hpin : ∀ i, i < xs.length → σ i = xs.getD i false) {f : Nat}
    (y : Fin f → Bool) (hy : ∀ j, j < f → freeBits y j = freeOf xs σ j)
    (hf : f = C.inputs - xs.length) :
    ∀ i, i < C.inputs → σ i = inputsOf xs (freeBits y) i := by
  intro i hi
  unfold inputsOf
  by_cases h : i < xs.length
  · simp only [h, ↓reduceIte]
    exact hpin i h
  · simp only [h, ↓reduceIte]
    rw [hy _ (by omega)]
    unfold freeOf
    congr 1
    omega

/-- **Parsimony of the circuit CNF.** For a well-formed circuit whose pinned bits are inputs and
whose output is a signal, restriction to the free inputs and evaluation are inverse bijections
between the models of the CNF and the witnesses. -/
theorem tseitin_parsimonious (C : Circuit) (xs : List Bool) (out : Nat) (hwf : C.WellFormed)
    (hxs : xs.length ≤ C.inputs) (hout : out < C.size) :
    ∃ (encode : Witnesses C xs out → Models C.size (tseitin C xs out))
      (decode : Models C.size (tseitin C xs out) → Witnesses C xs out),
      (∀ y, decode (encode y) = y) ∧ (∀ σ, encode (decode σ) = σ) := by
  have hwfc := tseitin_wf C xs out hwf hxs hout
  have hsize : C.inputs ≤ C.size := by unfold Circuit.size; omega
  -- evaluation satisfies the CNF
  have enc : ∀ y : Witnesses C xs out,
      CnfSat (ext (fun s : Fin C.size => value C (inputsOf xs (freeBits y.val)) s.val))
        (tseitin C xs out) := by
    intro y
    refine cnf_congr _ _ hwfc (value C (inputsOf xs (freeBits y.val))) _
      (fun s hs => by rw [ext_lt _ _ hs]) ?_
    refine (cnf_iff C xs out _).2 ⟨fun k hk => value_fn C hwf _ k hk, fun i hi => ?_, y.property⟩
    rw [value_input C _ i (by omega)]
    unfold inputsOf
    simp only [hi, ↓reduceIte]
  -- the free bits of a model form a witness
  have agree : ∀ σ : Models C.size (tseitin C xs out), ∀ i, i < C.inputs →
      ext σ.val i = inputsOf xs
        (freeBits (fun j : Fin (C.inputs - xs.length) => freeOf xs (ext σ.val) j.val)) i := by
    intro σ
    obtain ⟨-, hpin, -⟩ := (cnf_iff C xs out _).1 σ.property
    refine inputs_agree C xs hxs _ hpin _ (fun j hj => ?_) rfl
    unfold freeBits
    simp only [hj, ↓reduceDIte]
  have fixed : ∀ σ : Models C.size (tseitin C xs out), ∀ s, s < C.size →
      ext σ.val s = value C
        (inputsOf xs (freeBits (fun j : Fin (C.inputs - xs.length) => freeOf xs (ext σ.val) j.val)))
        s := by
    intro σ s hs
    obtain ⟨hg, -, -⟩ := (cnf_iff C xs out _).1 σ.property
    rw [consistent_value C hwf _ hg s hs]
    exact value_congr C _ _ (agree σ) s
  have dec : ∀ σ : Models C.size (tseitin C xs out),
      value C (inputsOf xs
        (freeBits (fun j : Fin (C.inputs - xs.length) => freeOf xs (ext σ.val) j.val))) out =
        true := by
    intro σ
    obtain ⟨-, -, ho⟩ := (cnf_iff C xs out _).1 σ.property
    rw [← fixed σ out hout]
    exact ho
  refine ⟨fun y => ⟨_, enc y⟩, fun σ => ⟨_, dec σ⟩, ?_, ?_⟩
  · intro y
    apply Subtype.ext
    funext j
    show freeOf xs (ext (fun s : Fin C.size => value C (inputsOf xs (freeBits y.val)) s.val))
      j.val = y.val j
    unfold freeOf
    rw [ext_lt _ _ (by have := j.isLt; omega)]
    show value C (inputsOf xs (freeBits y.val)) (xs.length + j.val) = y.val j
    rw [value_input C _ _ (by have := j.isLt; omega)]
    unfold inputsOf freeBits
    simp only [show ¬ xs.length + j.val < xs.length by omega, ↓reduceIte,
      show xs.length + j.val - xs.length = j.val by omega, j.isLt, ↓reduceDIte]
  · intro σ
    apply Subtype.ext
    funext s
    show value C (inputsOf xs
      (freeBits (fun j : Fin (C.inputs - xs.length) => freeOf xs (ext σ.val) j.val))) s.val =
      σ.val s
    rw [← fixed σ s.val s.isLt, ext_lt _ _ s.isLt]

/-- **From a circuit to a cubic formula.** The witnesses of a well-formed circuit correspond one
to one to the solutions of the cubic formula built from the positive translation of its CNF. -/
theorem circuit_cubic_parsimonious (C : Circuit) (xs : List Bool) (out : Nat)
    (hwf : C.WellFormed) (hxs : xs.length ≤ C.inputs) (hout : out < C.size) :
    ∃ (encode : Witnesses C xs out → CubicSolutions (positive C.size (tseitin C xs out)))
      (decode : CubicSolutions (positive C.size (tseitin C xs out)) → Witnesses C xs out),
      (∀ y, decode (encode y) = y) ∧ (∀ τ, encode (decode τ) = τ) := by
  obtain ⟨e₁, d₁, h₁, h₁'⟩ := tseitin_parsimonious C xs out hwf hxs hout
  obtain ⟨e₂, d₂, h₂, h₂'⟩ :=
    cnf_cubic_parsimonious C.size (tseitin C xs out) (tseitin_wf C xs out hwf hxs hout)
  exact ⟨fun y => e₂ (e₁ y), fun τ => d₁ (d₂ τ),
    fun y => (congrArg d₁ (h₂ (e₁ y))).trans (h₁ y),
    fun τ => (congrArg e₂ (h₁' (d₂ τ))).trans (h₂' τ)⟩

/-- The cubic formula of a circuit has `12(1 + size + 7m)` triples with `m ≤ 3g + |xs| + 1`, and
every variable occurs in exactly three slots. -/
theorem circuit_cubic_size (C : Circuit) (xs : List Bool) (out : Nat) :
    (cubic (positive C.size (tseitin C xs out))).length =
      12 * (1 + C.size + 7 * (tseitin C xs out).length) ∧
    (tseitin C xs out).length ≤ 3 * C.gates.length + xs.length + 1 ∧
    ∀ v, v < 12 * (positive C.size (tseitin C xs out)).length →
      degree (cubic (positive C.size (tseitin C xs out))) v = 3 :=
  ⟨(cnf_cubic_degree _ _).1, tseitin_length C xs out, (cnf_cubic_degree _ _).2⟩

/-! ## Empty clauses -/

/-- Replace every empty clause by two conflicting units on the fresh variable `n`. -/
def replaceEmpty (n : Nat) (Φ : List (List Lit)) : List (List Lit) :=
  Φ.flatMap fun c => if c = [] then [[(n, true)], [(n, false)]] else [c]

/-- A formula with an empty clause has no models, and neither has the formula in which its empty
clauses are replaced by two conflicting units on a fresh variable; the replacement leaves a formula
without empty clauses unchanged, and clauses that are nonempty, of at most three literals on the
variables below `n`, give a well-formed formula on `n + 1` variables. -/
theorem empty_clause (n : Nat) (Φ : List (List Lit)) :
    ([] ∈ Φ → (∀ a, ¬ CnfSat a Φ) ∧ (∀ a, ¬ CnfSat a (replaceEmpty n Φ))) ∧
    ([] ∉ Φ → replaceEmpty n Φ = Φ) ∧
    ((∀ c ∈ Φ, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < n) → WellFormed (n + 1) (replaceEmpty n Φ)) := by
  refine ⟨fun he => ⟨fun a ha => ?_, fun a ha => ?_⟩, fun hn => ?_, fun hw => ?_⟩
  · obtain ⟨l, hl, -⟩ := ha [] he
    exact List.not_mem_nil hl
  · have h1 := ha [(n, true)] (List.mem_flatMap.2 ⟨[], he, by simp⟩)
    have h2 := ha [(n, false)] (List.mem_flatMap.2 ⟨[], he, by simp⟩)
    rw [unit_iff] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  · induction Φ with
    | nil => rfl
    | cons c cs ih =>
      have hc : c ≠ [] := fun h => hn (h ▸ List.mem_cons_self ..)
      have hcs : [] ∉ cs := fun h => hn (List.mem_cons_of_mem _ h)
      have e := ih hcs
      unfold replaceEmpty at e ⊢
      simp only [List.flatMap_cons, hc, ↓reduceIte, List.singleton_append, e]
  · intro c hc
    obtain ⟨d, hd, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨hlen, hvar⟩ := hw d hd
    by_cases h : d = []
    · simp only [h, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl <;>
        refine ⟨List.cons_ne_nil _ _, by simp, fun l hl => ?_⟩ <;>
        simp only [List.mem_singleton] at hl <;> subst hl <;> dsimp only <;> omega
    · simp only [h, ↓reduceIte, List.mem_singleton] at hc
      subst hc
      exact ⟨h, hlen, fun l hl => by have := hvar l hl; omega⟩

end OpenNotebook.CircuitCnf
