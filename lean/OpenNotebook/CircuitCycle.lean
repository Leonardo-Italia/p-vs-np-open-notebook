import OpenNotebook.CircuitExactOne
import OpenNotebook.InverseAlignment

set_option autoImplicit false
set_option warningAsError true

/-!
# From a verifier circuit to one cycle of distinct weights (Note 04, *Black-box verifier*)

The relations of `CircuitExactOne` become an `ExactOneFormula` on `nvars C` variables. Every
variable occurs, so the verified exact-one compiler of the construction note applies.
`circuit_parsimonious` composes the two bijections: the numerical solutions of the compiled
layout correspond one to one to the witnesses, the values of the free inputs for which the circuit
outputs one. `circuit_layout` records that the layout has distinct weights and at most
`308 (4 + |C| + 3g + p) + 7` bit positions for a circuit with `|C|` signals, `g` gates and `p`
pinned inputs.

`closing_block` checks the arithmetic of the closing block of the fixed-topology completion.
-/

namespace OpenNotebook.CircuitCompile

open OpenNotebook

theorem nvars_pos (C : Circuit) : 0 < nvars C := by unfold nvars; omega

/-- A variable index as an element of `Fin (nvars C)`. -/
def toVar (C : Circuit) (v : Nat) : Fin (nvars C) := ⟨v % nvars C, Nat.mod_lt _ (nvars_pos C)⟩

/-- The relations as an exact-one formula. -/
def exactOne (C : Circuit) (xs : List Bool) (out : Nat) : ExactOneFormula (nvars C) :=
  (formula C xs out).map fun c => (toVar C c.1, toVar C c.2.1, toVar C c.2.2)

/-- An assignment of the formula as a function on all indices. -/
def extend (C : Circuit) (a : Fin (nvars C) → Bool) (v : Nat) : Bool :=
  if h : v < nvars C then a ⟨v, h⟩ else false

theorem extend_toVar (C : Circuit) (a : Fin (nvars C) → Bool) (v : Nat) (hv : v < nvars C) :
    extend C a v = a (toVar C v) := by
  unfold extend
  simp only [hv, ↓reduceDIte]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hv).symm

theorem length_exactOne (C : Circuit) (xs : List Bool) (out : Nat) :
    (exactOne C xs out).length = 4 + C.size + 3 * C.gates.length + xs.length := by
  rw [exactOne, List.length_map, length_formula]

theorem exactOne_ne_nil (C : Circuit) (xs : List Bool) (out : Nat) : exactOne C xs out ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_exactOne] at this
  simp at this

theorem exactOne_getElem (C : Circuit) (xs : List Bool) (out : Nat) (i : Nat)
    (hi : i < (exactOne C xs out).length) :
    (exactOne C xs out)[i] = (toVar C ((formula C xs out)[i]'(by simpa [exactOne] using hi)).1,
      toVar C ((formula C xs out)[i]'(by simpa [exactOne] using hi)).2.1,
      toVar C ((formula C xs out)[i]'(by simpa [exactOne] using hi)).2.2) := by
  simp [exactOne]

theorem occurrence_first (C : Circuit) (xs : List Bool) (out : Nat)
    (i : Fin (exactOne C xs out).length) :
    occurrenceVariable (exactOne C xs out) (i, .first) =
      toVar C ((formula C xs out)[i.val]'(by simpa [exactOne] using i.isLt)).1 := by
  simp only [occurrenceVariable, List.get_eq_getElem, exactOne_getElem]

theorem occurrence_second (C : Circuit) (xs : List Bool) (out : Nat)
    (i : Fin (exactOne C xs out).length) :
    occurrenceVariable (exactOne C xs out) (i, .second) =
      toVar C ((formula C xs out)[i.val]'(by simpa [exactOne] using i.isLt)).2.1 := by
  simp only [occurrenceVariable, List.get_eq_getElem, exactOne_getElem]

theorem occurrence_third (C : Circuit) (xs : List Bool) (out : Nat)
    (i : Fin (exactOne C xs out).length) :
    occurrenceVariable (exactOne C xs out) (i, .third) =
      toVar C ((formula C xs out)[i.val]'(by simpa [exactOne] using i.isLt)).2.2 := by
  simp only [occurrenceVariable, List.get_eq_getElem, exactOne_getElem]

/-- The exact-one formula is satisfied exactly when its relations hold. -/
theorem exactOne_iff (C : Circuit) (xs : List Bool) (out : Nat) (hwf : C.WellFormed)
    (hxs : xs.length ≤ C.inputs) (hout : out < C.size) (a : Fin (nvars C) → Bool) :
    ExactOneSatisfied (exactOne C xs out) a ↔ Sat (extend C a) (formula C xs out) := by
  have key : ∀ c ∈ formula C xs out, (Holds (extend C a) c ↔
      (a (toVar C c.1)).toNat + (a (toVar C c.2.1)).toNat + (a (toVar C c.2.2)).toNat = 1) := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := formula_vars C xs out hwf hxs hout c hc
    unfold Holds
    rw [extend_toVar C a _ h1, extend_toVar C a _ h2, extend_toVar C a _ h3]
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [key _ hc]
    have := h ⟨i, by simp [exactOne, hi]⟩
    rw [occurrence_first, occurrence_second, occurrence_third] at this
    exact this
  · intro h i
    have hi : i.val < (formula C xs out).length := by simpa [exactOne] using i.isLt
    have := (key _ (List.getElem_mem hi)).1 (h _ (List.getElem_mem hi))
    rw [occurrence_first, occurrence_second, occurrence_third]
    exact this

/-- Every variable occurs in the exact-one formula. -/
theorem exactOne_used (C : Circuit) (xs : List Bool) (out : Nat) :
    ∀ v, ∃ p, occurrenceVariable (exactOne C xs out) p = v := by
  intro v
  obtain ⟨c, hc, hv⟩ := formula_occurs C xs out v.val v.isLt
  obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hc
  have hi' : i < (exactOne C xs out).length := by simp [exactOne, hi]
  have hvar : ∀ w, w = v.val → toVar C w = v := fun w hw =>
    Fin.ext (by simp only [toVar, hw, Nat.mod_eq_of_lt v.isLt])
  rcases hv with h | h | h
  · refine ⟨(⟨i, hi'⟩, .first), ?_⟩
    rw [occurrence_first]
    exact hvar _ (by simp only [hci]; exact h)
  · refine ⟨(⟨i, hi'⟩, .second), ?_⟩
    rw [occurrence_second]
    exact hvar _ (by simp only [hci]; exact h)
  · refine ⟨(⟨i, hi'⟩, .third), ?_⟩
    rw [occurrence_third]
    exact hvar _ (by simp only [hci]; exact h)

/-! ## Witnesses -/

/-- The inputs: the pinned bits `xs`, then the free bits `y`. -/
def inputsOf (xs : List Bool) (y : Nat → Bool) (i : Nat) : Bool :=
  if i < xs.length then xs.getD i false else y (i - xs.length)

/-- The free bits as a function on all indices. -/
def freeBits {f : Nat} (y : Fin f → Bool) (j : Nat) : Bool :=
  if h : j < f then y ⟨j, h⟩ else false

/-- The witnesses: values of the free inputs for which the circuit outputs one. -/
abbrev Witnesses (C : Circuit) (xs : List Bool) (out : Nat) :=
  {y : Fin (C.inputs - xs.length) → Bool // value C (inputsOf xs (freeBits y)) out = true}

theorem sat_congr (C : Circuit) (xs : List Bool) (out : Nat) (hwf : C.WellFormed)
    (hxs : xs.length ≤ C.inputs) (hout : out < C.size) (σ τ : Nat → Bool)
    (h : ∀ v, v < nvars C → σ v = τ v) (hs : Sat σ (formula C xs out)) :
    Sat τ (formula C xs out) := by
  intro c hc
  obtain ⟨h1, h2, h3⟩ := formula_vars C xs out hwf hxs hout c hc
  have := hs c hc
  unfold Holds at this ⊢
  rw [← h _ h1, ← h _ h2, ← h _ h3]
  exact this

/-- The satisfying assignments of the exact-one formula correspond to the witnesses. -/
theorem witness_bijection (C : Circuit) (xs : List Bool) (out : Nat) (hwf : C.WellFormed)
    (hxs : xs.length ≤ C.inputs) (hout : out < C.size) :
    ∃ (encode : SatisfyingAssignments (exactOne C xs out) → Witnesses C xs out)
      (decode : Witnesses C xs out → SatisfyingAssignments (exactOne C xs out)),
      (∀ a, decode (encode a) = a) ∧ (∀ y, encode (decode y) = y) := by
  have hsize : C.inputs ≤ C.size := by unfold Circuit.size; omega
  -- the inputs read from an assignment
  have agree : ∀ σ : Nat → Bool, (∀ i, i < xs.length → σ (sig i) = xs.getD i false) →
      ∀ i, i < C.inputs → inputsOf xs (freeBits (f := C.inputs - xs.length)
        (fun j => σ (sig (xs.length + j.val)))) i = σ (sig i) := by
    intro σ hp i hi
    unfold inputsOf freeBits
    by_cases hip : i < xs.length
    · simp only [hip, ↓reduceIte]
      exact (hp i hip).symm
    · simp only [hip, ↓reduceIte, show i - xs.length < C.inputs - xs.length by omega,
        ↓reduceDIte]
      congr 2
      omega
  have fwd : ∀ a : SatisfyingAssignments (exactOne C xs out),
      value C (inputsOf xs (freeBits (f := C.inputs - xs.length)
        (fun j => extend C a.val (sig (xs.length + j.val))))) out = true := by
    intro a
    have hs := (exactOne_iff C xs out hwf hxs hout a.val).1 a.property
    obtain ⟨_, hp, hv⟩ := (sat_iff_canon C xs out hwf hxs hout _).1 hs
    rw [value_congr C _ _ (agree _ hp) out]
    exact hv
  have bwd : ∀ y : Witnesses C xs out,
      ExactOneSatisfied (exactOne C xs out)
        (fun v => canon C (inputsOf xs (freeBits y.val)) v.val) := by
    intro y
    rw [exactOne_iff C xs out hwf hxs hout]
    have hs := canon_sat C xs out hwf hxs hout (inputsOf xs (freeBits y.val))
      (fun i hi => by unfold inputsOf; simp only [hi, ↓reduceIte]) y.property
    refine sat_congr C xs out hwf hxs hout _ _ (fun v hv => ?_) hs
    unfold extend
    simp only [hv, ↓reduceDIte]
  refine ⟨fun a => ⟨fun j => extend C a.val (sig (xs.length + j.val)), fwd a⟩,
    fun y => ⟨fun v => canon C (inputsOf xs (freeBits y.val)) v.val, bwd y⟩, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    funext v
    have hs := (exactOne_iff C xs out hwf hxs hout a.val).1 a.property
    obtain ⟨hc, hp, _⟩ := (sat_iff_canon C xs out hwf hxs hout _).1 hs
    show canon C _ v.val = a.val v
    rw [canon_congr C _ _ (agree _ hp), ← hc v.val v.isLt]
    unfold extend
    simp only [v.isLt, ↓reduceDIte]
  · intro y
    apply Subtype.ext
    funext j
    have hj := j.isLt
    show extend C _ (sig (xs.length + j.val)) = y.val j
    unfold extend
    simp only [show sig (xs.length + j.val) < nvars C by unfold sig nvars; omega, ↓reduceDIte]
    rw [canon_sig C _ _ (by omega), value_input C _ _ (by omega)]
    unfold inputsOf freeBits
    simp only [show ¬ xs.length + j.val < xs.length by omega, ↓reduceIte,
      show xs.length + j.val - xs.length = j.val by omega, hj, ↓reduceDIte]

/-! ## The compiled cycle -/

/-- The weighted layout compiled from the circuit. -/
def circuitLayout (C : Circuit) (xs : List Bool) (out : Nat) : CarryLayout :=
  compileExactOne (exactOne C xs out) (exactOne_used C xs out)

/-- **Parsimony of the black-box compilation.** The numerical solutions of the compiled layout
correspond one to one to the witnesses. -/
theorem circuit_parsimonious (C : Circuit) (xs : List Bool) (out : Nat) (hwf : C.WellFormed)
    (hxs : xs.length ≤ C.inputs) (hout : out < C.size) :
    ∃ (encode : Witnesses C xs out → NumericalSolutions (circuitLayout C xs out))
      (decode : NumericalSolutions (circuitLayout C xs out) → Witnesses C xs out),
      (∀ y, decode (encode y) = y) ∧ (∀ ws, encode (decode ws) = ws) := by
  obtain ⟨enc, dec, _, de, ed⟩ := compileExactOne_parsimonious (exactOne C xs out)
    (exactOne_ne_nil C xs out) (exactOne_used C xs out)
  obtain ⟨e, d, de', ed'⟩ := witness_bijection C xs out hwf hxs hout
  refine ⟨fun y => enc (d y), fun ws => e (dec ws), fun y => ?_, fun ws => ?_⟩
  · show e (dec (enc (d y))) = y
    rw [de, ed']
  · show enc (d (e (dec ws))) = ws
    rw [de']
    exact ed ws

/-- The compiled layout has distinct weights, one per bit position, and its size is linear in the
circuit. -/
theorem circuit_layout (C : Circuit) (xs : List Bool) (out : Nat) :
    ((circuitLayout C xs out).edges.map positionWeight).Nodup ∧
    (circuitLayout C xs out).edges.length = (circuitLayout C xs out).bits.length ∧
    (circuitLayout C xs out).bits.length ≤
      308 * (4 + C.size + 3 * C.gates.length + xs.length) + 7 := by
  have sound := firstOccurrence_sound (exactOne C xs out) (exactOne_used C xs out)
  refine ⟨exactOneCycle_distinctWeights _ _ sound, exactOneCycle_edge_count _ _ sound, ?_⟩
  have := exactOneCycle_width_le _ _ sound
  rw [length_exactOne] at this
  exact this

/-! ## The closing block of the fixed topology -/

/-- The closing path of the fixed-topology completion has local weights `(1, 5, 12, 24, 18, 2)`
in units of `B`. With every lower position covered by at most two weights, the lower sum `low` is
at most `2 (B - 1)`. If the selected weights reach `29 B + target` with `target < B`, then exactly
the edges of weights `5` and `24` are selected and the lower sum is the lower target. -/
theorem closing_block (B low target : Nat) (e1 e2 e3 e4 e5 e6 : Bool)
    (hlow : low ≤ 2 * (B - 1)) (ht : target < B)
    (h : (e1.toNat * 1 + e2.toNat * 5 + e3.toNat * 12 + e4.toNat * 24 + e5.toNat * 18 +
      e6.toNat * 2) * B + low = 29 * B + target) :
    e1 = false ∧ e2 = true ∧ e3 = false ∧ e4 = true ∧ e5 = false ∧ e6 = false ∧ low = target := by
  generalize hH : e1.toNat * 1 + e2.toNat * 5 + e3.toNat * 12 + e4.toNat * 24 + e5.toNat * 18 +
    e6.toNat * 2 = H at h
  have hne : H ≠ 28 := by
    subst hH
    cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> cases e5 <;> cases e6 <;> decide
  have hH29 : H = 29 := by
    rcases Nat.lt_or_ge H 28 with hl | hl
    · have : H * B ≤ 27 * B := Nat.mul_le_mul_right B (by omega)
      omega
    · rcases Nat.lt_or_ge H 30 with hu | hu
      · omega
      · have : 30 * B ≤ H * B := Nat.mul_le_mul_right B hu
        omega
  subst hH29
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩ <;>
  · revert hH
    cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> cases e5 <;> cases e6 <;> decide

end OpenNotebook.CircuitCompile
