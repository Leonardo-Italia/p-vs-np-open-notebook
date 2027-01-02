import OpenNotebook.SwitchRelations

set_option autoImplicit false
set_option warningAsError true

/-!
# A spurious tail carry and a six-column carry pin (Note 06)

The finite certificates of the Note 06 section *A spurious tail carry and a transparent
six-column carry pin*, in the carry model of `CarryCycles`.

* `cyclic_triples`: the four cyclic triples modulo four have no exact-one assignment.
* `spurious_solution`, `spurious_degrees`, `spurious_carries`: the displayed 48-column traversal and
  selection solve the target `(0^6 1)^4 0^4 1^16`, whose value is `281470817017920`, with the
  displayed degree and carry strings.
* `spurious_boundaries`, `pinned_excludes`: of the prescribed run-boundary carries only `c₃₂`
  differs; since the carry vector of a solution is unique, no admissible carry vector with
  `c₃₂ = 0` has the degrees of this selection.
* `pin_zero`, `pin_one`: the complete solution lists of the local equation of the six-column pin
  with traversal `(1,2,5,4,0,3)`, for `U = 42` and `U = 21`.
* `pinned_counts`: the column and run counts of the pinned layout.

Not formalized: the insertion of the pin into an arbitrary instance and the bijection obtained by
collapsing the path, and the transfer of running times to Positive Exact-One 3-SAT.
-/

namespace OpenNotebook
namespace CarryPin

/-- The four cyclic triples `(xᵢ, xᵢ₊₁, xᵢ₊₂)` modulo four are not simultaneously exact-one:
summing gives `3 Σ xᵢ = 4`. -/
theorem cyclic_triples (a b c d : Bool) :
    ¬ (a.toNat + b.toNat + c.toNat = 1 ∧ b.toNat + c.toNat + d.toNat = 1 ∧
      c.toNat + d.toNat + a.toNat = 1 ∧ d.toNat + a.toNat + b.toNat = 1) := by
  rintro ⟨h1, h2, h3, h4⟩
  omega

/-! ## The spurious tail carry -/

/-- The target bits `(0^6 1)^4 0^4 1^16`, least significant first. -/
def bits48 : List Bool :=
  ((List.range 4).flatMap (fun _ => List.replicate 6 false ++ [true])) ++
    List.replicate 4 false ++ List.replicate 16 true

/-- The traversal, one anchored segment of six columns after another. -/
def order48 : List Nat :=
  [6, 1, 0, 32, 5, 33, 13, 8, 7, 34, 12, 35, 20, 15, 14, 36, 19, 37, 27, 22, 21, 38, 26, 39,
    28, 2, 40, 9, 41, 16, 29, 10, 42, 17, 43, 23, 30, 18, 44, 24, 45, 3, 31, 25, 46, 4, 47, 11]

/-- The outgoing selection bits in traversal order. -/
def sel48 : List Bool :=
  [false, true, true, true, false, false, false, true, true, false, true, false,
    false, true, true, false, true, false, false, true, true, false, true, false,
    false, true, false, true, false, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true, false, true, false, true, false]

/-- The degree string in bit order. -/
def degrees48 : List Nat :=
  [2, 1, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 1, 0,
    0, 2, 1, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- The outgoing carries `c₁, …, c₄₈`; the carry string of the text prepends `c₀ = 0`. -/
def carries48 : List Bool :=
  [true, true, true, true, true, true, false, true, true, true, true, true, true, false,
    true, true, true, true, true, true, false, true, true, true, true, true, true, false,
    false, true, true, true, true, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false]

theorem order48_perm : order48.Perm (List.range bits48.length) := by decide

theorem target_value : binaryValue bits48 = 281470817017920 := by decide

/-- The selection hits the target. -/
theorem spurious_solution : cycleSum order48 sel48 = binaryValue bits48 := by decide

/-- The degrees of the selection are the degree string. -/
theorem spurious_degrees : cycleDegrees sel48 = order48.map (fun v => degrees48.getD v 0) := by
  decide

/-- A Boolean test of admissibility. -/
def feasibleB : List Bool → Bool → List Bool → Bool
  | [], incoming, [] => !incoming
  | t :: rest, incoming, out :: carries =>
      decide (incoming.toNat ≤ t.toNat + 2 * out.toNat) &&
        decide (t.toNat + 2 * out.toNat ≤ incoming.toNat + 2) && feasibleB rest out carries
  | _, _, _ => false

theorem feasibleB_sound (bits : List Bool) (incoming : Bool) (carries : List Bool)
    (h : feasibleB bits incoming carries = true) : CarryFeasible bits incoming carries := by
  induction bits generalizing incoming carries with
  | nil =>
    cases carries with
    | nil =>
      cases incoming
      · rfl
      · exact absurd h (by decide)
    | cons _ _ => exact absurd h (by simp [feasibleB])
  | cons t rest ih =>
    cases carries with
    | nil => exact absurd h (by simp [feasibleB])
    | cons out cs =>
      simp only [feasibleB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2, ih out cs h.2⟩

/-- The carry string is admissible and requires exactly these degrees: each column satisfies the
carry equation. -/
theorem spurious_carries :
    CarryFeasible bits48 false carries48 ∧
      cycleDegrees sel48 = order48.map (requiredAt bits48 carries48) :=
  ⟨feasibleB_sound _ _ _ (by decide), by decide⟩

/-- The prescribed run-boundary carries of the passive layout: four rising zero runs of length six
followed by singleton falling one runs, a flat zero run of length four and a flat one run of
length sixteen. -/
def prescribed : List (Nat × Bool) :=
  [(0, false), (6, true), (7, false), (13, true), (14, false), (20, true), (21, false),
    (27, true), (28, false), (32, false), (48, false)]

/-- Of the prescribed boundary carries only `c₃₂` differs. -/
theorem spurious_boundaries :
    (prescribed.filter (fun kc => (false :: carries48).getD kc.1 false != kc.2)).map Prod.fst = [32] := by
  decide

/-- **Pinning `c₃₂` excludes the witness.** Every admissible carry vector requiring the degrees of
this selection has `c₃₂ = 1`. -/
theorem pinned_excludes (c : List Bool) (hc : CarryFeasible bits48 false c)
    (hdeg : cycleDegrees sel48 = order48.map (requiredAt bits48 c)) : c.getD 31 false = true := by
  have := cycleSolution_carries_unique order48 bits48 order48_perm sel48 c carries48 ⟨hc, hdeg⟩
    spurious_carries
  rw [this]
  decide

/-! ## The six-column carry pin -/

/-- The local bit positions of the six columns in traversal order. -/
def pinOrder : List Nat := [1, 2, 5, 4, 0, 3]

/-- `Σ_{j<6} (eⱼ + eⱼ₊₁) 2^{pⱼ}` for the seven path-edge bits from entrance to exit. -/
def pinSum (e : List Bool) : Nat :=
  ((List.range 6).map (fun j =>
    ((e.getD j false).toNat + (e.getD (j + 1) false).toNat) * 2 ^ (pinOrder.getD j 0))).sum

/-- The local equation `Σ = U + 64 c_out - c_in`. -/
def PinEq (U : Nat) (cin cout : Bool) (e : List Bool) : Prop :=
  pinSum e + cin.toNat = U + 64 * cout.toNat

instance (U : Nat) (cin cout : Bool) (e : List Bool) : Decidable (PinEq U cin cout e) :=
  inferInstanceAs (Decidable (_ = _))

theorem pin_zero_table : ∀ cin ∈ [false, true], ∀ cout ∈ [false, true], ∀ e ∈ allBoolLists 7,
    (PinEq 42 cin cout e ↔ cin = false ∧ cout = false ∧
      (e = [false, true, true, false, false, false, false] ∨
        e = [true, true, false, false, true, true, true])) := by
  decide +kernel

theorem pin_one_table : ∀ cin ∈ [false, true], ∀ cout ∈ [false, true], ∀ e ∈ allBoolLists 7,
    (PinEq 21 cin cout e ↔ cin = true ∧ cout = true ∧
      (e = [false, false, true, true, false, false, false] ∨
        e = [true, false, false, true, true, true, true])) := by
  decide +kernel

theorem bool_mem (b : Bool) : b ∈ [false, true] := by cases b <;> decide

/-- **Pin zero.** For `U = 42` the solutions have carries `(0,0)` and path words `0110000` and
`1100111`. -/
theorem pin_zero (cin cout : Bool) (e : List Bool) (he : e.length = 7) :
    PinEq 42 cin cout e ↔ cin = false ∧ cout = false ∧
      (e = [false, true, true, false, false, false, false] ∨
        e = [true, true, false, false, true, true, true]) :=
  pin_zero_table cin (bool_mem cin) cout (bool_mem cout) e ((mem_allBoolLists 7 e).mpr he)

/-- **Pin one.** For `U = 21` the solutions have carries `(1,1)` and path words `0011000` and
`1001111`. -/
theorem pin_one (cin cout : Bool) (e : List Bool) (he : e.length = 7) :
    PinEq 21 cin cout e ↔ cin = true ∧ cout = true ∧
      (e = [false, false, true, true, false, false, false] ∨
        e = [true, false, false, true, true, true, true]) :=
  pin_one_table cin (bool_mem cin) cout (bool_mem cout) e ((mem_allBoolLists 7 e).mpr he)

/-- The pinned layout has `6(m+h) + 6(2m+1) = 18m + 6h + 6` columns and at most
`2m + 2 + 7(2m+1) = 16m + 9` runs. -/
theorem pinned_counts (m h : Nat) :
    6 * (m + h) + 6 * (2 * m + 1) = 18 * m + 6 * h + 6 ∧
      2 * m + 2 + 7 * (2 * m + 1) = 16 * m + 9 := by
  constructor <;> omega

end CarryPin
end OpenNotebook
