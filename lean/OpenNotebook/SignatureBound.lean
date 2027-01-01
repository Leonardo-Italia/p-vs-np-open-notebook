import OpenNotebook.MatchingRun

set_option autoImplicit false
set_option warningAsError true

/-!
# Matching signatures of a zero run (Note 01)

This module formalizes the lower bound of the Note 01 section *Source slack and a lower bound for
matching signatures of a cycle run*. The `2L` selection wires of a zero run of length `L` form `L`
slots of two wires; a wire set is a map from slots to pairs of bits. With exterior carries `0, 1`
the valid wire sets are those with one switch `j` (`Valid`): slots before `j` are empty, slot `j`
is full and every later slot holds exactly one wire (compare `MatchingRun.zero_run`).

* `Exchange L S`: the symmetric exchange property of the note. For members `A, B` of `S` and a wire
  `e` in their symmetric difference there is a different wire `f` in it with `A Δ {e, f}` in `S`.
* `one_switch`: a family of valid wire sets with the exchange property contains only one switch.
* `union_bound`: if the valid wire sets are a union of `T` families with the exchange property,
  then `L ≤ T`.
That every matching signature has the exchange property (the alternating-path argument, or even
delta-matroid exchange) and the converse construction of one signature per switch are not
formalized; the lower bound is proved for every family with the exchange property.
-/

namespace OpenNotebook.SignatureBound

open OpenNotebook OpenNotebook.MatchingRun

/-- A wire set: slot `i` holds the two bits of its wires. -/
abbrev Wires := Nat → Bool × Bool

/-- A wire: its slot and its side. -/
abbrev Wire := Nat × Bool

/-- Membership of a wire. -/
def bit (A : Wires) (e : Wire) : Bool := if e.2 then (A e.1).2 else (A e.1).1

/-- Toggle one wire. -/
def toggle (A : Wires) (e : Wire) : Wires := fun i =>
  if i = e.1 then (if e.2 then ((A i).1, !(A i).2) else (!(A i).1, (A i).2)) else A i

/-- A valid wire set of the zero run with switch `j`. -/
def Valid (L j : Nat) (A : Wires) : Prop :=
  j < L ∧ (∀ i, i < j → A i = (false, false)) ∧ A j = (true, true) ∧
    (∀ i, j < i → i < L → (A i).1 ≠ (A i).2) ∧ ∀ i, L ≤ i → A i = (false, false)

/-- The symmetric exchange property with a different second wire. -/
def Exchange (L : Nat) (S : Wires → Prop) : Prop :=
  ∀ A B, S A → S B → ∀ e : Wire, e.1 < L → bit A e ≠ bit B e →
    ∃ f : Wire, f.1 < L ∧ f ≠ e ∧ bit A f ≠ bit B f ∧ S (toggle (toggle A e) f)

theorem toggle_ne (A : Wires) (e : Wire) (i : Nat) (h : i ≠ e.1) : toggle A e i = A i := by
  simp only [toggle, h, ↓reduceIte]

theorem no_two (L : Nat) (S : Wires → Prop) (hS : ∀ A, S A → ∃ j, Valid L j A)
    (hx : Exchange L S) (A B : Wires) (hA : S A) (hB : S B) (j k : Nat) (vA : Valid L j A)
    (vB : Valid L k B) (hjk : j < k) : False := by
  obtain ⟨hjL, a0, a1, a2, _⟩ := vA
  obtain ⟨_, b0, _, _, _⟩ := vB
  have hBj := b0 j hjk
  obtain ⟨f, _, hfe, hfd, hS'⟩ := hx A B hA hB (j, false) hjL (by simp [bit, a1, hBj])
  obtain ⟨j', hj'L, c0, c1, c2, _⟩ := hS _ hS'
  rcases Nat.lt_trichotomy f.1 j with hf | hf | hf
  · apply hfd
    have h1 := a0 f.1 hf
    have h2 := b0 f.1 (by omega)
    simp only [bit, h1, h2]
  · obtain ⟨f1, f2⟩ := f
    simp only at hf
    subst hf
    have hf2 : f2 = true := by
      cases f2
      · exact absurd rfl hfe
      · rfl
    subst hf2
    have hj : toggle (toggle A (f1, false)) (f1, true) f1 = (false, false) := by
      simp [toggle, a1]
    rcases Nat.lt_trichotomy j' f1 with h | h | h
    · rw [toggle_ne _ _ _ (by simp only; omega), toggle_ne _ _ _ (by simp only; omega), a0 j' h] at c1
      simp at c1
    · subst h
      rw [hj] at c1
      simp at c1
    · rw [toggle_ne _ _ _ (by simp only; omega), toggle_ne _ _ _ (by simp only; omega)] at c1
      exact a2 j' h hj'L (by rw [c1])
  · have hj : toggle (toggle A (j, false)) f j = (false, true) := by
      rw [toggle_ne _ _ _ (by omega)]
      simp [toggle, a1]
    rcases Nat.lt_trichotomy j' j with h | h | h
    · rw [toggle_ne _ _ _ (by omega), toggle_ne _ _ _ (by simp only; omega), a0 j' h] at c1
      simp at c1
    · subst h
      rw [hj] at c1
      simp at c1
    · have := c0 j h
      rw [hj] at this
      simp at this

/-- A family of valid wire sets with the exchange property contains a single switch. -/
theorem one_switch (L : Nat) (S : Wires → Prop) (hS : ∀ A, S A → ∃ j, Valid L j A)
    (hx : Exchange L S) (A B : Wires) (hA : S A) (hB : S B) (j k : Nat) (vA : Valid L j A)
    (vB : Valid L k B) : j = k := by
  rcases Nat.lt_trichotomy j k with h | h | h
  · exact (no_two L S hS hx A B hA hB j k vA vB h).elim
  · exact h
  · exact (no_two L S hS hx B A hB hA k j vB vA h).elim

/-- The witness with switch `j`: after the switch the first wire of each slot. -/
def witness (L j : Nat) : Wires := fun i =>
  if i < j then (false, false) else if i = j then (true, true) else if i < L then (true, false)
  else (false, false)

theorem witness_valid (L j : Nat) (hj : j < L) : Valid L j (witness L j) := by
  refine ⟨hj, fun i hi => ?_, ?_, fun i h1 h2 => ?_, fun i hi => ?_⟩
  · simp only [witness, hi, ↓reduceIte]
  · simp only [witness, Nat.lt_irrefl, ↓reduceIte]
  · simp only [witness, show ¬ i < j by omega, show i ≠ j by omega, h2, ↓reduceIte]
    decide
  · simp only [witness, show ¬ i < j by omega, show i ≠ j by omega, show ¬ i < L by omega,
      ↓reduceIte]

theorem nodup_map_of_inj (f : Nat → Nat) : ∀ (l : List Nat),
    (∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hnd => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj f l
      (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hl⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    have := h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb
    subst this
    exact ha hb

/-- A union of `T` families with the exchange property equal to the valid wire sets needs
`T ≥ L`. -/
theorem union_bound (L T : Nat) (S : Nat → Wires → Prop)
    (hU : ∀ A, (∃ j, Valid L j A) ↔ ∃ t, t < T ∧ S t A)
    (hx : ∀ t, t < T → Exchange L (S t)) : L ≤ T := by
  have hch : ∀ j, j < L → ∃ t, t < T ∧ S t (witness L j) :=
    fun j hj => (hU _).mp ⟨j, witness_valid L j hj⟩
  let tf : Nat → Nat := fun j => if h : j < L then Classical.choose (hch j h) else 0
  have tf_spec : ∀ j, j < L → tf j < T ∧ S (tf j) (witness L j) := fun j hj => by
    simp only [tf, hj, ↓reduceDIte]
    exact Classical.choose_spec (hch j hj)
  have hinj : ∀ x, x ∈ List.range L → ∀ y, y ∈ List.range L → tf x = tf y → x = y := by
    intro x hxm y hym hxy
    have hx' := List.mem_range.mp hxm
    have hy' := List.mem_range.mp hym
    obtain ⟨ht, hSx⟩ := tf_spec x hx'
    obtain ⟨_, hSy⟩ := tf_spec y hy'
    rw [hxy] at hSx
    exact one_switch L (S (tf y)) (fun A hA => (hU A).mpr ⟨tf y, hxy ▸ ht, hA⟩) (hx _ (hxy ▸ ht))
      _ _ hSx hSy x y (witness_valid L x hx') (witness_valid L y hy')
  have hnd := nodup_map_of_inj tf (List.range L) hinj List.nodup_range
  have hsub : (List.range L).map tf ⊆ List.range T := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact List.mem_range.mpr (tf_spec j (List.mem_range.mp hj)).1
  have := List.Nodup.length_le_of_subset hnd hsub
  simpa using this

end OpenNotebook.SignatureBound
