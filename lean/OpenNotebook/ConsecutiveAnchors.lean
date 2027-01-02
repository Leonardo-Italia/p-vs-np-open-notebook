import OpenNotebook.TwoRunFamilies

set_option autoImplicit false
set_option warningAsError true

/-!
# The consecutive-anchor lemma (Note 06)

The lemma of the section *Consecutive anchors and a quadratic family of solutions* of Note 06, for
every cyclic degree word with entries at most two.

An anchor is a vertex of required degree zero or two; both its edge bits equal its pin, half its
degree. A word is written as anchors `a₁, …, a_r`, the anchor `a_i` preceded by `t_i` vertices of
degree one, followed by `z` vertices of degree one (`word`). Every word with entries at most two has
this form (`exists_word`).

* `ps_word`: along a path, each degree-one vertex flips the bit, and each anchor requires its pin.
* `anchor_lemma`: with at least one anchor the cycle has exactly one selection when every gap test
  passes, also across the closing edge (gap `z + t₁`), and none otherwise.
* `single_anchor`: a single anchor has the one gap `N - 1`.
* `no_anchor`: without anchors there are two selections for even `N` and none for odd `N`.
* `anchor_subsets`: the same counts for edge subsets; a word with an anchor has at most one.
-/

namespace OpenNotebook
namespace ConsecutiveAnchors

open DegreeBalance TwoRunFamilies

/-- The word with anchors `a_i`, each preceded by `t_i` degree-one vertices, and `z` degree-one
vertices after the last anchor. -/
def word : List (Nat × Nat) → Nat → List Nat
  | [], z => List.replicate z 1
  | (t, a) :: S, z => List.replicate t 1 ++ a :: word S z

/-- An anchor has required degree zero or two. -/
def IsAnchor (a : Nat) : Prop := a = 0 ∨ a = 2

/-- The gap tests from the pin `π`: each anchor's pin is the previous pin flipped once per
intervening vertex. -/
def chainOK : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | π, (t, a) :: S => decide (a / 2 = (π + t) % 2) && chainOK (a / 2) S

/-- The pin of the last anchor, or `π` without anchors. -/
def lastPin : Nat → List (Nat × Nat) → Nat
  | π, [] => π
  | _, (_, a) :: S => lastPin (a / 2) S

theorem pin_le (a : Nat) (ha : IsAnchor a) : a / 2 ≤ 1 := by
  rcases ha with rfl | rfl <;> decide

theorem lastPin_le : ∀ (π : Nat) (S : List (Nat × Nat)), π ≤ 1 → (∀ p ∈ S, IsAnchor p.2) →
    lastPin π S ≤ 1
  | _, [], h, _ => h
  | _, (_, a) :: S, _, hS =>
    lastPin_le _ S (pin_le a (hS _ List.mem_cons_self)) (fun p hp => hS p (List.mem_cons_of_mem _ hp))

/-- **Paths through anchors.** From the entering bit `x`, every degree-one vertex flips the bit and
every anchor requires its pin on both edges. -/
theorem ps_word : ∀ (S : List (Nat × Nat)) (z x y : Nat), (∀ p ∈ S, IsAnchor p.2) →
    (PathSelection (word S z) x (some y) ↔
      x ≤ 1 ∧ chainOK x S = true ∧ y = (lastPin x S + z) % 2)
  | [], z, x, y, _ => by
    rw [word, ps_flips]
    simp [chainOK, lastPin]
  | (t, a) :: S, z, x, y, hS => by
    have ha : IsAnchor a := hS (t, a) List.mem_cons_self
    have hS' : ∀ p ∈ S, IsAnchor p.2 := fun p hp => hS p (List.mem_cons_of_mem _ hp)
    rw [word, pathSelection_append]
    simp only [chainOK, lastPin, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨w, h1, h2⟩
      obtain ⟨hx, hw⟩ := (ps_flips t x w).mp h1
      obtain ⟨_, v, _, hsum, hrest⟩ := (ps_cons _ _ _ _).mp h2
      have hv : v = a / 2 := by rcases ha with rfl | rfl <;> omega
      subst hv
      have := (ps_word S z (a / 2) y hS').mp hrest
      exact ⟨hx, ⟨by rcases ha with rfl | rfl <;> omega, this.2.1⟩, this.2.2⟩
    · rintro ⟨hx, ⟨h1, h2⟩, h3⟩
      refine ⟨(x + t) % 2, (ps_flips t x _).mpr ⟨hx, rfl⟩, ?_⟩
      refine (ps_cons _ _ _ _).mpr ⟨by omega, a / 2, pin_le a ha, by rcases ha with rfl | rfl <;> omega, ?_⟩
      exact (ps_word S z (a / 2) y hS').mpr ⟨pin_le a ha, h2, h3⟩

/-- **The consecutive-anchor lemma.** With at least one anchor, the gap tests between consecutive
anchors, including the gap `z + t₁` across the closing edge, are necessary and sufficient, and a
passing word has exactly one selection: start from a pin and propagate through each gap. -/
theorem anchor_lemma (t a : Nat) (S : List (Nat × Nat)) (z : Nat)
    (hS : ∀ p ∈ (t, a) :: S, IsAnchor p.2) :
    cycleCount (word ((t, a) :: S) z) =
      if chainOK (a / 2) S = true ∧ a / 2 = (lastPin (a / 2) S + z + t) % 2 then 1 else 0 := by
  have ha : IsAnchor a := hS (t, a) List.mem_cons_self
  have hπ := pin_le a ha
  have hL := lastPin_le (a / 2) S hπ (fun p hp => hS p (List.mem_cons_of_mem _ hp))
  have key : ∀ b, PathSelection (word ((t, a) :: S) z) b (some b) ↔
      b = (a / 2 + t) % 2 ∧ (chainOK (a / 2) S = true ∧ a / 2 = (lastPin (a / 2) S + z + t) % 2) := by
    intro b
    rw [ps_word _ z b b hS]
    simp only [chainOK, lastPin, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hb, ⟨h1, h2⟩, h3⟩
      exact ⟨by omega, h2, by omega⟩
    · rintro ⟨hb, h2, h3⟩
      exact ⟨by omega, ⟨by omega, h2⟩, by omega⟩
  rw [cycleCount_eq]
  by_cases hc : chainOK (a / 2) S = true ∧ a / 2 = (lastPin (a / 2) S + z + t) % 2
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    rcases (by omega : (a / 2 + t) % 2 = 0 ∨ (a / 2 + t) % 2 = 1) with h | h
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((key 0).mpr ⟨h.symm, hc⟩)),
        ite_eq_right_of_eq_false _ _ (eq_false (fun p => by have := ((key 1).mp p).1; omega))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun p => by have := ((key 0).mp p).1; omega)),
        ite_eq_left_of_eq_true _ _ (eq_true ((key 1).mpr ⟨h.symm, hc⟩))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
      ite_eq_right_of_eq_false _ _ (eq_false (fun p => hc ((key 0).mp p).2)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun p => hc ((key 1).mp p).2))]

theorem length_word : ∀ (S : List (Nat × Nat)) (z : Nat),
    (word S z).length = (S.map (fun p => p.1 + 1)).sum + z
  | [], z => by simp [word]
  | (t, a) :: S, z => by
    rw [word, List.length_append, List.length_replicate, List.length_cons, length_word S z]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A single anchor has the one gap `N - 1`: one selection exactly when `N` is odd. -/
theorem single_anchor (t a z : Nat) (ha : IsAnchor a) :
    cycleCount (word [(t, a)] z) = if (word [(t, a)] z).length % 2 = 1 then 1 else 0 := by
  rw [anchor_lemma t a [] z (by simpa using ha), length_word]
  have hπ := pin_le a ha
  simp only [chainOK, lastPin, true_and, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  by_cases h : (t + 1 + 0 + z) % 2 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- Without anchors all vertices flip: two selections for even `N` and none for odd `N`. -/
theorem no_anchor (N : Nat) : cycleCount (List.replicate N 1) = if N % 2 = 0 then 2 else 0 := by
  rw [cycleCount_eq]
  have k : ∀ b, b ≤ 1 → (PathSelection (List.replicate N 1) b (some b) ↔ N % 2 = 0) := by
    intro b hb
    rw [ps_flips]
    omega
  by_cases h : N % 2 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((k 0 (by omega)).mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true ((k 1 (by omega)).mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun p => h ((k 0 (by omega)).mp p))),
      ite_eq_right_of_eq_false _ _ (eq_false (fun p => h ((k 1 (by omega)).mp p))),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Every word with entries at most two is a word of anchors and gaps. -/
theorem exists_word : ∀ (D : List Nat), (∀ d ∈ D, d ≤ 2) →
    ∃ S z, D = word S z ∧ ∀ p ∈ S, IsAnchor p.2
  | [], _ => ⟨[], 0, rfl, by simp⟩
  | d :: rest, hD => by
    obtain ⟨S, z, rfl, hS⟩ := exists_word rest (fun d hd => hD d (List.mem_cons_of_mem _ hd))
    have hd : d ≤ 2 := hD d List.mem_cons_self
    by_cases h1 : d = 1
    · subst h1
      cases S with
      | nil => exact ⟨[], z + 1, by simp [word, List.replicate_succ], by simp⟩
      | cons p S' =>
        obtain ⟨t, a⟩ := p
        refine ⟨(t + 1, a) :: S', z, by simp [word, List.replicate_succ], ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hS (t, a) List.mem_cons_self
        · exact hS q (List.mem_cons_of_mem _ hq)
    · refine ⟨(0, d) :: S, z, by simp [word], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · show d = 0 ∨ d = 2
        omega
      · exact hS p hp

/-- **Edge subsets.** The number of edge subsets with the degrees of a word is its cycle count, so
the lemma counts them; a word with entries at most two and at least one anchor has at most one. -/
theorem anchor_subsets (D : List Nat) (hne : D ≠ []) (hD : ∀ d ∈ D, d ≤ 2) (hA : ∃ d ∈ D, d ≠ 1) :
    (allBoolLists D.length).countP (fun sel => decide (cycleDegrees sel = D)) = cycleCount D ∧
      cycleCount D ≤ 1 := by
  refine ⟨count_degrees D hne, ?_⟩
  obtain ⟨S, z, rfl, hS⟩ := exists_word D hD
  cases S with
  | nil =>
    exfalso
    obtain ⟨d, hd, h⟩ := hA
    rw [word] at hd
    exact h (List.eq_of_mem_replicate hd)
  | cons p S' =>
    obtain ⟨t, a⟩ := p
    rw [anchor_lemma t a S' z hS]
    split <;> omega

end ConsecutiveAnchors
end OpenNotebook
