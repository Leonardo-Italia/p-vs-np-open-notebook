import OpenNotebook.RunTrees

set_option autoImplicit false
set_option warningAsError true

/-!
# The zigzag order of Note 02

The cyclic order `m, m + 1, m - 1, m + 2, …, 1, 2m` of the columns `1, …, 2m`.

`zig m j` is the `j`-th column of the order: `m - j/2` at even `j` and `m + 1 + j/2` at odd `j`.

* `zigzag_cut`: all `2m` cycle edges cross the bit cut between `m` and `m + 1`.
* `zigzag_prefix`: every prefix of the cyclic order is an interval of bit positions, so
  successively extending the prefixes gives a binary interval decomposition.

The decomposition algorithm and its running time are not formalized.
-/

namespace OpenNotebook

namespace IntervalExample

open RunTrees

/-- The `j`-th column of the zigzag order. -/
def zig (m j : Nat) : Nat := if j % 2 = 0 then m - j / 2 else m + 1 + j / 2

def zigzag (m : Nat) : List Nat := (List.range (2 * m)).map (zig m)

/-- The cycle edges, including the closing edge. -/
def cycleEdges (m : Nat) : List (Nat × Nat) :=
  (List.range (2 * m)).map (fun j => (zig m j, zig m ((j + 1) % (2 * m))))

/-- **Every cycle edge crosses the middle cut.** -/
theorem zigzag_cut (m : Nat) (hm : 1 ≤ m) :
    cut (cycleEdges m) ((List.range m).map (· + 1)) = 2 * m := by
  unfold cut cycleEdges
  rw [List.countP_map]
  rw [List.countP_eq_length.mpr, List.length_range]
  intro j hj
  rw [List.mem_range] at hj
  simp only [Function.comp, Crosses, List.mem_map, List.mem_range]
  have low : ∀ k, k < 2 * m → ((∃ a, a < m ∧ a + 1 = zig m k) ↔ k % 2 = 0) := by
    intro k hk
    unfold zig
    constructor
    · rintro ⟨a, ha, e⟩
      split at e <;> omega
    · intro h
      refine ⟨m - k / 2 - 1, by omega, ?_⟩
      simp only [h, ↓reduceIte]
      omega
  have h1 := low j hj
  have h2 := low ((j + 1) % (2 * m)) (Nat.mod_lt _ (by omega))
  have par : (j + 1) % (2 * m) % 2 = (j + 1) % 2 := by
    by_cases hj' : j + 1 = 2 * m
    · rw [hj', Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (show j + 1 < 2 * m by omega)]
  by_cases he : j % 2 = 0
  · have a := h1.mpr he
    have b : ¬ ∃ a, a < m ∧ a + 1 = zig m ((j + 1) % (2 * m)) := fun h => by
      have := h2.mp h; omega
    simp [a, b]
  · have a : ¬ ∃ a, a < m ∧ a + 1 = zig m j := fun h => he (h1.mp h)
    have b := h2.mpr (by omega)
    simp [a, b]

/-- **Every prefix is a bit interval.** The first `k ≥ 1` columns of the cyclic order are
exactly the columns `x` with `m + 1 - (k + 1) / 2 ≤ x ≤ m + k / 2`. -/
theorem zigzag_prefix (m k : Nat) (hk : 1 ≤ k) (hkm : k ≤ 2 * m) (x : Nat) :
    x ∈ (zigzag m).take k ↔ m + 1 - (k + 1) / 2 ≤ x ∧ x ≤ m + k / 2 := by
  unfold zigzag
  rw [← List.map_take, List.take_range, Nat.min_eq_left hkm, List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    unfold zig
    split <;> omega
  · intro ⟨h1, h2⟩
    by_cases hx : x ≤ m
    · refine ⟨2 * (m - x), by omega, ?_⟩
      unfold zig
      simp only [show 2 * (m - x) % 2 = 0 by omega, ↓reduceIte]
      omega
    · refine ⟨2 * (x - m - 1) + 1, by omega, ?_⟩
      unfold zig
      simp only [show (2 * (x - m - 1) + 1) % 2 = 1 by omega, Nat.one_ne_zero, ↓reduceIte]
      omega

end IntervalExample

end OpenNotebook
