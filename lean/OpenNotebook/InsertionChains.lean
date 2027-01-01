import OpenNotebook.BlockInsertion

set_option autoImplicit false
set_option warningAsError true

/-!
# Repeated insertions and alternating targets

* `chain_count`: any sequence of transparent insertions, each at any edge and any gap, preserves
  the number of solutions and keeps every column an endpoint of at most two edges.
* `transparent_templates`, `pin_templates`: the four transparent blocks and the six pins of
  Notes 09 and 11 are permutations of their columns and satisfy the insertion hypotheses.
* `insertTarget_bits`: inserting the target bits of a block between the first `g` target bits
  and the rest is the target of `insert_count`.
* `insert_alternating`: an even block in the phase of its position keeps an alternating target
  alternating.
-/

namespace OpenNotebook

namespace Instances

theorem endpoints_perm {E E' : List (Nat × Nat)} (h : E.Perm E') (v : Nat) :
    (endpoints E).count v = (endpoints E').count v :=
  (h.flatMap_right _).count_eq v

/-- A sequence of transparent insertions. Each step moves some edge `(a, b)` to the front, which
does not change the count, and routes it through a transparent block at some gap. -/
inductive TransparentChain : List (Nat × Nat) → Nat → List (Nat × Nat) → Nat → Prop
  | refl (E : List (Nat × Nat)) (T : Nat) : TransparentChain E T E T
  | step (E : List (Nat × Nat)) (T : Nat) (g : Nat) (p : List Nat) (s : Bool) (a b : Nat)
      (rest : List (Nat × Nat)) (E' : List (Nat × Nat)) (T' : Nat)
      (hE : E.Perm ((a, b) :: rest)) (hT : Transparent p)
      (hp : p.Perm (List.range p.length)) (hne : p ≠ [])
      (tail : TransparentChain (insertEdges g p a b rest)
        (insertTarget g p.length (alternatingTarget s p.length) T) E' T') :
      TransparentChain E T E' T'

/-- **Repeated transparent insertions preserve the count.** -/
theorem chain_count {E : List (Nat × Nat)} {T : Nat} {E' : List (Nat × Nat)} {T' : Nat}
    (h : TransparentChain E T E' T') (hdeg : ∀ v, (endpoints E).count v ≤ 2) :
    solutionCount E' T' = solutionCount E T ∧ ∀ v, (endpoints E').count v ≤ 2 := by
  revert hdeg
  induction h with
  | refl E T => exact fun hdeg => ⟨rfl, hdeg⟩
  | step E T g p s a b rest E' T' hE hT hp hne _ ih =>
    intro hdeg
    have hdeg' : ∀ v, (endpoints ((a, b) :: rest)).count v ≤ 2 := fun v => by
      rw [← endpoints_perm hE v]
      exact hdeg v
    obtain ⟨h1, h2⟩ := ih (insert_degree g p a b rest hp hne hdeg')
    refine ⟨?_, h2⟩
    rw [h1, transparent_insert g p s a b rest T hT hp hne (lowTotal_lt g _ hdeg'),
      solutionCount_perm hE.symm]

/-! ## The templates -/

theorem templates_perm :
    evenTransparent.Perm (List.range evenTransparent.length) ∧
    oddTransparent.Perm (List.range oddTransparent.length) ∧
    planarCrossing.Perm (List.range planarCrossing.length) ∧
    bipartiteCrossing.Perm (List.range bipartiteCrossing.length) ∧
    oddAlignedPin.Perm (List.range oddAlignedPin.length) ∧
    oddOpposedPin.Perm (List.range oddOpposedPin.length) ∧
    evenAlignedPin.Perm (List.range evenAlignedPin.length) ∧
    evenOpposedPin.Perm (List.range evenOpposedPin.length) ∧
    bipartiteZeroPin.Perm (List.range bipartiteZeroPin.length) ∧
    bipartiteOnePin.Perm (List.range bipartiteOnePin.length) := by
  decide

/-- The two straight transparent blocks and the two crossings satisfy the hypotheses of
`transparent_insert` and `TransparentChain`. -/
theorem transparent_templates :
    ∀ p ∈ [evenTransparent, oddTransparent, planarCrossing, bipartiteCrossing],
      Transparent p ∧ p.Perm (List.range p.length) ∧ p ≠ [] := by
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  obtain ⟨h1, h2, h3, h4, -⟩ := templates_perm
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨evenTransparent_table, h1, by decide⟩
  · exact ⟨oddTransparent_table, h2, by decide⟩
  · exact ⟨planarCrossing_table, h3, by decide⟩
  · exact ⟨bipartiteCrossing_table, h4, by decide⟩

/-- The six pins with their carries satisfy the hypotheses of `pin_insert`. -/
theorem pin_templates :
    ∀ pk ∈ [(oddAlignedPin, false), (oddOpposedPin, true), (evenAlignedPin, false),
        (evenOpposedPin, true), (bipartiteZeroPin, false), (bipartiteOnePin, true)],
      Pin pk.1 pk.2 ∧ pk.1.Perm (List.range pk.1.length) ∧ pk.1 ≠ [] := by
  intro pk hpk
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpk
  obtain ⟨-, -, -, -, h5, h6, h7, h8, h9, h10⟩ := templates_perm
  rcases hpk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨oddAlignedPin_table, h5, by decide⟩
  · exact ⟨oddOpposedPin_table, h6, by decide⟩
  · exact ⟨evenAlignedPin_table, h7, by decide⟩
  · exact ⟨evenOpposedPin_table, h8, by decide⟩
  · exact ⟨bipartiteZeroPin_table, h9, by decide⟩
  · exact ⟨bipartiteOnePin_table, h10, by decide⟩

/-- The pin of Note 10 in the block model: in phase zero it accepts exactly `(0, l, 0, l)`. -/
theorem pinPath_block (c d l r : Bool) :
    blockCount pinPath 2730 c d l r = if d = c ∧ r = l ∧ (c == false) = true then 1 else 0 := by
  rw [blockCount_eq_fast _ (by decide)]
  revert c d l r
  decide +kernel

/-- **Inserting the pin of Note 10** keeps exactly the solutions with zero carry across the gap. -/
theorem note10_pin_insert (g a b : Nat) (rest : List (Nat × Nat)) (T : Nat)
    (hlow : lowTotal g ((a, b) :: rest) < 2 ^ (g + 1)) :
    solutionCount (insertEdges g pinPath a b rest) (insertTarget g 12 2730 T) =
      carryCount ((a, b) :: rest) T g (fun c => c == false) :=
  insert_count g pinPath 2730 (fun c => c == false) a b rest T (by decide) (by decide)
    (by decide) hlow pinPath_block

/-! ## Target bits -/

/-- **The inserted target in bits.** -/
theorem insertTarget_bits (g : Nat) (bits ub : List Bool) (hg : g ≤ bits.length) :
    insertTarget g ub.length (binaryValue ub) (binaryValue bits) =
      binaryValue (bits.take g ++ ub ++ bits.drop g) := by
  have htake : (bits.take g).length = g := by rw [List.length_take]; omega
  have hsplit : binaryValue bits = binaryValue (bits.take g) + 2 ^ g * binaryValue (bits.drop g) := by
    conv => lhs; rw [← List.take_append_drop g bits]
    rw [binaryValue_append, htake]
  have hlt : binaryValue (bits.take g) < 2 ^ g := by
    have := binaryValue_lt (bits.take g)
    rw [htake] at this
    exact this
  have hX : 0 < 2 ^ g := Nat.pow_pos (by decide)
  have hmod : binaryValue bits % 2 ^ g = binaryValue (bits.take g) := by
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hdiv : binaryValue bits / 2 ^ g = binaryValue (bits.drop g) := by
    rw [hsplit, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt hlt, Nat.zero_add]
  unfold insertTarget
  rw [hmod, hdiv, List.append_assoc, binaryValue_append, binaryValue_append, htake]

/-- The alternating bits with least significant bit `s`. -/
def altBits (s : Bool) (n : Nat) : List Bool := (List.range n).map (fun i => s ^^ (i % 2 == 1))

theorem length_altBits (s : Bool) (n : Nat) : (altBits s n).length = n := by
  simp [altBits]

theorem alternatingTarget_eq (s : Bool) (n : Nat) :
    alternatingTarget s n = binaryValue (altBits s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : alternatingTarget s (n + 1) =
        alternatingTarget s n + (s ^^ (n % 2 == 1)).toNat * 2 ^ n := by
      unfold alternatingTarget
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
    have h2 : altBits s (n + 1) = altBits s n ++ [s ^^ (n % 2 == 1)] := by
      simp [altBits, List.range_succ]
    rw [h1, h2, binaryValue_append, length_altBits, ih]
    simp only [binaryValue, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_comm]

theorem parity_split (g i : Nat) (h : g ≤ i) :
    (i % 2 == 1) = ((g % 2 == 1) ^^ ((i - g) % 2 == 1)) := by
  rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one g with h2 | h2
  · have h3 : (i - g) % 2 = 0 := by omega
    simp [h1, h2, h3]
  · have h3 : (i - g) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (i - g) % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h3 : (i - g) % 2 = 0 := by omega
    simp [h1, h2, h3]

/-- **An even block in the phase of its position keeps the target alternating.** The block at
gap `g` starts with the bit that the alternating target would have at position `g`. -/
theorem insert_alternating (s : Bool) (N g n : Nat) (hg : g ≤ N) (hn : n % 2 = 0) :
    (altBits s N).take g ++ altBits (s ^^ (g % 2 == 1)) n ++ (altBits s N).drop g =
      altBits s (N + n) := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_take, List.length_drop, length_altBits]
    omega
  · intro i h1 h2
    simp only [altBits, List.getElem_map, List.getElem_range]
    by_cases hi : i < g
    · rw [List.getElem_append_left (by
          simp only [List.length_take, List.length_map, List.length_range, List.length_append]; omega),
        List.getElem_append_left (by
          simp only [List.length_take, List.length_map, List.length_range]; omega)]
      simp [List.getElem_take]
    · by_cases hi' : i < g + n
      · rw [List.getElem_append_left (by
          simp only [List.length_take, List.length_map, List.length_range, List.length_append]; omega),
          List.getElem_append_right (by
          simp only [List.length_take, List.length_map, List.length_range]; omega)]
        simp only [List.length_take, List.length_map, List.length_range, List.getElem_map,
          List.getElem_range]
        rw [show i - min g N = i - g by omega, parity_split g i (by omega), Bool.xor_assoc]
      · rw [List.getElem_append_right (by
          simp only [List.length_take, List.length_map, List.length_range, List.length_append]; omega)]
        simp only [List.length_append, List.length_take, List.length_map, List.length_range,
          List.getElem_drop, List.getElem_map, List.getElem_range]
        have : (g + (i - (min g N + n))) % 2 = i % 2 := by omega
        rw [this]

/-! ## A concrete check -/

/-- Routing the edge `(0, 1)` of a triangle through the even transparent block at the gap `1`
keeps the single solution of the target `5`. The count is evaluated directly, independently of
`transparent_insert`. -/
theorem triangle_insert_check :
    solutionCount (insertEdges 1 evenTransparent 0 1 [(1, 2), (2, 0)])
        (insertTarget 1 8 (alternatingTarget true 8) 5) = 1 ∧
      solutionCount [(0, 1), (1, 2), (2, 0)] 5 = 1 := by
  rw [solutionCount_eq, solutionCount_eq]
  decide +kernel

end Instances

end OpenNotebook
