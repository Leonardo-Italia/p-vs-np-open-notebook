import OpenNotebook.PinFamily
import OpenNotebook.OddFibers

set_option autoImplicit false
set_option warningAsError true

/-!
# Flat selections of the pin family (Note 13)

The masks in `family_choice` are already grouped by blocks. Here the input is any list of
edge bits in cycle order. We split the list at the prescribed lengths, prove uniqueness on
the actual block indices, and index the successful words by finite binary choices.
-/

namespace OpenNotebook.PinFamily

open OpenNotebook OpenNotebook.PinBlocks

private theorem splitWord (s : List Bool) (k n : Nat) (hs : s.length = k + 1 + n) :
    ∃ (a : List Bool) (z : Bool) (t : List Bool),
      a.length = k ∧ t.length = n ∧ s = (a ++ [z]) ++ t := by
  have ha : (s.take k).length = k := by rw [List.length_take]; omega
  have ht : (s.drop k).length = n + 1 := by rw [List.length_drop]; omega
  have he := List.take_append_drop k s
  cases h : s.drop k with
  | nil => rw [h] at ht; simp at ht
  | cons z t =>
    rw [h, List.length_cons] at ht
    rw [h] at he
    exact ⟨_, z, t, ha, by omega, by simpa using he.symm⟩

/-- Every flat selection of the correct length has a block representation. -/
theorem famSel_surjective (m : Nat) (s : List Bool) (hs : s.length = 12 * m + 18) :
    ∃ (M : Nat → List Bool) (Z : Nat → Bool), Lengths m M ∧ s = famSel m M Z := by
  induction m generalizing s with
  | zero =>
    obtain ⟨a, z, t, ha, ht, he⟩ := splitWord s 17 0 hs
    have := List.eq_nil_of_length_eq_zero ht
    subst t
    exact ⟨fun _ => a, fun _ => z, ⟨by simp, ha⟩, by simpa [famSel] using he⟩
  | succ m ih =>
    obtain ⟨a, z, t, ha, ht, he⟩ := splitWord s 11 (12 * m + 18) (by omega)
    obtain ⟨M, Z, hM, hZ⟩ := ih t ht
    let M' : Nat → List Bool := fun | 0 => a | j+1 => M j
    let Z' : Nat → Bool := fun | 0 => z | j+1 => Z j
    refine ⟨M', Z', ⟨?_, hM.2⟩, ?_⟩
    · intro j hj
      cases j with
      | zero => exact ha
      | succ i => exact hM.1 i (by omega)
    · rw [he, hZ]
      rfl

theorem famSel_length (m : Nat) (M : Nat → List Bool) (Z : Nat → Bool) (hM : Lengths m M) :
    (famSel m M Z).length = 12 * m + 18 := by
  induction m generalizing M Z with
  | zero => simp [famSel, hM.2]
  | succ m ih =>
    rw [famSel, List.length_append, List.length_append, hM.1 0 (by omega),
        ih _ _ (lengths_succ m M hM)]
    simp
    omega

/-- Equality of flat selections is equality of their blocks on indices 0 through m. -/
theorem famSel_eq_iff (m : Nat) (M N : Nat → List Bool) (Z W : Nat → Bool)
    (hM : Lengths m M) (hN : Lengths m N) :
    famSel m M Z = famSel m N W ↔ ∀ j, j ≤ m → M j = N j ∧ Z j = W j := by
  induction m generalizing M N Z W with
  | zero =>
    rw [famSel, famSel]
    constructor
    · intro h j hj
      obtain ⟨ha, hz⟩ := List.append_inj h (hM.2.trans hN.2.symm)
      have : j = 0 := by omega
      subst j
      exact ⟨ha, by simpa using hz⟩
    · intro h
      rw [(h 0 (by omega)).1, (h 0 (by omega)).2]
  | succ m ih =>
    rw [famSel, famSel]
    have hl := (hM.1 0 (by omega)).trans (hN.1 0 (by omega)).symm
    have ht := ih _ _ (fun j => Z (j+1)) (fun j => W (j+1))
      (lengths_succ m M hM) (lengths_succ m N hN)
    constructor
    · intro h j hj
      obtain ⟨ha, hr⟩ := List.append_inj h (by simp [hl])
      cases j with
      | zero =>
        obtain ⟨hb, hz⟩ := List.append_inj ha hl
        exact ⟨hb, by simpa using hz⟩
      | succ j => exact ht.mp hr j (by omega)
    · intro h
      rw [(h 0 (by omega)).1, (h 0 (by omega)).2, ht.mpr (fun j hj => h (j+1) (by omega))]

def masksOf (m : Nat) (ch : Fin (m + 1) → Bool) (j : Nat) : List Bool :=
  if h : j < m then choiceB (ch ⟨j, by omega⟩) else choiceH (ch ⟨m, by omega⟩)

def flatChoice (m : Nat) (ch : Fin (m + 1) → Bool) : List Bool :=
  famSel m (masksOf m ch) (fun _ => false)

private theorem maskLengths (m : Nat) (ch : Fin (m + 1) → Bool) :
    Lengths m (masksOf m ch) := by
  constructor
  · intro j hj
    rw [masksOf, dite_eq_left hj]
    exact (show ∀ b, (choiceB b).length = 11 by decide) _
  · rw [masksOf, dite_eq_right (Nat.lt_irrefl _)]
    exact (show ∀ b, (choiceH b).length = 17 by decide) _

theorem flatChoice_injective (m : Nat) (ch d : Fin (m + 1) → Bool)
    (he : flatChoice m ch = flatChoice m d) : ch = d := by
  have eq := (famSel_eq_iff m _ _ (fun _ => false) (fun _ => false)
    (maskLengths m ch) (maskLengths m d)).mp he
  funext i
  obtain ⟨j, hj⟩ := i
  have e := (eq j (by omega)).1
  by_cases h : j < m
  · rw [masksOf, masksOf, dite_eq_left h, dite_eq_left h] at e
    exact (show ∀ x y, choiceB x = choiceB y → x = y by decide) _ _ e
  · have : j = m := by omega
    subst j
    rw [masksOf, masksOf, dite_eq_right h, dite_eq_right h] at e
    exact (show ∀ x y, choiceH x = choiceH y → x = y by decide) _ _ e

/-- Flat words meeting the numerical target correspond bijectively to the m+1 bits. -/
theorem flat_witness_iff (m : Nat) (s : List Bool) :
    (s.length = 12 * m + 18 ∧ cycleSum (famOrder m 0) s = target (12 * m + 18)) ↔
      ∃ ch : Fin (m + 1) → Bool, s = flatChoice m ch ∧
        ∀ d, s = flatChoice m d → d = ch := by
  constructor
  · rintro ⟨hl, hs⟩
    obtain ⟨M, Z, hm, rfl⟩ := famSel_surjective m s hl
    obtain ⟨f, hz, hb, hh⟩ := (family_choice m M Z hm).mp hs
    let ch : Fin (m + 1) → Bool := fun i => f i.val
    have he : famSel m M Z = flatChoice m ch := by
      apply (famSel_eq_iff m M _ Z (fun _ => false) hm (maskLengths m ch)).mpr
      intro j hj
      refine ⟨?_, hz j hj⟩
      by_cases h : j < m
      · rw [masksOf, dite_eq_left h]
        exact hb j h
      · have : j = m := by omega
        subst j
        rw [masksOf, dite_eq_right h]
        exact hh
    exact ⟨ch, he, fun d hd => flatChoice_injective m d ch (hd.symm.trans he)⟩
  · rintro ⟨ch, rfl, _⟩
    have hm := maskLengths m ch
    refine ⟨famSel_length m _ (fun _ => false) hm, ?_⟩
    apply (family_choice m _ (fun _ => false) hm).mpr
    refine ⟨fun j => if h : j ≤ m then ch ⟨j, by omega⟩ else false, fun _ _ => rfl, ?_, ?_⟩
    · intro j hj
      simp only [masksOf, dite_eq_left hj, dite_eq_left (Nat.le_of_lt hj)]
    · simp [masksOf]

/-- Count actual flat selections, with one bit per edge including the closing edge. -/
theorem flat_count (m : Nat) :
    (allBoolLists (12 * m + 18)).countP
      (fun s => decide (cycleSum (famOrder m 0) s = target (12 * m + 18))) = 2 ^ (m + 1) := by
  generalize hw : 12 * m + 18 = n
  let readBits : List Bool → Fin (m + 1) → Bool := fun l i => l.getD i.val false
  let enc : List Bool → List Bool := fun l => flatChoice m (readBits l)
  have hinj : ∀ a ∈ allBoolLists (m + 1), ∀ b ∈ allBoolLists (m + 1), enc a = enc b → a = b := by
    intro a ha b hb he
    have la := (mem_allBoolLists _ _).mp ha
    have lb := (mem_allBoolLists _ _).mp hb
    have eq := flatChoice_injective m (readBits a) (readBits b) he
    apply List.ext_getElem (la.trans lb.symm)
    intro i hia hib
    have e := congrFun eq ⟨i, by omega⟩
    simpa [readBits, List.getD_eq_getElem?_getD, hia, hib] using e
  have hn : ((allBoolLists (m + 1)).map enc).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (allBoolLists_nodup _).imp_of_mem (fun ha hb ne he => ne (hinj _ ha _ hb he))
  have hc : ((allBoolLists (m + 1)).map enc).length = 2 ^ (m + 1) := by
    rw [List.length_map, OddFibers.length_all]
  rw [List.countP_eq_length_filter, ← hc]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((allBoolLists_nodup _).filter _) hn).mpr
  intro s
  have char := flat_witness_iff m s
  rw [hw] at char
  rw [List.mem_filter, mem_allBoolLists, decide_eq_true_eq, char, List.mem_map]
  constructor
  · rintro ⟨ch, he, _⟩
    refine ⟨List.ofFn ch, (mem_allBoolLists _ _).mpr (by simp), ?_⟩
    have e : readBits (List.ofFn ch) = ch := by
      funext i
      have hi : i.val < (List.ofFn ch).length := by rw [List.length_ofFn]; exact i.isLt
      unfold readBits
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getElem_ofFn]
    exact (congrArg (flatChoice m) e).trans he.symm
  · rintro ⟨l, _, rfl⟩
    exact ⟨readBits l, rfl, fun d hd => flatChoice_injective m d _ hd.symm⟩

end OpenNotebook.PinFamily
