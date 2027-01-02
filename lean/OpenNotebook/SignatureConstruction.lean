import OpenNotebook.MatchingExchange

set_option autoImplicit false
set_option warningAsError true

/-!
# One matching signature per switch (Note 01)

This module proves the converse half of the Note 01 bound *Source slack and a lower bound for
matching signatures of a cycle run*: for every switch `j < L` there is one graph whose matching
signature on the `2L` wires is exactly the set of valid wire sets with switch `j`. Together with
`MatchingExchange.matching_bound`, exactly `L` matching signatures are needed.

The graph for switch `j` has the terminals `2i, 2i + 1` of slot `i` (`term`). Before the switch
each terminal has a private leaf `2L + 2i`, `2L + 2i + 1`, which demands that it stays. At the
switch both terminals are isolated, which demands that both are deleted. After the switch the two
terminals share a private neighbour `common L j i`, which demands that exactly one is deleted. The
graph is the disjoint union of these slot graphs (`graph`), on `size L j = 3L + j - 1` vertices.

* `sig_iff`: the signature of `graph L j` is exactly `Valid L j`.
* `exact_union`: the valid wire sets are the union of the `L` signatures.
* `exactly_L`: `L` matching signatures suffice for an exact union, and every exact union of
  matching signatures with fixed complements has at least `L` members.
-/

namespace OpenNotebook.SignatureConstruction

open OpenNotebook.SignatureBound OpenNotebook.MatchingExchange

/-- The terminal vertex of a wire. -/
def term : Wire → Nat
  | (i, false) => 2 * i
  | (i, true) => 2 * i + 1

/-- The private neighbour of a slot after the switch. -/
def common (L j i : Nat) : Nat := 2 * L + j + i - 1

/-- The number of vertices. -/
def size (L j : Nat) : Nat := 3 * L + j - 1

/-- The edges of slot `i`. -/
def slotEdges (L j i : Nat) : List Edge :=
  if i < j then [(2 * i, 2 * L + 2 * i), (2 * i + 1, 2 * L + 2 * i + 1)]
  else if i = j then []
  else [(2 * i, common L j i), (2 * i + 1, common L j i)]

/-- The disjoint union of the slot graphs. -/
def graph (L j : Nat) : List Edge := (List.range L).flatMap (slotEdges L j)

theorem mem_graph {L j : Nat} {p : Edge} (hj : j < L) : p ∈ graph L j ↔
    (∃ i, i < j ∧ (p = (2 * i, 2 * L + 2 * i) ∨ p = (2 * i + 1, 2 * L + 2 * i + 1))) ∨
    (∃ i, j < i ∧ i < L ∧ (p = (2 * i, common L j i) ∨ p = (2 * i + 1, common L j i))) := by
  simp only [graph, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hp⟩
    unfold slotEdges at hp
    by_cases h1 : i < j
    · simp only [h1, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hp
      exact Or.inl ⟨i, h1, hp⟩
    · by_cases h2 : i = j
      · simp only [h2, Nat.lt_irrefl, ↓reduceIte, List.mem_nil_iff] at hp
      · simp only [h1, h2, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hp
        exact Or.inr ⟨i, by omega, hi, hp⟩
  · rintro (⟨i, hi, hp⟩ | ⟨i, hi, hiL, hp⟩)
    · refine ⟨i, by omega, ?_⟩
      simp only [slotEdges, hi, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false]
      exact hp
    · refine ⟨i, hiL, ?_⟩
      simp only [slotEdges, show ¬ i < j by omega, show i ≠ j by omega, ↓reduceIte,
        List.mem_cons, List.mem_nil_iff, or_false]
      exact hp

theorem graph_simple {L j : Nat} (hj : j < L) : Simple (size L j) (graph L j) := by
  intro p hp
  rcases (mem_graph hj).mp hp with ⟨i, hi, h | h⟩ | ⟨i, hi, hiL, h | h⟩ <;> subst h <;>
    simp only [size, common] <;> omega

theorem terms (n L : Nat) (hn : 2 * L ≤ n) : Terminals n L term := by
  refine ⟨fun w hw => ?_, fun w w' _ _ h => ?_⟩
  · obtain ⟨i, b⟩ := w
    cases b <;> simp only [term] at hw ⊢ <;> omega
  · obtain ⟨i, b⟩ := w
    obtain ⟨i', b'⟩ := w'
    cases b <;> cases b' <;> simp only [term] at h
    · rw [show i = i' by omega]
    · exact absurd h (by omega)
    · exact absurd h (by omega)
    · rw [show i = i' by omega]

theorem del_even (L : Nat) (A : Wires) (i : Nat) (hi : i < L) :
    deleted L term A (2 * i) = (A i).1 :=
  deleted_term (terms (2 * L) L (Nat.le_refl _)) A (i, false) hi

theorem del_odd (L : Nat) (A : Wires) (i : Nat) (hi : i < L) :
    deleted L term A (2 * i + 1) = (A i).2 :=
  deleted_term (terms (2 * L) L (Nat.le_refl _)) A (i, true) hi

theorem del_high (L : Nat) (A : Wires) (v : Nat) (hv : 2 * L ≤ v) : deleted L term A v = false := by
  cases h : deleted L term A v
  · rfl
  · obtain ⟨w, hw, _, hwv⟩ := (deleted_iff L term A v).mp h
    have := (terms (2 * L) L (Nat.le_refl _)).1 w hw
    omega

/-! ## Edges at a vertex -/

theorem leaf_partner {L j m : Nat} {p : Edge} (hj : j < L) (hp : p ∈ graph L j) (hm : m < 2 * j)
    (h : p.1 = 2 * L + m ∨ p.2 = 2 * L + m) : p.1 = m ∨ p.2 = m := by
  rcases (mem_graph hj).mp hp with ⟨i, hi, h' | h'⟩ | ⟨i, hi, hiL, h' | h'⟩ <;> subst h' <;>
    simp only [common] at h ⊢ <;> omega

theorem switch_free {L j v : Nat} {p : Edge} (hj : j < L) (hp : p ∈ graph L j)
    (hv : v = 2 * j ∨ v = 2 * j + 1) (h : p.1 = v ∨ p.2 = v) : False := by
  rcases (mem_graph hj).mp hp with ⟨i, hi, h' | h'⟩ | ⟨i, hi, hiL, h' | h'⟩ <;> subst h' <;>
    simp only [common] at h <;> omega

theorem common_at {L j i : Nat} {p : Edge} (hj : j < L) (hp : p ∈ graph L j) (hi : j < i)
    (hiL : i < L) (h : p.1 = common L j i ∨ p.2 = common L j i) :
    p = (2 * i, common L j i) ∨ p = (2 * i + 1, common L j i) := by
  rcases (mem_graph hj).mp hp with ⟨i', hi', h' | h'⟩ | ⟨i', hi', hiL', h' | h'⟩ <;> subst h' <;>
    simp only [Prod.mk.injEq, common] at h ⊢ <;> omega

theorem term_at {L j i v : Nat} {p : Edge} (hj : j < L) (hp : p ∈ graph L j) (hi : j < i)
    (hiL : i < L) (hv : v = 2 * i ∨ v = 2 * i + 1) (h : p.1 = v ∨ p.2 = v) :
    p = (v, common L j i) := by
  rcases (mem_graph hj).mp hp with ⟨i', hi', h' | h'⟩ | ⟨i', hi', hiL', h' | h'⟩ <;> subst h' <;>
    simp only [Prod.mk.injEq, common] at h ⊢ <;> omega

/-- A feasible wire set of `graph L j` is valid with switch `j`. -/
theorem valid_of_sig {L j : Nat} (hj : j < L) (A : Wires)
    (h : Signature (size L j) (graph L j) L term A) : Valid L j A := by
  obtain ⟨hhigh, M, hM⟩ := h
  have cover : ∀ v, v < size L j → deleted L term A v = false →
      ∃ p, p ∈ M ∧ p ∈ graph L j ∧ (p.1 = v ∨ p.2 = v) := by
    intro v hv hd
    obtain ⟨p, hp, hpv⟩ := inc_of_cov (cov_of_false hM hv hd)
    exact ⟨p, hp, hM.1 p hp, hpv⟩
  refine ⟨hj, fun i hi => ?_, ?_, fun i hi hiL => ?_, hhigh⟩
  · have key : ∀ m, m < 2 * j → deleted L term A m = false := by
      intro m hm
      obtain ⟨p, hp, hpE, hpx⟩ := cover (2 * L + m) (by simp only [size]; omega)
        (del_high L A _ (by omega))
      exact bool_of_cov hM (by simp only [size]; omega) (cov_pos hp (leaf_partner hj hpE hm hpx))
    have h1 := key (2 * i) (by omega)
    have h2 := key (2 * i + 1) (by omega)
    rw [del_even L A i (by omega)] at h1
    rw [del_odd L A i (by omega)] at h2
    exact Prod.ext h1 h2
  · have key : ∀ v, (v = 2 * j ∨ v = 2 * j + 1) → deleted L term A v = true := by
      intro v hv
      cases hd : deleted L term A v
      · obtain ⟨p, _, hpE, hpv⟩ := cover v (by simp only [size]; omega) hd
        exact (switch_free hj hpE hv hpv).elim
      · rfl
    have h1 := key (2 * j) (Or.inl rfl)
    have h2 := key (2 * j + 1) (Or.inr rfl)
    rw [del_even L A j hj] at h1
    rw [del_odd L A j hj] at h2
    exact Prod.ext h1 h2
  · have hc : common L j i < size L j := by simp only [common, size]; omega
    obtain ⟨p, hp, hpE, hpc⟩ := cover _ hc (del_high L A _ (by simp only [common]; omega))
    have hle : cov M (common L j i) ≤ 1 := by
      have := hM.2 _ hc
      omega
    have tedge : ∀ v, (v = 2 * i ∨ v = 2 * i + 1) → deleted L term A v = false →
        (v, common L j i) ∈ M := by
      intro v hv hd
      obtain ⟨q, hq, hqE, hqv⟩ := cover v (by simp only [size]; omega) hd
      rw [term_at hj hqE hi hiL hv hqv] at hq
      exact hq
    rw [← del_even L A i hiL, ← del_odd L A i hiL]
    rcases common_at hj hpE hi hiL hpc with h' | h'
    · subst h'
      have d0 : deleted L term A (2 * i) = false :=
        bool_of_cov hM (by simp only [size]; omega) (cov_pos hp (Or.inl rfl))
      have d1 : deleted L term A (2 * i + 1) = true := by
        cases hd : deleted L term A (2 * i + 1)
        · have hq := tedge (2 * i + 1) (Or.inr rfl) hd
          have := uniq_of_cov (p := (2 * i, common L j i)) (q := (2 * i + 1, common L j i))
            (v := common L j i) (Or.inr rfl) (Or.inr rfl) hle hp hq
          have h1 := congrArg Prod.fst this
          simp only at h1
          omega
        · rfl
      rw [d0, d1]
      decide
    · subst h'
      have d1 : deleted L term A (2 * i + 1) = false :=
        bool_of_cov hM (by simp only [size]; omega) (cov_pos hp (Or.inl rfl))
      have d0 : deleted L term A (2 * i) = true := by
        cases hd : deleted L term A (2 * i)
        · have hq := tedge (2 * i) (Or.inl rfl) hd
          have := uniq_of_cov (p := (2 * i + 1, common L j i)) (q := (2 * i, common L j i))
            (v := common L j i) (Or.inr rfl) (Or.inr rfl) hle hp hq
          have h1 := congrArg Prod.fst this
          simp only at h1
          omega
        · rfl
      rw [d0, d1]
      decide

/-! ## The matching of a valid wire set -/

/-- The matching edges of slot `i` for the wire set `A`. -/
def slotMatch (L j : Nat) (A : Wires) (i : Nat) : List Edge :=
  if i < j then slotEdges L j i
  else if i = j then []
  else if (A i).1 then [(2 * i + 1, common L j i)] else [(2 * i, common L j i)]

/-- The matching on the first `k` slots. -/
def build (L j : Nat) (A : Wires) : Nat → List Edge
  | 0 => []
  | k + 1 => slotMatch L j A k ++ build L j A k

/-- The slot of a vertex. -/
def slot (L j v : Nat) : Nat :=
  if v < 2 * L then v / 2 else if v < 2 * L + 2 * j then (v - 2 * L) / 2 else v + 1 - 2 * L - j

/-- The deletion set after the first `k` slots: later slots are still deleted. -/
def stage (L j : Nat) (A : Wires) (k v : Nat) : Bool :=
  if slot L j v < k then deleted L term A v else true

/-- Toggle a list of vertices. -/
def flips (D : Nat → Bool) : List Nat → Nat → Bool
  | [] => D
  | a :: l => flip (flips D l) a

theorem flips_out (D : Nat → Bool) (x : Nat) : ∀ (l : List Nat), x ∉ l → flips D l x = D x
  | [], _ => rfl
  | a :: l, h => by
    have hxa : x ≠ a := fun e => h (by rw [e]; exact List.mem_cons_self)
    have hxl : x ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    simp only [flips]
    rw [flip_ne _ _ _ hxa, flips_out D x l hxl]

theorem flips_in (D : Nat → Bool) (x : Nat) :
    ∀ (l : List Nat), l.Nodup → x ∈ l → flips D l x = !D x
  | [], _, h => by simp at h
  | a :: l, hnd, h => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    simp only [flips]
    by_cases hxa : x = a
    · subst hxa
      rw [flip_self, flips_out D x l ha]
    · rw [flip_ne _ _ _ hxa, flips_in D x l hl (by simpa [hxa] using h)]

theorem pm_congr {n : Nat} {E : List Edge} {D D' : Nat → Bool} {M : List Edge}
    (hM : IsPM n E D M) (h : ∀ v, v < n → D v = D' v) : IsPM n E D' M :=
  ⟨hM.1, fun v hv => by rw [← h v hv]; exact hM.2 v hv⟩

theorem slot_even (L j i : Nat) (hi : i < L) : slot L j (2 * i) = i := by
  simp only [slot]
  split <;> (try split) <;> omega

theorem slot_odd (L j i : Nat) (hi : i < L) : slot L j (2 * i + 1) = i := by
  simp only [slot]
  split <;> (try split) <;> omega

theorem slot_leaf (L j i b : Nat) (hi : i < j) (hb : b < 2) : slot L j (2 * L + 2 * i + b) = i := by
  simp only [slot]
  split <;> (try split) <;> omega

theorem slot_common (L j i : Nat) (hi : j < i) : slot L j (common L j i) = i := by
  have h1 : ¬ common L j i < 2 * L := by simp only [common]; omega
  have h2 : ¬ common L j i < 2 * L + 2 * j := by simp only [common]; omega
  simp only [slot, h1, h2, ↓reduceIte]
  simp only [common]
  omega

theorem slot_lt {L j v : Nat} (hj : j < L) (hv : v < size L j) : slot L j v < L := by
  simp only [size] at hv
  simp only [slot]
  split <;> (try split) <;> omega

theorem slot_cases {L j v k : Nat} (h : slot L j v = k) :
    (k < j ∧ (v = 2 * k ∨ v = 2 * k + 1 ∨ v = 2 * L + 2 * k ∨ v = 2 * L + 2 * k + 1)) ∨
    (k = j ∧ (v = 2 * k ∨ v = 2 * k + 1)) ∨
    (j < k ∧ (v = 2 * k ∨ v = 2 * k + 1 ∨ v = common L j k)) := by
  simp only [slot] at h
  simp only [common]
  split at h <;> (try split at h) <;> omega

theorem stage_succ (L j : Nat) (A : Wires) (k v : Nat) :
    stage L j A (k + 1) v = if slot L j v = k then deleted L term A v else stage L j A k v := by
  simp only [stage]
  by_cases h : slot L j v = k
  · simp only [h, Nat.lt_succ_self, ↓reduceIte]
  · by_cases h' : slot L j v < k
    · simp only [h, h', show slot L j v < k + 1 by omega, ↓reduceIte]
    · simp only [h, h', show ¬ slot L j v < k + 1 by omega, ↓reduceIte]

theorem stage_at {L j : Nat} (A : Wires) {k v : Nat} (h : slot L j v = k) :
    stage L j A k v = true := by
  simp only [stage, h, Nat.lt_irrefl, ↓reduceIte]

/-- The matching of the first `k` slots is a perfect matching after deleting `stage k`. -/
theorem stage_pm {L j : Nat} (hj : j < L) (A : Wires) (hA : Valid L j A) :
    ∀ k, k ≤ L → IsPM (size L j) (graph L j) (stage L j A k) (build L j A k)
  | 0, _ => ⟨fun p hp => by simp [build] at hp, fun v _ => by simp [stage, cov, build]⟩
  | k + 1, hk => by
    have ih := stage_pm hj A hA k (by omega)
    have hE := graph_simple hj
    obtain ⟨_, hbefore, hat, hafter, _⟩ := hA
    rcases Nat.lt_trichotomy k j with hkj | hkj | hkj
    · have e1 : (2 * k, 2 * L + 2 * k) ∈ graph L j :=
        (mem_graph hj).mpr (Or.inl ⟨k, hkj, Or.inl rfl⟩)
      have e2 : (2 * k + 1, 2 * L + 2 * k + 1) ∈ graph L j :=
        (mem_graph hj).mpr (Or.inl ⟨k, hkj, Or.inr rfl⟩)
      have s1 : stage L j A k (2 * k + 1) = true := stage_at A (slot_odd L j k (by omega))
      have s2 : stage L j A k (2 * L + 2 * k + 1) = true :=
        stage_at A (slot_leaf L j k 1 hkj (by omega))
      have h2 := pm_add hE ih e2 s1 s2
      have s3 : flip (flip (stage L j A k) (2 * k + 1)) (2 * L + 2 * k + 1) (2 * k) = true := by
        rw [flip_ne _ _ _ (by omega), flip_ne _ _ _ (by omega)]
        exact stage_at A (slot_even L j k (by omega))
      have s4 : flip (flip (stage L j A k) (2 * k + 1)) (2 * L + 2 * k + 1) (2 * L + 2 * k) =
          true := by
        rw [flip_ne _ _ _ (by omega), flip_ne _ _ _ (by omega)]
        exact stage_at A (slot_leaf L j k 0 hkj (by omega))
      have h3 := pm_add hE h2 e1 s3 s4
      have hb : build L j A (k + 1) =
          (2 * k, 2 * L + 2 * k) :: (2 * k + 1, 2 * L + 2 * k + 1) :: build L j A k := by
        simp only [build, slotMatch, slotEdges, hkj, ↓reduceIte, List.cons_append,
          List.nil_append]
      rw [hb]
      refine pm_congr h3 (fun v hv => ?_)
      have hnd : [2 * L + 2 * k, 2 * k, 2 * L + 2 * k + 1, 2 * k + 1].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, List.nodup_nil,
          and_true, not_or, not_false_eq_true]
        and_intros <;> omega
      change flips (stage L j A k) [2 * L + 2 * k, 2 * k, 2 * L + 2 * k + 1, 2 * k + 1] v = _
      rw [stage_succ]
      by_cases hs : slot L j v = k
      · simp only [hs, ↓reduceIte]
        have hAk := hbefore k hkj
        rcases slot_cases hs with ⟨_, hv' | hv' | hv' | hv'⟩ | ⟨h', _⟩ | ⟨h', _⟩
        · subst hv'
          rw [flips_in _ _ _ hnd (by simp), stage_at A hs, del_even L A k (by omega), hAk]
          rfl
        · subst hv'
          rw [flips_in _ _ _ hnd (by simp), stage_at A hs, del_odd L A k (by omega), hAk]
          rfl
        · subst hv'
          rw [flips_in _ _ _ hnd (by simp), stage_at A hs, del_high L A _ (by omega)]
          rfl
        · subst hv'
          rw [flips_in _ _ _ hnd (by simp), stage_at A hs, del_high L A _ (by omega)]
          rfl
        · omega
        · omega
      · simp only [hs, ↓reduceIte]
        refine flips_out _ _ _ (fun hm => hs ?_)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with hm | hm | hm | hm <;> subst hm
        · exact slot_leaf L j k 0 hkj (by omega)
        · exact slot_even L j k (by omega)
        · exact slot_leaf L j k 1 hkj (by omega)
        · exact slot_odd L j k (by omega)
    · subst hkj
      have hb : build L k A (k + 1) = build L k A k := by
        simp only [build, slotMatch, Nat.lt_irrefl, ↓reduceIte, List.nil_append]
      rw [hb]
      refine pm_congr ih (fun v hv => ?_)
      rw [stage_succ]
      by_cases hs : slot L k v = k
      · simp only [hs, ↓reduceIte]
        rw [stage_at A hs]
        rcases slot_cases hs with ⟨h', _⟩ | ⟨_, hv' | hv'⟩ | ⟨h', _⟩
        · omega
        · subst hv'
          rw [del_even L A k hj, hat]
        · subst hv'
          rw [del_odd L A k hj, hat]
        · omega
      · simp only [hs, ↓reduceIte]
    · have hkL : k < L := by omega
      have hne := hafter k hkj hkL
      have ec0 : (2 * k, common L j k) ∈ graph L j :=
        (mem_graph hj).mpr (Or.inr ⟨k, hkj, hkL, Or.inl rfl⟩)
      have ec1 : (2 * k + 1, common L j k) ∈ graph L j :=
        (mem_graph hj).mpr (Or.inr ⟨k, hkj, hkL, Or.inr rfl⟩)
      have sc : stage L j A k (common L j k) = true := stage_at A (slot_common L j k hkj)
      have s0 : stage L j A k (2 * k) = true := stage_at A (slot_even L j k hkL)
      have s1 : stage L j A k (2 * k + 1) = true := stage_at A (slot_odd L j k hkL)
      have hc0 : common L j k ≠ 2 * k := by simp only [common]; omega
      have hc1 : common L j k ≠ 2 * k + 1 := by simp only [common]; omega
      cases hA1 : (A k).1 with
      | true =>
        have hA2 : (A k).2 = false := by
          cases h : (A k).2
          · rfl
          · rw [hA1, h] at hne
            exact absurd rfl hne
        have h3 := pm_add hE ih ec1 s1 sc
        have hb : build L j A (k + 1) = (2 * k + 1, common L j k) :: build L j A k := by
          simp only [build, slotMatch, show ¬ k < j by omega, show k ≠ j by omega, hA1,
            ↓reduceIte, List.cons_append, List.nil_append]
        rw [hb]
        refine pm_congr h3 (fun v hv => ?_)
        have hnd : [common L j k, 2 * k + 1].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, List.nodup_nil,
            and_true, not_false_eq_true, common]
          omega
        change flips (stage L j A k) [common L j k, 2 * k + 1] v = _
        rw [stage_succ]
        by_cases hs : slot L j v = k
        · simp only [hs, ↓reduceIte]
          rcases slot_cases hs with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hv' | hv' | hv'⟩
          · omega
          · omega
          · subst hv'
            rw [flips_out _ _ _ (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega),
              stage_at A hs, del_even L A k hkL, hA1]
          · subst hv'
            rw [flips_in _ _ _ hnd (by simp), stage_at A hs, del_odd L A k hkL, hA2]
            rfl
          · subst hv'
            rw [flips_in _ _ _ hnd (by simp), stage_at A hs,
              del_high L A _ (by simp only [common]; omega)]
            rfl
        · simp only [hs, ↓reduceIte]
          refine flips_out _ _ _ (fun hm => hs ?_)
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with hm | hm <;> subst hm
          · exact slot_common L j k hkj
          · exact slot_odd L j k hkL
      | false =>
        have hA2 : (A k).2 = true := by
          cases h : (A k).2
          · rw [hA1, h] at hne
            exact absurd rfl hne
          · rfl
        have h3 := pm_add hE ih ec0 s0 sc
        have hb : build L j A (k + 1) = (2 * k, common L j k) :: build L j A k := by
          simp only [build, slotMatch, show ¬ k < j by omega, show k ≠ j by omega, hA1,
            Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        rw [hb]
        refine pm_congr h3 (fun v hv => ?_)
        have hnd : [common L j k, 2 * k].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, List.nodup_nil,
            and_true, not_false_eq_true, common]
          omega
        change flips (stage L j A k) [common L j k, 2 * k] v = _
        rw [stage_succ]
        by_cases hs : slot L j v = k
        · simp only [hs, ↓reduceIte]
          rcases slot_cases hs with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hv' | hv' | hv'⟩
          · omega
          · omega
          · subst hv'
            rw [flips_in _ _ _ hnd (by simp), stage_at A hs, del_even L A k hkL, hA1]
            rfl
          · subst hv'
            rw [flips_out _ _ _ (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega),
              stage_at A hs, del_odd L A k hkL, hA2]
          · subst hv'
            rw [flips_in _ _ _ hnd (by simp), stage_at A hs,
              del_high L A _ (by simp only [common]; omega)]
            rfl
        · simp only [hs, ↓reduceIte]
          refine flips_out _ _ _ (fun hm => hs ?_)
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
          rcases hm with hm | hm <;> subst hm
          · exact slot_common L j k hkj
          · exact slot_even L j k hkL

/-- A valid wire set with switch `j` is feasible in `graph L j`. -/
theorem sig_of_valid {L j : Nat} (hj : j < L) (A : Wires) (hA : Valid L j A) :
    Signature (size L j) (graph L j) L term A := by
  refine ⟨hA.2.2.2.2, build L j A L,
    pm_congr (stage_pm hj A hA L (Nat.le_refl _)) (fun v hv => ?_)⟩
  simp only [stage, slot_lt hj hv, ↓reduceIte]

/-- The matching signature of `graph L j` is exactly the set of valid wire sets with switch
`j`. -/
theorem sig_iff {L j : Nat} (hj : j < L) (A : Wires) :
    Signature (size L j) (graph L j) L term A ↔ Valid L j A :=
  ⟨valid_of_sig hj A, sig_of_valid hj A⟩

/-- The valid wire sets are the union of the `L` signatures. -/
theorem exact_union (L : Nat) (A : Wires) :
    (∃ j, Valid L j A) ↔ ∃ k, k < L ∧ Signature (size L k) (graph L k) L term A := by
  constructor
  · rintro ⟨j, hA⟩
    exact ⟨j, hA.1, sig_of_valid hA.1 A hA⟩
  · rintro ⟨k, hk, hS⟩
    exact ⟨k, valid_of_sig hk A hS⟩

theorem comp_zero (A : Wires) : comp (fun _ => (false, false)) A = A := by
  funext i
  simp only [comp, Bool.xor_false]

/-- Exactly `L` matching signatures: the `L` graphs give an exact union, and every exact union of
matching signatures with fixed complements has at least `L` members. -/
theorem exactly_L (L : Nat) :
    (∀ k, k < L → Simple (size L k) (graph L k) ∧ Terminals (size L k) L term) ∧
    (∀ A, (∃ j, Valid L j A) ↔
      ∃ k, k < L ∧ Signature (size L k) (graph L k) L term (comp (fun _ => (false, false)) A)) ∧
    ∀ (T : Nat) (n : Nat → Nat) (E : Nat → List Edge) (t : Nat → Wire → Nat) (C : Nat → Wires),
      (∀ k, k < T → Simple (n k) (E k)) → (∀ k, k < T → Terminals (n k) L (t k)) →
      (∀ A, (∃ j, Valid L j A) ↔ ∃ k, k < T ∧ Signature (n k) (E k) L (t k) (comp (C k) A)) →
      L ≤ T := by
  refine ⟨fun k hk => ⟨graph_simple hk, terms _ L (by simp only [size]; omega)⟩,
    fun A => ?_, fun T n E t C hE hT hU => matching_bound L T n E t C hE hT hU⟩
  rw [comp_zero]
  exact exact_union L A

end OpenNotebook.SignatureConstruction
