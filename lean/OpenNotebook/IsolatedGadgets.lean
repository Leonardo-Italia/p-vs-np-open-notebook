import OpenNotebook.IsolatedBounds

set_option autoImplicit false
set_option warningAsError true

/-!
# Constructions attaining the bounds of Note 05

The transfer matrix `M_s[x,y] = 1[x + y = s]` counts path selections, and its trace counts
cyclic selections. The two-choice path of Lemma 1, the six-column cycle of Theorem 2 and their
grouped versions in Theorem 4 attain the bounds `2p` and `3p`.
-/

namespace OpenNotebook

/-! ## Transfer matrices -/

/-- A `2 × 2` matrix with natural entries. -/
structure Mat2 where
  e00 : Nat
  e01 : Nat
  e10 : Nat
  e11 : Nat
deriving DecidableEq, Repr

def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.e00 * N.e00 + M.e01 * N.e10, M.e00 * N.e01 + M.e01 * N.e11,
   M.e10 * N.e00 + M.e11 * N.e10, M.e10 * N.e01 + M.e11 * N.e11⟩

def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

def Mat2.trace (M : Mat2) : Nat := M.e00 + M.e11

def Mat2.entry (M : Mat2) : Nat → Nat → Nat
  | 0, 0 => M.e00
  | 0, _ => M.e01
  | _, 0 => M.e10
  | _, _ => M.e11

/-- The degree transfer matrix `M_s[x,y] = 1[x + y = s]`. -/
def transfer (s : Nat) : Mat2 :=
  ⟨if s = 0 then 1 else 0, if s = 1 then 1 else 0, if s = 1 then 1 else 0,
   if s = 2 then 1 else 0⟩

def transferProduct : List Nat → Mat2
  | [] => Mat2.one
  | s :: rest => (transfer s).mul (transferProduct rest)

theorem pathSelection_cons_iff (s : Nat) (rest : List Nat) (e : Nat) (exit : Option Nat) :
    PathSelection (s :: rest) e exit ↔
      e ≤ 1 ∧ ((e = s ∧ PathSelection rest 0 exit) ∨ (e + 1 = s ∧ PathSelection rest 1 exit)) := by
  constructor
  · rintro ⟨he, x, hx, sum, tail⟩
    refine ⟨he, ?_⟩
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
    · exact Or.inl ⟨by omega, tail⟩
    · exact Or.inr ⟨sum, tail⟩
  · rintro ⟨he, (⟨sum, tail⟩ | ⟨sum, tail⟩)⟩
    · exact ⟨he, 0, by omega, by omega, tail⟩
    · exact ⟨he, 1, by omega, sum, tail⟩

theorem pathSelection_nil_some (e f : Nat) (hf : f ≤ 1) :
    PathSelection [] e (some f) ↔ e = f := by
  constructor
  · rintro ⟨_, h⟩; exact h f rfl
  · rintro rfl; exact ⟨hf, fun b hb => Option.some.inj hb⟩

theorem Mat2.entry_mul (M N : Mat2) (e f : Nat) (he : e ≤ 1) (hf : f ≤ 1) :
    (M.mul N).entry e f = M.entry e 0 * N.entry 0 f + M.entry e 1 * N.entry 1 f := by
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;>
    rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> rfl

theorem transfer_entry (s e x : Nat) (he : e ≤ 1) (hx : x ≤ 1) :
    (transfer s).entry e x = if e + x = s then 1 else 0 := by
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;>
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
    simp only [transfer, Mat2.entry] <;>
    by_cases h : s = 0 <;> by_cases h' : s = 1 <;> by_cases h'' : s = 2 <;> simp [h, h', h''] <;>
    omega

/-- Entries of the transfer product count path selections with the given end bits. -/
theorem transferProduct_entry (degrees : List Nat) (e f : Nat) (he : e ≤ 1) (hf : f ≤ 1) :
    (transferProduct degrees).entry e f = if PathSelection degrees e (some f) then 1 else 0 := by
  induction degrees generalizing e with
  | nil =>
    by_cases h : PathSelection [] e (some f)
    · simp only [h, ↓reduceIte]
      rw [(pathSelection_nil_some e f hf).mp h]
      rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> rfl
    · simp only [h, ↓reduceIte]
      have : e ≠ f := fun e' => h ((pathSelection_nil_some e f hf).mpr e')
      rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;>
        rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> first | rfl | omega
  | cons s rest ih =>
    simp only [transferProduct]
    rw [Mat2.entry_mul _ _ e f he hf, transfer_entry s e 0 he (by omega),
      transfer_entry s e 1 he (by omega), ih 0 (by omega), ih 1 (by omega)]
    have hiff := pathSelection_cons_iff s rest e (some f)
    by_cases p0 : PathSelection rest 0 (some f) <;> by_cases p1 : PathSelection rest 1 (some f) <;>
      by_cases whole : PathSelection (s :: rest) e (some f) <;>
      simp only [p0, p1, whole, ↓reduceIte, and_true, and_false, or_false, false_or, true_iff,
        false_iff] at hiff ⊢ <;>
      split <;> split <;> omega

/-- The trace of the transfer product counts the valid cyclic seeds. -/
theorem trace_transferProduct (degrees : List Nat) :
    (transferProduct degrees).trace = cycleCount degrees := by
  have h0 := transferProduct_entry degrees 0 0 (by omega) (by omega)
  have h1 := transferProduct_entry degrees 1 1 (by omega) (by omega)
  simp only [Mat2.entry] at h0 h1
  simp only [Mat2.trace, cycleCount, h0, h1]

/-! ## The Boolean gadgets -/

/-- Lemma 1's path on two indicators, with both ends fixed at zero. -/
def twoChoicePath (a b : Nat) : List Nat := [a, 1 - b, 1 - b, a]

theorem twoChoicePath_table : ∀ a b : Bool,
    PathSelection (twoChoicePath a.toNat b.toNat) 0 (some 0) ↔ ¬ (a = true ∧ b = true) := by
  decide

/-- The six-column cycle of Theorem 2, in cyclic order. -/
def sixCycle (a b c : Nat) : List Nat := [a, 1 - b, 1 - a, b, 1 - c, 1 - c]

theorem sixCycle_table : ∀ a b c : Bool,
    (CycleSelection (sixCycle a.toNat b.toNat c.toNat) ↔
      ¬ (a = true ∧ b = true ∧ c = true)) ∧
    cycleCount (sixCycle a.toNat b.toNat c.toNat) = if a && b && c then 0 else 1 := by
  decide

/-- The two transfer products named in the note: the first four columns give `M₂` when
`a = b = 1` and `M₀` otherwise; the last two give the identity for `c = 0` and `M₀` for `c = 1`. -/
theorem sixCycle_transfers : ∀ a b c : Bool,
    transferProduct [a.toNat, 1 - b.toNat, 1 - a.toNat, b.toNat] =
      (if a && b then transfer 2 else transfer 0) ∧
    transferProduct [1 - c.toNat, 1 - c.toNat] = (if c then transfer 0 else Mat2.one) ∧
    (transferProduct (sixCycle a.toNat b.toNat c.toNat)).trace = if a && b && c then 0 else 1 := by
  decide

/-! ## Columns given by indicators on arbitrary domains -/

section Indicators

variable {ι : Type} [DecidableEq ι] {D : ι → Type}

/-- The six columns of Theorem 2 read through three Boolean indicators. -/
def sixCycleColumns (A B C : ((i : ι) → D i) → Bool) : List (((i : ι) → D i) → Nat) :=
  [fun α => (A α).toNat, fun α => 1 - (B α).toNat, fun α => 1 - (A α).toNat,
   fun α => (B α).toNat, fun α => 1 - (C α).toNat, fun α => 1 - (C α).toNat]

/-- The four columns of Lemma 1's path read through two Boolean indicators. -/
def twoChoiceColumns (A B : ((i : ι) → D i) → Bool) : List (((i : ι) → D i) → Nat) :=
  [fun α => (A α).toNat, fun α => 1 - (B α).toNat, fun α => 1 - (B α).toNat,
   fun α => (A α).toNat]

omit [DecidableEq ι] in
theorem sixCycleColumns_degrees (A B C : ((i : ι) → D i) → Bool) (α : (i : ι) → D i) :
    degreesAt (sixCycleColumns A B C) α = sixCycle (A α).toNat (B α).toNat (C α).toNat := rfl

omit [DecidableEq ι] in
theorem sixCycleColumns_accepts (A B C : ((i : ι) → D i) → Bool) (α : (i : ι) → D i) :
    CycleSelection (degreesAt (sixCycleColumns A B C) α) ↔
      ¬ (A α = true ∧ B α = true ∧ C α = true) := by
  rw [sixCycleColumns_degrees]
  exact (sixCycle_table (A α) (B α) (C α)).1

omit [DecidableEq ι] in
/-- The six-column cycle is parsimonious: each accepted assignment has one selection vector. -/
theorem sixCycleColumns_unique (A B C : ((i : ι) → D i) → Bool) (α : (i : ι) → D i)
    (h : ¬ (A α = true ∧ B α = true ∧ C α = true)) :
    ∃ edges, CycleEdges (degreesAt (sixCycleColumns A B C) α) edges ∧
      ∀ other, CycleEdges (degreesAt (sixCycleColumns A B C) α) other → other = edges := by
  apply cycleEdges_existsUnique
  rw [sixCycleColumns_degrees, (sixCycle_table (A α) (B α) (C α)).2]
  cases hA : A α <;> cases hB : B α <;> cases hC : C α <;> simp_all

omit [DecidableEq ι] in
theorem twoChoiceColumns_accepts (A B : ((i : ι) → D i) → Bool) (α : (i : ι) → D i) :
    PathSelection (degreesAt (twoChoiceColumns A B) α) 0 (some 0) ↔
      ¬ (A α = true ∧ B α = true) :=
  twoChoicePath_table (A α) (B α)

omit [DecidableEq ι] in
theorem sixCycleColumns_reads (p : Nat) (A B C : ((i : ι) → D i) → Bool) (WA WB WC : List ι)
    (hA : WA.length ≤ p ∧ DependsOn WA A) (hB : WB.length ≤ p ∧ DependsOn WB B)
    (hC : WC.length ≤ p ∧ DependsOn WC C) : ReadsAtMost p (sixCycleColumns A B C) := by
  intro s hs
  simp only [sixCycleColumns, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨WA, hA.1, fun α β h => by simp [hA.2 α β h]⟩
  · exact ⟨WB, hB.1, fun α β h => by simp [hB.2 α β h]⟩
  · exact ⟨WA, hA.1, fun α β h => by simp [hA.2 α β h]⟩
  · exact ⟨WB, hB.1, fun α β h => by simp [hB.2 α β h]⟩
  · exact ⟨WC, hC.1, fun α β h => by simp [hC.2 α β h]⟩
  · exact ⟨WC, hC.1, fun α β h => by simp [hC.2 α β h]⟩

omit [DecidableEq ι] in
theorem twoChoiceColumns_reads (p : Nat) (A B : ((i : ι) → D i) → Bool) (WA WB : List ι)
    (hA : WA.length ≤ p ∧ DependsOn WA A) (hB : WB.length ≤ p ∧ DependsOn WB B) :
    ReadsAtMost p (twoChoiceColumns A B) := by
  intro s hs
  simp only [twoChoiceColumns, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨WA, hA.1, fun α β h => by simp [hA.2 α β h]⟩
  · exact ⟨WB, hB.1, fun α β h => by simp [hB.2 α β h]⟩
  · exact ⟨WB, hB.1, fun α β h => by simp [hB.2 α β h]⟩
  · exact ⟨WA, hA.1, fun α β h => by simp [hA.2 α β h]⟩

end Indicators

/-! ## Sharpness on arbitrary domains -/

section Sharp

/-- Indicator that a whole group of choices takes its designated values. -/
def groupIndicator {k p : Nat} {D : Fin k × Fin p → Type} [∀ i, DecidableEq (D i)]
    (u : (i : Fin k × Fin p) → D i) (t : Fin k) (α : (i : Fin k × Fin p) → D i) : Bool :=
  (List.finRange p).all (fun r => decide (α (t, r) = u (t, r)))

/-- The coordinates of group `t`. -/
def groupCoordinates {k : Nat} (p : Nat) (t : Fin k) : List (Fin k × Fin p) :=
  (List.finRange p).map (fun r => (t, r))

theorem groupIndicator_eq_true {k p : Nat} {D : Fin k × Fin p → Type} [∀ i, DecidableEq (D i)]
    (u : (i : Fin k × Fin p) → D i) (t : Fin k) (α : (i : Fin k × Fin p) → D i) :
    groupIndicator u t α = true ↔ ∀ r, α (t, r) = u (t, r) := by
  simp [groupIndicator, List.all_eq_true, List.mem_finRange]

theorem groupIndicator_reads {k p : Nat} {D : Fin k × Fin p → Type} [∀ i, DecidableEq (D i)]
    (u : (i : Fin k × Fin p) → D i) (t : Fin k) :
    (groupCoordinates p t).length ≤ p ∧ DependsOn (groupCoordinates p t) (groupIndicator u t) := by
  refine ⟨by simp [groupCoordinates], ?_⟩
  intro α β h
  have : ∀ r, α (t, r) = β (t, r) := fun r =>
    h (t, r) (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩)
  simp [groupIndicator, this]

theorem fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  match t with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

theorem fin2_cases (t : Fin 2) : t = 0 ∨ t = 1 := by
  match t with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

theorem groupCoordinates_nodup {k : Nat} (p : Nat) (t : Fin k) : (groupCoordinates p t).Nodup := by
  unfold groupCoordinates List.Nodup
  rw [List.pairwise_map]
  exact (List.nodup_finRange p).imp (fun h e => h (congrArg Prod.snd e))

/-- The grouped coordinates listed group by group: `k * p` of them, each exactly once. -/
theorem groupCoordinates_complete {k : Nat} (p : Nat) :
    let all := (List.finRange k).flatMap (groupCoordinates (k := k) p)
    all.length = k * p ∧ all.Nodup ∧ ∀ i, i ∈ all := by
  intro all
  have general : ∀ groups : List (Fin k), groups.Nodup →
      (groups.flatMap (groupCoordinates (k := k) p)).length = groups.length * p ∧
        (groups.flatMap (groupCoordinates (k := k) p)).Nodup := by
    intro groups hg
    induction groups with
    | nil => simp
    | cons t rest ih =>
      have ht := (List.nodup_cons.mp hg).1
      obtain ⟨hlen, hnd⟩ := ih (List.nodup_cons.mp hg).2
      rw [List.flatMap_cons, List.length_append, hlen, List.nodup_append]
      refine ⟨by simp [groupCoordinates, Nat.succ_mul]; omega, groupCoordinates_nodup p t, hnd, ?_⟩
      intro a ha b hb e
      subst e
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨t', ht', _⟩ := List.mem_flatMap.mp hb
      obtain ⟨r', _, e'⟩ := List.mem_map.mp ‹_›
      have htt : t' = t := congrArg Prod.fst e'
      exact ht (htt ▸ ht')
  obtain ⟨hlen, hnd⟩ := general (List.finRange k) (List.nodup_finRange k)
  refine ⟨by rw [hlen, List.length_finRange], hnd, ?_⟩
  intro ⟨t, r⟩
  exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
    List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩

/-- **Theorem 4, attainment for cycles.** On `3p` choices in three groups, the six-column cycle
on the group indicators reads at most `p` choices per column, accepts exactly the assignments
other than the designated one and has a unique selection at each of them. -/
theorem grouped_sixCycle {p : Nat} {D : Fin 3 × Fin p → Type} [∀ i, DecidableEq (D i)]
    (u : (i : Fin 3 × Fin p) → D i) :
    let columns := sixCycleColumns (groupIndicator u 0) (groupIndicator u 1) (groupIndicator u 2)
    columns.length = 6 ∧ ReadsAtMost p columns ∧
      (∀ α, CycleSelection (degreesAt columns α) ↔ α ≠ u) ∧
      (∀ α, α ≠ u → ∃ edges, CycleEdges (degreesAt columns α) edges ∧
        ∀ other, CycleEdges (degreesAt columns α) other → other = edges) := by
  intro columns
  have key : ∀ α, (groupIndicator u 0 α = true ∧ groupIndicator u 1 α = true ∧
      groupIndicator u 2 α = true) ↔ α = u := by
    intro α
    simp only [groupIndicator_eq_true]
    constructor
    · rintro ⟨h0, h1, h2⟩
      funext ⟨t, r⟩
      rcases fin3_cases t with rfl | rfl | rfl
      · exact h0 r
      · exact h1 r
      · exact h2 r
    · rintro rfl; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨rfl, sixCycleColumns_reads p _ _ _ _ _ _ (groupIndicator_reads u 0)
    (groupIndicator_reads u 1) (groupIndicator_reads u 2), ?_, ?_⟩
  · intro α
    rw [sixCycleColumns_accepts, key]
  · intro α hα
    exact sixCycleColumns_unique _ _ _ α (fun h => hα ((key α).mp h))

/-- **Theorem 4, attainment for paths.** On `2p` choices in two groups, Lemma 1's path on the
group indicators has both ends fixed at zero and accepts exactly the other assignments. -/
theorem grouped_twoChoicePath {p : Nat} {D : Fin 2 × Fin p → Type} [∀ i, DecidableEq (D i)]
    (u : (i : Fin 2 × Fin p) → D i) :
    let columns := twoChoiceColumns (groupIndicator u 0) (groupIndicator u 1)
    columns.length = 4 ∧ ReadsAtMost p columns ∧
      (∀ α, PathSelection (degreesAt columns α) 0 (some 0) ↔ α ≠ u) := by
  intro columns
  have key : ∀ α, (groupIndicator u 0 α = true ∧ groupIndicator u 1 α = true) ↔ α = u := by
    intro α
    simp only [groupIndicator_eq_true]
    constructor
    · rintro ⟨h0, h1⟩
      funext ⟨t, r⟩
      rcases fin2_cases t with rfl | rfl
      · exact h0 r
      · exact h1 r
    · rintro rfl; exact ⟨fun _ => rfl, fun _ => rfl⟩
  refine ⟨rfl, twoChoiceColumns_reads p _ _ _ _ (groupIndicator_reads u 0)
    (groupIndicator_reads u 1), ?_⟩
  intro α
  rw [twoChoiceColumns_accepts, key]

/-- **Theorem 2, sharpness.** On three choices with arbitrary domains, the six-column cycle on
the exact-value indicators is unary, rejects exactly the designated tuple and is parsimonious. -/
theorem three_choice_sixCycle {D : Fin 3 → Type} [∀ i, DecidableEq (D i)] (u : (i : Fin 3) → D i) :
    let columns := sixCycleColumns (fun α => decide (α 0 = u 0)) (fun α => decide (α 1 = u 1))
      (fun α => decide (α 2 = u 2))
    columns.length = 6 ∧ ReadsAtMost 1 columns ∧
      (∀ α, CycleSelection (degreesAt columns α) ↔ α ≠ u) ∧
      (∀ α, α ≠ u → ∃ edges, CycleEdges (degreesAt columns α) edges ∧
        ∀ other, CycleEdges (degreesAt columns α) other → other = edges) := by
  intro columns
  have reads : ∀ t : Fin 3, ([t] : List (Fin 3)).length ≤ 1 ∧
      DependsOn [t] (fun α : (i : Fin 3) → D i => decide (α t = u t)) := by
    intro t
    refine ⟨by simp, fun α β h => ?_⟩
    simp [h t List.mem_cons_self]
  have key : ∀ α : (i : Fin 3) → D i, (decide (α 0 = u 0) = true ∧ decide (α 1 = u 1) = true ∧
      decide (α 2 = u 2) = true) ↔ α = u := by
    intro α
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩
      funext t
      rcases fin3_cases t with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  refine ⟨rfl, sixCycleColumns_reads 1 _ _ _ _ _ _ (reads 0) (reads 1) (reads 2), ?_, ?_⟩
  · intro α
    rw [sixCycleColumns_accepts, key]
  · intro α hα
    exact sixCycleColumns_unique _ _ _ α (fun h => hα ((key α).mp h))

/-- **Lemma 1, sharpness.** Two choices can be isolated by a unary path with both ends fixed. -/
theorem two_choice_path {D : Fin 2 → Type} [∀ i, DecidableEq (D i)] (u : (i : Fin 2) → D i) :
    let columns := twoChoiceColumns (fun α => decide (α 0 = u 0)) (fun α => decide (α 1 = u 1))
    ReadsAtMost 1 columns ∧ (∀ α, PathSelection (degreesAt columns α) 0 (some 0) ↔ α ≠ u) := by
  intro columns
  have reads : ∀ t : Fin 2, ([t] : List (Fin 2)).length ≤ 1 ∧
      DependsOn [t] (fun α : (i : Fin 2) → D i => decide (α t = u t)) := by
    intro t
    refine ⟨by simp, fun α β h => ?_⟩
    simp [h t List.mem_cons_self]
  refine ⟨twoChoiceColumns_reads 1 _ _ _ _ (reads 0) (reads 1), ?_⟩
  intro α
  rw [twoChoiceColumns_accepts]
  simp only [decide_eq_true_eq]
  constructor
  · intro h e
    subst e
    exact h ⟨rfl, rfl⟩
  · rintro h ⟨h0, h1⟩
    apply h
    funext t
    rcases fin2_cases t with rfl | rfl
    · exact h0
    · exact h1

end Sharp

end OpenNotebook
