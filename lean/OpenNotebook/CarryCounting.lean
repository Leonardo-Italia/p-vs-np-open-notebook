import OpenNotebook.CarryCycles

set_option autoImplicit false
set_option warningAsError true

/-!
# Counting single-cycle solutions through carry vectors (Note 02)

Every solution has a unique admissible carry vector, and the cycle bits realizing one vector
are fixed by the bit on the closing edge. Summing the number of cyclic selections over the
admissible carry vectors therefore counts the solutions exactly. In a run of equal target bits
the carries are monotone, so a run of length `ℓ` multiplies the number of carry vectors by at
most `ℓ + 1`.
-/

namespace OpenNotebook

/-! ## Finite counting lemmas -/

theorem countP_le_one_of_unique {α : Type} (l : List α) (p : α → Bool) (hnd : l.Nodup)
    (huniq : ∀ a b, a ∈ l → b ∈ l → p a = true → p b = true → a = b) : l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp hnd
    rw [List.countP_cons]
    by_cases hpx : p x = true
    · have zero : l.countP p = 0 := by
        apply List.countP_eq_zero.mpr
        intro a ha hpa
        have := huniq a x (List.mem_cons_of_mem _ ha) List.mem_cons_self hpa hpx
        subst this
        exact hx ha
      simp [zero, hpx]
    · have := ih hl (fun a b ha hb => huniq a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))
      simp only [hpx, Bool.false_eq_true, ↓reduceIte]
      omega

theorem countP_eq_one_of_unique {α : Type} (l : List α) (p : α → Bool) (hnd : l.Nodup)
    (huniq : ∀ a b, a ∈ l → b ∈ l → p a = true → p b = true → a = b) (a : α) (ha : a ∈ l)
    (hpa : p a = true) : l.countP p = 1 := by
  have := countP_le_one_of_unique l p hnd huniq
  have := List.countP_pos_iff.mpr ⟨a, ha, hpa⟩
  omega

theorem countP_eq_sum (α : Type) (l : List α) (p : α → Bool) :
    l.countP p = (l.map (fun x => if p x = true then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.countP_cons, ih, List.map_cons, List.sum_cons]; omega

theorem sum_map_add_nat {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_congr_nat {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x, x ∈ l → f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_inj_left.mpr h]

theorem sum_map_le_nat {α : Type} (l : List α) (f : α → Nat) (k : Nat) (h : ∀ x, x ∈ l → f x ≤ k) :
    (l.map f).sum ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have := h x List.mem_cons_self
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- Double counting: summing the row counts equals summing the column counts. -/
theorem sum_countP_swap {α β : Type} (A : List α) (B : List β) (R : α → β → Bool) :
    (A.map (fun a => B.countP (R a))).sum = (B.map (fun b => A.countP (fun a => R a b))).sum := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.countP_nil]
    induction B with
    | nil => rfl
    | cons b B ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [ih, sum_map_add_nat, countP_eq_sum]
    omega

theorem countP_split {α : Type} (l : List α) (p q r : α → Bool)
    (cover : ∀ x, x ∈ l → p x = true → q x = true ∨ r x = true)
    (disjoint : ∀ x, x ∈ l → ¬ (q x = true ∧ r x = true)) :
    l.countP p = l.countP (fun x => p x && q x) + l.countP (fun x => p x && r x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    rw [ih (fun x hx => cover x (List.mem_cons_of_mem _ hx))
      (fun x hx => disjoint x (List.mem_cons_of_mem _ hx))]
    have c := cover a List.mem_cons_self
    have d := disjoint a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;> simp_all <;> omega

theorem nodup_flatMap_of {α β : Type} (l : List α) (f : α → List β) (hl : l.Nodup)
    (hf : ∀ a, a ∈ l → (f a).Nodup)
    (hdisj : ∀ a b x, a ∈ l → b ∈ l → x ∈ f a → x ∈ f b → a = b) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hy, hl'⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf y List.mem_cons_self,
      ih hl' (fun a ha => hf a (List.mem_cons_of_mem _ ha))
        (fun a b x ha hb => hdisj a b x (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)), ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨z, hz, haz⟩ := List.mem_flatMap.mp hb
    have := hdisj y z a List.mem_cons_self (List.mem_cons_of_mem _ hz) ha haz
    subst this
    exact hy hz

theorem nodup_map_cons {α : Type} (l : List (List α)) (b : α) (h : l.Nodup) :
    (l.map (b :: ·)).Nodup :=
  List.pairwise_map.mpr (h.imp (fun hab e => hab (List.cons.inj e).2))

/-! ## Enumerations of subsets and carry vectors -/

/-- All Boolean lists of length `n`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBoolLists n).flatMap (fun l => [false :: l, true :: l])

theorem mem_allBoolLists (n : Nat) (l : List Bool) : l ∈ allBoolLists n ↔ l.length = n := by
  induction n generalizing l with
  | zero =>
    simp only [allBoolLists, List.mem_singleton]
    exact ⟨fun h => by simp [h], fun h => List.eq_nil_of_length_eq_zero h⟩
  | succ n ih =>
    simp only [allBoolLists, List.mem_flatMap, List.mem_cons]
    constructor
    · rintro ⟨l', hl', h⟩
      rcases h with rfl | rfl | h
      · simp [(ih l').mp hl']
      · simp [(ih l').mp hl']
      · simp at h
    · intro h
      match l, h with
      | b :: l', h =>
        refine ⟨l', (ih l').mpr (by simpa using h), ?_⟩
        cases b <;> simp

theorem allBoolLists_nodup (n : Nat) : (allBoolLists n).Nodup := by
  induction n with
  | zero => simp [allBoolLists]
  | succ n ih =>
    unfold allBoolLists
    apply nodup_flatMap_of _ _ ih
    · intro l _
      simp
    · intro a b x _ _ hx hy
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with h | h | hy <;> simp_all

/-- The admissible outgoing carries of one column. -/
def carryOptions (t incoming : Bool) : List Bool :=
  [false, true].filter (fun out => decide (incoming.toNat ≤ t.toNat + 2 * out.toNat ∧
    t.toNat + 2 * out.toNat ≤ incoming.toNat + 2))

/-- All admissible carry vectors, with the final carry zero. -/
def carryVectors : List Bool → Bool → List (List Bool)
  | [], incoming => if incoming = false then [[]] else []
  | t :: rest, incoming =>
      (carryOptions t incoming).flatMap (fun out => (carryVectors rest out).map (out :: ·))

theorem mem_carryVectors (bits : List Bool) (incoming : Bool) (carries : List Bool) :
    carries ∈ carryVectors bits incoming ↔ CarryFeasible bits incoming carries := by
  induction bits generalizing incoming carries with
  | nil =>
    cases carries with
    | nil => cases incoming <;> simp [carryVectors, CarryFeasible]
    | cons c cs => cases incoming <;> simp [carryVectors, CarryFeasible]
  | cons t rest ih =>
    cases carries with
    | nil => simp [carryVectors, CarryFeasible]
    | cons out cs =>
      simp only [carryVectors, List.mem_flatMap, List.mem_map, List.cons.injEq, CarryFeasible]
      constructor
      · rintro ⟨out', hout', cs', hcs', rfl, rfl⟩
        simp only [carryOptions, List.mem_filter, decide_eq_true_eq] at hout'
        exact ⟨hout'.2.1, hout'.2.2, (ih out' cs').mp hcs'⟩
      · rintro ⟨h1, h2, feas⟩
        refine ⟨out, ?_, cs, (ih out cs).mpr feas, rfl, rfl⟩
        simp only [carryOptions, List.mem_filter, decide_eq_true_eq]
        exact ⟨by cases out <;> simp, h1, h2⟩

theorem carryVectors_nodup (bits : List Bool) (incoming : Bool) :
    (carryVectors bits incoming).Nodup := by
  induction bits generalizing incoming with
  | nil => cases incoming <;> simp [carryVectors]
  | cons t rest ih =>
    unfold carryVectors
    apply nodup_flatMap_of
    · exact List.Pairwise.filter _ (by decide)
    · intro out _
      exact nodup_map_cons _ out (ih out)
    · intro a b x _ _ hx hy
      obtain ⟨x', _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y', _, e⟩ := List.mem_map.mp hy
      exact (List.cons.inj e).1.symm

/-! ## Seeds and subsets -/

theorem map_toNat_inj (a b : List Bool) (h : a.map Bool.toNat = b.map Bool.toNat) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hxy : x = y := by cases x <;> cases y <;> simp_all
      rw [hxy, ih b h.2]

/-- Reading a subset from its closing edge gives an explicit path of edge bits. -/
theorem pathEdges_of_cycle (init : List Bool) (z : Bool) :
    PathEdges (cycleDegrees (init ++ [z])) (z.toNat :: (init ++ [z]).map Bool.toNat)
      (some z.toNat) := by
  unfold cycleDegrees
  rw [List.map_append, List.map_cons, List.map_nil, cyclicPrev_concat]
  have general : ∀ (xs : List Bool) (e : Nat), e ≤ 1 →
      PathEdges (List.zipWith (· + ·) (e :: xs.map Bool.toNat) (xs.map Bool.toNat ++ [z.toNat]))
        (e :: (xs.map Bool.toNat ++ [z.toNat])) (some z.toNat) := by
    intro xs
    induction xs with
    | nil =>
      intro e he
      simp only [List.map_nil, List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left]
      exact ⟨he, rfl, by cases z <;> simp, fun b hb => Option.some.inj hb⟩
    | cons x xs ih =>
      intro e he
      simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons]
      exact ⟨he, rfl, ih x.toNat (by cases x <;> simp)⟩
  exact general init z.toNat (by cases z <;> simp)

/-- A subset whose closing bit is `z` yields a valid seed `z`. -/
theorem pathSelection_of_cycle (init : List Bool) (z : Bool) :
    PathSelection (cycleDegrees (init ++ [z])) z.toNat (some z.toNat) :=
  (pathSelection_iff_edges _ _ _).mpr ⟨_, rfl, pathEdges_of_cycle init z⟩

/-- Two subsets with equal degrees around the cycle and equal closing bits coincide. -/
theorem cycle_subsets_same_seed (init init' : List Bool) (z : Bool)
    (h : cycleDegrees (init ++ [z]) = cycleDegrees (init' ++ [z])) : init = init' := by
  have p := pathEdges_of_cycle init z
  have p' := pathEdges_of_cycle init' z
  rw [h] at p
  have e := pathEdges_unique p p' rfl
  simp only [List.cons.injEq, true_and] at e
  exact List.append_cancel_right (map_toNat_inj _ _ e)

/-- The edge bits determine the degrees. -/
theorem pathEdges_degrees_unique {D D' edges : List Nat} {x x' : Option Nat}
    (h : PathEdges D edges x) (h' : PathEdges D' edges x') : D = D' := by
  induction D generalizing D' edges with
  | nil =>
    match D', edges, h, h' with
    | [], _, _, _ => rfl
    | _ :: _, [_], _, h' => simp [PathEdges] at h'
  | cons d D ih =>
    match D', edges, h, h' with
    | [], _ :: _ :: _, _, h' => simp [PathEdges] at h'
    | d' :: D', e :: y :: rest, ⟨_, s1, t1⟩, ⟨_, s2, t2⟩ =>
      rw [ih t1 t2]
      congr 1
      omega

theorem pathEdges_bits_le {D edges : List Nat} {exit : Option Nat} (h : PathEdges D edges exit) :
    ∀ x, x ∈ edges → x ≤ 1 := by
  induction D generalizing edges with
  | nil =>
    match edges, h with
    | [e], h =>
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact h.1
  | cons d D ih =>
    match edges, h with
    | e :: y :: rest, ⟨he, _, tail⟩ =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact he
      · exact ih tail x hx

theorem pathEdges_length {D edges : List Nat} {exit : Option Nat} (h : PathEdges D edges exit) :
    edges.length = D.length + 1 := by
  induction D generalizing edges with
  | nil => match edges, h with | [_], _ => rfl
  | cons d D ih => match edges, h with | e :: y :: rest, ⟨_, _, tail⟩ => simp [ih tail]

theorem pathEdges_exit {D edges : List Nat} {f : Nat} (h : PathEdges D edges (some f)) :
    ∃ init, edges = init ++ [f] := by
  induction D generalizing edges with
  | nil => match edges, h with | [e], h => exact ⟨[], by rw [h.2 f rfl]; rfl⟩
  | cons d D ih =>
    match edges, h with
    | e :: y :: rest, ⟨_, _, tail⟩ =>
      obtain ⟨init, hinit⟩ := ih tail
      exact ⟨e :: init, by rw [hinit]; rfl⟩

/-- Convert bits `≤ 1` to Booleans. -/
def toBools (xs : List Nat) : List Bool := xs.map (fun x => decide (x = 1))

theorem toBools_toNat (xs : List Nat) (h : ∀ x, x ∈ xs → x ≤ 1) :
    (toBools xs).map Bool.toNat = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [toBools, List.map_cons, List.map_map] at rest ⊢
    rw [rest]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl

/-- A valid seed yields a subset with the prescribed degrees and that closing bit. -/
theorem cycle_subset_of_seed (D : List Nat) (hD : D ≠ []) (z : Bool)
    (hz : PathSelection D z.toNat (some z.toNat)) :
    ∃ init : List Bool, cycleDegrees (init ++ [z]) = D := by
  obtain ⟨edges, head, pe⟩ := (pathSelection_iff_edges D z.toNat (some z.toNat)).mp hz
  obtain ⟨pre, hpre⟩ := pathEdges_exit pe
  have hlen := pathEdges_length pe
  have bitsLe := pathEdges_bits_le pe
  match edges, head, pre, hpre with
  | e :: xs, head, [], hpre =>
    simp only [List.nil_append, List.cons.injEq] at hpre
    rw [hpre.2] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hD
  | e :: xs, head, i :: pre, hpre =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst head
    simp only [List.cons_append, List.cons.injEq] at hpre
    have preLe : ∀ x, x ∈ pre → x ≤ 1 := by
      intro x hx
      exact bitsLe x (List.mem_cons_of_mem _ (hpre.2 ▸ List.mem_append_left _ hx))
    refine ⟨toBools pre, ?_⟩
    have p := pathEdges_of_cycle (toBools pre) z
    rw [List.map_append, toBools_toNat pre preLe, List.map_cons, List.map_nil, ← hpre.2] at p
    exact pathEdges_degrees_unique p pe

/-! ## Subsets with prescribed degrees -/

/-- The number of subsets of a cycle with prescribed degrees is the number of valid seeds. -/
theorem count_degrees (D : List Nat) (hD : D ≠ []) :
    (allBoolLists D.length).countP (fun sel => decide (cycleDegrees sel = D)) = cycleCount D := by
  let last : Bool → List Bool → Bool := fun z sel => decide (sel.getLast? = some z)
  have split := countP_split (allBoolLists D.length) (fun sel => decide (cycleDegrees sel = D))
    (last false) (last true)
    (by
      intro sel _ hsel
      have hne : sel ≠ [] := by
        intro e; subst e; exact hD (by simpa [cycleDegrees, cyclicPrev] using hsel.symm)
      obtain ⟨init, z, rfl⟩ : ∃ init z, sel = init ++ [z] :=
        ⟨sel.dropLast, sel.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
      cases z <;> simp [last])
    (by
      rintro sel _ ⟨h1, h2⟩
      simp only [last, decide_eq_true_eq] at h1 h2
      rw [h1] at h2
      simp at h2)
  rw [split]
  have part : ∀ z : Bool, (allBoolLists D.length).countP
      (fun sel => decide (cycleDegrees sel = D) && last z sel) =
        if PathSelection D z.toNat (some z.toNat) then 1 else 0 := by
    intro z
    by_cases hz : PathSelection D z.toNat (some z.toNat)
    · simp only [hz, ↓reduceIte]
      obtain ⟨init, hinit⟩ := cycle_subset_of_seed D hD z hz
      apply countP_eq_one_of_unique _ _ (allBoolLists_nodup _)
      · intro a b _ _ ha hb
        simp only [last, Bool.and_eq_true, decide_eq_true_eq, List.getLast?_eq_some_iff] at ha hb
        obtain ⟨ha, ia, rfl⟩ := ha
        obtain ⟨hb, ib, rfl⟩ := hb
        rw [cycle_subsets_same_seed ia ib z (ha.trans hb.symm)]
      · exact (mem_allBoolLists _ _).mpr (by
          rw [← hinit, cycleDegrees_length])
      · simp [last, hinit]
    · simp only [hz, ↓reduceIte]
      apply List.countP_eq_zero.mpr
      intro sel _ h
      simp only [last, Bool.and_eq_true, decide_eq_true_eq, List.getLast?_eq_some_iff] at h
      obtain ⟨hdeg, init, rfl⟩ := h
      exact hz (hdeg ▸ pathSelection_of_cycle init z)
  rw [part false, part true]
  rfl

theorem cycleCount_le_two (D : List Nat) : cycleCount D ≤ 2 := by
  unfold cycleCount
  split <;> split <;> omega

/-! ## The counting identity -/

/-- **Carry counting.** The number of subsets of a single cycle through all columns whose
weight equals the target is the sum, over admissible carry vectors, of the number of cyclic
selections with the required degrees. -/
theorem solution_count (order : List Nat) (bits : List Bool)
    (hperm : order.Perm (List.range bits.length)) (hne : bits ≠ []) :
    (allBoolLists order.length).countP (fun sel => decide (cycleSum order sel = binaryValue bits)) =
      ((carryVectors bits false).map (fun c => cycleCount (order.map (requiredAt bits c)))).sum := by
  have hlen : order.length = bits.length := by rw [hperm.length_eq, List.length_range]
  have orderNe : order ≠ [] := by
    intro e; rw [e] at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  let R : List Bool → List Bool → Bool :=
    fun c sel => decide (cycleDegrees sel = order.map (requiredAt bits c))
  have rows : ((carryVectors bits false).map (fun c => cycleCount (order.map (requiredAt bits c)))).sum =
      ((carryVectors bits false).map (fun c => (allBoolLists order.length).countP (R c))).sum := by
    apply sum_map_congr_nat
    intro c _
    have := count_degrees (order.map (requiredAt bits c)) (by simpa using orderNe)
    rw [List.length_map] at this
    exact this.symm
  rw [rows, sum_countP_swap, countP_eq_sum]
  apply sum_map_congr_nat
  intro sel hsel
  have hsl : sel.length = order.length := (mem_allBoolLists _ _).mp hsel
  by_cases hsol : cycleSum order sel = binaryValue bits
  · simp only [hsol, decide_true, ↓reduceIte]
    obtain ⟨c, feas, degs⟩ := (cycleSolution_iff order bits hperm sel hsl).mp hsol
    symm
    apply countP_eq_one_of_unique _ _ (carryVectors_nodup _ _)
    · intro a b ha hb hRa hRb
      simp only [R, decide_eq_true_eq] at hRa hRb
      exact cycleSolution_carries_unique order bits hperm sel a b
        ⟨(mem_carryVectors _ _ _).mp ha, hRa⟩ ⟨(mem_carryVectors _ _ _).mp hb, hRb⟩
    · exact (mem_carryVectors _ _ _).mpr feas
    · simpa [R] using degs
  · simp only [hsol, decide_false, Bool.false_eq_true, ↓reduceIte]
    symm
    apply List.countP_eq_zero.mpr
    intro c hc hR
    simp only [R, decide_eq_true_eq] at hR
    exact hsol ((cycleSolution_iff order bits hperm sel hsl).mpr
      ⟨c, (mem_carryVectors _ _ _).mp hc, hR⟩)

/-- **At most two subsets per carry vector.** -/
theorem solution_count_le (order : List Nat) (bits : List Bool)
    (hperm : order.Perm (List.range bits.length)) (hne : bits ≠ []) :
    (allBoolLists order.length).countP (fun sel => decide (cycleSum order sel = binaryValue bits)) ≤
      2 * (carryVectors bits false).length := by
  rw [solution_count order bits hperm hne]
  exact sum_map_le_nat _ _ 2 (fun c _ => cycleCount_le_two _)

/-! ## Monotone carries in runs -/

/-- The number of admissible carry vectors. -/
def carryCount (bits : List Bool) (incoming : Bool) : Nat := (carryVectors bits incoming).length

theorem carryCount_nil (incoming : Bool) : carryCount [] incoming ≤ 1 := by
  cases incoming <;> simp [carryCount, carryVectors]

theorem carryCount_zero_false (rest : List Bool) :
    carryCount (false :: rest) false = carryCount rest false + carryCount rest true := by
  simp [carryCount, carryVectors, carryOptions, List.filter]

theorem carryCount_zero_true (rest : List Bool) :
    carryCount (false :: rest) true = carryCount rest true := by
  simp [carryCount, carryVectors, carryOptions, List.filter]

theorem carryCount_one_false (rest : List Bool) :
    carryCount (true :: rest) false = carryCount rest false := by
  simp [carryCount, carryVectors, carryOptions, List.filter]

theorem carryCount_one_true (rest : List Bool) :
    carryCount (true :: rest) true = carryCount rest false + carryCount rest true := by
  simp [carryCount, carryVectors, carryOptions, List.filter]

/-- In a zero run the carry can only increase: once it is one it stays one. -/
theorem zero_run_carryCount (ℓ : Nat) (rest : List Bool) :
    carryCount (List.replicate ℓ false ++ rest) true = carryCount rest true ∧
      carryCount (List.replicate ℓ false ++ rest) false =
        carryCount rest false + ℓ * carryCount rest true := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [List.replicate_succ, List.cons_append, carryCount_zero_true, carryCount_zero_false,
      ih.1, ih.2, Nat.succ_mul]
    exact ⟨rfl, by omega⟩

/-- In a one run the carry can only decrease: once it is zero it stays zero. -/
theorem one_run_carryCount (ℓ : Nat) (rest : List Bool) :
    carryCount (List.replicate ℓ true ++ rest) false = carryCount rest false ∧
      carryCount (List.replicate ℓ true ++ rest) true =
        ℓ * carryCount rest false + carryCount rest true := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [List.replicate_succ, List.cons_append, carryCount_one_false, carryCount_one_true,
      ih.1, ih.2, Nat.succ_mul]
    exact ⟨rfl, by omega⟩

/-- A run of length `ℓ` multiplies the number of carry vectors by at most `1 + ℓ`. -/
theorem run_carryCount_le (t : Bool) (ℓ : Nat) (rest : List Bool) (K : Nat)
    (h : ∀ c, carryCount rest c ≤ K) :
    ∀ c, carryCount (List.replicate ℓ t ++ rest) c ≤ (1 + ℓ) * K := by
  have h0 := h false
  have h1 := h true
  have mul : ℓ * carryCount rest true ≤ ℓ * K := Nat.mul_le_mul_left ℓ h1
  have mul' : ℓ * carryCount rest false ≤ ℓ * K := Nat.mul_le_mul_left ℓ h0
  have expand : (1 + ℓ) * K = K + ℓ * K := by rw [Nat.add_mul, Nat.one_mul]
  intro c
  rw [expand]
  cases t
  · obtain ⟨z1, z0⟩ := zero_run_carryCount ℓ rest
    cases c
    · rw [z0]; omega
    · rw [z1]; omega
  · obtain ⟨o0, o1⟩ := one_run_carryCount ℓ rest
    cases c
    · rw [o0]; omega
    · rw [o1]; omega

/-- The target bits of a list of constant blocks `(t, ℓ)`. -/
def blockBits (blocks : List (Bool × Nat)) : List Bool :=
  blocks.flatMap (fun p => List.replicate p.2 p.1)

/-- **Run bound.** For any decomposition of the target bits into constant blocks of lengths
`ℓᵢ`, with either incoming carry, there are at most `∏ (1 + ℓᵢ)` admissible carry vectors. -/
theorem carryCount_le_prod (blocks : List (Bool × Nat)) (incoming : Bool) :
    carryCount (blockBits blocks) incoming ≤ (blocks.map (fun p => 1 + p.2)).prod := by
  induction blocks generalizing incoming with
  | nil => simpa [blockBits] using carryCount_nil incoming
  | cons p blocks ih =>
    simp only [blockBits, List.flatMap_cons, List.map_cons, List.prod_cons] at ih ⊢
    exact run_carryCount_le p.1 p.2 _ _ ih incoming

/-- **Two subsets per carry vector, with the run bound.** A single-cycle instance whose target
decomposes into constant blocks of lengths `ℓᵢ` has at most `2 ∏ (1 + ℓᵢ)` solutions. -/
theorem solution_count_le_prod (order : List Nat) (blocks : List (Bool × Nat))
    (hperm : order.Perm (List.range (blockBits blocks).length)) (hne : blockBits blocks ≠ []) :
    (allBoolLists order.length).countP
        (fun sel => decide (cycleSum order sel = binaryValue (blockBits blocks))) ≤
      2 * (blocks.map (fun p => 1 + p.2)).prod := by
  have := solution_count_le order (blockBits blocks) hperm hne
  have := carryCount_le_prod blocks false
  simp only [carryCount] at this
  omega

/-! ## Carry vectors realized by two subsets -/

/-- Both seeds succeed exactly when every required degree is one and the cycle is even. -/
theorem cycleCount_eq_two_iff (D : List Nat) :
    cycleCount D = 2 ↔ (∀ s, s ∈ D → s = 1) ∧ D.length % 2 = 0 := by
  constructor
  · intro h
    unfold cycleCount at h
    have h0 : PathSelection D 0 (some 0) := by
      by_cases h0 : PathSelection D 0 (some 0)
      · exact h0
      · simp only [h0, ↓reduceIte] at h; split at h <;> omega
    have h1 : PathSelection D 1 (some 1) := by
      by_cases h1 : PathSelection D 1 (some 1)
      · exact h1
      · simp only [h1, ↓reduceIte] at h; split at h <;> omega
    have ones := pathSelection_both_bits h0 h1 (by omega)
    exact ⟨ones, (cycleSelection_ones_iff D ones).mp ⟨0, h0⟩⟩
  · rintro ⟨ones, even⟩
    have hd : D = List.replicate D.length 1 := List.eq_replicate_iff.mpr ⟨rfl, ones⟩
    have p0 := pathSelection_ones D.length 0 (by omega)
    have p1 := pathSelection_ones D.length 1 (by omega)
    rw [← hd, show (0 + D.length) % 2 = 0 by omega] at p0
    rw [← hd, show (1 + D.length) % 2 = 1 by omega] at p1
    simp [cycleCount, p0, p1]

/-! ## Penalties for one and several cycles -/

/-- The single-cycle penalty from seed `b`, evaluated at the required degrees. -/
def cyclePenalty (D : List Nat) (b : Nat) : Int :=
  pathPenalty (D.map (fun n : Nat => (n : Int))) b (some b)

theorem cyclePenalty_nonneg (D : List Nat) (b : Nat) : 0 ≤ cyclePenalty D b :=
  pathPenalty_nonneg _ _ _

theorem cyclePenalty_eq_zero_iff (D : List Nat) (b : Nat) :
    cyclePenalty D b = 0 ↔ PathSelection D b (some b) := by
  unfold cyclePenalty
  rw [pathPenalty_eq_zero_iff]
  constructor
  · rintro ⟨e, he, h⟩
    have : e = b := by omega
    subst this; exact h
  · intro h; exact ⟨b, rfl, h⟩

/-- **Several cycles.** For a disjoint union of cycles with required degree lists `Ds`, the
carry vector is realizable exactly when `Σ_C F_{C,0} F_{C,1} = 0`. -/
theorem cycles_penalty_eq_zero_iff (Ds : List (List Nat)) :
    (Ds.map (fun D => cyclePenalty D 0 * cyclePenalty D 1)).sum = 0 ↔
      ∀ D, D ∈ Ds → CycleSelection D := by
  have seed : ∀ D, cyclePenalty D 0 * cyclePenalty D 1 = 0 ↔ CycleSelection D := by
    intro D
    rw [Int.mul_eq_zero, cyclePenalty_eq_zero_iff, cyclePenalty_eq_zero_iff,
      cycleSelection_iff_seeds]
  have nonneg : ∀ D, 0 ≤ cyclePenalty D 0 * cyclePenalty D 1 :=
    fun D => Int.mul_nonneg (cyclePenalty_nonneg D 0) (cyclePenalty_nonneg D 1)
  induction Ds with
  | nil => simp
  | cons D Ds ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    have rest : 0 ≤ (Ds.map (fun D => cyclePenalty D 0 * cyclePenalty D 1)).sum := by
      clear ih
      induction Ds with
      | nil => simp
      | cons E Ds ih' =>
        simp only [List.map_cons, List.sum_cons]
        have := nonneg E
        omega
    have hD := nonneg D
    constructor
    · intro h
      have h1 : cyclePenalty D 0 * cyclePenalty D 1 = 0 := by omega
      have h2 := ih.mp (by omega)
      intro E hE
      rcases hE with rfl | hE
      · exact (seed E).mp h1
      · exact h2 E hE
    · intro h
      have h1 := (seed D).mpr (h D (Or.inl rfl))
      have h2 := ih.mpr (fun E hE => h E (Or.inr hE))
      omega

end OpenNotebook
