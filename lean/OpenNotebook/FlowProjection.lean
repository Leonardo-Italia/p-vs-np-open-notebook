import OpenNotebook.FlowNetworks
import OpenNotebook.SignedWindows

set_option autoImplicit false
set_option warningAsError true

/-!
# Integral flows cannot project onto `R` (Note 21, Section 4)

A network with integral bounds and balances *realizes* a relation on four bits through four of its
arcs when a bit vector is in the relation exactly when some feasible integral flow takes those bit
values on the four arcs. All other arcs are hidden and may have any integral bounds; the four
designated arcs may have any bounds too, and only their values `0` and `1` are read.

* `no_flow_realization`: for every complement pattern `c`, no network realizes the relation
  `{y | y xor c ∈ R}`, where `R = {0000, 0111, 1011, 1101, 1110}`. With `c = 0` this is
  `no_flow_realization_R`. A relabeling of the bits is a different choice of the four arcs, and
  `R` is symmetric, so relabelings are included.
* `flip_feasible`, `flip_realizes`: complements can also be absorbed into the network, as the note
  says: reversing an arc, with bounds `[1 - hi, 1 - lo]` and the balances of its endpoints adjusted,
  turns the feasible flows into the feasible flows of the original network with `1 - f` on that
  arc, and so complements the corresponding bit of the realized relation.
* `no_flow_control`: for every positive control `A^q C` with `q ≥ 1`, no network with one unit arc
  per observed bit `x_i`, `z_i`, possibly complemented, has the cyclic solutions as the projection
  of its feasible integral flows. This combines `no_flow_realization` with `positive_projection`.

The proof follows the note. A baseline flow realizes `0000`. On the four designated arcs, put
`i → j` when the end of the step that flips bit `i` reaches the start of the step that flips bit
`j` by hidden residual steps of the baseline.

* `no_short_cycle`: a closed walk through designated steps of at most two bits shortens to one
  with distinct sources, and augmenting along it is feasible and flips one or two bits, which is
  not in `R`. So there are no loops and no opposite pairs.
* `triangle`: for each triple, the difference between a flow realizing the triple and the
  baseline is a circulation. A closed conformal walk through one designated arc of the triple
  flips a set of bits containing it and avoiding the fourth bit, so it flips the whole triple; its
  hidden segments form a cyclic triangle.
* `tournament`: four cyclic triples and no opposite pairs are incompatible.
-/

namespace OpenNotebook

namespace Flows

/-! ## Walks through a given step -/

/-- A walk back from the end of `t` to its start closes, after shortening, into a closed walk
starting with `t` whose steps have distinct sources. -/
theorem closed_through (N : Network) (t : Step) (rest : List Step)
    (h : IsWalk N (dst N t) rest (src N t)) :
    ∃ w, IsWalk N (src N t) (t :: w) (src N t) ∧ (∀ s ∈ w, s ∈ rest) ∧
      ((t :: w).map (src N)).Nodup := by
  obtain ⟨w, h1, h2, h3, h4⟩ := short_walk N rest (dst N t) (src N t) h
  refine ⟨w, ⟨rfl, h1⟩, h2, ?_⟩
  rw [List.map_cons, List.nodup_cons]
  exact ⟨h4, h3⟩

theorem nodup_of_map {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map_of_mem ha), ih h.2⟩

/-- The change of a walk without repeated steps on an arc used by at most one of its steps. -/
theorem aug_single (w : List Step) (t : Step) (hnd : w.Nodup)
    (h : ∀ s ∈ w, s.arc = t.arc → s = t) :
    aug w t.arc = if t ∈ w then (if t.fwd then 1 else -1) else 0 := by
  induction w with
  | nil => simp [aug]
  | cons s w ih =>
    rw [List.nodup_cons] at hnd
    rw [aug_cons, ih hnd.2 (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    by_cases hs : s.arc = t.arc
    · have hst := h s (by simp) hs
      subst hst
      simp [hnd.1]
    · have hne : t ≠ s := fun e => hs (by rw [e])
      simp [hs, hne]

/-- Every walk is either made of steps satisfying `P` or has a first step that does not. -/
theorem split_first (P : Step → Prop) (w : List Step) :
    (∀ s ∈ w, P s) ∨ ∃ A t B, w = A ++ t :: B ∧ (∀ s ∈ A, P s) ∧ ¬ P t := by
  induction w with
  | nil => exact Or.inl (by simp)
  | cons s w ih =>
    by_cases hs : P s
    · rcases ih with h | ⟨A, t, B, rfl, hA, ht⟩
      · exact Or.inl (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hs
          · exact h x hx)
      · refine Or.inr ⟨s :: A, t, B, rfl, fun x hx => ?_, ht⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hs
        · exact hA x hx
    · exact Or.inr ⟨[], s, w, rfl, by simp, hs⟩

/-! ## The relation `R` on four bits -/

def bit (b : Bool) : Int := if b then 1 else 0

/-- `R` as a relation on bit vectors indexed by `Fin 4`. -/
def inR (T : Fin 4 → Bool) : Prop := [T 0, T 1, T 2, T 3] ∈ SignedWindows.projR

/-- A network realizes `P` through the arcs `d`: a bit vector satisfies `P` exactly when some
feasible integral flow takes its values on the arcs `d`. -/
def Realizes (N : Network) (d : Fin 4 → Nat) (P : (Fin 4 → Bool) → Prop) : Prop :=
  ∀ y : Fin 4 → Bool, (∃ f, Feasible N f ∧ ∀ i, f (d i) = bit (y i)) ↔ P y

theorem eta4 (T : Fin 4 → Bool) : ∀ m : Fin 4, T m = [T 0, T 1, T 2, T 3].getD m.val false
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨n + 4, h⟩ => absurd h (by omega)

theorem inR_zero : inR (fun _ => false) := by
  unfold inR
  decide

/-- The four words of weight three. -/
theorem inR_drop (l : Fin 4) : inR (fun m => decide (m ≠ l)) := by
  unfold inR
  revert l
  decide

theorem small_table : ∀ t0 t1 t2 t3 : Bool, ∀ i j : Fin 4,
    [t0, t1, t2, t3].getD i.val false = true →
    (∀ m : Fin 4, [t0, t1, t2, t3].getD m.val false = true → m = i ∨ m = j) →
    [t0, t1, t2, t3] ∉ SignedWindows.projR := by
  decide

/-- A word with one or two ones is not in `R`. -/
theorem not_inR_small (T : Fin 4 → Bool) (i j : Fin 4) (hi : T i = true)
    (hsub : ∀ m, T m = true → m = i ∨ m = j) : ¬ inR T := by
  unfold inR
  refine small_table (T 0) (T 1) (T 2) (T 3) i j ?_ ?_
  · rw [← eta4 T i]
    exact hi
  · intro m hm
    rw [← eta4 T m] at hm
    exact hsub m hm

theorem triple_table : ∀ t0 t1 t2 t3 : Bool, ∀ a l m : Fin 4,
    [t0, t1, t2, t3].getD a.val false = true → [t0, t1, t2, t3].getD l.val false = false →
    [t0, t1, t2, t3] ∈ SignedWindows.projR → m ≠ l → [t0, t1, t2, t3].getD m.val false = true := by
  decide

/-- A word of `R` with a one and a zero at given places has ones everywhere else. -/
theorem inR_triple (T : Fin 4 → Bool) (a l : Fin 4) (ha : T a = true) (hl : T l = false)
    (h : inR T) (m : Fin 4) (hm : m ≠ l) : T m = true := by
  rw [eta4 T m]
  refine triple_table (T 0) (T 1) (T 2) (T 3) a l m ?_ ?_ h hm
  · rw [← eta4 T a]
    exact ha
  · rw [← eta4 T l]
    exact hl

theorem fin4_pair : ∀ a b b' l x : Fin 4, a ≠ b → a ≠ b' → a ≠ l → b ≠ b' → b ≠ l → b' ≠ l →
    x ≠ a → x ≠ l → x = b ∨ x = b' := by
  decide

theorem fin4_four : ∀ a l x y m : Fin 4, a ≠ l → x ≠ a → x ≠ l → y ≠ a → y ≠ l → x ≠ y →
    m = a ∨ m = l ∨ m = x ∨ m = y := by
  decide

theorem fin4_other : ∀ i : Fin 4, ∃ l : Fin 4, l ≠ i := by
  decide

/-- **The last step of the note.** If every pair carries at most one direction, the four triples
cannot all be cyclic. The variable `bij` stands for the arc `i → j`. -/
theorem tournament : ∀ b01 b02 b03 b12 b13 b23 b10 b20 b30 b21 b31 b32 : Bool,
    (b01 && b10) = false → (b02 && b20) = false → (b03 && b30) = false →
    (b12 && b21) = false → (b13 && b31) = false → (b23 && b32) = false →
    ((b01 && b12 && b20) || (b02 && b21 && b10)) = true →
    ((b01 && b13 && b30) || (b03 && b31 && b10)) = true →
    ((b02 && b23 && b30) || (b03 && b32 && b20)) = true →
    ((b12 && b23 && b31) || (b13 && b32 && b21)) = true → False := by
  decide

theorem and_false_of (p q : Prop) [Decidable p] [Decidable q] (h : p → q → False) :
    (decide p && decide q) = false := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem cyc_of (p q r p' q' r' : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable p']
    [Decidable q'] [Decidable r'] (h : (p ∧ q ∧ r) ∨ (p' ∧ q' ∧ r')) :
    ((decide p && decide q && decide r) || (decide p' && decide q' && decide r')) = true := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]

/-! ## The projection argument -/

section Projection

variable (N : Network) (d : Fin 4 → Nat) (c : Fin 4 → Bool) (f0 : Nat → Int)

/-- The step that flips bit `i` from its baseline value `c i`. -/
def sd (i : Fin 4) : Step := ⟨d i, !c i⟩

/-- Hidden residual steps of the baseline `f0`. -/
def OK (s : Step) : Prop := Residual N f0 s ∧ ∀ m, s.arc ≠ d m

/-- The digraph on the four designated arcs. -/
def Dg (i j : Fin 4) : Prop := Reach N (OK N d f0) (dst N (sd d c i)) (src N (sd d c j))

theorem xor_xor (T c : Fin 4 → Bool) : (fun i => (T i ^^ c i) ^^ c i) = T := by
  funext i
  cases T i <;> cases c i <;> rfl

/-- A flow for every word of the relation. -/
theorem word_flow (hR : Realizes N d (fun y => inR (fun i => y i ^^ c i))) (T : Fin 4 → Bool)
    (hT : inR T) : ∃ f, Feasible N f ∧ ∀ i, f (d i) = bit (T i ^^ c i) := by
  apply (hR (fun i => T i ^^ c i)).mpr
  show inR (fun i => (T i ^^ c i) ^^ c i)
  rw [xor_xor]
  exact hT

/-- The word of every feasible flow with bit values. -/
theorem flow_word (hR : Realizes N d (fun y => inR (fun i => y i ^^ c i))) (f : Nat → Int)
    (hf : Feasible N f) (T : Fin 4 → Bool) (h : ∀ i, f (d i) = bit (T i ^^ c i)) : inR T := by
  have := (hR (fun i => T i ^^ c i)).mp ⟨f, hf, h⟩
  change inR (fun i => (T i ^^ c i) ^^ c i) at this
  rw [xor_xor] at this
  exact this

/-- **Augmenting along a closed walk of hidden residual and designated steps** gives a feasible
flow; its word has a one exactly at the bits whose designated step the walk uses. -/
theorem cycle_word (hinj : ∀ i j, d i = d j → i = j)
    (hR : Realizes N d (fun y => inR (fun i => y i ^^ c i)))
    (hf0 : Feasible N f0) (hf0d : ∀ i, f0 (d i) = bit (c i))
    (hres : ∀ i, Residual N f0 (sd d c i))
    (u : Nat) (w : List Step) (hw : IsWalk N u w u) (hnd : (w.map (src N)).Nodup)
    (hok : ∀ s ∈ w, OK N d f0 s ∨ ∃ m, s = sd d c m) :
    inR (fun m => decide (sd d c m ∈ w)) := by
  have hfe := augment_feasible N f0 hf0 u w hw (fun s hs => by
    rcases hok s hs with h | ⟨m, rfl⟩
    · exact h.1
    · exact hres m) hnd
  apply flow_word N d c hR _ hfe
  intro j
  show f0 (d j) + aug w (sd d c j).arc = bit (decide (sd d c j ∈ w) ^^ c j)
  rw [aug_single w (sd d c j) (nodup_of_map _ _ hnd) (by
    intro s hs harc
    rcases hok s hs with h | ⟨m, rfl⟩
    · exact absurd harc (h.2 j)
    · rw [hinj m j harc]), hf0d j]
  by_cases hm : sd d c j ∈ w
  · simp only [hm, ↓reduceIte, decide_true]
    show bit (c j) + (if (!c j) = true then 1 else -1) = bit (true ^^ c j)
    cases c j <;> rfl
  · simp only [hm, ↓reduceIte, decide_false]
    cases c j <;> rfl

/-- **No loops and no opposite pairs.** A walk back from the end of the designated step of `i`
to its start, through hidden residual steps and the designated step of `j`, is impossible. -/
theorem no_short_cycle (hinj : ∀ i j, d i = d j → i = j)
    (hR : Realizes N d (fun y => inR (fun i => y i ^^ c i)))
    (hf0 : Feasible N f0) (hf0d : ∀ i, f0 (d i) = bit (c i))
    (hres : ∀ i, Residual N f0 (sd d c i)) (i j : Fin 4) (rest : List Step)
    (h : IsWalk N (dst N (sd d c i)) rest (src N (sd d c i)))
    (hok : ∀ s ∈ rest, OK N d f0 s ∨ s = sd d c j) : False := by
  obtain ⟨w, hw, hsub, hnd⟩ := closed_through N (sd d c i) rest h
  have hword := cycle_word N d c f0 hinj hR hf0 hf0d hres _ (sd d c i :: w) hw hnd (by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Or.inr ⟨i, rfl⟩
    · rcases hok s (hsub s hs) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨j, h⟩)
  refine not_inR_small _ i j (by simp) ?_ hword
  intro m hm
  simp only [decide_eq_true_eq, List.mem_cons] at hm
  rcases hm with hm | hm
  · exact Or.inl (hinj m i (congrArg Step.arc hm))
  · rcases hok _ (hsub _ hm) with h | h
    · exact absurd rfl (h.2 m)
    · exact Or.inr (hinj m j (congrArg Step.arc h))

theorem no_pair (hinj : ∀ i j, d i = d j → i = j)
    (hR : Realizes N d (fun y => inR (fun i => y i ^^ c i)))
    (hf0 : Feasible N f0) (hf0d : ∀ i, f0 (d i) = bit (c i))
    (hres : ∀ i, Residual N f0 (sd d c i)) (i j : Fin 4)
    (hij : Dg N d c f0 i j) (hji : Dg N d c f0 j i) : False := by
  obtain ⟨p, hp, hpok⟩ := hij
  obtain ⟨q, hq, hqok⟩ := hji
  refine no_short_cycle N d c f0 hinj hR hf0 hf0d hres i j (p ++ sd d c j :: q)
    ((isWalk_append N p _ _ _).mpr ⟨_, hp, rfl, hq⟩) (fun s hs => ?_)
  rcases List.mem_append.mp hs with hs | hs
  · exact Or.inl (hpok s hs)
  · rcases List.mem_cons.mp hs with hs | hs
    · exact Or.inr hs
    · exact Or.inl (hqok s hs)

/-- **A cyclic triangle on every triple.** If `a, b, b', l` are the four bits, the triple
`a, b, b'` is cyclic. -/
theorem triangle (hd : ∀ i, d i < N.arcs.length) (hinj : ∀ i j, d i = d j → i = j)
    (hR : Realizes N d (fun y => inR (fun i => y i ^^ c i)))
    (hf0 : Feasible N f0) (hf0d : ∀ i, f0 (d i) = bit (c i))
    (hres : ∀ i, Residual N f0 (sd d c i)) (a b b' l : Fin 4)
    (hab : a ≠ b) (hab' : a ≠ b') (hal : a ≠ l) (hbb' : b ≠ b') (hbl : b ≠ l) (hb'l : b' ≠ l) :
    (Dg N d c f0 a b ∧ Dg N d c f0 b b' ∧ Dg N d c f0 b' a) ∨
      (Dg N d c f0 a b' ∧ Dg N d c f0 b' b ∧ Dg N d c f0 b a) := by
  obtain ⟨g, hg, hgd⟩ := word_flow N d c hR (fun m => decide (m ≠ l)) (inR_drop l)
  obtain ⟨δ, hδk⟩ : ∃ δ : Nat → Int, ∀ k, δ k = g k - f0 k := ⟨fun k => g k - f0 k, fun _ => rfl⟩
  have hδ : ∀ v, net N δ v = 0 := by
    intro v
    rw [show δ = fun k => g k - f0 k from funext hδk, net_sub, hg.2 v, hf0.2 v]
    omega
  have hδd : ∀ m, δ (d m) = if m = l then 0 else (if c m then -1 else 1) := by
    intro m
    rw [hδk, hgd m, hf0d m]
    by_cases hm : m = l <;> cases c m <;> simp [hm, bit]
  have hsdl : ∀ m, m ≠ l → Conformal N δ (sd d c m) := by
    intro m hm
    refine ⟨hd m, ?_⟩
    show if (!c m) = true then 0 < δ (d m) else δ (d m) < 0
    rw [hδd m]
    cases c m <;> simp [hm]
  have hconf : ∀ s, Conformal N δ s → OK N d f0 s ∨ ∃ m, m ≠ l ∧ s = sd d c m := by
    intro s hs
    obtain ⟨e, fw⟩ := s
    obtain ⟨he, hsgn⟩ := hs
    by_cases hh : ∀ m, e ≠ d m
    · left
      refine ⟨⟨he, ?_⟩, hh⟩
      have hb := hg.1 e he
      have hb0 := hf0.1 e he
      have := hδk e
      cases fw
      · have : δ e < 0 := by simpa using hsgn
        show lo N e < f0 e
        omega
      · have : 0 < δ e := by simpa using hsgn
        show f0 e < hi N e
        omega
    · right
      obtain ⟨m, rfl⟩ : ∃ m, e = d m :=
        Classical.byContradiction fun hne => hh fun m hm => hne ⟨m, hm⟩
      refine ⟨m, fun hml => ?_, ?_⟩
      · subst hml
        rw [hδd] at hsgn
        cases fw <;> simp at hsgn
      · rw [hδd m] at hsgn
        by_cases hml : m = l
        · subst hml
          cases fw <;> simp at hsgn
        · simp only [hml, ↓reduceIte] at hsgn
          unfold sd
          cases fw <;> cases hcm : c m <;> simp [hcm] at hsgn ⊢
  obtain ⟨p, hp, hpc⟩ := conformal_reach_step N δ hδ (sd d c a) (hsdl a hal)
  obtain ⟨w, hw, hsub, hnd⟩ := closed_through N (sd d c a) p hp
  have hwok : ∀ s ∈ w, OK N d f0 s ∨ ∃ m, m ≠ l ∧ s = sd d c m :=
    fun s hs => hconf s (hpc s (hsub s hs))
  have hword := cycle_word N d c f0 hinj hR hf0 hf0d hres _ (sd d c a :: w) hw hnd (by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Or.inr ⟨a, rfl⟩
    · rcases hwok s hs with h | ⟨m, _, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, h⟩)
  have hsd_ne : ∀ m m', m ≠ m' → sd d c m ≠ sd d c m' :=
    fun m m' hmm e => hmm (hinj m m' (congrArg Step.arc e))
  have hnotok : ∀ m, ¬ OK N d f0 (sd d c m) := fun m h => h.2 m rfl
  have hl : decide (sd d c l ∈ sd d c a :: w) = false := by
    simp only [decide_eq_false_iff_not, List.mem_cons, not_or]
    refine ⟨hsd_ne l a (Ne.symm hal), fun hmem => ?_⟩
    rcases hwok _ hmem with h | ⟨m, hm, h⟩
    · exact hnotok l h
    · exact hm (hinj l m (congrArg Step.arc h)).symm
  have hall := inR_triple _ a l (by simp) hl hword
  have hin : ∀ m, m ≠ l → m ≠ a → sd d c m ∈ w := by
    intro m hml hma
    have := hall m hml
    simp only [decide_eq_true_eq, List.mem_cons] at this
    rcases this with h | h
    · exact absurd (hinj m a (congrArg Step.arc h)) hma
    · exact h
  rw [List.map_cons, List.nodup_cons] at hnd
  have hwnd : w.Nodup := nodup_of_map _ _ hnd.2
  -- every step of `w` is hidden residual or designated for a bit other than `a` and `l`
  have hF : ∀ s ∈ w, OK N d f0 s ∨ ∃ m, m ≠ l ∧ m ≠ a ∧ s = sd d c m := by
    intro s hs
    rcases hwok s hs with h | ⟨m, hm, rfl⟩
    · exact Or.inl h
    · refine Or.inr ⟨m, hm, fun hma => ?_, rfl⟩
      subst hma
      exact hnd.1 (List.mem_map_of_mem hs)
  have hwalk : IsWalk N (dst N (sd d c a)) w (src N (sd d c a)) := hw.2
  -- the first designated step
  rcases split_first (OK N d f0) w with h1 | ⟨A1, t1, B1, rfl, hA1, ht1⟩
  · exact absurd (h1 _ (hin b hbl (Ne.symm hab))) (hnotok b)
  obtain ⟨x, hxl, hxa, rfl⟩ : ∃ x, x ≠ l ∧ x ≠ a ∧ t1 = sd d c x := by
    rcases hF t1 (by simp) with h | h
    · exact absurd h ht1
    · exact h
  have hB1 : ∀ m, m ≠ l → m ≠ a → m ≠ x → sd d c m ∈ B1 := by
    intro m hml hma hmx
    have := hin m hml hma
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h | h | h
    · exact absurd (hA1 _ h) (hnotok m)
    · exact absurd h (hsd_ne m x hmx)
    · exact h
  have hnd1 := List.nodup_append.mp hwnd
  have hxB1 : sd d c x ∉ B1 := (List.nodup_cons.mp hnd1.2.1).1
  obtain ⟨z, hzl, hza, hzx⟩ : ∃ z, z ≠ l ∧ z ≠ a ∧ z ≠ x := by
    rcases fin4_pair a b b' l x hab hab' hal hbb' hbl hb'l hxa hxl with h | h
    · exact ⟨b', hb'l, Ne.symm hab', fun e => hbb' (e.trans h).symm⟩
    · exact ⟨b, hbl, Ne.symm hab, fun e => hbb' (e.trans h)⟩
  -- the second designated step
  rcases split_first (OK N d f0) B1 with h2 | ⟨A2, t2, B2, rfl, hA2, ht2⟩
  · exact absurd (h2 _ (hB1 z hzl hza hzx)) (hnotok z)
  obtain ⟨y, hyl, hya, rfl⟩ : ∃ y, y ≠ l ∧ y ≠ a ∧ t2 = sd d c y := by
    rcases hF t2 (by simp) with h | h
    · exact absurd h ht2
    · exact h
  have hxy : x ≠ y := fun e => hxB1 (by rw [e]; simp)
  have hnd2 := List.nodup_append.mp (List.nodup_cons.mp hnd1.2.1).2
  have hyB2 : sd d c y ∉ B2 := (List.nodup_cons.mp hnd2.2.1).1
  -- no further designated step
  have hB2 : ∀ s ∈ B2, OK N d f0 s := by
    intro s hs
    rcases hF s (by simp [hs]) with h | ⟨m, hml, hma, rfl⟩
    · exact h
    · exfalso
      rcases fin4_four a l x y m hal hxa hxl hya hyl hxy with e | e | e | e
      · exact hma e
      · exact hml e
      · subst e
        exact hxB1 (by simp [hs])
      · subst e
        exact hyB2 hs
  -- the three hidden segments
  obtain ⟨u1, hA1w, hrest⟩ := (isWalk_append N A1 _ _ _).mp hwalk
  obtain ⟨hu1, hrest⟩ := hrest
  obtain ⟨u2, hA2w, hrest⟩ := (isWalk_append N A2 _ _ _).mp hrest
  obtain ⟨hu2, hB2w⟩ := hrest
  have dax : Dg N d c f0 a x := ⟨A1, hu1 ▸ hA1w, hA1⟩
  have dxy : Dg N d c f0 x y := ⟨A2, hu2 ▸ hA2w, hA2⟩
  have dya : Dg N d c f0 y a := ⟨B2, hB2w, hB2⟩
  rcases fin4_pair a b b' l x hab hab' hal hbb' hbl hb'l hxa hxl with hx | hx <;>
    rcases fin4_pair a b b' l y hab hab' hal hbb' hbl hb'l hya hyl with hy | hy
  · exact absurd (hx.trans hy.symm) hxy
  · subst hx
    subst hy
    exact Or.inl ⟨dax, dxy, dya⟩
  · subst hx
    subst hy
    exact Or.inr ⟨dax, dxy, dya⟩
  · exact absurd (hx.trans hy.symm) hxy

end Projection

/-- **No integral flow network projects onto `R`, up to complements.** For every network with
integral bounds and balances, every choice of four of its arcs and every complement pattern `c`,
the bit vectors `y` realized by feasible integral flows on the four arcs are not the vectors with
`y xor c ∈ R`. -/
theorem no_flow_realization (N : Network) (d : Fin 4 → Nat) (c : Fin 4 → Bool)
    (hd : ∀ i, d i < N.arcs.length) :
    ¬ Realizes N d (fun y => inR (fun i => y i ^^ c i)) := by
  intro hR
  obtain ⟨f0, hf0, hf0d'⟩ := word_flow N d c hR (fun _ => false) inR_zero
  have hf0d : ∀ i, f0 (d i) = bit (c i) := fun i => by rw [hf0d' i]; simp
  -- the four arcs are distinct
  have hinj : ∀ i j, d i = d j → i = j := by
    intro i j hij
    apply Classical.byContradiction
    intro hne
    obtain ⟨g, _, hgd⟩ := word_flow N d c hR (fun m => decide (m ≠ i)) (inR_drop i)
    have h1 := hgd i
    have h2 := hgd j
    have h3 := hf0d i
    have h4 := hf0d j
    rw [← hij] at h2 h4
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_xor, Ne.symm hne,
      not_false_eq_true, decide_true, Bool.true_xor] at h1 h2
    cases hci : c i <;> cases hcj : c j <;> simp [hci, hcj, bit] at h1 h2 h3 h4 <;> omega
  -- each designated step is residual for the baseline
  have hres : ∀ i, Residual N f0 (sd d c i) := by
    intro i
    obtain ⟨l, hl⟩ := fin4_other i
    obtain ⟨g, hg, hgd⟩ := word_flow N d c hR (fun m => decide (m ≠ l)) (inR_drop l)
    have hb := hg.1 (d i) (hd i)
    have h1 := hgd i
    have h0 := hf0d i
    simp only [ne_eq, Ne.symm hl, not_false_eq_true, decide_true, Bool.true_xor] at h1
    refine ⟨hd i, ?_⟩
    show if (!c i) = true then f0 (d i) < hi N (d i) else lo N (d i) < f0 (d i)
    cases hci : c i <;> simp [hci, bit] at h0 h1 ⊢ <;> omega
  have pair := no_pair N d c f0 hinj hR hf0 hf0d hres
  have tri := triangle N d c f0 hd hinj hR hf0 hf0d hres
  classical
  exact tournament _ _ _ _ _ _ _ _ _ _ _ _
    (and_false_of _ _ (pair 0 1)) (and_false_of _ _ (pair 0 2)) (and_false_of _ _ (pair 0 3))
    (and_false_of _ _ (pair 1 2)) (and_false_of _ _ (pair 1 3)) (and_false_of _ _ (pair 2 3))
    (cyc_of _ _ _ _ _ _ (tri 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)))
    (cyc_of _ _ _ _ _ _ (tri 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)))
    (cyc_of _ _ _ _ _ _ (tri 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)))
    (cyc_of _ _ _ _ _ _ (tri 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)))

/-- The case without complements: no network realizes `R` itself. -/
theorem no_flow_realization_R (N : Network) (d : Fin 4 → Nat) (hd : ∀ i, d i < N.arcs.length) :
    ¬ Realizes N d inR := by
  have := no_flow_realization N d (fun _ => false) hd
  simpa using this

/-! ## Complements by reversing arcs -/

/-- Reverse arc `k`, with bounds `[1 - hi, 1 - lo]`, and adjust the balances of its endpoints. A
unit arc stays a unit arc. -/
def flipArc (N : Network) (k : Nat) : Network where
  arcs := N.arcs.set k ⟨hd N k, tl N k, 1 - hi N k, 1 - lo N k⟩
  bal := fun v => N.bal v - (ind (tl N k = v) - ind (hd N k = v))

/-- Complement the flow on arc `k`. -/
def flipFlow (f : Nat → Int) (k : Nat) : Nat → Int := fun j => if j = k then 1 - f j else f j

theorem flipFlow_flipFlow (f : Nat → Int) (k : Nat) : flipFlow (flipFlow f k) k = f := by
  funext j
  unfold flipFlow
  by_cases h : j = k <;> simp [h] <;> omega

theorem flip_length (N : Network) (k : Nat) : (flipArc N k).arcs.length = N.arcs.length :=
  List.length_set

theorem flip_getD (N : Network) (k : Nat) (hk : k < N.arcs.length) (j : Nat) :
    (flipArc N k).arcs.getD j default =
      if j = k then ⟨hd N k, tl N k, 1 - hi N k, 1 - lo N k⟩ else N.arcs.getD j default := by
  simp only [flipArc, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = k
  · subst h
    simp [hk]
  · simp [h, Ne.symm h]

theorem flip_tl (N : Network) (k : Nat) (hk : k < N.arcs.length) (j : Nat) :
    tl (flipArc N k) j = if j = k then hd N k else tl N j := by
  unfold tl
  rw [flip_getD N k hk]
  by_cases h : j = k <;> simp [h]

theorem flip_hd (N : Network) (k : Nat) (hk : k < N.arcs.length) (j : Nat) :
    hd (flipArc N k) j = if j = k then tl N k else hd N j := by
  unfold hd
  rw [flip_getD N k hk]
  by_cases h : j = k <;> simp [h]

theorem flip_lo (N : Network) (k : Nat) (hk : k < N.arcs.length) (j : Nat) :
    lo (flipArc N k) j = if j = k then 1 - hi N k else lo N j := by
  unfold lo
  rw [flip_getD N k hk]
  by_cases h : j = k <;> simp [h]

theorem flip_hi (N : Network) (k : Nat) (hk : k < N.arcs.length) (j : Nat) :
    hi (flipArc N k) j = if j = k then 1 - lo N k else hi N j := by
  unfold hi
  rw [flip_getD N k hk]
  by_cases h : j = k <;> simp [h]

theorem flip_net (N : Network) (k : Nat) (hk : k < N.arcs.length) (f : Nat → Int) (v : Nat) :
    net (flipArc N k) f v =
      net N (flipFlow f k) v - (ind (tl N k = v) - ind (hd N k = v)) := by
  unfold net
  rw [flip_length]
  have key : ∀ j, f j * (ind (tl (flipArc N k) j = v) - ind (hd (flipArc N k) j = v)) =
      flipFlow f k j * (ind (tl N j = v) - ind (hd N j = v)) -
        (if k = j then ind (tl N k = v) - ind (hd N k = v) else 0) := by
    intro j
    rw [flip_tl N k hk, flip_hd N k hk]
    unfold flipFlow
    by_cases h : j = k
    · subst h
      simp only [↓reduceIte, Int.sub_mul, Int.mul_sub, Int.one_mul]
      omega
    · simp [h, Ne.symm h]
  simp only [key]
  rw [isum_sub, isum_single _ List.nodup_range k (List.mem_range.mpr hk)]

/-- **Reversing an arc complements its flow.** The feasible flows of the network with arc `k`
reversed are exactly the feasible flows of the original network with `1 - f` on arc `k`. -/
theorem flip_feasible (N : Network) (k : Nat) (hk : k < N.arcs.length) (f : Nat → Int) :
    Feasible (flipArc N k) f ↔ Feasible N (flipFlow f k) := by
  unfold Feasible
  rw [flip_length]
  have hbal : ∀ v, (flipArc N k).bal v = N.bal v - (ind (tl N k = v) - ind (hd N k = v)) :=
    fun _ => rfl
  constructor
  · rintro ⟨hb, hn⟩
    refine ⟨fun j hj => ?_, fun v => ?_⟩
    · have := hb j hj
      rw [flip_lo N k hk, flip_hi N k hk] at this
      unfold flipFlow
      by_cases h : j = k
      · subst h
        simp only [↓reduceIte] at this ⊢
        omega
      · simp only [h, ↓reduceIte] at this ⊢
        exact this
    · have := hn v
      rw [flip_net N k hk, hbal] at this
      omega
  · rintro ⟨hb, hn⟩
    refine ⟨fun j hj => ?_, fun v => ?_⟩
    · have := hb j hj
      rw [flip_lo N k hk, flip_hi N k hk]
      unfold flipFlow at this
      by_cases h : j = k
      · subst h
        simp only [↓reduceIte] at this ⊢
        omega
      · simp only [h, ↓reduceIte] at this ⊢
        exact this
    · have := hn v
      rw [flip_net N k hk, hbal]
      omega

/-- Complement bit `i` of a bit vector. -/
def flipBit (y : Fin 4 → Bool) (i : Fin 4) : Fin 4 → Bool := fun j => if j = i then !y j else y j

theorem flipBit_flipBit (y : Fin 4 → Bool) (i : Fin 4) : flipBit (flipBit y i) i = y := by
  funext j
  unfold flipBit
  by_cases h : j = i <;> simp [h]

/-- **Complements are absorbed by reversing arcs.** If no other designated arc is arc `d i`,
reversing it realizes the relation with bit `i` complemented. -/
theorem flip_realizes (N : Network) (d : Fin 4 → Nat) (i : Fin 4) (hk : d i < N.arcs.length)
    (hinj : ∀ j, d j = d i → j = i) (P : (Fin 4 → Bool) → Prop) :
    Realizes (flipArc N (d i)) d P ↔ Realizes N d (fun y => P (flipBit y i)) := by
  have key : ∀ y, (∃ f, Feasible (flipArc N (d i)) f ∧ ∀ j, f (d j) = bit (y j)) ↔
      (∃ g, Feasible N g ∧ ∀ j, g (d j) = bit (flipBit y i j)) := by
    intro y
    have hval : ∀ (f : Nat → Int) j, (∀ j, f (d j) = bit (y j)) →
        flipFlow f (d i) (d j) = bit (flipBit y i j) := by
      intro f j hfd
      unfold flipFlow flipBit
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceIte, hfd j]
        cases y j <;> rfl
      · have : d j ≠ d i := fun e => hj (hinj j e)
        simp only [this, hj, ↓reduceIte, hfd j]
    constructor
    · rintro ⟨f, hf, hfd⟩
      exact ⟨flipFlow f (d i), (flip_feasible N _ hk f).mp hf, fun j => hval f j hfd⟩
    · rintro ⟨g, hg, hgd⟩
      refine ⟨flipFlow g (d i), (flip_feasible N _ hk _).mpr (by rw [flipFlow_flipFlow]; exact hg),
        fun j => ?_⟩
      unfold flipBit at hgd
      unfold flipFlow
      by_cases hj : j = i
      · subst hj
        have := hgd j
        simp only [↓reduceIte] at this ⊢
        cases hy : y j <;> simp [hy, bit] at this ⊢ <;> omega
      · have hne : d j ≠ d i := fun e => hj (hinj j e)
        have := hgd j
        simp only [hne, hj, ↓reduceIte] at this ⊢
        exact this
  constructor
  · intro h y
    have : _ ↔ P (flipBit y i) := h (flipBit y i)
    rw [key, flipBit_flipBit] at this
    exact this
  · intro h y
    rw [key]
    have : _ ↔ P (flipBit (flipBit y i) i) := h (flipBit y i)
    rw [flipBit_flipBit] at this
    exact this

/-! ## The positive controls -/

theorem periodic_mod (x : Nat → Bool) (r : Nat) (hx : ∀ i, x (i + r) = x i) (i : Nat) :
    x (i % r) = x i := by
  have h : ∀ n a, x (a + r * n) = x a := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih => intro a; rw [Nat.mul_succ, ← Nat.add_assoc, hx, ih]
  have := h (i / r) (i % r)
  rw [Nat.mod_add_div] at this
  exact this.symm

/-- The rows of the positive control `A^q C`, here with `q + 1` blocks `A`. -/
abbrev control (q : Nat) : List SignedWindows.Row :=
  SignedWindows.reps (q + 1) ++ SignedWindows.blockC

theorem control_length (q : Nat) : (control q).length = 3 * q + 7 := by
  simp [control, SignedWindows.length_reps, SignedWindows.blockC]
  omega

theorem bit_value (f : Int) (h0 : 0 ≤ f) (h1 : f ≤ 1) : f = bit (decide (f = 1)) := by
  by_cases e : f = 1
  · simp [e, bit]
  · simp [e, bit]
    omega

theorem decide_bit (b : Bool) : decide (bit b = 1) = b := by
  cases b <;> decide

/-- **No direct flow model of a positive control.** For every `q`, there is no network with
integral bounds and balances that associates each observed bit `x_i` and `z_i` of the positive
control with its own unit arc (bounds within `[0, 1]`), possibly complemented, such that the
feasible integral flows project exactly onto the cyclic solutions. -/
theorem no_flow_control (q : Nat) (N : Network) (ax az : Nat → Nat) (cx cz : Nat → Bool)
    (hd : ∀ i < (control q).length, ax i < N.arcs.length ∧ az i < N.arcs.length)
    (hunit : ∀ i < (control q).length,
      0 ≤ lo N (ax i) ∧ hi N (ax i) ≤ 1 ∧ 0 ≤ lo N (az i) ∧ hi N (az i) ≤ 1) :
    ¬ ∀ x z : Nat → Bool,
      (∃ f, Feasible N f ∧ ∀ i < (control q).length,
        f (ax i) = bit (x i ^^ cx i) ∧ f (az i) = bit (z i ^^ cz i)) ↔
      SignedWindows.SolutionZ (control q) (fun i => x (i % (control q).length)) z := by
  intro hreal
  have hr := control_length q
  have h0 : 0 < (control q).length := by omega
  have h1 : 1 < (control q).length := by omega
  have h2 : 2 < (control q).length := by omega
  apply no_flow_realization N (fun i => [ax 0, ax 1, ax 2, az 0].getD i.val 0)
    (fun i => [cx 0, cx 1, cx 2, cz 0].getD i.val false)
  · intro i
    match i with
    | ⟨0, _⟩ => exact (hd 0 h0).1
    | ⟨1, _⟩ => exact (hd 1 h1).1
    | ⟨2, _⟩ => exact (hd 2 h2).1
    | ⟨3, _⟩ => exact (hd 0 h0).2
  intro y
  have hy0 := eta4 y 0
  show _ ↔ [y 0 ^^ cx 0, y 1 ^^ cx 1, y 2 ^^ cx 2, y 3 ^^ cz 0] ∈ SignedWindows.projR
  constructor
  · rintro ⟨f, hf, hfd⟩
    have hbin : ∀ k, k < N.arcs.length → 0 ≤ lo N k → hi N k ≤ 1 → f k = bit (decide (f k = 1)) :=
      fun k hk hl hh => bit_value (f k) (Int.le_trans hl (hf.1 k hk).1)
        (Int.le_trans (hf.1 k hk).2 hh)
    have hsol := (hreal (fun i => decide (f (ax i) = 1) ^^ cx i)
      (fun i => decide (f (az i) = 1) ^^ cz i)).mp ⟨f, hf, fun i hi => by
        obtain ⟨ha, hz⟩ := hd i hi
        obtain ⟨u1, u2, u3, u4⟩ := hunit i hi
        simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        exact ⟨hbin _ ha u1 u2, hbin _ hz u3 u4⟩⟩
    have hproj := (SignedWindows.positive_projection q _ _ _ _).mp ⟨_, _, hsol, rfl, rfl, rfl, rfl⟩
    have e0 : f (ax 0) = bit (y 0) := hfd 0
    have e1 : f (ax 1) = bit (y 1) := hfd 1
    have e2 : f (ax 2) = bit (y 2) := hfd 2
    have e3 : f (az 0) = bit (y 3) := hfd 3
    simp only [Nat.zero_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, e0, e1, e2, e3,
      decide_bit] at hproj
    exact hproj
  · intro hR
    obtain ⟨x, z, hsol, hx0, hx1, hx2, hz0⟩ := (SignedWindows.positive_projection q _ _ _ _).mpr hR
    have hper : (fun i => x (i % (control q).length)) = x :=
      funext fun i => periodic_mod x _ hsol.1 i
    obtain ⟨f, hf, hfd⟩ := (hreal x z).mpr (by rw [hper]; exact hsol)
    refine ⟨f, hf, fun i => ?_⟩
    match i with
    | ⟨0, _⟩ =>
      show f (ax 0) = bit (y 0)
      rw [(hfd 0 h0).1, hx0, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    | ⟨1, _⟩ =>
      show f (ax 1) = bit (y 1)
      rw [(hfd 1 h1).1, hx1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    | ⟨2, _⟩ =>
      show f (ax 2) = bit (y 2)
      rw [(hfd 2 h2).1, hx2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    | ⟨3, _⟩ =>
      show f (az 0) = bit (y 3)
      rw [(hfd 0 h0).2, hz0, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

end Flows

end OpenNotebook
