import OpenNotebook.CarryCounting

set_option autoImplicit false
set_option warningAsError true

/-!
# The 48-versus-64 count of Theorem 3 (Note 13, *Two vertices per parameter*)

The twelve indices form three groups of four, `{0, …, 3}`, `{4, …, 7}`, `{8, …, 11}`. A triple is
*forbidden* when it meets every group and *permitted* otherwise.

* `accepted_count`: the prescribed table `F`, one at the empty set and at the permitted triples,
  accepts exactly `1 + binom(12, 3) - 4^3 = 157` inputs;
* `G_count`, `accept_eq`: the threshold gates `G_{i,j} = G_{i-1,j} ∨ (y_i ∧ G_{i-1,j-1})` test
  whether the first `i` bits contain at least `j` ones, and the acceptance
  `¬G_{12,1} ∨ (G_{12,3} ∧ ¬G_{12,4} ∧ ¬R)` computes `F`;
* `no_directions`: the final step of the proof. If at every permitted triple the directions at each
  center differ, and at every forbidden triple the directions at some center agree, the
  agreements at a center form a matching between the two other groups, covering at most four
  forbidden triples; twelve centers cover at most `48 < 64`, a contradiction. The directions take
  values in an arbitrary type, as the projective directions of the note do.

`PfaffianTriples.no_pfaffian_table` derives these directions from principal Pfaffians on at most
three pins, through the rank-one blocks; the reduction from the claimed single Pfaffian to those
principal Pfaffians, through the path-exchange identity, is not formalized.
-/

namespace OpenNotebook.TripleObstruction

open OpenNotebook

/-- The group of an index. -/
def group (i : Nat) : Nat := i / 4

/-- A triple of distinct indices is forbidden when it meets all three groups. -/
def Forbidden (i j k : Nat) : Prop := group i ≠ group j ∧ group j ≠ group k ∧ group i ≠ group k

instance (i j k : Nat) : Decidable (Forbidden i j k) := by unfold Forbidden; infer_instance

/-! ## The prescribed table -/

/-- The bits of group `g`. -/
def groupBits (y : List Bool) (g : Nat) : List Bool := (y.drop (4 * g)).take 4

/-- The table `F`: one at the empty set and at triples missing a group. -/
def tableF (y : List Bool) : Bool :=
  y.count true == 0 ||
    (y.count true == 3 && !((groupBits y 0).any id && (groupBits y 1).any id &&
      (groupBits y 2).any id))

set_option maxRecDepth 100000 in
/-- **157 accepted inputs.** -/
theorem accepted_count : (allBoolLists 12).countP tableF = 157 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem forbidden_count :
    ((List.range 12).flatMap fun i => (List.range 12).flatMap fun j => (List.range 12).filter
      fun k => decide (i < j ∧ j < k ∧ Forbidden i j k)).length = 64 ∧
    ((List.range 12).flatMap fun i => (List.range 12).flatMap fun j => (List.range 12).filter
      fun k => decide (i < j ∧ j < k)).length = 220 := by
  decide

/-! ## The threshold circuit -/

/-- `Grev ys j` for the reversed prefix `ys`: the gate `G_{i,j}` of the note. -/
def Grev : List Bool → Nat → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | y :: ys, j + 1 => Grev ys (j + 1) || (y && Grev ys j)

/-- `G_{i,j}` tests whether the bits contain at least `j` ones. -/
theorem G_count (ys : List Bool) (j : Nat) : Grev ys j = decide (j ≤ ys.count true) := by
  induction ys generalizing j with
  | nil => cases j <;> simp [Grev]
  | cons y ys ih =>
    cases j with
    | zero => simp [Grev]
    | succ j =>
      simp only [Grev, ih, List.count_cons]
      cases y <;> simp <;> omega

/-- The acceptance gate `¬G_{12,1} ∨ (G_{12,3} ∧ ¬G_{12,4} ∧ ¬R)`, with `R` the AND of the three
within-group ORs. -/
def accept (y : List Bool) : Bool :=
  !Grev y.reverse 1 ||
    (Grev y.reverse 3 && !Grev y.reverse 4 &&
      !((groupBits y 0).any id && (groupBits y 1).any id && (groupBits y 2).any id))

set_option maxRecDepth 100000 in
theorem accept_eq : ∀ y ∈ allBoolLists 12, accept y = tableF y := by
  decide +kernel

/-! ## The count of agreements -/

def G0 : List Nat := [0, 1, 2, 3]
def G1 : List Nat := [4, 5, 6, 7]
def G2 : List Nat := [8, 9, 10, 11]

theorem countP_or3_le {α : Type} (l : List α) (p q r s : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true ∨ s x = true) :
    l.countP p ≤ l.countP q + l.countP r + l.countP s := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons]
    have hx := h x List.mem_cons_self
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> cases hs : s x <;> simp_all <;> omega

theorem sum_le_sum {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x List.mem_cons_self
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

/-- **No directions realize the table.** -/
theorem no_directions {α : Type} [DecidableEq α] (dir : Nat → Nat → α)
    (hperm : ∀ i j k, i < 12 → j < 12 → k < 12 → i ≠ j → i ≠ k → j ≠ k → ¬ Forbidden i j k →
      dir i j ≠ dir i k)
    (hforb : ∀ a ∈ G0, ∀ b ∈ G1, ∀ c ∈ G2,
      dir a b = dir a c ∨ dir b a = dir b c ∨ dir c a = dir c b) : False := by
  -- at a center, a neighbor in one group agrees with at most one neighbor in another group
  have uniq : ∀ x y, x < 12 → y < 12 → ∀ (L : List Nat), L.Nodup → (∀ z ∈ L, z < 12) →
      (∀ z ∈ L, z ≠ x ∧ z ≠ y) → (∀ z ∈ L, ∀ z' ∈ L, group z = group z') →
      L.countP (fun z => decide (dir x y = dir x z)) ≤ 1 := by
    intro x y hx hy L hnd hL hne hg
    apply countP_le_one_of_unique L _ hnd
    intro z z' hz hz' e e'
    simp only [decide_eq_true_eq] at e e'
    by_cases hzz : z = z'
    · exact hzz
    · exfalso
      refine hperm x z z' hx (hL z hz) (hL z' hz') (hne z hz).1.symm (hne z' hz').1.symm hzz ?_
        (e.symm.trans e')
      unfold Forbidden
      rintro ⟨-, h2, -⟩
      exact h2 (hg z hz z' hz')
  have g1 : ∀ z ∈ G1, ∀ z' ∈ G1, group z = group z' := by decide
  have g2 : ∀ z ∈ G2, ∀ z' ∈ G2, group z = group z' := by decide
  have n1 : G1.Nodup := by decide
  have n2 : G2.Nodup := by decide
  have b1 : ∀ z ∈ G1, z < 12 := by decide
  have b2 : ∀ z ∈ G2, z < 12 := by decide
  -- every forbidden triple is covered
  have total : (G0.map fun a => (G1.map fun b => G2.countP fun c =>
      decide (dir a b = dir a c) || decide (dir b a = dir b c) || decide (dir c a = dir c b)).sum).sum
      = 64 := by
    have : ∀ a ∈ G0, (G1.map fun b => G2.countP fun c =>
        decide (dir a b = dir a c) || decide (dir b a = dir b c) ||
          decide (dir c a = dir c b)).sum = 16 := by
      intro a ha
      have : ∀ b ∈ G1, (G2.countP fun c => decide (dir a b = dir a c) ||
          decide (dir b a = dir b c) || decide (dir c a = dir c b)) = 4 := by
        intro b hb
        rw [List.countP_eq_length.2]
        · rfl
        · intro c hc
          rcases hforb a ha b hb c hc with h | h | h <;> simp [h]
      rw [sum_map_congr_nat _ _ (fun _ => 4) this]
      rfl
    rw [sum_map_congr_nat _ _ (fun _ => 16) this]
    rfl
  -- at most twelve agreements per index of the first group
  have bound : ∀ a ∈ G0, (G1.map fun b => G2.countP fun c =>
      decide (dir a b = dir a c) || decide (dir b a = dir b c) ||
        decide (dir c a = dir c b)).sum ≤ 12 := by
    intro a ha
    have ha' : a < 4 := by simp only [G0, List.mem_cons, List.mem_nil_iff, or_false] at ha; omega
    have step : ∀ b ∈ G1, (G2.countP fun c => decide (dir a b = dir a c) ||
        decide (dir b a = dir b c) || decide (dir c a = dir c b)) ≤
        2 + G2.countP (fun c => decide (dir c a = dir c b)) := by
      intro b hb
      have hb' : 4 ≤ b ∧ b < 8 := by
        simp only [G1, List.mem_cons, List.mem_nil_iff, or_false] at hb; omega
      have u1 := uniq a b (by omega) (by omega) G2 n2 b2
        (fun z hz => by simp only [G2, List.mem_cons, List.mem_nil_iff, or_false] at hz; omega) g2
      have u2 := uniq b a (by omega) (by omega) G2 n2 b2
        (fun z hz => by simp only [G2, List.mem_cons, List.mem_nil_iff, or_false] at hz; omega) g2
      have := countP_or3_le G2 (fun c => decide (dir a b = dir a c) ||
        decide (dir b a = dir b c) || decide (dir c a = dir c b)) (fun c => decide (dir a b = dir a c))
        (fun c => decide (dir b a = dir b c)) (fun c => decide (dir c a = dir c b))
        (fun c _ h => by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
          exact or_assoc.1 h)
      omega
    have hC : (G1.map fun b => G2.countP (fun c => decide (dir c a = dir c b))).sum ≤ 4 := by
      rw [sum_countP_swap G1 G2 (fun b c => decide (dir c a = dir c b))]
      have : ∀ c ∈ G2, G1.countP (fun b => decide (dir c a = dir c b)) ≤ 1 := by
        intro c hc
        have hc' : 8 ≤ c ∧ c < 12 := by
          simp only [G2, List.mem_cons, List.mem_nil_iff, or_false] at hc; omega
        exact uniq c a (by omega) (by omega) G1 n1 b1
          (fun z hz => by simp only [G1, List.mem_cons, List.mem_nil_iff, or_false] at hz; omega) g1
      exact sum_map_le_nat _ _ 1 this
    have hs := sum_le_sum G1 _ (fun b => 2 + G2.countP (fun c => decide (dir c a = dir c b))) step
    rw [sum_map_add_nat G1 (fun _ => 2)] at hs
    have h8 : (G1.map fun _ => 2).sum = 8 := rfl
    omega
  have := sum_map_le_nat G0 _ 12 bound
  have hl : G0.length = 4 := rfl
  rw [hl, total] at this
  omega

end OpenNotebook.TripleObstruction
