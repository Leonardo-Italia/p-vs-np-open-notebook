import OpenNotebook.SlackPropagation

set_option autoImplicit false
set_option warningAsError true

/-!
# The deficiency bound on true boundary variables (Note 01)

This module proves the first paragraph of the Note 01 section *Deficiency slack either limits
boundary variables or exposes forced bridges*. The matching graph `G` is a loopless graph on the
vertices below `n` (`Simple`); `I` is the set of unmarked vertices and its complement below `n` is
the set `B` of marked vertices, with `b = |B|`. The deficiency is `d = |I| - 2ν(G[I])`
(`SlackPropagation.defi`) and the slack is `s = b - d`.

* `tot_cov_weighted`: the handshake count with vertex weights.
* `marks_bound`: if deleting a set `D` of `δ` marked vertices leaves a perfect matching of `G`,
  then `δ ≤ s` and `δ ≡ s (mod 2)`: at least `d` marks must remain to match exposed internal
  vertices, and `|I| + b - δ` is even.
* `true_bound`: when every one of `t` true boundary variables deletes three distinct marks, so
  that `δ = 3t`, this gives `3t ≤ s` and `t ≡ s (mod 2)`.

The structural alternative with forced bridges (through the Tutte–Berge formula), the decision
cost and the sharpness paragraph are not formalized here; the finite examples of the sharpness
paragraph are in `ResidualExamples`.
-/

namespace OpenNotebook.DeficiencyBound

open OpenNotebook.MatchingExchange OpenNotebook.SlackPropagation

theorem tot_single (w : Nat → Nat) (a b : Nat) (hab : a ≠ b) : ∀ n,
    tot n (fun v => if a = v ∨ b = v then w v else 0) =
      (if a < n then w a else 0) + (if b < n then w b else 0)
  | 0 => by simp [tot]
  | k + 1 => by
    simp only [tot]
    rw [tot_single w a b hab k]
    by_cases ha : a = k
    · subst ha
      repeat' split
      all_goals omega
    · by_cases hb : b = k
      · subst hb
        repeat' split
        all_goals omega
      · have : ¬ (a = k ∨ b = k) := by omega
        simp only [this, ↓reduceIte, Nat.add_zero]
        repeat' split
        all_goals omega

theorem tot_zero : ∀ n, tot n (fun _ => 0) = 0
  | 0 => rfl
  | k + 1 => by simp only [tot, tot_zero k]

/-- The handshake count with vertex weights. -/
theorem tot_cov_weighted (n : Nat) (w : Nat → Nat) : ∀ (M : List Edge),
    (∀ p, p ∈ M → p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) →
    tot n (fun v => w v * cov M v) = (M.map (fun p => w p.1 + w p.2)).sum
  | [], _ => by
    rw [tot_congr _ (fun _ => 0) n (fun v _ => by simp [cov])]
    simp only [List.map_nil, List.sum_nil]
    exact tot_zero n
  | p :: M, hM => by
    have h := hM p List.mem_cons_self
    have hc : (fun v => w v * cov (p :: M) v) =
        fun v => w v * cov M v + (if p.1 = v ∨ p.2 = v then w v else 0) := by
      funext v
      rw [cov_cons]
      split <;> simp only [Nat.mul_add, Nat.mul_one, Nat.mul_zero]
    rw [hc, tot_add, tot_cov_weighted n w M (fun q hq => hM q (List.mem_cons_of_mem _ hq)),
      tot_single w p.1 p.2 h.2.2 n]
    simp only [h.1, h.2.1, ↓reduceIte, List.map_cons, List.sum_cons]
    omega

/-- The weight of the ends of the edges of `M` in `J`. -/
def ends (J : Nat → Bool) (M : List Edge) : Nat :=
  (M.map (fun p => (J p.1).toNat + (J p.2).toNat)).sum

/-- The edges of `M` inside `J`. -/
def inside (J : Nat → Bool) (M : List Edge) : List Edge := M.filter (fun p => J p.1 && J p.2)

theorem ends_le (I : Nat → Bool) : ∀ M : List Edge,
    ends I M ≤ 2 * (inside I M).length + ends (fun v => !I v) M
  | [] => by simp [ends, inside]
  | p :: M => by
    have ih := ends_le I M
    unfold ends inside at *
    dsimp only at ih
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases h1 : I p.1 <;> cases h2 : I p.2 <;>
      simp only [Bool.and_true, Bool.and_false, Bool.not_true,
        Bool.not_false, Bool.toNat_true, Bool.toNat_false, ↓reduceIte, Bool.false_eq_true,
        List.length_cons] <;> omega

theorem inside_matching {n : Nat} {E : List Edge} (hE : Simple n E) {D : Nat → Bool}
    {M : List Edge} (hM : IsPM n E D M) (I : Nat → Bool) : IsMatching E I (inside I M) := by
  refine ⟨fun p hp => ?_, fun v => ?_⟩
  · simp only [inside, List.mem_filter, Bool.and_eq_true] at hp
    exact ⟨hM.1 p hp.1, hp.2.1, hp.2.2⟩
  · have hsub : cov (inside I M) v ≤ cov M v := by
      unfold inside cov
      exact List.Sublist.countP_le List.filter_sublist
    by_cases hv : v < n
    · have := hM.2 v hv
      omega
    · have h0 : cov M v = 0 := by
        unfold cov
        rw [List.countP_eq_zero]
        intro p hp hpv
        have := hE p (hM.1 p hp)
        simp only [decide_eq_true_eq] at hpv
        omega
      omega

/-- At least `d` marks remain, and `|I| + b - δ` is even: `δ ≤ s` and `δ ≡ s (mod 2)`. -/
theorem marks_bound {n : Nat} {E : List Edge} (hE : Simple n E) {I D : Nat → Bool}
    (hD : ∀ v, v < n → D v = true → I v = false) {k : Nat} (hk : IsNu E I k)
    (hF : Feasible n E D) :
    (card n D : Int) ≤ (card n (fun v => !I v) : Int) - defi n I k ∧
      ((card n D : Int) - ((card n (fun v => !I v) : Int) - defi n I k)) % 2 = 0 := by
  obtain ⟨M, hM⟩ := hF
  have hends : ∀ p, p ∈ M → p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2 := fun p hp => hE p (hM.1 p hp)
  have hI : tot n (fun v => (I v).toNat * cov M v) = card n I := by
    unfold card
    apply tot_congr
    intro v hv
    have := hM.2 v hv
    cases hIv : I v
    · simp only [Bool.toNat_false, Nat.zero_mul]
    · have hDv : D v = false := by
        cases hDv : D v
        · rfl
        · have := hD v hv hDv
          rw [hIv] at this
          exact absurd this (by decide)
      rw [hDv, Bool.toNat_false] at this
      simp only [Bool.toNat_true, Nat.one_mul]
      omega
  have hB : tot n (fun v => (!I v).toNat * cov M v) + card n D = card n (fun v => !I v) := by
    unfold card
    rw [← tot_add]
    apply tot_congr
    intro v hv
    dsimp only
    have := hM.2 v hv
    cases hIv : I v
    · simp only [Bool.not_false, Bool.toNat_true, Nat.one_mul]
      omega
    · have hDv : D v = false := by
        cases hDv : D v
        · rfl
        · have := hD v hv hDv
          rw [hIv] at this
          exact absurd this (by decide)
      simp only [hDv, Bool.not_true, Bool.toNat_false, Nat.zero_mul]
  rw [tot_cov_weighted n _ M hends] at hI hB
  have hle := ends_le I M
  have hnu := hk.2 _ (inside_matching hE hM I)
  have hpar := pm_card hE hM
  have hsplit : card n I + card n (fun v => !I v) = n := by
    unfold card
    rw [← tot_add]
    rw [tot_congr _ (fun _ => 1) n (fun v _ => by dsimp only; cases I v <;> rfl)]
    exact tot_one n
  unfold ends at hle
  dsimp only at hle
  unfold defi
  change 2 * M.length + card n D = n at hpar
  constructor <;> omega

/-- With three distinct deleted marks per true boundary variable, `δ = 3t` gives `3t ≤ s` and
`t ≡ s (mod 2)`. -/
theorem true_bound {n : Nat} {E : List Edge} (hE : Simple n E) {I D : Nat → Bool}
    (hD : ∀ v, v < n → D v = true → I v = false) {k t : Nat} (hk : IsNu E I k)
    (hF : Feasible n E D) (ht : card n D = 3 * t) :
    (3 * t : Int) ≤ (card n (fun v => !I v) : Int) - defi n I k ∧
      ((t : Int) - ((card n (fun v => !I v) : Int) - defi n I k)) % 2 = 0 := by
  have := marks_bound hE hD hk hF
  rw [ht] at this
  push_cast at this
  omega

end OpenNotebook.DeficiencyBound
