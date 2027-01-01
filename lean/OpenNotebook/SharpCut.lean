import OpenNotebook.BipartiteBlocks

set_option autoImplicit false
set_option warningAsError true

/-!
# Finite certificates of the sharp cut (Note 14, Theorem 3, part 2)

A block of width `n` is a list of selector paths in local indices. Path `p` receives the input
bit `u_p` at its first column and emits the output bit `v_p` at its last; its internal edges
`(a, b)` weigh `2^a + 2^b`. With boundary carries `c, d`, the block supports `(c, d, u, v)` when
some set of internal edges has sum `T_n + 2^n d - c - Σ_p (2^{first p} u_p + 2^{last p} v_p)`,
where `T_n` is the alternating target (`localTarget`). This is the criterion of the note.

* `blocks_wellFormed`: the paths of each block partition its columns, have even length and
  alternate in parity from an even first column.
* `plus_rows`, `zero_rows`, `minus_rows`, `free_rows`, `filterZero_rows`, `filterOne_rows`,
  `leftCap_rows`, `rightCap_rows`, `spacer_rows`, `swap_rows`: the ten rows of the table.
* `register_iff`: the program `+₀₁, +₀₂, 0₀₁, -₀₂, -₀₁` on three channels allows exactly the
  pairs of triples of equal weight modulo three, `register_count` counts them (22), and
  `register_outputs` lists the output sets of the note.
* `chain_iff`: a nonempty sequence of stages, each the register program with its data bit on
  channel 0, joins the register states `s` and `e` exactly when
  `|s| + Σ inputs ≡ |e| + Σ outputs (mod 3)`.
  `left_side` and `right_side`: both sides allow exactly `Σ x_i - Σ y_i ≡ z (mod 3)`, equation (1).
* `residue_counts_pairs`: there are `(4^k + 2)/3` settings with `z = 0` and `(4^k - 1)/3` with
  `z = 1`.
-/

namespace OpenNotebook.SharpCut

open OpenNotebook

/-! ## Blocks of several paths -/

def internalWeights (paths : List (List Nat)) : List Nat := paths.flatMap pathWeights

/-- The terminal contributions `2^{first p} u_p + 2^{last p} v_p`. -/
def terminalSum : List (List Nat) → List Bool → List Bool → Nat
  | p :: ps, a :: us, b :: vs =>
    a.toNat * 2 ^ p.headD 0 + b.toNat * 2 ^ p.getLastD 0 + terminalSum ps us vs
  | _, _, _ => 0

def width (paths : List (List Nat)) : Nat := (paths.map List.length).sum

/-- The block supports the boundary setting `(c, d, u, v)`. -/
def supports (paths : List (List Nat)) (c d : Bool) (u v : List Bool) : Bool :=
  (allBoolLists (internalWeights paths).length).any (fun x =>
    c.toNat + terminalSum paths u v + selectedSum x (internalWeights paths) ==
      localTarget (width paths) + 2 ^ width paths * d.toNat)

def plusBlock : List (List Nat) := [[6, 5, 2, 7, 4, 1], [0, 3]]
def zeroBlock : List (List Nat) := [[8, 3], [0, 5, 6, 9, 10, 7, 4, 11, 2, 1]]
def minusBlock : List (List Nat) := [[6, 1, 8, 7], [4, 3, 0, 5, 2, 9]]
def freeBlock : List (List Nat) := [[0, 5, 2, 1, 4, 3]]
def filterZero : List (List Nat) := [[4, 1, 2, 3, 0, 5]]
def filterOne : List (List Nat) := [[2, 3, 4, 5, 0, 1]]
def leftCap : List (List Nat) := [[0, 5, 2, 3, 4, 1]]
def rightCap : List (List Nat) := [[2, 3, 0, 1, 4, 5]]
def spacer : List (List Nat) := [pinPath]
def swap : List (List Nat) := [swapP, swapQ]

/-- The paths partition the columns, have even length, and alternate from an even column. -/
def WellFormed (paths : List (List Nat)) : Prop :=
  paths.flatten.Perm (List.range (width paths)) ∧
    ∀ p, p ∈ paths → p.length % 2 = 0 ∧ Alternates p = true ∧ p.headD 0 % 2 = 0

instance (paths : List (List Nat)) : Decidable (WellFormed paths) := by
  unfold WellFormed; infer_instance

theorem blocks_wellFormed :
    WellFormed plusBlock ∧ WellFormed zeroBlock ∧ WellFormed minusBlock ∧ WellFormed freeBlock ∧
      WellFormed filterZero ∧ WellFormed filterOne ∧ WellFormed leftCap ∧ WellFormed rightCap ∧
      WellFormed spacer ∧ WellFormed swap := by
  decide

theorem widths :
    width plusBlock = 8 ∧ width zeroBlock = 12 ∧ width minusBlock = 10 ∧ width freeBlock = 6 ∧
      width filterZero = 6 ∧ width filterOne = 6 ∧ width leftCap = 6 ∧ width rightCap = 6 ∧
      width spacer = 12 ∧ width swap = 12 := by
  decide

/-- Hamming weight. -/
def wt (l : List Bool) : Nat := (l.map Bool.toNat).sum

/-- `|v| - |u| ≡ t (mod 3)` for words of at most two bits. -/
def deltaIs (t : Nat) (u v : List Bool) : Bool := (wt v + 3 - wt u) % 3 == t

/-! ## The table -/

/-- **`+`:** at `c = d = 0`, exactly `|v| - |u| ≡ 1`. -/
theorem plus_rows (a b c d : Bool) :
    supports plusBlock false false [a, b] [c, d] = deltaIs 1 [a, b] [c, d] := by
  revert a b c d
  decide +kernel

/-- **`0`:** at `c = d = 0`, exactly `|v| ≡ |u|`. -/
theorem zero_rows (a b c d : Bool) :
    supports zeroBlock false false [a, b] [c, d] = deltaIs 0 [a, b] [c, d] := by
  revert a b c d
  decide +kernel

/-- **`-`:** at `c = d = 0`, exactly `|v| - |u| ≡ -1`. -/
theorem minus_rows (a b c d : Bool) :
    supports minusBlock false false [a, b] [c, d] = deltaIs 2 [a, b] [c, d] := by
  revert a b c d
  decide +kernel

/-- **Free filter:** at `c = d = 0`, exactly `u = v`. -/
theorem free_rows (a b : Bool) : supports freeBlock false false [a] [b] = (a == b) := by
  revert a b
  decide +kernel

/-- **Filter zero:** at `c = d = 0`, exactly `u = v = 0`. -/
theorem filterZero_rows (a b : Bool) : supports filterZero false false [a] [b] = (!a && !b) := by
  revert a b
  decide +kernel

/-- **Filter one:** at `c = d = 0`, exactly `u = v = 1`. -/
theorem filterOne_rows (a b : Bool) : supports filterOne false false [a] [b] = (a && b) := by
  revert a b
  decide +kernel

/-- **Left cap:** given `c = 0`, exactly `u = d` and `v = 0`. -/
theorem leftCap_rows (d a b : Bool) : supports leftCap false d [a] [b] = ((a == d) && !b) := by
  revert d a b
  decide +kernel

/-- **Right cap:** given `d = 0`, exactly `u = 0` and `v = c`. -/
theorem rightCap_rows (c a b : Bool) : supports rightCap c false [a] [b] = (!a && (b == c)) := by
  revert c a b
  decide +kernel

/-- **Spacer (the pin of Note 10):** exactly `c = d = 0` and `u = v`. -/
theorem spacer_rows (c d a b : Bool) : supports spacer c d [a] [b] = (!c && !d && (a == b)) := by
  revert c d a b
  decide +kernel

/-- **Swap (the crossing of Note 10):** exactly `c = d = 0` and `v = (u₂, u₁)`. -/
theorem swap_rows (c d a₁ a₂ b₁ b₂ : Bool) :
    supports swap c d [a₁, a₂] [b₁, b₂] = (!c && !d && (b₁ == a₂) && (b₂ == a₁)) := by
  revert c d a₁ a₂ b₁ b₂
  decide +kernel

/-! ## The two-bit register -/

abbrev Triple := Bool × Bool × Bool

def triples : List Triple :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)

theorem mem_triples (s : Triple) : s ∈ triples := by
  obtain ⟨a, b, c⟩ := s
  cases a <;> cases b <;> cases c <;> decide

def twt (s : Triple) : Nat := s.1.toNat + s.2.1.toNat + s.2.2.toNat

/-- A block on channels `0, 1`, carrying channel 2 unchanged. -/
def step01 (g : List (List Nat)) (s t : Triple) : Bool :=
  supports g false false [s.1, s.2.1] [t.1, t.2.1] && (s.2.2 == t.2.2)

/-- A block on channels `0, 2`, carrying channel 1 unchanged. -/
def step02 (g : List (List Nat)) (s t : Triple) : Bool :=
  supports g false false [s.1, s.2.2] [t.1, t.2.2] && (s.2.1 == t.2.1)

/-- Composition of relations on triples. -/
def comp (R S : Triple → Triple → Bool) (s t : Triple) : Bool := triples.any (fun m => R s m && S m t)

theorem comp_iff (R S : Triple → Triple → Bool) (s t : Triple) :
    comp R S s t = true ↔ ∃ m, R s m = true ∧ S m t = true := by
  simp only [comp, List.any_eq_true, Bool.and_eq_true]
  exact ⟨fun ⟨m, _, h⟩ => ⟨m, h⟩, fun ⟨m, h⟩ => ⟨m, mem_triples m, h⟩⟩

/-- The register program `+₀₁, +₀₂, 0₀₁, -₀₂, -₀₁`. -/
def register : Triple → Triple → Bool :=
  comp (comp (comp (comp (step01 plusBlock) (step02 plusBlock)) (step01 zeroBlock))
    (step02 minusBlock)) (step01 minusBlock)

/-- The same program with the rows of the table in place of the blocks. -/
def registerRows : Triple → Triple → Bool :=
  comp (comp (comp (comp (fun s t => deltaIs 1 [s.1, s.2.1] [t.1, t.2.1] && (s.2.2 == t.2.2))
    (fun s t => deltaIs 1 [s.1, s.2.2] [t.1, t.2.2] && (s.2.1 == t.2.1)))
    (fun s t => deltaIs 0 [s.1, s.2.1] [t.1, t.2.1] && (s.2.2 == t.2.2)))
    (fun s t => deltaIs 2 [s.1, s.2.2] [t.1, t.2.2] && (s.2.1 == t.2.1)))
    (fun s t => deltaIs 2 [s.1, s.2.1] [t.1, t.2.1] && (s.2.2 == t.2.2))

theorem step01_rows (g : List (List Nat)) (t : Nat)
    (h : ∀ a b c d : Bool, supports g false false [a, b] [c, d] = deltaIs t [a, b] [c, d]) :
    step01 g = fun s u => deltaIs t [s.1, s.2.1] [u.1, u.2.1] && (s.2.2 == u.2.2) := by
  funext s u
  simp only [step01, h]

theorem step02_rows (g : List (List Nat)) (t : Nat)
    (h : ∀ a b c d : Bool, supports g false false [a, b] [c, d] = deltaIs t [a, b] [c, d]) :
    step02 g = fun s u => deltaIs t [s.1, s.2.2] [u.1, u.2.2] && (s.2.1 == u.2.1) := by
  funext s u
  simp only [step02, h]

theorem register_eq : register = registerRows := by
  unfold register registerRows
  rw [step01_rows plusBlock 1 plus_rows, step02_rows plusBlock 1 plus_rows,
    step01_rows zeroBlock 0 zero_rows, step02_rows minusBlock 2 minus_rows,
    step01_rows minusBlock 2 minus_rows]

/-- **The register.** The program allows exactly the pairs of triples of equal weight modulo
three. -/
theorem register_iff (s t : Triple) : register s t = decide (twt s % 3 = twt t % 3) := by
  rw [register_eq]
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := t
  revert a b c a' b' c'
  decide

/-- There are 22 such pairs. -/
theorem register_count :
    (triples.flatMap (fun s => triples.map (fun t => (s, t)))).countP
      (fun p => register p.1 p.2) = 22 := by
  simp only [register_iff]
  decide

/-- The output sets indexed by the input residue: `{000, 111}`, `{001, 010, 100}`,
`{011, 101, 110}`. -/
theorem register_outputs (s : Triple) :
    triples.filter (register s) =
      if twt s % 3 = 0 then [(false, false, false), (true, true, true)]
      else if twt s % 3 = 1 then [(false, false, true), (false, true, false), (true, false, false)]
      else [(false, true, true), (true, false, true), (true, true, false)] := by
  have e : register s = fun t => decide (twt s % 3 = twt t % 3) := funext (register_iff s)
  rw [e]
  clear e
  obtain ⟨a, b, c⟩ := s
  revert a b c
  decide

/-! ## Chaining the register along a data path -/

/-- A sequence of stages with data inputs `xs` and outputs `ys` joins the register states `s`
and `e`: each stage is the register program with its data bit on channel 0. -/
def chain : List Bool → List Bool → Bool × Bool → Bool × Bool → Prop
  | [], [], s, e => s = e
  | a :: xs, b :: ys, s, e => ∃ t : Bool × Bool, register (a, s) (b, t) = true ∧ chain xs ys t e
  | _, _, _, _ => False

def pwt (s : Bool × Bool) : Nat := s.1.toNat + s.2.toNat

/-- The canonical register state of a residue: `00`, `10`, `11`. -/
def rep (r : Nat) : Bool × Bool :=
  if r % 3 = 0 then (false, false) else if r % 3 = 1 then (true, false) else (true, true)

theorem pwt_rep (r : Nat) : pwt (rep r) % 3 = r % 3 := by
  unfold rep pwt
  split
  · simp; omega
  · split
    · simp; omega
    · simp; omega

theorem register_pair (a b : Bool) (s t : Bool × Bool) :
    register (a, s) (b, t) = true ↔ (a.toNat + pwt s) % 3 = (b.toNat + pwt t) % 3 := by
  rw [register_iff, decide_eq_true_eq]
  simp only [twt, pwt]
  omega

/-- **Chaining.** A nonempty sequence of stages joins the register states `s` and `e` exactly
when `|s| + Σ inputs ≡ |e| + Σ outputs (mod 3)`: every residue has a register state at each
inner cut, and the last stage reaches the prescribed state `e`. -/
theorem chain_iff (xs ys : List Bool) (hlen : xs.length = ys.length) :
    ∀ (a b : Bool) (s e : Bool × Bool),
      chain (a :: xs) (b :: ys) s e ↔ (pwt s + wt (a :: xs)) % 3 = (pwt e + wt (b :: ys)) % 3 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      intro a b s e
      simp only [chain, wt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      constructor
      · rintro ⟨t, h, rfl⟩
        rw [register_pair] at h
        omega
      · intro h
        exact ⟨e, (register_pair a b s e).2 (by omega), rfl⟩
    | cons b ys => simp at hlen
  | cons a' xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b' ys =>
      have hl : xs.length = ys.length := by simpa using hlen
      intro a b s e
      show (∃ t : Bool × Bool, register (a, s) (b, t) = true ∧ chain (a' :: xs) (b' :: ys) t e) ↔ _
      constructor
      · rintro ⟨t, h1, h2⟩
        rw [register_pair] at h1
        rw [ih ys hl a' b' t e] at h2
        simp only [wt, List.map_cons, List.sum_cons] at h2 ⊢
        omega
      · intro h
        refine ⟨rep (a.toNat + pwt s + 2 * b.toNat), ?_, ?_⟩
        · rw [register_pair]
          have := pwt_rep (a.toNat + pwt s + 2 * b.toNat)
          omega
        · rw [ih ys hl a' b' _ e]
          have := pwt_rep (a.toNat + pwt s + 2 * b.toNat)
          simp only [wt, List.map_cons, List.sum_cons] at h ⊢
          omega

/-- **The left side allows exactly (1).** Its register starts at `00` and ends at `z0`; its data
inputs are the `x_i` and its outputs the `y_i`. -/
theorem left_side (xs ys : List Bool) (hne : xs ≠ []) (hlen : xs.length = ys.length) (z : Bool) :
    chain xs ys (false, false) (z, false) ↔ wt xs % 3 = (z.toNat + wt ys) % 3 := by
  obtain ⟨a, xs', rfl⟩ : ∃ a xs', xs = a :: xs' := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons a xs' => exact ⟨a, xs', rfl⟩
  obtain ⟨b, ys', rfl⟩ : ∃ b ys', ys = b :: ys' := by
    cases ys with
    | nil => simp at hlen
    | cons b ys' => exact ⟨b, ys', rfl⟩
  rw [chain_iff xs' ys' (by simpa using hlen)]
  simp only [pwt, Bool.toNat_false, Nat.zero_add, Nat.add_zero]

/-- The cyclic shift `x_1, …, x_{k-1}, x_0`. -/
def rot1 : List Bool → List Bool
  | [] => []
  | a :: l => l ++ [a]

theorem wt_rot1 (xs : List Bool) : wt (rot1 xs) = wt xs := by
  cases xs with
  | nil => rfl
  | cons a l =>
    simp only [rot1, wt, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

theorem length_rot1 (xs : List Bool) : (rot1 xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons a l => simp [rot1]

/-- **The right side allows exactly (1).** Its register starts at `z0` and ends at `00`; its data
inputs are the `y_i` and its outputs the `x_{i+1}`, cyclically. -/
theorem right_side (xs ys : List Bool) (hne : xs ≠ []) (hlen : xs.length = ys.length) (z : Bool) :
    chain ys (rot1 xs) (z, false) (false, false) ↔ wt xs % 3 = (z.toNat + wt ys) % 3 := by
  have hlen' : ys.length = (rot1 xs).length := by rw [length_rot1]; exact hlen.symm
  obtain ⟨b, ys', rfl⟩ : ∃ b ys', ys = b :: ys' := by
    cases ys with
    | nil => cases xs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
    | cons b ys' => exact ⟨b, ys', rfl⟩
  obtain ⟨a, xs', hx⟩ : ∃ a xs', rot1 xs = a :: xs' := by
    cases h : rot1 xs with
    | nil => rw [h] at hlen'; simp at hlen'
    | cons a xs' => exact ⟨a, xs', rfl⟩
  rw [hx, chain_iff ys' xs' (by rw [hx] at hlen'; simpa using hlen'), ← hx, wt_rot1]
  simp only [pwt, Bool.toNat_false, Nat.zero_add, Nat.add_zero]
  omega

/-! ## Counting the settings -/

/-- All settings of `k` pairs `(x_i, y_i)`. -/
def pairLists : Nat → List (List (Bool × Bool))
  | 0 => [[]]
  | k + 1 => (pairLists k).flatMap fun l =>
      [(false, false) :: l, (false, true) :: l, (true, false) :: l, (true, true) :: l]

/-- `Σ x_i - Σ y_i` modulo three, as `Σ (x_i + 2 y_i)`. -/
def pres (l : List (Bool × Bool)) : Nat := (l.map (fun p => p.1.toNat + 2 * p.2.toNat)).sum % 3

def pcount (k r : Nat) : Nat := (pairLists k).countP (fun l => decide (pres l = r))

theorem length_pairLists (k : Nat) : (pairLists k).length = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pairLists, List.length_flatMap, List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ]

theorem countP_three (L : List (List (Bool × Bool))) :
    L.countP (fun l => decide (pres l = 0)) + L.countP (fun l => decide (pres l = 1)) +
      L.countP (fun l => decide (pres l = 2)) = L.length := by
  induction L with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.countP_cons, List.length_cons]
    have : pres l < 3 := Nat.mod_lt _ (by omega)
    by_cases h0 : pres l = 0 <;> by_cases h1 : pres l = 1 <;> by_cases h2 : pres l = 2 <;>
      simp [h0, h1, h2] <;> omega

theorem pcount_total (k : Nat) : pcount k 0 + pcount k 1 + pcount k 2 = 4 ^ k := by
  rw [← length_pairLists k]
  exact countP_three _

theorem pres_cons (p : Bool × Bool) (l : List (Bool × Bool)) :
    pres (p :: l) = (p.1.toNat + 2 * p.2.toNat + pres l) % 3 := by
  simp only [pres, List.map_cons, List.sum_cons]
  omega

theorem countP_eq_sum' (L : List (List (Bool × Bool))) (p : List (Bool × Bool) → Bool) :
    L.countP p = (L.map (fun l => (p l).toNat)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases h : p a <;> simp [h, ih] <;> omega

theorem toNat_decide (P : Prop) [Decidable P] : (decide P).toNat = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

/-- Appending a pair adds the previous total to each previous count. -/
theorem pcount_succ (k r : Nat) (hr : r < 3) : pcount (k + 1) r = 4 ^ k + pcount k r := by
  have tot := pcount_total k
  unfold pcount at tot ⊢
  simp only [pairLists, List.countP_flatMap, Function.comp_def]
  have each : ∀ l : List (Bool × Bool), ([(false, false) :: l, (false, true) :: l,
      (true, false) :: l, (true, true) :: l].countP (fun l => decide (pres l = r))) =
      2 * (decide (pres l = r)).toNat + (decide (pres l = (r + 1) % 3)).toNat +
        (decide (pres l = (r + 2) % 3)).toNat := by
    intro l
    have hl : pres l < 3 := Nat.mod_lt _ (by omega)
    simp only [List.countP_cons, List.countP_nil, pres_cons, Bool.toNat_false, Bool.toNat_true,
      decide_eq_true_eq, toNat_decide]
    repeat' split
    all_goals omega
  rw [List.map_congr_left (fun l _ => each l)]
  have split3 : ∀ f g h : List (Bool × Bool) → Nat, ∀ L : List (List (Bool × Bool)),
      (L.map (fun l => 2 * f l + g l + h l)).sum =
        2 * (L.map f).sum + (L.map g).sum + (L.map h).sum := by
    intro f g h L
    induction L with
    | nil => rfl
    | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [split3, ← countP_eq_sum', ← countP_eq_sum', ← countP_eq_sum']
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] <;> omega

theorem four_pow_mod (k : Nat) : 4 ^ k % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ]; omega

/-- **The residue counts.** There are `(4^k + 2)/3` settings of the data bits with
`Σ x_i - Σ y_i ≡ 0` and `(4^k - 1)/3` with `Σ x_i - Σ y_i ≡ 1`, hence `M_k = (2·4^k + 1)/3` words
satisfying (1) with a binary carry `z`. -/
theorem residue_counts_pairs (k : Nat) :
    pcount k 0 = (4 ^ k + 2) / 3 ∧ pcount k 1 = (4 ^ k - 1) / 3 ∧ pcount k 2 = (4 ^ k - 1) / 3 ∧
      pcount k 0 + pcount k 1 = (2 * 4 ^ k + 1) / 3 := by
  have main : pcount k 0 = (4 ^ k + 2) / 3 ∧ pcount k 1 = (4 ^ k - 1) / 3 ∧
      pcount k 2 = (4 ^ k - 1) / 3 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pcount_succ k 0 (by omega), pcount_succ k 1 (by omega), pcount_succ k 2 (by omega),
        ih.1, ih.2.1, ih.2.2, Nat.pow_succ]
      have := four_pow_mod k
      omega
  refine ⟨main.1, main.2.1, main.2.2, ?_⟩
  rw [main.1, main.2.1]
  have := four_pow_mod k
  omega

end OpenNotebook.SharpCut
