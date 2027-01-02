import OpenNotebook.CarryCounting
import OpenNotebook.OddFibers
import OpenNotebook.GuardedRows
import OpenNotebook.DualRankCount

set_option autoImplicit false
set_option warningAsError true

/-!
# Rows at a pair and residues at a cut (Note 14)

The pairs of a shared-matching instance carry the rows `(a, c, b, d) = 0011, 0100, 1000, 1101`
of `GuardedRows.Row`, with selector input `a`, carry input `c`, selector output `b` and carry
output `d`.

* `row_output`, `row_le`, `row_flow`: the output depends only on the ordinary sum `a + c`, it
  satisfies `b ≤ d`, and `b + d - a - c = 3b - 1` (*From the guards to a pair with
  interchangeable inputs*, and the upper bound of Theorem 3);
* `row_of_carries`, `selWord_eq_iff`, `selWords_count`: on `t` consecutive pairs exposing both
  selector bits the carry sequence determines the word by `a = [c = d]`, `b = (1 - c) d`; two
  carry sequences give the same word exactly when they are equal or both constant, so there are
  `2^{t+1} - 1` words (Theorem 2, the local estimate);
* `cut_flow`: for a set of nodes, the sum of outgoing minus incoming bits over the nodes equals
  the bits of the wires leaving the set minus those entering it; internal wires cancel;
* `residue_counts`, `cnt_le`: for `W` signed bits the three residue classes of the signed sum
  modulo three have sizes that differ by at most one, so each has at most `⌈2^W/3⌉` words;
* `viable_bound`, `viable_bound_odd`: at a cut whose left side consists of a bottom node of
  residue zero and `j` pairs of residue `-1`, every viable word has signed sum `-j` modulo three,
  so at most `⌈2^W/3⌉` words are viable, which is `M_k = (2·4^k + 1)/3` for `W = 2k + 1`
  (Theorem 3, part 1). `pair_balanced` and `bottom_balanced` give these residues from the rows and
  from the bottom singleton;
* `path_count`, `cycle_count`: a path on `l` vertices has `F_{l+2}` independent sets, a cycle on
  `l ≥ 2` vertices `F_{l-1} + F_{l+1}` (Theorem 1);
* `join_lower_bound`, `pigeonhole_labels`: an identity submatrix of order `M` in the decision
  matrix forces at least `M` products of predicates, and among `M` diagonal entries with one of
  `s ≥ 1` labels some label carries at least `⌈M/s⌉` (Theorem 3, part 3, and *What this rules
  out*).
-/

namespace OpenNotebook.CutResidues

open OpenNotebook OpenNotebook.GuardedRows

/-! ## The rows of a pair -/

/-- The output of a pair depends only on the ordinary sum `a + c` of its inputs. -/
theorem row_output : ∀ a c b d a' c' b' d' : Bool, Row a c b d → Row a' c' b' d' →
    a.toNat + c.toNat = a'.toNat + c'.toNat → b = b' ∧ d = d' := by
  decide

/-- Every output satisfies `b ≤ d`. -/
theorem row_le : ∀ a c b d : Bool, Row a c b d → b.toNat ≤ d.toNat := by
  decide

/-- The flow identity `b + d - a - c = 3b - 1` of a pair. -/
theorem row_flow : ∀ a c b d : Bool, Row a c b d →
    (b.toNat + d.toNat : Int) - a.toNat - c.toNat = 3 * b.toNat - 1 := by
  decide

/-- The two carries determine the row: `a = [c = d]` and `b = (1 - c) d`. -/
theorem row_of_carries : ∀ a c b d : Bool, Row a c b d ↔ (a = (c == d) ∧ b = (!c && d)) := by
  decide

/-! ## The carry sequence determines the selector word -/

/-- The selector bits `(a_i, b_i)` of consecutive pairs with carries `c_{i-1}, c_i`. -/
def selWord : List Bool → List (Bool × Bool)
  | c :: d :: rest => ((c == d), (!c && d)) :: selWord (d :: rest)
  | _ => []

/-- A constant sequence. -/
def IsConst : List Bool → Prop
  | a :: b :: rest => a = b ∧ IsConst (b :: rest)
  | _ => True

theorem selWord_cons_cons (c d : Bool) (x : List Bool) :
    selWord (c :: d :: x) = ((c == d), (!c && d)) :: selWord (d :: x) := rfl

theorem head_eq : ∀ c d c' d' : Bool, ((c == d), (!c && d)) = ((c' == d'), (!c' && d')) ↔
    ((c = c' ∧ d = d') ∨ (c = d ∧ c' = d')) := by
  decide

theorem isConst_replicate (b : Bool) : ∀ n, IsConst (List.replicate n b)
  | 0 => trivial
  | 1 => trivial
  | n + 2 => ⟨rfl, isConst_replicate b (n + 1)⟩

theorem isConst_eq_replicate : ∀ (x : List Bool), IsConst x → ∀ b ∈ x.head?,
    x = List.replicate x.length b
  | [], _, _, _ => rfl
  | [a], _, b, hb => by simp at hb; simp [hb]
  | a :: a' :: rest, h, b, hb => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    obtain ⟨h1, h2⟩ := h
    subst h1
    have ih := isConst_eq_replicate (a :: rest) h2 a rfl
    rw [List.length_cons, List.replicate_succ, ← ih]

/-- Two constant sequences of the same length with the same first entry are equal. -/
theorem const_eq (x y : List Bool) (hx : IsConst x) (hy : IsConst y) (hl : x.length = y.length)
    (hh : x.head? = y.head?) : x = y := by
  cases x with
  | nil => cases y with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons a x =>
    have e1 := isConst_eq_replicate (a :: x) hx a rfl
    have e2 := isConst_eq_replicate y hy a (by rw [← hh]; rfl)
    rw [e1, e2, hl]

theorem selWord_const (b : Bool) : ∀ n, selWord (List.replicate (n + 1) b) = List.replicate n (true, false)
  | 0 => rfl
  | n + 1 => by
    show selWord (b :: b :: List.replicate n b) = (true, false) :: List.replicate n (true, false)
    rw [selWord_cons_cons]
    have := selWord_const b n
    rw [show b :: List.replicate n b = List.replicate (n + 1) b from rfl, this]
    cases b <;> rfl

theorem isConst_bool (x : List Bool) (hx : IsConst x) :
    x = List.replicate x.length true ∨ x = List.replicate x.length false := by
  cases x with
  | nil => left; rfl
  | cons a x =>
    have := isConst_eq_replicate (a :: x) hx a rfl
    cases a
    · right; exact this
    · left; exact this

/-- Two carry sequences of the same length give the same selector word exactly when they are equal
or both constant. -/
theorem selWord_eq_iff : ∀ (x y : List Bool), x.length = y.length → 1 ≤ x.length →
    (selWord x = selWord y ↔ x = y ∨ (IsConst x ∧ IsConst y)) := by
  intro x
  induction x with
  | nil => intro y _ h; simp at h
  | cons c x ih =>
    intro y hl h1
    cases y with
    | nil => simp at hl
    | cons c' y =>
      cases x with
      | nil =>
        cases y with
        | nil => exact ⟨fun _ => Or.inr ⟨trivial, trivial⟩, fun _ => rfl⟩
        | cons _ _ => simp at hl
      | cons d x =>
        cases y with
        | nil => simp at hl
        | cons d' y =>
          have hl' : (d :: x).length = (d' :: y).length := by simpa using hl
          rw [selWord_cons_cons, selWord_cons_cons, List.cons.injEq, head_eq,
            ih (d' :: y) hl' (by simp)]
          show _ ↔ _ ∨ ((c = d ∧ IsConst (d :: x)) ∧ (c' = d' ∧ IsConst (d' :: y)))
          constructor
          · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ht | ⟨hx, hy⟩⟩
            · rw [ht]
              exact Or.inl rfl
            · rw [const_eq _ _ hx hy hl' rfl]
              exact Or.inl rfl
            · rw [List.cons.injEq] at ht
              rw [ht.1, ht.2]
              exact Or.inl rfl
            · exact Or.inr ⟨⟨rfl, hx⟩, ⟨rfl, hy⟩⟩
          · rintro (h | ⟨⟨hc, hx⟩, ⟨hc', hy⟩⟩)
            · rw [List.cons.injEq, List.cons.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl rfl⟩
            · exact ⟨Or.inr ⟨hc, hc'⟩, Or.inr ⟨hx, hy⟩⟩

theorem nodup_map_on {α β : Type} (f : α → β) (L : List α) (hL : L.Nodup)
    (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact hL.imp_of_mem (fun ha hb hne hf => hne (hinj _ ha _ hb hf))

/-- **The local estimate.** Over the carry sequences of length `t + 1`, omitting the constant
sequence of ones, the selector words are distinct, and they are all the selector words; so there
are exactly `2^{t+1} - 1` of them. -/
theorem selWords_count (t : Nat) :
    let L := (allBoolLists (t + 1)).filter (fun x => x != List.replicate (t + 1) true)
    (L.map selWord).Nodup ∧ L.length = 2 ^ (t + 1) - 1 ∧
      ∀ x ∈ allBoolLists (t + 1), selWord x ∈ L.map selWord := by
  intro L
  have hmem : ∀ x ∈ L, x.length = t + 1 ∧ x ≠ List.replicate (t + 1) true := by
    intro x hx
    simp only [L, List.mem_filter, bne_iff_ne, ne_eq] at hx
    exact ⟨(mem_allBoolLists _ _).1 hx.1, hx.2⟩
  have hfalse : ∀ x, x.length = t + 1 → x ≠ List.replicate (t + 1) true → IsConst x →
      x = List.replicate (t + 1) false := by
    intro x hl ht hc
    rcases isConst_bool x hc with h | h
    · rw [hl] at h
      exact absurd h ht
    · rw [hl] at h
      exact h
  refine ⟨?_, ?_, ?_⟩
  · apply nodup_map_on _ _ ((allBoolLists_nodup _).filter _)
    intro x hx y hy hxy
    obtain ⟨hxl, hxt⟩ := hmem x hx
    obtain ⟨hyl, hyt⟩ := hmem y hy
    rcases (selWord_eq_iff x y (by rw [hxl, hyl]) (by omega)).1 hxy with h | ⟨hcx, hcy⟩
    · exact h
    · rw [hfalse x hxl hxt hcx, hfalse y hyl hyt hcy]
  · have hsplit := List.length_eq_countP_add_countP (fun x => x != List.replicate (t + 1) true)
      (l := allBoolLists (t + 1))
    have hone : (allBoolLists (t + 1)).countP
        (fun x => decide ¬((x != List.replicate (t + 1) true) = true)) = 1 := by
      have : (allBoolLists (t + 1)).countP
          (fun x => decide ¬((x != List.replicate (t + 1) true) = true)) =
          (allBoolLists (t + 1)).count (List.replicate (t + 1) true) := by
        rw [List.count]
        apply List.countP_congr
        intro x _
        simp [bne_iff_ne, beq_iff_eq]
      rw [this]
      exact (allBoolLists_nodup _).count_of_mem ((mem_allBoolLists _ _).2 (by simp))
    rw [OddFibers.length_all] at hsplit
    simp only [L]
    rw [← List.countP_eq_length_filter]
    omega
  · intro x hx
    by_cases ht : x = List.replicate (t + 1) true
    · have hne : List.replicate (t + 1) false ≠ List.replicate (t + 1) true := by
        intro h
        have := congrArg List.head? h
        simp [List.replicate_succ] at this
      have hf : List.replicate (t + 1) false ∈ L := by
        simp only [L, List.mem_filter, bne_iff_ne, ne_eq]
        exact ⟨(mem_allBoolLists _ _).2 (by simp), hne⟩
      rw [ht]
      refine List.mem_map.2 ⟨_, hf, ?_⟩
      rw [selWord_const, selWord_const]
    · refine List.mem_map.2 ⟨x, ?_, rfl⟩
      simp only [L, List.mem_filter, bne_iff_ne, ne_eq]
      exact ⟨hx, ht⟩

/-! ## The flow across a cut -/

/-- A wire from the node `src` to the node `dst`, with its bit. -/
abbrev Wire := Nat × Nat × Bool

/-- The sum of the bits of the wires whose endpoint `key` is `v`. -/
def keySum (ws : List Wire) (key : Wire → Nat) (v : Nat) : Int :=
  (ws.map (fun w => if key w = v then (w.2.2.toNat : Int) else 0)).sum

/-- Outgoing and incoming bits at a node. -/
def outSum (ws : List Wire) (v : Nat) : Int := keySum ws (·.1) v
def inSum (ws : List Wire) (v : Nat) : Int := keySum ws (·.2.1) v

/-- The bits of the wires leaving, respectively entering, the node set `S`. -/
def cutOut (ws : List Wire) (S : List Nat) : Int :=
  (ws.map (fun w => if w.1 ∈ S ∧ w.2.1 ∉ S then (w.2.2.toNat : Int) else 0)).sum
def cutIn (ws : List Wire) (S : List Nat) : Int :=
  (ws.map (fun w => if w.1 ∉ S ∧ w.2.1 ∈ S then (w.2.2.toNat : Int) else 0)).sum

theorem sum_map_add_int (S : List Nat) (f g : Nat → Int) :
    (S.map (fun v => f v + g v)).sum = (S.map f).sum + (S.map g).sum := by
  induction S with
  | nil => rfl
  | cons v S ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_sub_int (S : List Nat) (f g : Nat → Int) :
    (S.map (fun v => f v - g v)).sum = (S.map f).sum - (S.map g).sum := by
  induction S with
  | nil => rfl
  | cons v S ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_indicator (S : List Nat) (hS : S.Nodup) (x : Nat) (b : Int) :
    (S.map (fun v => if x = v then b else 0)).sum = if x ∈ S then b else 0 := by
  induction S with
  | nil => simp
  | cons v S ih =>
    have hv : v ∉ S := (List.nodup_cons.1 hS).1
    simp only [List.map_cons, List.sum_cons, ih (List.nodup_cons.1 hS).2, List.mem_cons]
    by_cases h : x = v
    · subst h
      simp [hv]
    · simp [h]

/-- Each wire is counted at its endpoint, if that endpoint lies in `S`. -/
theorem sum_keySum (S : List Nat) (hS : S.Nodup) (key : Wire → Nat) (ws : List Wire) :
    (S.map (keySum ws key)).sum =
      (ws.map (fun w => if key w ∈ S then (w.2.2.toNat : Int) else 0)).sum := by
  induction ws with
  | nil =>
    have e : keySum [] key = fun _ => 0 := by funext v; rfl
    rw [e]
    clear hS
    induction S with
    | nil => rfl
    | cons v S ih => simp [ih]
  | cons w ws ih =>
    have e : keySum (w :: ws) key = fun v =>
        (if key w = v then (w.2.2.toNat : Int) else 0) + keySum ws key v := by
      funext v
      simp [keySum]
    rw [e, sum_map_add_int, ih, sum_indicator S hS]
    simp

/-- **Internal wires cancel.** The outgoing minus incoming bits summed over a set of nodes equal
the bits leaving the set minus those entering it. -/
theorem cut_flow (ws : List Wire) (S : List Nat) (hS : S.Nodup) :
    (S.map (fun v => outSum ws v - inSum ws v)).sum = cutOut ws S - cutIn ws S := by
  rw [sum_map_sub_int]
  show (S.map (keySum ws (·.1))).sum - (S.map (keySum ws (·.2.1))).sum = _
  rw [sum_keySum S hS, sum_keySum S hS]
  unfold cutOut cutIn
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons]
    have := ih
    by_cases h1 : w.1 ∈ S <;> by_cases h2 : w.2.1 ∈ S <;> simp [h1, h2] <;> omega

/-! ## Residues of signed words -/

/-- The signed sum modulo three, with `-x ≡ 2x`: a sign `true` counts the bit once, a sign
`false` counts it twice. -/
def sres : List Bool → List Bool → Nat
  | s :: ss, x :: xs => (if s then x.toNat else 2 * x.toNat) + sres ss xs
  | _, _ => 0

/-- The number of words with signed residue `r`. -/
def cnt (signs : List Bool) (r : Nat) : Nat :=
  (allBoolLists signs.length).countP (fun x => sres signs x % 3 == r)

theorem cnt_step (s : Bool) (ss : List Bool) (r : Nat) (hr : r < 3) :
    cnt (s :: ss) r = cnt ss r + cnt ss ((r + 3 - (if s then 1 else 2)) % 3) := by
  unfold cnt
  simp only [List.length_cons, allBoolLists]
  rw [OddFibers.countP_pairs]
  congr 1
  · apply List.countP_congr
    intro x _
    simp [sres]
  · apply List.countP_congr
    intro x _
    cases s <;> simp only [sres, Bool.toNat_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte] <;>
      omega

/-- **The residue counts.** The three counts add up to `2^W` and differ pairwise by at most one:
adding a bit replaces each count by the sum of two of them, starting from `(1, 0, 0)`. -/
theorem residue_counts (signs : List Bool) :
    cnt signs 0 + cnt signs 1 + cnt signs 2 = 2 ^ signs.length ∧
    cnt signs 0 ≤ cnt signs 1 + 1 ∧ cnt signs 1 ≤ cnt signs 0 + 1 ∧
    cnt signs 0 ≤ cnt signs 2 + 1 ∧ cnt signs 2 ≤ cnt signs 0 + 1 ∧
    cnt signs 1 ≤ cnt signs 2 + 1 ∧ cnt signs 2 ≤ cnt signs 1 + 1 := by
  induction signs with
  | nil => decide
  | cons s ss ih =>
    have h0 := cnt_step s ss 0 (by decide)
    have h1 := cnt_step s ss 1 (by decide)
    have h2 := cnt_step s ss 2 (by decide)
    rw [List.length_cons, Nat.pow_succ]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1 h2 <;>
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at h0 h1 h2 <;> omega

theorem cnt_ge (signs : List Bool) (r : Nat) (hr : 3 ≤ r) : cnt signs r = 0 := by
  unfold cnt
  rw [List.countP_eq_zero]
  intro x _
  simp only [beq_iff_eq]
  omega

/-- Every residue class has at most `⌈2^W/3⌉` words. -/
theorem cnt_le (signs : List Bool) (r : Nat) : cnt signs r ≤ (2 ^ signs.length + 2) / 3 := by
  have h := residue_counts signs
  rcases Nat.lt_or_ge r 3 with hr | hr
  · have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  · rw [cnt_ge signs r hr]
    exact Nat.zero_le _

theorem ceil_odd (k : Nat) : (2 ^ (2 * k + 1) + 2) / 3 = (2 * 4 ^ k + 1) / 3 := by
  have h4 : 4 ^ k % 3 = 1 := by
    rw [Nat.pow_mod]
    simp
  rw [Nat.pow_succ, Nat.pow_mul]
  simp only [Nat.reducePow]
  omega

/-! ## Viable words at a cut -/

/-- The wires of a wiring with an assignment of bits. -/
def wires (ws : List (Nat × Nat)) (xs : List Bool) : List Wire :=
  List.zipWith (fun e b => (e.1, e.2, b)) ws xs

/-- A wire crosses the cut when exactly one endpoint lies in `S`. -/
def Crossing (S : List Nat) (e : Nat × Nat) : Bool := decide (e.1 ∈ S) != decide (e.2 ∈ S)

/-- The signs of the crossing wires: `true` for leaving `S`. -/
def cutSigns (ws : List (Nat × Nat)) (S : List Nat) : List Bool :=
  (ws.filter (Crossing S)).map (fun e => decide (e.1 ∈ S))

/-- The word on the crossing wires. -/
def cutWord (ws : List (Nat × Nat)) (S : List Nat) (xs : List Bool) : List Bool :=
  ((wires ws xs).filter (fun w => Crossing S (w.1, w.2.1))).map (·.2.2)

theorem cutWord_spec (ws : List (Nat × Nat)) (S : List Nat) :
    ∀ xs : List Bool, xs.length = ws.length →
      (cutWord ws S xs).length = (cutSigns ws S).length ∧
      (sres (cutSigns ws S) (cutWord ws S xs) : Int) =
        cutOut (wires ws xs) S + 2 * cutIn (wires ws xs) S := by
  induction ws with
  | nil =>
    intro xs hxs
    cases xs with
    | nil => simp [cutWord, cutSigns, wires, sres, cutOut, cutIn]
    | cons _ _ => simp at hxs
  | cons e ws ih =>
    intro xs hxs
    obtain ⟨e1, e2⟩ := e
    cases xs with
    | nil => simp at hxs
    | cons b xs =>
      obtain ⟨ihl, ihs⟩ := ih xs (by simpa using hxs)
      have hw : wires ((e1, e2) :: ws) (b :: xs) = (e1, e2, b) :: wires ws xs := rfl
      unfold cutWord cutSigns at ihl ihs ⊢
      rw [hw]
      unfold cutOut cutIn at ihs ⊢
      by_cases h1 : e1 ∈ S <;> by_cases h2 : e2 ∈ S <;>
        simp [Crossing, h1, h2, sres] at ihl ihs ⊢ <;> omega

/-- The local residues of a side: every pair node has outgoing minus incoming bits `≡ -1`, the
bottom node `≡ 0` modulo three. -/
def Balanced (ws : List Wire) (bottom : Nat) (pairs : List Nat) : Prop :=
  (outSum ws bottom - inSum ws bottom) % 3 = 0 ∧ ∀ v ∈ pairs, (outSum ws v - inSum ws v) % 3 = 2

/-- A pair whose incoming bits are `a, c` and outgoing bits `b, d`, on one of the four rows, has
residue `-1`. -/
theorem pair_balanced (ws : List Wire) (v : Nat) (a c b d : Bool) (hr : Row a c b d)
    (hout : outSum ws v = b.toNat + d.toNat) (hin : inSum ws v = a.toNat + c.toNat) :
    (outSum ws v - inSum ws v) % 3 = 2 := by
  have := row_flow a c b d hr
  rw [hout, hin]
  omega

/-- The bottom singleton sends its bit `β` on its three outgoing wires and receives nothing. -/
theorem bottom_balanced (ws : List Wire) (v : Nat) (β : Bool)
    (hout : outSum ws v = 3 * β.toNat) (hin : inSum ws v = 0) :
    (outSum ws v - inSum ws v) % 3 = 0 := by
  rw [hout, hin]
  omega

/-- On a balanced side with `j` pairs, the signed residue of the word at the cut is `-j`. -/
theorem cut_residue (ws : List (Nat × Nat)) (bottom : Nat) (pairs : List Nat)
    (hS : (bottom :: pairs).Nodup) (xs : List Bool) (hxs : xs.length = ws.length)
    (hb : Balanced (wires ws xs) bottom pairs) :
    sres (cutSigns ws (bottom :: pairs)) (cutWord ws (bottom :: pairs) xs) % 3 =
      (2 * pairs.length) % 3 := by
  have hflow := cut_flow (wires ws xs) (bottom :: pairs) hS
  have hspec := (cutWord_spec ws (bottom :: pairs) xs hxs).2
  have hpairs : ∀ P : List Nat, (∀ v ∈ P, (outSum (wires ws xs) v - inSum (wires ws xs) v) % 3 = 2) →
      (P.map (fun v => outSum (wires ws xs) v - inSum (wires ws xs) v)).sum % 3 =
        (2 * P.length : Int) % 3 := by
    intro P hP
    induction P with
    | nil => rfl
    | cons v P ih =>
      have h1 := hP v (List.mem_cons_self ..)
      have h2 := ih (fun u hu => hP u (List.mem_cons_of_mem _ hu))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      omega
  have hp := hpairs pairs hb.2
  have h0 := hb.1
  simp only [List.map_cons, List.sum_cons] at hflow
  omega

/-- **Theorem 3, part 1.** Let a side consist of a bottom node of residue zero and `j` pairs of
residue `-1`. However the viable words at the cut arise, a list of distinct viable words has at
most `⌈2^W/3⌉` entries, where `W` is the number of crossing wires. -/
theorem viable_bound (ws : List (Nat × Nat)) (bottom : Nat) (pairs : List Nat)
    (hS : (bottom :: pairs).Nodup) (viable : List (List Bool)) (hnd : viable.Nodup)
    (hv : ∀ u ∈ viable, ∃ xs : List Bool, xs.length = ws.length ∧
      Balanced (wires ws xs) bottom pairs ∧ cutWord ws (bottom :: pairs) xs = u) :
    viable.length ≤ (2 ^ (cutSigns ws (bottom :: pairs)).length + 2) / 3 := by
  let signs := cutSigns ws (bottom :: pairs)
  let r := (2 * pairs.length) % 3
  have hsub : viable ⊆ (allBoolLists signs.length).filter (fun x => sres signs x % 3 == r) := by
    intro u hu
    obtain ⟨xs, hxs, hb, rfl⟩ := hv u hu
    simp only [List.mem_filter, beq_iff_eq]
    exact ⟨(mem_allBoolLists _ _).2 (cutWord_spec ws _ xs hxs).1,
      cut_residue ws bottom pairs hS xs hxs hb⟩
  have hle := List.Nodup.length_le_of_subset hnd hsub
  rw [← List.countP_eq_length_filter] at hle
  exact Nat.le_trans hle (cnt_le signs r)

/-- With `W = 2k + 1` crossing wires the bound is `M_k = (2·4^k + 1)/3`. -/
theorem viable_bound_odd (ws : List (Nat × Nat)) (bottom : Nat) (pairs : List Nat)
    (hS : (bottom :: pairs).Nodup) (viable : List (List Bool)) (hnd : viable.Nodup)
    (hv : ∀ u ∈ viable, ∃ xs : List Bool, xs.length = ws.length ∧
      Balanced (wires ws xs) bottom pairs ∧ cutWord ws (bottom :: pairs) xs = u)
    (k : Nat) (hW : (cutSigns ws (bottom :: pairs)).length = 2 * k + 1) :
    viable.length ≤ (2 * 4 ^ k + 1) / 3 := by
  have := viable_bound ws bottom pairs hS viable hnd hv
  rw [hW, ceil_odd] at this
  exact this

/-! ## Independent sets of paths and cycles (Theorem 1) -/

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- No two consecutive entries are both selected: an independent set of a path. -/
def noAdj : List Bool → Bool
  | a :: b :: rest => !(a && b) && noAdj (b :: rest)
  | _ => true

/-- An independent set of a cycle: also the first and the last entries are not both selected. -/
def cycInd (x : List Bool) : Bool := noAdj x && !(x.headD false && x.getLastD false)

theorem noAdj_false (l : List Bool) : noAdj (false :: l) = noAdj l := by
  cases l <;> rfl

theorem noAdj_true_false (l : List Bool) : noAdj (true :: false :: l) = noAdj l := by
  cases l <;> rfl

theorem noAdj_snoc_false : ∀ l : List Bool, noAdj (l ++ [false]) = noAdj l
  | [] => rfl
  | [a] => by cases a <;> rfl
  | a :: b :: rest => by
    show (!(a && b) && noAdj ((b :: rest) ++ [false])) = _
    rw [noAdj_snoc_false (b :: rest)]
    rfl

theorem count_true_aux (n : Nat) (ih : (allBoolLists n).countP noAdj = fib (n + 2)) :
    (allBoolLists (n + 1)).countP (fun l => noAdj (true :: l)) = fib (n + 2) := by
  rw [countP_allBoolLists_succ n]
  have h0 : (allBoolLists n).countP (fun l => noAdj (true :: true :: l)) = 0 := by
    rw [List.countP_eq_zero]
    intro l _
    simp [noAdj]
  rw [h0, Nat.add_zero, ← ih]
  apply List.countP_congr
  intro l _
  rw [noAdj_true_false]

/-- **A path on `l` vertices has `F_{l+2}` independent sets.** -/
theorem path_count : ∀ n, (allBoolLists n).countP noAdj = fib (n + 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [countP_allBoolLists_succ (n + 1)]
    have e1 : (allBoolLists (n + 1)).countP (fun l => noAdj (false :: l)) =
        (allBoolLists (n + 1)).countP noAdj := by
      apply List.countP_congr
      intro l _
      rw [noAdj_false]
    rw [e1, count_true_aux n (path_count n), path_count (n + 1)]
    show fib (n + 3) + fib (n + 2) = fib (n + 2) + fib (n + 3)
    omega

/-- **A cycle on `l ≥ 2` vertices has `F_{l-1} + F_{l+1}` independent sets.** -/
theorem cycle_count (m : Nat) : (allBoolLists (m + 2)).countP cycInd = fib (m + 1) + fib (m + 3) := by
  rw [countP_allBoolLists_succ (m + 1)]
  have e1 : (allBoolLists (m + 1)).countP (fun l => cycInd (false :: l)) =
      (allBoolLists (m + 1)).countP noAdj := by
    apply List.countP_congr
    intro l _
    simp [cycInd, noAdj_false]
  rw [e1, path_count (m + 1)]
  cases m with
  | zero => rfl
  | succ k =>
    rw [countP_allBoolLists_snoc (k + 1)]
    have e2 : (allBoolLists (k + 1)).countP (fun l => cycInd (true :: (l ++ [true]))) = 0 := by
      rw [List.countP_eq_zero]
      intro l _
      have hl : (true :: (l ++ [true])).getLastD false = true := by
        rw [List.getLastD_cons, List.getLastD_concat]
      unfold cycInd
      rw [hl, List.headD_cons]
      simp
    have e3 : (allBoolLists (k + 1)).countP (fun l => cycInd (true :: (l ++ [false]))) =
        (allBoolLists (k + 1)).countP (fun l => noAdj (true :: l)) := by
      apply List.countP_congr
      intro l _
      have h := noAdj_snoc_false (true :: l)
      simp only [List.cons_append] at h
      have hl : (true :: (l ++ [false])).getLastD false = false := by
        rw [List.getLastD_cons, List.getLastD_concat]
      unfold cycInd
      rw [hl, List.headD_cons, h]
      simp
    rw [e2, e3, count_true_aux k (path_count k)]
    show fib (k + 4) + (fib (k + 2) + 0) = fib (k + 2) + fib (k + 4)
    omega

/-! ## Boolean joins and an identity submatrix (Theorem 3, part 3) -/

/-- An injection of `{0, …, M-1}` into `{0, …, t-1}` forces `M ≤ t`. -/
theorem le_of_injOn (M t : Nat) (f : Nat → Nat) (hf : ∀ i, i < M → f i < t)
    (hinj : ∀ i, i < M → ∀ j, j < M → f i = f j → i = j) : M ≤ t := by
  have hnd : ((List.range M).map f).Nodup := by
    apply nodup_map_on f _ List.nodup_range
    intro i hi j hj h
    exact hinj i (List.mem_range.1 hi) j (List.mem_range.1 hj) h
  have hsub : (List.range M).map f ⊆ List.range t := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (hf i (List.mem_range.1 hi))
  have := List.Nodup.length_le_of_subset hnd hsub
  simpa using this

/-- **A fooling set.** If left sides `Lw i` and right sides `Rw j`, `i, j < M`, give `YES` exactly
on the diagonal, then every rule `YES(L, R) = ⋁_{λ < t} (P_λ(L) ∧ Q_λ(R))` has `t ≥ M`: a product
covering two diagonal entries would also cover an off-diagonal zero. The predicates are
arbitrary. -/
theorem join_lower_bound {α β : Type} (YES : α → β → Prop) (M : Nat) (Lw : Nat → α)
    (Rw : Nat → β) (hdiag : ∀ i, i < M → ∀ j, j < M → (YES (Lw i) (Rw j) ↔ i = j))
    (t : Nat) (P : Nat → α → Prop) (Q : Nat → β → Prop)
    (hrep : ∀ L R, YES L R ↔ ∃ l, l < t ∧ P l L ∧ Q l R) : M ≤ t := by
  classical
  have hex : ∀ i, i < M → ∃ l, l < t ∧ P l (Lw i) ∧ Q l (Rw i) := fun i hi =>
    (hrep _ _).1 ((hdiag i hi i hi).2 rfl)
  let f : Nat → Nat := fun i => if h : i < M then Classical.choose (hex i h) else 0
  have hf : ∀ i (hi : i < M), f i < t ∧ P (f i) (Lw i) ∧ Q (f i) (Rw i) := by
    intro i hi
    simp only [f, hi, ↓reduceDIte]
    exact Classical.choose_spec (hex i hi)
  apply le_of_injOn M t f (fun i hi => (hf i hi).1)
  intro i hi j hj hij
  have hy : YES (Lw i) (Rw j) := (hrep _ _).2 ⟨f i, (hf i hi).1, (hf i hi).2.1, hij ▸ (hf j hj).2.2⟩
  exact (hdiag i hi j hj).1 hy

/-- **Pigeonhole for fixed guesses.** If each of `M` diagonal entries receives one of `s ≥ 1`
labels, some label is carried by at least `⌈M/s⌉` of them. -/
theorem pigeonhole_labels (M s : Nat) (hs : 1 ≤ s) (g : Nat → Nat) (hg : ∀ i, i < M → g i < s) :
    ∃ c, c < s ∧ (M + s - 1) / s ≤ (List.range M).countP (fun i => g i == c) := by
  have hsum : ((List.range s).map (fun c => (List.range M).countP (fun i => g i == c))).sum = M := by
    rw [sum_countP_swap (List.range s) (List.range M) (fun c i => g i == c)]
    have h1 : ∀ i, i ∈ List.range M →
        (List.range s).countP (fun c => g i == c) = 1 := by
      intro i hi
      have hgi := hg i (List.mem_range.1 hi)
      have : (List.range s).countP (fun c => g i == c) = (List.range s).count (g i) := by
        rw [List.count]
        apply List.countP_congr
        intro c _
        simp only [beq_iff_eq]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      rw [this]
      exact List.nodup_range.count_of_mem (List.mem_range.2 hgi)
    rw [sum_map_congr_nat _ _ (fun _ => 1) h1]
    have hc : ∀ (L : List Nat), (L.map (fun _ => 1)).sum = L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
    rw [hc, List.length_range]
  apply Classical.byContradiction
  intro hno
  have hM : 1 ≤ M := by
    apply Classical.byContradiction
    intro h
    exact hno ⟨0, hs, by
      have : M = 0 := by omega
      subst this
      simp only [Nat.zero_add]
      rw [Nat.div_eq_of_lt (by omega)]
      exact Nat.zero_le _⟩
  let q := (M + s - 1) / s
  have hlt : ∀ c, c ∈ List.range s → (List.range M).countP (fun i => g i == c) ≤ q - 1 := by
    intro c hc
    apply Classical.byContradiction
    intro h
    exact hno ⟨c, List.mem_range.1 hc, by omega⟩
  have hle := sum_map_le_nat (List.range s) _ (q - 1) hlt
  rw [hsum, List.length_range, Nat.sub_mul, Nat.one_mul] at hle
  have hdiv : s * q ≤ M + s - 1 := Nat.mul_div_le _ _
  rw [Nat.mul_comm] at hdiv
  omega

end OpenNotebook.CutResidues
