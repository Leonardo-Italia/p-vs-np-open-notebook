set_option autoImplicit false
set_option warningAsError true

/-!
# The joint column transformation of Note 03

A column with target bit `t`, incoming carry `a`, selection bits `x, y` and outgoing carry `d`
has the signature `T_t(a, x, y, d) = 1[x + y + a = t + 2d]`. The note applies the matrix `A_t`
to the pair of selection ports, in the order `(00, 10, 01, 11)`.

* `column_transform` proves that the transformed column equals the coefficients of
  `2 (1 + y) e^{ax + xd}` in the exterior algebra on `a, x, y, d`, with the outgoing carry bit
  flipped for `t = 0` and the incoming carry bit flipped for `t = 1`. `exp_expansion` and
  `product_expansion` compute `e^{ax + xd} = 1 + ax + xd` and the product inside a small exterior
  algebra on four generators, with the usual signs.
* `open_chain_identities` checks the four-term matchgate identities
  `Σ_k (-1)^k G(a ⊕ e_{i_k}) G(b ⊕ e_{i_k}) = 0` for both parity components of the open chain
  of transformed columns, for every target word of length one to three: `67,648` identities.

That these identities characterize planar matchgates, the Baker–Campbell–Hausdorff argument for
every length, and all rank bounds of the note are not formalized.
-/

namespace OpenNotebook

namespace MatchgateColumn

/-! ## A small exterior algebra -/

/-- An element of the exterior algebra on `n` generators: a coefficient for each bitmask. -/
abbrev Ext := Nat → Int

/-- `(-1)^{#inversions}` when the monomial `s` is moved past the monomial `r`: the number of
pairs `i ∈ s`, `j ∈ r` with `i > j`. -/
def mergeSign (n s r : Nat) : Int :=
  if ((List.range n).map (fun i => if s.testBit i then
      ((List.range i).filter (fun j => r.testBit j)).length else 0)).sum % 2 = 0 then 1 else -1

/-- The product of the exterior algebra on `n` generators. -/
def wedge (n : Nat) (u v : Ext) (m : Nat) : Int :=
  ((List.range (2 ^ n)).map (fun s =>
    if s &&& m = s then mergeSign n s (m - s) * u s * v (m - s) else 0)).sum

def single (m : Nat) (c : Int) : Ext := fun k => if k = m then c else 0

def add (u v : Ext) : Ext := fun k => u k + v k

/-- Generators `a = bit 0`, `x = bit 1`, `y = bit 2`, `d = bit 3`. -/
def one : Ext := single 0 1
def gy : Ext := single 4 1
/-- `ax + xd`: each monomial written in the order `a, x, y, d`. -/
def quad : Ext := add (single 3 1) (single 10 1)

/-- The coefficients of `(1 + y)(1 + ax + xd)`, in the notation of the checker. -/
def phi (m : Nat) : Int :=
  if m = 0 then 1 else if m = 4 then 1 else if m = 3 then 1 else if m = 10 then 1
  else if m = 7 then 1 else if m = 14 then -1 else 0

/-- `(ax + xd)² = 0`, so `e^{ax + xd} = 1 + ax + xd`. -/
theorem exp_expansion : ∀ m, m < 16 → wedge 4 quad quad m = 0 := by decide

/-- `(1 + y)(1 + ax + xd) = 1 + y + ax + xd + axy - xyd`. -/
theorem product_expansion :
    ∀ m, m < 16 → wedge 4 (add one gy) (add one quad) m = phi m := by decide

/-! ## The transformed column -/

def A0 : List (List Int) := [[0, 0, 0, 2], [2, 1, 1, 0], [0, -1, 1, 2], [-2, 1, 1, 0]]

/-- `A₁ = A₀ P_{00,11}`: the first and last entries of each row exchanged. -/
def A1 : List (List Int) := A0.map (fun row => [row.getD 3 0, row.getD 1 0, row.getD 2 0, row.getD 0 0])

def entry (t : Bool) (slot ab : Nat) : Int := ((if t then A1 else A0).getD slot []).getD ab 0

def popcount2 (ab : Nat) : Nat := ab % 2 + ab / 2 % 2

/-- The transformed column: `Σ_{x + y + c = t + 2d} A_t[slot][xy]`. -/
def transformed (t : Bool) (c d slot : Nat) : Int :=
  ((List.range 4).map (fun ab =>
    if popcount2 ab + c = t.toNat + 2 * d then entry t slot ab else 0)).sum

/-- **The local transformation.** All `32` entries equal the coefficients of
`2 (1 + y) e^{ax + xd}` after flipping the outgoing carry (`t = 0`) or the incoming carry
(`t = 1`). -/
theorem column_transform (t : Bool) (c d slot : Nat) (hc : c < 2) (hd : d < 2) (hs : slot < 4) :
    transformed t c d slot = 2 * phi (Nat.xor (c + 2 * slot + 8 * d) (if t then 1 else 8)) := by
  have h : ∀ t : Bool, ∀ c, c < 2 → ∀ d, d < 2 → ∀ slot, slot < 4 →
      transformed t c d slot = 2 * phi (Nat.xor (c + 2 * slot + 8 * d) (if t then 1 else 8)) := by
    decide
  exact h t c hc d hd slot hs

/-! ## Matchgate identities of the open chain -/

/-- The open signature of a chain of transformed columns, with both outer carries zero: the
state packs the two selection ports of each column. -/
def openSignature (word : List Bool) (state : Nat) : Int :=
  let step := fun (acc : Int × Int) (it : Nat × Bool) =>
    let slot := state / 4 ^ it.1 % 4
    (acc.1 * transformed it.2 0 0 slot + acc.2 * transformed it.2 1 0 slot,
      acc.1 * transformed it.2 0 1 slot + acc.2 * transformed it.2 1 1 slot)
  ((List.range word.length).zip word).foldl step (1, 0) |>.1

def popcount (k : Nat) : Nat := ((List.range 8).filter (fun i => k.testBit i)).length

/-- The component of a given parity. -/
def component (word : List Bool) (parity : Nat) (state : Nat) : Int :=
  if popcount state % 2 = parity then openSignature word state else 0

/-- The component as a table, indexed by the state. -/
def componentTable (word : List Bool) (parity : Nat) : List Int :=
  (List.range (4 ^ word.length)).map (component word parity)

/-- The four-term identity for the pair `a, b`: `Σ_k (-1)^k G(a ⊕ e_k) G(b ⊕ e_k)` over the
positions `k` where `a` and `b` differ, in increasing order. -/
def identityValue (G : Nat → Int) (a b : Nat) : Int :=
  let diffs := (List.range 8).filter (fun i => (Nat.xor a b).testBit i)
  ((List.range diffs.length).zip diffs).foldl (fun acc (it : Nat × Nat) =>
    acc + (if it.1 % 2 = 0 then 1 else -1) * G (Nat.xor a (2 ^ it.2)) * G (Nat.xor b (2 ^ it.2))) 0

def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).flatMap (fun w => [false :: w, true :: w])

/-- The number of identities checked for one word. -/
def identityCount (word : List Bool) : Nat := 2 * 4 ^ word.length * 4 ^ word.length

def wordsUpToThree : List (List Bool) := allWords 1 ++ allWords 2 ++ allWords 3

def tableHolds (word : List Bool) (table : List Int) : Bool :=
  (List.range (4 ^ word.length)).all (fun a => (List.range (4 ^ word.length)).all (fun b =>
    identityValue (fun k => table.getD k 0) a b == 0))

theorem table_eq (word : List Bool) (parity : Nat) (k : Nat) (hk : k < 4 ^ word.length) :
    (componentTable word parity).getD k 0 = component word parity k := by
  simp [componentTable, List.getD_eq_getElem?_getD, hk]

theorem tables_hold :
    wordsUpToThree.all (fun word => [0, 1].all (fun parity =>
      tableHolds word (componentTable word parity))) = true := by
  decide +kernel

/-- **The open chain satisfies the matchgate identities** for both parity components and every
target word of length one to three. The signature is the vector `componentTable` of its `4^n`
entries (`table_eq`). -/
theorem open_chain_identities (word : List Bool) (hw : word ∈ wordsUpToThree) (parity : Nat)
    (hp : parity = 0 ∨ parity = 1) (a b : Nat) (ha : a < 4 ^ word.length)
    (hb : b < 4 ^ word.length) :
    identityValue (fun k => (componentTable word parity).getD k 0) a b = 0 := by
  have h := tables_hold
  simp only [List.all_eq_true] at h
  have hw' := h word hw parity (by rcases hp with rfl | rfl <;> simp)
  unfold tableHolds at hw'
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hw'
  exact hw' a ha b hb

theorem identity_total : (wordsUpToThree.map identityCount).sum = 67648 := by decide

end MatchgateColumn

end OpenNotebook
