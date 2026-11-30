import OpenNotebook.TseitinIdentity

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

universe u

def xorSupport {E : Type u} (A B : E → Bool) : E → Bool := fun e => Bool.xor (A e) (B e)

def signCharacter {E : Type u} {R : Type} [Lean.Grind.CommRing R]
    (value : E → R) (support : E → Bool) (edges : List E) : R :=
  edges.foldr (fun e rest => if support e then value e * rest else rest) 1

theorem signCharacter_square {E : Type u} {R : Type} [Lean.Grind.CommRing R]
    (value : E → R) (isSign : ∀ e, value e * value e = 1)
    (support : E → Bool) (edges : List E) :
    signCharacter value support edges * signCharacter value support edges = 1 := by
  induction edges with
  | nil => simp [signCharacter, Lean.Grind.Semiring.one_mul]
  | cons e rest ih =>
    cases bit : support e <;> simp only [signCharacter, List.foldr_cons, bit,
      Bool.false_eq_true, ite_false, ite_true] at *
    · exact ih
    · have h := isSign e
      grind

theorem signCharacter_xor {E : Type u} {R : Type} [Lean.Grind.CommRing R]
    (value : E → R) (isSign : ∀ e, value e * value e = 1)
    (A B : E → Bool) (edges : List E) :
    signCharacter value (xorSupport A B) edges =
      signCharacter value A edges * signCharacter value B edges := by
  induction edges with
  | nil => simp [signCharacter, Lean.Grind.Semiring.one_mul]
  | cons e rest ih =>
    cases a : A e <;> cases b : B e <;>
      simp [signCharacter, xorSupport, a, b] at *
    all_goals
      have h := isSign e
      grind

/-- A character shift preserves the deficit square. The formula uses four
characters of the already shifted supports, without multiplying out a
high-degree intermediate polynomial. -/
theorem shiftedCharacterSquare {E : Type u} {R : Type} [Lean.Grind.CommRing R]
    (value : E → R) (isSign : ∀ e, value e * value e = 1) (edges : List E)
    (A B T : E → Bool) (s t : R) (hs : s * s = 1) (ht : t * t = 1) :
    let char := fun S => signCharacter value S edges
    let u := s * char A
    let v := t * char B
    let w := (s * t) * char (xorSupport A B)
    let p := char T - s * char (xorSupport T A) - t * char (xorSupport T B) +
      (s * t) * char (xorSupport T (xorSupport A B))
    4 * ((1 - u) + (1 - v) - (1 - w)) = p * p := by
  dsimp
  have hA := signCharacter_square value isSign A edges
  have hB := signCharacter_square value isSign B edges
  have hT := signCharacter_square value isSign T edges
  rw [signCharacter_xor value isSign T A edges, signCharacter_xor value isSign T B edges,
      signCharacter_xor value isSign T (xorSupport A B) edges,
      signCharacter_xor value isSign A B edges]
  have h := xorSquareIdentity (s * signCharacter value A edges) (t * signCharacter value B edges)
    ((s * t) * (signCharacter value A edges * signCharacter value B edges))
    (by grind) (by grind) (by grind)
  grind

end OpenNotebook
