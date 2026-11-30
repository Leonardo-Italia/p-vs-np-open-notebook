import Lean

set_option autoImplicit false
set_option warningAsError true

namespace OpenNotebook

open Std Lean.Grind

/-- The algebraic shape of an XOR deficit proof. Each merge uses a square
within the permitted degree budget. Four clears the denominator in the
balanced character identity. -/
inductive DeficitTree {P : Type} [CommRing P]
    (initial permittedSquare : P → Prop) : P → Prop
  | leaf {p : P} (h : initial p) : DeficitTree initial permittedSquare p
  | join {p q r : P} (left : DeficitTree initial permittedSquare p)
      (right : DeficitTree initial permittedSquare q) (squareRoot : P)
      (permitted : permittedSquare squareRoot)
      (identity : 4 * ((p + q) - r) = squareRoot * squareRoot) :
      DeficitTree initial permittedSquare r

/-- Nonpositive leaf moments and square positivity imply a nonpositive
moment at the root of any certified deficit tree. -/
theorem deficitTree_nonpositive {P R : Type} [CommRing P] [CommRing R]
    [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
    {initial permittedSquare : P → Prop} (expect : P → R)
    (mapAdd : ∀ p q, expect (p + q) = expect p + expect q)
    (mapSub : ∀ p q, expect (p - q) = expect p - expect q)
    (mapFour : ∀ p, expect (4 * p) = 4 * expect p)
    (leafBound : ∀ p, initial p → expect p ≤ 0)
    (positive : ∀ p, permittedSquare p → 0 ≤ expect (p * p))
    {root : P} (tree : DeficitTree initial permittedSquare root) : expect root ≤ 0 := by
  induction tree with
  | leaf h => exact leafBound _ h
  | @join p q r _ _ squareRoot permitted identity ihLeft ihRight =>
    have equation := congrArg expect identity
    rw [mapFour, mapSub, mapAdd] at equation
    have squareNonnegative := positive squareRoot permitted
    have one : (0 : R) < 1 := OrderedRing.zero_lt_one
    grind

end OpenNotebook
