import OpenNotebook.CarryProof
import OpenNotebook.CarryWindow
import OpenNotebook.TangleXor
import OpenNotebook.TseitinIdentity
import Lean

set_option autoImplicit false
set_option warningAsError true

example : OpenNotebook.CarryEquivalence := OpenNotebook.carryEquivalence

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let theorems := #[
    ``OpenNotebook.carryEquivalence,
    ``OpenNotebook.carryWindowIdentities,
    ``OpenNotebook.noNarrowXorRefutationOfTangle,
    ``OpenNotebook.tseitinQuotientIdentity,
    ``OpenNotebook.tseitinQuotientSplit,
    ``OpenNotebook.xorSquareIdentity
  ]
  for theoremName in theorems do
    let dependencies ← Lean.collectAxioms theoremName
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "Unexpected axiom dependency: {dependency} in {theoremName}"

#print axioms OpenNotebook.carryEquivalence
#print axioms OpenNotebook.carryWindowIdentities
#print axioms OpenNotebook.noNarrowXorRefutationOfTangle
#print axioms OpenNotebook.tseitinQuotientIdentity
#print axioms OpenNotebook.tseitinQuotientSplit
#print axioms OpenNotebook.xorSquareIdentity
