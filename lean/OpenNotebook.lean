import OpenNotebook.CarryProof
import OpenNotebook.TseitinIdentity
import Lean

set_option autoImplicit false
set_option warningAsError true

example : OpenNotebook.CarryEquivalence := OpenNotebook.carryEquivalence

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for theoremName in #[``OpenNotebook.carryEquivalence, ``OpenNotebook.tseitinQuotientIdentity] do
    let dependencies ← Lean.collectAxioms theoremName
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "Unexpected axiom dependency: {dependency} in {theoremName}"

#print axioms OpenNotebook.carryEquivalence
#print axioms OpenNotebook.tseitinQuotientIdentity
