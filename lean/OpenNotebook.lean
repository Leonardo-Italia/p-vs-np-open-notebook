import OpenNotebook.BlockTables
import OpenNotebook.CarvingWidth
import OpenNotebook.CarryProof
import OpenNotebook.CarryWindow
import OpenNotebook.CutGraph
import OpenNotebook.CutFunction
import OpenNotebook.DeficitTree
import OpenNotebook.ShiftedSquare
import OpenNotebook.LocalGadgets
import OpenNotebook.MergeDegree
import OpenNotebook.MomentLemmas
import OpenNotebook.TangleXor
import OpenNotebook.TseitinCuts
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
    ``OpenNotebook.balancedMergeDegree,
    ``OpenNotebook.mergeDegree_le_shift,
    ``OpenNotebook.mergeDegree_le_carving,
    ``OpenNotebook.noNarrowXorRefutationOfTangle,
    ``OpenNotebook.tseitinQuotientIdentity,
    ``OpenNotebook.tseitinQuotientSplit,
    ``OpenNotebook.narrowPartitionTree_toXor,
    ``OpenNotebook.narrowXorRefutation_iff_partitionTree,
    ``OpenNotebook.narrowGaussianDerivable_iff_image,
    ``OpenNotebook.edgeCut_symmetricDifference,
    ``OpenNotebook.tseitinRefutation_iff_partitionTree,
    ``OpenNotebook.cutConnected_of_reach,
    ``OpenNotebook.listedCharge_empty,
    ``OpenNotebook.listedCharge_full,
    ``OpenNotebook.listedCharge_symmetricDifference,
    ``OpenNotebook.finiteTseitinRefutation_iff_partitionTree,
    ``OpenNotebook.signCharacter_square,
    ``OpenNotebook.signCharacter_xor,
    ``OpenNotebook.shiftedCharacterSquare,
    ``OpenNotebook.mixedMoment_eq_zero,
    ``OpenNotebook.integerCarryOfPositiveRow,
    ``OpenNotebook.productBooleanResidual,
    ``OpenNotebook.listedEdgeCut_empty,
    ``OpenNotebook.listedEdgeCut_symmetric,
    ``OpenNotebook.listedEdgeCut_submodular,
    ``OpenNotebook.deficitTree_nonpositive,
    ``OpenNotebook.mem_allBlockSelections,
    ``OpenNotebook.mem_blockSolutions,
    ``OpenNotebook.identityZero_blockTable,
    ``OpenNotebook.identityOne_blockTable,
    ``OpenNotebook.bridge_blockTable,
    ``OpenNotebook.closing_blockTable,
    ``OpenNotebook.relayColumn_bit,
    ``OpenNotebook.carryRelay_iff,
    ``OpenNotebook.variableBlock_iff,
    ``OpenNotebook.clauseBlock_iff,
    ``OpenNotebook.freeEndBlock_iff,
    ``OpenNotebook.ternaryParityColumn_iff,
    ``OpenNotebook.xorSquareIdentity
  ]
  for theoremName in theorems do
    let dependencies ← Lean.collectAxioms theoremName
    for dependency in dependencies do
      unless allowed.contains dependency do
        throwError "Unexpected axiom dependency: {dependency} in {theoremName}"

#print axioms OpenNotebook.carryEquivalence
#print axioms OpenNotebook.carryWindowIdentities
#print axioms OpenNotebook.balancedMergeDegree
#print axioms OpenNotebook.mergeDegree_le_shift
#print axioms OpenNotebook.mergeDegree_le_carving
#print axioms OpenNotebook.noNarrowXorRefutationOfTangle
#print axioms OpenNotebook.tseitinQuotientIdentity
#print axioms OpenNotebook.tseitinQuotientSplit
#print axioms OpenNotebook.xorSquareIdentity
#print axioms OpenNotebook.narrowPartitionTree_toXor
#print axioms OpenNotebook.narrowXorRefutation_iff_partitionTree
#print axioms OpenNotebook.narrowGaussianDerivable_iff_image
#print axioms OpenNotebook.edgeCut_symmetricDifference
#print axioms OpenNotebook.tseitinRefutation_iff_partitionTree
#print axioms OpenNotebook.cutConnected_of_reach
#print axioms OpenNotebook.listedCharge_empty
#print axioms OpenNotebook.listedCharge_full
#print axioms OpenNotebook.listedCharge_symmetricDifference
#print axioms OpenNotebook.finiteTseitinRefutation_iff_partitionTree
#print axioms OpenNotebook.signCharacter_square
#print axioms OpenNotebook.signCharacter_xor
#print axioms OpenNotebook.shiftedCharacterSquare
#print axioms OpenNotebook.mixedMoment_eq_zero
#print axioms OpenNotebook.integerCarryOfPositiveRow
#print axioms OpenNotebook.productBooleanResidual
#print axioms OpenNotebook.listedEdgeCut_empty
#print axioms OpenNotebook.listedEdgeCut_symmetric
#print axioms OpenNotebook.listedEdgeCut_submodular
#print axioms OpenNotebook.deficitTree_nonpositive
#print axioms OpenNotebook.mem_allBlockSelections
#print axioms OpenNotebook.mem_blockSolutions
#print axioms OpenNotebook.identityZero_blockTable
#print axioms OpenNotebook.identityOne_blockTable
#print axioms OpenNotebook.bridge_blockTable
#print axioms OpenNotebook.closing_blockTable
#print axioms OpenNotebook.relayColumn_bit
#print axioms OpenNotebook.carryRelay_iff
#print axioms OpenNotebook.variableBlock_iff
#print axioms OpenNotebook.clauseBlock_iff
#print axioms OpenNotebook.freeEndBlock_iff
#print axioms OpenNotebook.ternaryParityColumn_iff
