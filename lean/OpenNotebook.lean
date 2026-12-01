import OpenNotebook.AlternatingTarget
import OpenNotebook.BlockTables
import OpenNotebook.CarvingWidth
import OpenNotebook.CarryProof
import OpenNotebook.CarryWindow
import OpenNotebook.CutGraph
import OpenNotebook.CutFunction
import OpenNotebook.CycleLayout
import OpenNotebook.DeficitTree
import OpenNotebook.ExactOneColumns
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
    ``OpenNotebook.xorSquareIdentity,
    ``OpenNotebook.targetValueWithCarry_eq,
    ``OpenNotebook.carrySegment_unique,
    ``OpenNotebook.weightedCarrySegment_iff,
    ``OpenNotebook.hasCarrySegment_iff,
    ``OpenNotebook.hasCarrySegment_final_unique,
    ``OpenNotebook.carrySegment_append_iff,
    ``OpenNotebook.hasCarrySegment_append_iff,
    ``OpenNotebook.insertCarryIdentity_iff,
    ``OpenNotebook.columnsOfPositions_length,
    ``OpenNotebook.targetValue_columnsOfPositions,
    ``OpenNotebook.selectedValue_columnsOfPositions,
    ``OpenNotebook.CarryLayout.fits_of_checks,
    ``OpenNotebook.CarryLayout.mem_solutions_iff,
    ``OpenNotebook.identityLayout_fits,
    ``OpenNotebook.connectorLayout_fits,
    ``OpenNotebook.identityLayout_carry_iff,
    ``OpenNotebook.connectorLayout_carry_iff,
    ``OpenNotebook.connectorLayout_excludes_terminalEdges,
    ``OpenNotebook.insertAlternatingIdentity_iff,
    ``OpenNotebook.appendAlternatingConnector_iff,
    ``OpenNotebook.alternatingTarget_scaled,
    ``OpenNotebook.alternatingTarget_value,
    ``OpenNotebook.twoBitWeight_lt_alternatingTarget,
    ``OpenNotebook.originalColumns_align,
    ``OpenNotebook.alignmentTargets_alternate,
    ``OpenNotebook.materializedAlignment_targets,
    ``OpenNotebook.materializedAlignment_erases,
    ``OpenNotebook.materializedAlignment_exists,
    ``OpenNotebook.materializedAlignment_unique,
    ``OpenNotebook.alignColumns_unique_extension,
    ``OpenNotebook.interleaveBridges_perm,
    ``OpenNotebook.completedCycleOrder_perm,
    ``OpenNotebook.cyclicEdges_positions_perm,
    ``OpenNotebook.completedCycle_degree_two,
    ``OpenNotebook.cyclicNext_lt,
    ``OpenNotebook.cyclicEdges_length,
    ``OpenNotebook.cyclicEdges_getElem,
    ``OpenNotebook.twoBitWeight_eq_unordered,
    ``OpenNotebook.cyclicWeights_nodup,
    ``OpenNotebook.completedCycle_distinctWeights,
    ``OpenNotebook.completedCycle_topPairExcluded,
    ``OpenNotebook.completedCycle_weights_lt_target,
    ``OpenNotebook.columnsOfPositions_bounded_of_counts,
    ``OpenNotebook.alternatingBits_length,
    ``OpenNotebook.completedCycleLayout_fits,
    ``OpenNotebook.completedCycleLayout_weighted_iff,
    ``OpenNotebook.completionConnectors_targets,
    ``OpenNotebook.completedAlternatingTargets,
    ``OpenNotebook.canonicalConnectors_valid,
    ``OpenNotebook.materializedConnectors_forced,
    ``OpenNotebook.materializedConnectors_prefix,
    ``OpenNotebook.validCompletionSelection_erases,
    ``OpenNotebook.carryCompletion_unique_extension,
    ``OpenNotebook.mem_occurrences,
    ``OpenNotebook.firstOccurrence_sound,
    ``OpenNotebook.validCoreSelection_extends,
    ``OpenNotebook.validCoreSelection_extracts,
    ``OpenNotebook.exactOne_iff_unique_coreSelection,
    ``OpenNotebook.zeroSeparator_pins,
    ``OpenNotebook.separatedColumns_carry_iff,
    ``OpenNotebook.relayColumns_carry_iff,
    ``OpenNotebook.variableColumns_carry_iff,
    ``OpenNotebook.clauseAndCap_carry_iff,
    ``OpenNotebook.coreSelectedColumns_carry_iff,
    ``OpenNotebook.exactOne_iff_unique_columnCompletion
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
#print axioms OpenNotebook.targetValueWithCarry_eq
#print axioms OpenNotebook.carrySegment_unique
#print axioms OpenNotebook.weightedCarrySegment_iff
#print axioms OpenNotebook.hasCarrySegment_iff
#print axioms OpenNotebook.hasCarrySegment_final_unique
#print axioms OpenNotebook.carrySegment_append_iff
#print axioms OpenNotebook.hasCarrySegment_append_iff
#print axioms OpenNotebook.insertCarryIdentity_iff
#print axioms OpenNotebook.columnsOfPositions_length
#print axioms OpenNotebook.targetValue_columnsOfPositions
#print axioms OpenNotebook.selectedValue_columnsOfPositions
#print axioms OpenNotebook.CarryLayout.fits_of_checks
#print axioms OpenNotebook.CarryLayout.mem_solutions_iff
#print axioms OpenNotebook.identityLayout_fits
#print axioms OpenNotebook.connectorLayout_fits
#print axioms OpenNotebook.identityLayout_carry_iff
#print axioms OpenNotebook.connectorLayout_carry_iff
#print axioms OpenNotebook.connectorLayout_excludes_terminalEdges
#print axioms OpenNotebook.insertAlternatingIdentity_iff
#print axioms OpenNotebook.appendAlternatingConnector_iff
#print axioms OpenNotebook.alternatingTarget_scaled
#print axioms OpenNotebook.alternatingTarget_value
#print axioms OpenNotebook.twoBitWeight_lt_alternatingTarget
#print axioms OpenNotebook.originalColumns_align
#print axioms OpenNotebook.alignmentTargets_alternate
#print axioms OpenNotebook.materializedAlignment_targets
#print axioms OpenNotebook.materializedAlignment_erases
#print axioms OpenNotebook.materializedAlignment_exists
#print axioms OpenNotebook.materializedAlignment_unique
#print axioms OpenNotebook.alignColumns_unique_extension
#print axioms OpenNotebook.interleaveBridges_perm
#print axioms OpenNotebook.completedCycleOrder_perm
#print axioms OpenNotebook.cyclicEdges_positions_perm
#print axioms OpenNotebook.completedCycle_degree_two
#print axioms OpenNotebook.cyclicNext_lt
#print axioms OpenNotebook.cyclicEdges_length
#print axioms OpenNotebook.cyclicEdges_getElem
#print axioms OpenNotebook.twoBitWeight_eq_unordered
#print axioms OpenNotebook.cyclicWeights_nodup
#print axioms OpenNotebook.completedCycle_distinctWeights
#print axioms OpenNotebook.completedCycle_topPairExcluded
#print axioms OpenNotebook.completedCycle_weights_lt_target
#print axioms OpenNotebook.columnsOfPositions_bounded_of_counts
#print axioms OpenNotebook.alternatingBits_length
#print axioms OpenNotebook.completedCycleLayout_fits
#print axioms OpenNotebook.completedCycleLayout_weighted_iff
#print axioms OpenNotebook.completionConnectors_targets
#print axioms OpenNotebook.completedAlternatingTargets
#print axioms OpenNotebook.canonicalConnectors_valid
#print axioms OpenNotebook.materializedConnectors_forced
#print axioms OpenNotebook.materializedConnectors_prefix
#print axioms OpenNotebook.validCompletionSelection_erases
#print axioms OpenNotebook.carryCompletion_unique_extension
#print axioms OpenNotebook.mem_occurrences
#print axioms OpenNotebook.firstOccurrence_sound
#print axioms OpenNotebook.validCoreSelection_extends
#print axioms OpenNotebook.validCoreSelection_extracts
#print axioms OpenNotebook.exactOne_iff_unique_coreSelection
#print axioms OpenNotebook.zeroSeparator_pins
#print axioms OpenNotebook.separatedColumns_carry_iff
#print axioms OpenNotebook.relayColumns_carry_iff
#print axioms OpenNotebook.variableColumns_carry_iff
#print axioms OpenNotebook.clauseAndCap_carry_iff
#print axioms OpenNotebook.coreSelectedColumns_carry_iff
#print axioms OpenNotebook.exactOne_iff_unique_columnCompletion
