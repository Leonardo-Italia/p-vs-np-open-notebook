import OpenNotebook.AlternatingTarget
import OpenNotebook.BlockTables
import OpenNotebook.CarvingWidth
import OpenNotebook.CarryProof
import OpenNotebook.CarryWindow
import OpenNotebook.CutGraph
import OpenNotebook.CutFunction
import OpenNotebook.CycleLayout
import OpenNotebook.InverseAlignment
import OpenNotebook.PlacementCost
import OpenNotebook.DeficitTree
import OpenNotebook.ExactOneColumns
import OpenNotebook.ShiftedSquare
import OpenNotebook.LocalGadgets
import OpenNotebook.MergeDegree
import OpenNotebook.MomentLemmas
import OpenNotebook.TangleXor
import OpenNotebook.TseitinCuts
import OpenNotebook.TseitinIdentity
import OpenNotebook.IsolatedModel
import OpenNotebook.CubeDegree
import OpenNotebook.IsolatedBounds
import OpenNotebook.IsolatedGadgets
import OpenNotebook.IsolatedMinimality
import OpenNotebook.IsolatedTriples
import OpenNotebook.CarryCycles
import OpenNotebook.CarryCounting
import OpenNotebook.WitnessCapacity
import OpenNotebook.ThresholdModel
import OpenNotebook.ThresholdPairs
import OpenNotebook.DualRankCount
import OpenNotebook.RunTrees
import OpenNotebook.PaddingCount
import OpenNotebook.AppendixArithmetic
import OpenNotebook.BipartiteBlocks
import OpenNotebook.CrossoverBlocks
import OpenNotebook.SubcubicBlock
import OpenNotebook.LocalMinima
import OpenNotebook.RunCutwidth
import OpenNotebook.DegreeBalance
import OpenNotebook.MatchgateColumn
import OpenNotebook.IntervalExample
import OpenNotebook.Instances
import OpenNotebook.BlockInsertion
import OpenNotebook.InsertionChains
import OpenNotebook.CarryTracking
import OpenNotebook.ColumnReplacement
import OpenNotebook.OrderedReplacement
import OpenNotebook.TwoPathInsertion
import OpenNotebook.TreeCutwidth
import OpenNotebook.SeparationFamily
import OpenNotebook.SignedWindows
import OpenNotebook.SignedWindowCounts
import OpenNotebook.SignedWindowDeletions
import OpenNotebook.SignedWindowZero
import OpenNotebook.FlowNetworks
import OpenNotebook.FlowProjection
import OpenNotebook.SharpFamily
import OpenNotebook.CycleIntervals
import OpenNotebook.CircuitExactOne
import OpenNotebook.CircuitCycle
import OpenNotebook.SparseCNF
import OpenNotebook.CubicSource
import OpenNotebook.CubicDegree
import OpenNotebook.CnfTriples
import OpenNotebook.CircuitCnf
import OpenNotebook.GuardedRows
import OpenNotebook.PinBlocks
import OpenNotebook.OddFibers
import OpenNotebook.TripleObstruction
import OpenNotebook.PinFamily
import OpenNotebook.PinSelection
import OpenNotebook.CutResidues
import OpenNotebook.TemplateOverlap
import OpenNotebook.PfaffianTriples
import OpenNotebook.PaddingConnected
import OpenNotebook.CapacityBounds
import OpenNotebook.SubcubicCycle
import OpenNotebook.SignedWindowStructure
import OpenNotebook.SharpCut
import OpenNotebook.OccurrenceNormalization
import OpenNotebook.NormalizationRecovery
import OpenNotebook.MatchingRun
import OpenNotebook.ResidualExamples
import OpenNotebook.SignatureBound
import OpenNotebook.MatchingExchange
import OpenNotebook.SignatureConstruction
import OpenNotebook.ThreePaths
import OpenNotebook.SlackPropagation
import OpenNotebook.DeficiencyBound
import OpenNotebook.CapacityForms
import OpenNotebook.SwitchRelations
import OpenNotebook.ExactOneLayout
import OpenNotebook.CarryPin
import OpenNotebook.CarryProfiles
import OpenNotebook.IdentityMatrix
import OpenNotebook.SmallSharpCut
import OpenNotebook.EulerInstance
import OpenNotebook.GroupedInstance
import OpenNotebook.SeparationInstance
import OpenNotebook.TwoRunCertificates
import OpenNotebook.TwoRunFamilies
import OpenNotebook.TwoRunHoles
import OpenNotebook.ConsecutiveAnchors
import OpenNotebook.ReturnExcursions
import OpenNotebook.TwoRunThresholds
import OpenNotebook.ThresholdGadgets
import OpenNotebook.BalancedSignatures
import OpenNotebook.FourRectangles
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
    ``OpenNotebook.exactOne_iff_unique_columnCompletion,
    ``OpenNotebook.columnsOfPositions_getElem,
    ``OpenNotebook.identityPath_edges,
    ``OpenNotebook.placeAligned_partition,
    ``OpenNotebook.placeAligned_original_length,
    ``OpenNotebook.placeAligned_size,
    ``OpenNotebook.placeAligned_width_eq,
    ``OpenNotebook.placeAligned_parity,
    ``OpenNotebook.corePaths_count,
    ``OpenNotebook.corePaths_nonempty,
    ``OpenNotebook.coreVertices_nodup,
    ``OpenNotebook.corePaths_partition,
    ``OpenNotebook.CoreVertex.column_target,
    ``OpenNotebook.coreVertices_columns,
    ``OpenNotebook.coreVertices_length_le,
    ``OpenNotebook.usedVariables_le_occurrences,
    ``OpenNotebook.coreVertices_lastTarget,
    ``OpenNotebook.corePathWires_adjacent,
    ``OpenNotebook.corePathWires_covers,
    ``OpenNotebook.projectEdges_selection,
    ``OpenNotebook.projectEdges_columns,
    ``OpenNotebook.projectEdges_carry_window,
    ``OpenNotebook.projectEdges_forced_connector,
    ``OpenNotebook.projectEdges_cyclic_connector,
    ``OpenNotebook.completedCycle_project_bridge,
    ``OpenNotebook.completedCycle_project_closing,
    ``OpenNotebook.completedCycle_forces_bridge,
    ``OpenNotebook.completedCycle_forces_closing,
    ``OpenNotebook.exactOnePlacement_partition,
    ``OpenNotebook.exactOneCycle_width_le,
    ``OpenNotebook.exactOneCycle_fits,
    ``OpenNotebook.exactOneCycle_distinctWeights,
    ``OpenNotebook.exactOneCycle_edge_count,
    ``OpenNotebook.exactOneCycle_weight_lt_pow,
    ``OpenNotebook.exactOneCycle_encoding_le,
    ``OpenNotebook.exactOneCycle_even_width,
    ``OpenNotebook.exactOneCycle_weight_lt_target,
    ``OpenNotebook.exactOneCycle_connectors_forced,
    ``OpenNotebook.pathBlockEdges_sublist_cycle,
    ``OpenNotebook.completedCycle_contains_path,
    ``OpenNotebook.exactOneCycle_contains_path,
    ``OpenNotebook.exactOneCycle_contains_identity_edge,
    ``OpenNotebook.exactOneCycle_contains_core_wire,
    ``OpenNotebook.placed_internal_edges,
    ``OpenNotebook.placed_selection_iff,
    ``OpenNotebook.completedCycle_low_edges,
    ``OpenNotebook.exactOneCycle_low_edges,
    ``OpenNotebook.exactOneCycle_pair_side,
    ``OpenNotebook.exactOneCycle_read_low,
    ``OpenNotebook.exactOneCycle_write_low,
    ``OpenNotebook.exactOneCycle_wire_readback,
    ``OpenNotebook.exactOneCycle_read_weights,
    ``OpenNotebook.placedWireKeys_nodup,
    ``OpenNotebook.exactOnePlacement_original,
    ``OpenNotebook.placedCorePosition_inj,
    ``OpenNotebook.coreSelectedColumns_incidence,
    ``OpenNotebook.exactOneCycle_complete_low,
    ``OpenNotebook.exactOneCycle_valid_low,
    ``OpenNotebook.compileExactOne_reaches_target,
    ``OpenNotebook.placed_wire_fields_inj,
    ``OpenNotebook.exactOneCycle_encode_core,
    ``OpenNotebook.exactOneCycle_low_core_unique,
    ``OpenNotebook.exactOneCycle_low_carry,
    ``OpenNotebook.exactOneCycle_low_target,
    ``OpenNotebook.rebase_selected_rows,
    ``OpenNotebook.exactOneCycle_materialize,
    ``OpenNotebook.exactOneCycle_decode_valid,
    ``OpenNotebook.exactOneCycle_solution_eq_of_low,
    ``OpenNotebook.compileExactOne_parsimonious,
    ``OpenNotebook.costInputBits_length,
    ``OpenNotebook.indexComparisons_hit,
    ``OpenNotebook.placementIndexCost_exact,
    ``OpenNotebook.positionReadCells_hit,
    ``OpenNotebook.placementPositionReads_eq,
    ``OpenNotebook.compileExactOne_indexCost_input_bound,
    ``OpenNotebook.otherOccurrenceTrace_result,
    ``OpenNotebook.otherOccurrenceTrace_cost,
    ``OpenNotebook.otherOccurrenceTrace_all_variables,
    ``OpenNotebook.firstReadCells_find,
    ``OpenNotebook.firstOccurrence_readCells_exact,
    ``OpenNotebook.pathSelection_iff_edges,
    ``OpenNotebook.pathEdges_unique,
    ``OpenNotebook.cycleSelection_rotate,
    ``OpenNotebook.cycleSelection_ones_iff,
    ``OpenNotebook.pathCheck_iff,
    ``OpenNotebook.cycleEdges_existsUnique,
    ``OpenNotebook.LowDegree.mul,
    ``OpenNotebook.LowDegree.mixedDiff_eq_zero,
    ``OpenNotebook.mixedDiff_eq_top,
    ``OpenNotebook.LowDegree.top_eq_zero,
    ``OpenNotebook.LowDegree.top_even,
    ``OpenNotebook.pathPenalty_eq_zero_iff,
    ``OpenNotebook.pathPenalty_lowDegree,
    ``OpenNotebook.totalDegree_lowDegree,
    ``OpenNotebook.path_isolation_cube,
    ``OpenNotebook.cycle_isolation_cube,
    ``OpenNotebook.cycles_isolation_cube,
    ``OpenNotebook.path_forbidden_tuple_le,
    ``OpenNotebook.cycles_forbidden_tuple_le,
    ``OpenNotebook.path_forbidden_tuple_le_two,
    ``OpenNotebook.cycles_forbidden_tuple_le_three,
    ``OpenNotebook.transferProduct_entry,
    ``OpenNotebook.trace_transferProduct,
    ``OpenNotebook.twoChoicePath_table,
    ``OpenNotebook.sixCycle_table,
    ``OpenNotebook.sixCycle_transfers,
    ``OpenNotebook.sixCycleColumns_unique,
    ``OpenNotebook.groupCoordinates_complete,
    ``OpenNotebook.grouped_sixCycle,
    ``OpenNotebook.grouped_twoChoicePath,
    ``OpenNotebook.three_choice_sixCycle,
    ``OpenNotebook.two_choice_path,
    ``OpenNotebook.sixCycle_minimal,
    ``OpenNotebook.triples_final,
    ``OpenNotebook.triples_need_cycles,
    ``OpenNotebook.tripleCycles_realize,
    ``OpenNotebook.cycleSum_eq_degrees,
    ``OpenNotebook.cycleSolution_iff,
    ``OpenNotebook.cycleSolution_carries_unique,
    ``OpenNotebook.mem_carryVectors,
    ``OpenNotebook.count_degrees,
    ``OpenNotebook.solution_count,
    ``OpenNotebook.solution_count_le,
    ``OpenNotebook.zero_run_carryCount,
    ``OpenNotebook.one_run_carryCount,
    ``OpenNotebook.carryCount_le_prod,
    ``OpenNotebook.solution_count_le_prod,
    ``OpenNotebook.cycleCount_eq_two_iff,
    ``OpenNotebook.cyclePenalty_eq_zero_iff,
    ``OpenNotebook.cycles_penalty_eq_zero_iff,
    ``OpenNotebook.amgm,
    ``OpenNotebook.witness_capacity,
    ``OpenNotebook.paddingCompletions_true,
    ``OpenNotebook.paddingCompletions_false,
    ``OpenNotebook.padded_count_ge,
    ``OpenNotebook.step_unisolating,
    ``OpenNotebook.one_fixed_endpoint,
    ``OpenNotebook.threshold_no_interior_tuple,
    ``OpenNotebook.ThresholdPairs.pairs_need_cycles,
    ``OpenNotebook.count_binaryValue,
    ``OpenNotebook.bitOrder_cyclicWeights,
    ``OpenNotebook.bitOrder_cycleSum,
    ``OpenNotebook.dualFamily_count,
    ``OpenNotebook.rankBase_gt,
    ``OpenNotebook.RunTrees.caterpillar_width,
    ``OpenNotebook.RunTrees.heavyOrder_width,
    ``OpenNotebook.RunTrees.prefix_parts,
    ``OpenNotebook.countP_allBoolLists_add,
    ``OpenNotebook.padded_count,
    ``OpenNotebook.satCount_split,
    ``OpenNotebook.padded_satisfiable,
    ``OpenNotebook.few_run_capacity,
    ``OpenNotebook.contractionMap_twice,
    ``OpenNotebook.contractionMap_succ,
    ``OpenNotebook.cancellation_block,
    ``OpenNotebook.pin_table,
    ``OpenNotebook.swap_table,
    ``OpenNotebook.inverter_table,
    ``OpenNotebook.blocks_alternate,
    ``OpenNotebook.block_congruence,
    ``OpenNotebook.transmission_forced,
    ``OpenNotebook.preserved_length,
    ``OpenNotebook.localTarget_even,
    ``OpenNotebook.localTarget_twelve,
    ``OpenNotebook.localTarget_nine,
    ``OpenNotebook.top_weight_lt_target,
    ``OpenNotebook.output_width,
    ``OpenNotebook.contractionMap_grid,
    ``OpenNotebook.contractionMap_mod,
    ``OpenNotebook.cancellation_flip,
    ``OpenNotebook.portSum_eq,
    ``OpenNotebook.subsetCount_eq,
    ``OpenNotebook.blockCount_eq_fast,
    ``OpenNotebook.alternatingTarget_twelve,
    ``OpenNotebook.alternatingTarget_eighteen,
    ``OpenNotebook.evenTransparent_table,
    ``OpenNotebook.oddTransparent_table,
    ``OpenNotebook.planarCrossing_table,
    ``OpenNotebook.oddAlignedPin_table,
    ``OpenNotebook.oddOpposedPin_table,
    ``OpenNotebook.evenAlignedPin_table,
    ``OpenNotebook.evenOpposedPin_table,
    ``OpenNotebook.planarCrossing_words,
    ``OpenNotebook.bipartite_alternate,
    ``OpenNotebook.bipartiteCrossing_table,
    ``OpenNotebook.bipartiteZeroPin_table,
    ``OpenNotebook.bipartiteOnePin_table,
    ``OpenNotebook.bipartiteCrossing_words,
    ``OpenNotebook.suffixes_top_not_adjacent,
    ``OpenNotebook.sevenTarget_eq,
    ``OpenNotebook.sevenBlock_weights,
    ``OpenNotebook.sevenBlock_signature,
    ``OpenNotebook.sevenBlock_words,
    ``OpenNotebook.sevenBlock_blockCount,
    ``OpenNotebook.subcubic_width,
    ``OpenNotebook.top_pair_exceeds_target,
    ``OpenNotebook.LocalMinima.scan_determines,
    ``OpenNotebook.LocalMinima.solutions_le_pow,
    ``OpenNotebook.LocalMinima.countP_le_of_inj,
    ``OpenNotebook.LocalMinima.countP_cycleSum_eq,
    ``OpenNotebook.LocalMinima.sharp_family,
    ``OpenNotebook.LocalMinima.sharp_block_weights,
    ``OpenNotebook.RunCutwidth.family_cut,
    ``OpenNotebook.RunCutwidth.family_width,
    ``OpenNotebook.DegreeBalance.degree_balance,
    ``OpenNotebook.DegreeBalance.zero_run_monotone,
    ``OpenNotebook.DegreeBalance.one_run_monotone,
    ``OpenNotebook.DegreeBalance.feasible_last,
    ``OpenNotebook.DegreeBalance.feasible_required_le,
    ``OpenNotebook.MatchgateColumn.exp_expansion,
    ``OpenNotebook.MatchgateColumn.product_expansion,
    ``OpenNotebook.MatchgateColumn.column_transform,
    ``OpenNotebook.MatchgateColumn.open_chain_identities,
    ``OpenNotebook.MatchgateColumn.table_eq,
    ``OpenNotebook.MatchgateColumn.identity_total,
    ``OpenNotebook.IntervalExample.zigzag_cut,
    ``OpenNotebook.IntervalExample.zigzag_prefix,
    ``OpenNotebook.Instances.numSubsets_perm,
    ``OpenNotebook.Instances.solutionCount_perm,
    ``OpenNotebook.Instances.binaryValue_append,
    ``OpenNotebook.Instances.split_gap,
    ``OpenNotebook.Instances.gap_carry_unique,
    ``OpenNotebook.Instances.lowTotal_le,
    ``OpenNotebook.Instances.core_count,
    ``OpenNotebook.Instances.portSum_lt,
    ``OpenNotebook.Instances.alternatingTarget_lt,
    ``OpenNotebook.Instances.insert_count,
    ``OpenNotebook.Instances.transparent_insert,
    ``OpenNotebook.Instances.pin_insert,
    ``OpenNotebook.Instances.path_ends_count,
    ``OpenNotebook.Instances.insert_degree,
    ``OpenNotebook.Instances.lowTotal_lt,
    ``OpenNotebook.Instances.chain_count,
    ``OpenNotebook.Instances.templates_perm,
    ``OpenNotebook.Instances.transparent_templates,
    ``OpenNotebook.Instances.pin_templates,
    ``OpenNotebook.Instances.insertTarget_bits,
    ``OpenNotebook.Instances.alternatingTarget_eq,
    ``OpenNotebook.Instances.insert_alternating,
    ``OpenNotebook.Instances.triangle_insert_check,
    ``OpenNotebook.Instances.pinPath_block,
    ``OpenNotebook.Instances.note10_pin_insert,
    ``OpenNotebook.Instances.collapse,
    ``OpenNotebook.Instances.insert_point,
    ``OpenNotebook.Instances.lowPart_split,
    ``OpenNotebook.Instances.carry_compare,
    ``OpenNotebook.Instances.solution_split,
    ``OpenNotebook.Instances.insert_low_le,
    ``OpenNotebook.Instances.insert_low_high,
    ``OpenNotebook.Instances.old_low_high,
    ``OpenNotebook.Instances.insert_carry,
    ``OpenNotebook.Instances.insert_constrained,
    ``OpenNotebook.Instances.countP_pick_perm,
    ``OpenNotebook.Instances.constrainedCount_perm,
    ``OpenNotebook.Instances.constrainedCount_nil,
    ``OpenNotebook.Instances.carryChain_count,
    ``OpenNotebook.Instances.triangle_pin_chain,
    ``OpenNotebook.Instances.subst_sum,
    ``OpenNotebook.Instances.subst_point,
    ``OpenNotebook.Instances.count_split_some,
    ``OpenNotebook.Instances.count_split_none,
    ``OpenNotebook.Instances.collapse_two,
    ``OpenNotebook.Instances.substitute_count,
    ``OpenNotebook.Instances.seven_substitute,
    ``OpenNotebook.Instances.substitute_degree,
    ``OpenNotebook.Instances.replaceChain_count,
    ``OpenNotebook.Instances.triangle_replace_check,
    ``OpenNotebook.Instances.faceAt_count,
    ``OpenNotebook.Instances.faceAt_endpoints,
    ``OpenNotebook.Instances.faceAt_pair,
    ``OpenNotebook.Instances.ready_shift,
    ``OpenNotebook.Instances.InOrder.toChain,
    ``OpenNotebook.Instances.inOrder_exists,
    ``OpenNotebook.Instances.note12_inOrder,
    ``OpenNotebook.Instances.permutation_insufficient,
    ``OpenNotebook.Instances.adjacent_replacements,
    ``OpenNotebook.Instances.two_sum,
    ``OpenNotebook.Instances.collapse4,
    ``OpenNotebook.Instances.two_point,
    ``OpenNotebook.Instances.two_count,
    ``OpenNotebook.Instances.two_carry,
    ``OpenNotebook.Instances.two_constrained,
    ``OpenNotebook.Instances.two_degree,
    ``OpenNotebook.Instances.swap_twoCount,
    ``OpenNotebook.Instances.swap_perm,
    ``OpenNotebook.Instances.swapChain_count,
    ``OpenNotebook.Instances.top_carry_free,
    ``OpenNotebook.Instances.note10_swap_top,
    ``OpenNotebook.Instances.two_triangles_swap,
    ``OpenNotebook.Instances.pinPath_pin,
    ``OpenNotebook.Instances.two_triangles_chain,
    ``OpenNotebook.RunTrees.length_subVerts,
    ``OpenNotebook.RunTrees.length_subEdges,
    ``OpenNotebook.RunTrees.side_const,
    ``OpenNotebook.RunTrees.exists_split,
    ``OpenNotebook.RunTrees.cut_pos,
    ``OpenNotebook.RunTrees.cross_outside,
    ``OpenNotebook.RunTrees.cut_step,
    ``OpenNotebook.RunTrees.subtree_cut,
    ``OpenNotebook.RunTrees.binaryTree_linearWidth,
    ``OpenNotebook.RunTrees.cut_replicate,
    ``OpenNotebook.RunTrees.separation_linearWidth,
    ``OpenNotebook.RunTrees.height_nine,
    ``OpenNotebook.RunTrees.subVerts_nodup,
    ``OpenNotebook.RunTrees.snd_nodup,
    ``OpenNotebook.RunTrees.cross_full,
    ``OpenNotebook.RunTrees.cross_half,
    ``OpenNotebook.RunTrees.cross_single,
    ``OpenNotebook.RunTrees.cut_path_infix,
    ``OpenNotebook.RunTrees.subtrees_group,
    ``OpenNotebook.RunTrees.group_width,
    ``OpenNotebook.RunTrees.singleton_cut,
    ``OpenNotebook.RunTrees.separation,
    ``OpenNotebook.RunTrees.separation_with_path,
    ``OpenNotebook.RunTrees.height_nine_with_path,
    ``OpenNotebook.SignedWindows.prod_iff,
    ``OpenNotebook.SignedWindows.prefix_iff,
    ``OpenNotebook.SignedWindows.solution_diag,
    ``OpenNotebook.SignedWindows.prod_AA,
    ``OpenNotebook.SignedWindows.prod_AB,
    ``OpenNotebook.SignedWindows.prod_DAC,
    ``OpenNotebook.SignedWindows.diag_B,
    ``OpenNotebook.SignedWindows.negative_infeasible,
    ``OpenNotebook.SignedWindows.projR_table,
    ``OpenNotebook.SignedWindows.positive_projection,
    ``OpenNotebook.SignedWindows.projection_zero_repetitions,
    ``OpenNotebook.SignedWindows.positive_feasible,
    ``OpenNotebook.SignedWindows.four_triples,
    ``OpenNotebook.SignedWindows.trace_cyclic,
    ``OpenNotebook.SignedWindows.wprod_pos,
    ``OpenNotebook.SignedWindows.negative_trace,
    ``OpenNotebook.SignedWindows.packetW_pos,
    ``OpenNotebook.SignedWindows.weighted_A,
    ``OpenNotebook.SignedWindows.weighted_C,
    ``OpenNotebook.SignedWindows.weighted_A_triangular,
    ``OpenNotebook.SignedWindows.cayley_hamilton,
    ``OpenNotebook.SignedWindows.posTrace_rec,
    ``OpenNotebook.SignedWindows.posTrace_base,
    ``OpenNotebook.SignedWindows.positive_trace_add,
    ``OpenNotebook.SignedWindows.positive_trace,
    ``OpenNotebook.SignedWindows.seven_windows,
    ``OpenNotebook.SignedWindows.diag_cyclic,
    ``OpenNotebook.SignedWindows.prod_eq_bprod,
    ``OpenNotebook.SignedWindows.solution_of_diag,
    ``OpenNotebook.SignedWindows.trace_pos_of_solution,
    ``OpenNotebook.SignedWindows.negative_words,
    ``OpenNotebook.SignedWindows.prod_reps,
    ``OpenNotebook.SignedWindows.deleted_A_one,
    ``OpenNotebook.SignedWindows.deleted_A_A,
    ``OpenNotebook.SignedWindows.deleted_B_one,
    ``OpenNotebook.SignedWindows.deleted_B_A,
    ``OpenNotebook.SignedWindows.deletion_diag,
    ``OpenNotebook.SignedWindows.deletion_feasible,
    ``OpenNotebook.SignedWindows.witness_diag,
    ``OpenNotebook.SignedWindows.deletion_table,
    ``OpenNotebook.SignedWindows.return_paths,
    ``OpenNotebook.SignedWindows.allowed_zero,
    ``OpenNotebook.SignedWindows.sol_zeros,
    ``OpenNotebook.SignedWindows.sol_ones,
    ``OpenNotebook.SignedWindows.sol_oneZero,
    ``OpenNotebook.SignedWindows.zero_table,
    ``OpenNotebook.SignedWindows.zero_projection,
    ``OpenNotebook.SignedWindows.solCount_trace,
    ``OpenNotebook.SignedWindows.walks_three,
    ``OpenNotebook.SignedWindows.zero_count,
    ``OpenNotebook.SignedWindows.change_point,
    ``OpenNotebook.SignedWindows.not_product,
    ``OpenNotebook.Flows.isum_single,
    ``OpenNotebook.Flows.net_add,
    ``OpenNotebook.Flows.net_sub,
    ``OpenNotebook.Flows.isWalk_append,
    ``OpenNotebook.Flows.net_walk,
    ``OpenNotebook.Flows.aug_eq_count,
    ``OpenNotebook.Flows.augment_feasible,
    ``OpenNotebook.Flows.short_walk,
    ``OpenNotebook.Flows.endpoints_lt,
    ``OpenNotebook.Flows.cut_zero,
    ``OpenNotebook.Flows.conformal_reach,
    ``OpenNotebook.Flows.conformal_reach_step,
    ``OpenNotebook.Flows.closed_through,
    ``OpenNotebook.Flows.aug_single,
    ``OpenNotebook.Flows.split_first,
    ``OpenNotebook.Flows.not_inR_small,
    ``OpenNotebook.Flows.inR_triple,
    ``OpenNotebook.Flows.tournament,
    ``OpenNotebook.Flows.cycle_word,
    ``OpenNotebook.Flows.no_short_cycle,
    ``OpenNotebook.Flows.no_pair,
    ``OpenNotebook.Flows.triangle,
    ``OpenNotebook.Flows.no_flow_realization,
    ``OpenNotebook.Flows.no_flow_realization_R,
    ``OpenNotebook.Flows.flip_net,
    ``OpenNotebook.Flows.flip_feasible,
    ``OpenNotebook.Flows.flip_realizes,
    ``OpenNotebook.Flows.periodic_mod,
    ``OpenNotebook.Flows.no_flow_control,
    ``OpenNotebook.LocalMinima.sharpOrder_perm,
    ``OpenNotebook.LocalMinima.sharp_minima,
    ``OpenNotebook.LocalMinima.sharp_alternates,
    ``OpenNotebook.LocalMinima.cycleSum_append,
    ``OpenNotebook.LocalMinima.sharpSel_sum,
    ``OpenNotebook.LocalMinima.sharp_count,
    ``OpenNotebook.LocalMinima.sharp_weights,
    ``OpenNotebook.CycleIntervals.size_eq,
    ``OpenNotebook.CycleIntervals.monotone_threshold,
    ``OpenNotebook.CycleIntervals.arc_iff_ends,
    ``OpenNotebook.CycleIntervals.arc_iff,
    ``OpenNotebook.CycleIntervals.interval_iff,
    ``OpenNotebook.CircuitCompile.consts_forced,
    ``OpenNotebook.CircuitCompile.and_gadget,
    ``OpenNotebook.CircuitCompile.value_congr,
    ``OpenNotebook.CircuitCompile.sat_value,
    ``OpenNotebook.CircuitCompile.sat_canon,
    ``OpenNotebook.CircuitCompile.sat_pins,
    ``OpenNotebook.CircuitCompile.canon_sat,
    ``OpenNotebook.CircuitCompile.sat_iff_canon,
    ``OpenNotebook.CircuitCompile.canon_congr,
    ``OpenNotebook.CircuitCompile.formula_vars,
    ``OpenNotebook.CircuitCompile.formula_occurs,
    ``OpenNotebook.CircuitCompile.length_formula,
    ``OpenNotebook.CircuitCompile.exactOne_iff,
    ``OpenNotebook.CircuitCompile.exactOne_used,
    ``OpenNotebook.CircuitCompile.exactOne_ne_nil,
    ``OpenNotebook.CircuitCompile.witness_bijection,
    ``OpenNotebook.CircuitCompile.circuit_parsimonious,
    ``OpenNotebook.CircuitCompile.circuit_layout,
    ``OpenNotebook.CircuitCompile.closing_block,
    ``OpenNotebook.SparseCNF.clause_exclude,
    ``OpenNotebook.SparseCNF.localClauses_iff,
    ``OpenNotebook.SparseCNF.cnf_iff,
    ``OpenNotebook.SparseCNF.segment_iff,
    ``OpenNotebook.SparseCNF.columns_iff_segment,
    ``OpenNotebook.SparseCNF.cycleSum_iff_segment,
    ``OpenNotebook.SparseCNF.extend_spec,
    ``OpenNotebook.SparseCNF.sparse_parsimonious,
    ``OpenNotebook.SparseCNF.internal_clauses,
    ``OpenNotebook.SparseCNF.colClauses_le,
    ``OpenNotebook.SparseCNF.cnf_size,
    ``OpenNotebook.CubicSource.sat_iff,
    ``OpenNotebook.CubicSource.cycle_const,
    ``OpenNotebook.CubicSource.canon_sat,
    ``OpenNotebook.CubicSource.sat_canon,
    ``OpenNotebook.CubicSource.sat_first,
    ``OpenNotebook.CubicSource.cubic_vars,
    ``OpenNotebook.CubicSource.canon_congr,
    ``OpenNotebook.CubicSource.cubic_parsimonious,
    ``OpenNotebook.CubicSource.length_cubic,
    ``OpenNotebook.CubicSource.cubic_distinct,
    ``OpenNotebook.CubicSource.degree_cubic,
    ``OpenNotebook.CubicSource.cnt_aff,
    ``OpenNotebook.CubicSource.succ_inj,
    ``OpenNotebook.CubicSource.succ_surj,
    ``OpenNotebook.CubicSource.second_copy,
    ``OpenNotebook.CubicSource.second_high,
    ``OpenNotebook.CubicSource.cubic_degree,
    ``OpenNotebook.CnfTriples.length_positive,
    ``OpenNotebook.CnfTriples.pad_sat,
    ``OpenNotebook.CnfTriples.gadget_core,
    ``OpenNotebook.CnfTriples.gadget_holds,
    ``OpenNotebook.CnfTriples.canon_sat,
    ``OpenNotebook.CnfTriples.sat_T,
    ``OpenNotebook.CnfTriples.clause_forced,
    ``OpenNotebook.CnfTriples.sat_canon,
    ``OpenNotebook.CnfTriples.sat_cnf,
    ``OpenNotebook.CnfTriples.positive_parsimonious,
    ``OpenNotebook.CnfTriples.positive_source,
    ``OpenNotebook.CnfTriples.positive_var_lt,
    ``OpenNotebook.CnfTriples.positive_used,
    ``OpenNotebook.CnfTriples.cnf_cubic_parsimonious,
    ``OpenNotebook.CnfTriples.cnf_cubic_degree,
    ``OpenNotebook.CircuitCnf.gateCnf_iff,
    ``OpenNotebook.CircuitCnf.cnf_iff,
    ``OpenNotebook.CircuitCnf.tseitin_wf,
    ``OpenNotebook.CircuitCnf.tseitin_length,
    ``OpenNotebook.CircuitCnf.consistent_value,
    ``OpenNotebook.CircuitCnf.value_fn,
    ``OpenNotebook.CircuitCnf.tseitin_parsimonious,
    ``OpenNotebook.CircuitCnf.circuit_cubic_parsimonious,
    ``OpenNotebook.CircuitCnf.circuit_cubic_size,
    ``OpenNotebook.CircuitCnf.empty_clause,
    ``OpenNotebook.GuardedRows.guard_row,
    ``OpenNotebook.GuardedRows.physical_row,
    ``OpenNotebook.GuardedRows.top_row,
    ``OpenNotebook.GuardedRows.guard_physical,
    ``OpenNotebook.GuardedRows.guarded_chain_iff,
    ``OpenNotebook.GuardedRows.physical_chain_iff,
    ``OpenNotebook.GuardedRows.chain_correspondence,
    ``OpenNotebook.PinBlocks.tableB,
    ``OpenNotebook.PinBlocks.retained_B,
    ``OpenNotebook.PinBlocks.closedB,
    ``OpenNotebook.PinBlocks.closedB_pins,
    ``OpenNotebook.PinBlocks.H_split,
    ``OpenNotebook.PinBlocks.lowTable,
    ``OpenNotebook.PinBlocks.highTable,
    ``OpenNotebook.PinBlocks.combine,
    ``OpenNotebook.PinBlocks.tableH,
    ``OpenNotebook.PinBlocks.retained_H,
    ``OpenNotebook.OddFibers.dot_vadd,
    ``OpenNotebook.OddFibers.countP_translate,
    ``OpenNotebook.OddFibers.fiber_eq_kernel,
    ``OpenNotebook.OddFibers.feasible_affine,
    ``OpenNotebook.OddFibers.odd_affine,
    ``OpenNotebook.OddFibers.kernel_cons,
    ``OpenNotebook.OddFibers.kernel_pow_two,
    ``OpenNotebook.OddFibers.three_point,
    ``OpenNotebook.OddFibers.pinCount_B,
    ``OpenNotebook.OddFibers.no_linear_B,
    ``OpenNotebook.TripleObstruction.accepted_count,
    ``OpenNotebook.TripleObstruction.forbidden_count,
    ``OpenNotebook.TripleObstruction.G_count,
    ``OpenNotebook.TripleObstruction.accept_eq,
    ``OpenNotebook.TripleObstruction.no_directions,
    ``OpenNotebook.PinFamily.blockSum,
    ``OpenNotebook.PinFamily.family_sum,
    ``OpenNotebook.PinFamily.chain,
    ``OpenNotebook.PinFamily.TT_eq,
    ``OpenNotebook.PinFamily.LC_iff,
    ``OpenNotebook.PinFamily.family_witnesses,
    ``OpenNotebook.PinFamily.family_choice,
    ``OpenNotebook.PinFamily.choice_labels,
    ``OpenNotebook.PinFamily.famSel_surjective,
    ``OpenNotebook.PinFamily.famSel_length,
    ``OpenNotebook.PinFamily.famSel_eq_iff,
    ``OpenNotebook.PinFamily.flatChoice_injective,
    ``OpenNotebook.PinFamily.flat_witness_iff,
    ``OpenNotebook.PinFamily.flat_count,
    ``OpenNotebook.PinFamily.famOrder_perm,
    ``OpenNotebook.PinFamily.length_famOrder,
    ``OpenNotebook.PinFamily.pathWeightsTo_shift,
    ``OpenNotebook.PinFamily.famWeights_le,
    ``OpenNotebook.PinFamily.TT_ge,
    ``OpenNotebook.PinFamily.family_weights,
    ``OpenNotebook.PinFamily.pathEdgesTo_append,
    ``OpenNotebook.PinFamily.pathEdgesTo_shift,
    ``OpenNotebook.PinFamily.mem_shift,
    ``OpenNotebook.PinFamily.shift_mem,
    ``OpenNotebook.PinFamily.edgeOk_shift,
    ``OpenNotebook.PinFamily.pathEdgesTo_H,
    ``OpenNotebook.PinFamily.pathEdgesTo_succ,
    ``OpenNotebook.PinFamily.famEdges_ok,
    ``OpenNotebook.PinFamily.famEdges_cover,
    ``OpenNotebook.PinFamily.cyclicEdges_famOrder,
    ``OpenNotebook.PinFamily.family_union,
    ``OpenNotebook.PinFamily.crosses_shift,
    ``OpenNotebook.PinFamily.not_crosses_of_low,
    ``OpenNotebook.PinFamily.not_crosses_of_high,
    ``OpenNotebook.PinFamily.idxOf_shift,
    ``OpenNotebook.PinFamily.mem_B_shift,
    ``OpenNotebook.PinFamily.pos_H,
    ``OpenNotebook.PinFamily.pos_B,
    ``OpenNotebook.PinFamily.pos_rest,
    ``OpenNotebook.PinFamily.pos_rest_ge,
    ``OpenNotebook.PinFamily.pos_B_lt,
    ``OpenNotebook.PinFamily.famPages,
    ``OpenNotebook.PinFamily.family_pages,
    ``OpenNotebook.PinFamily.chords_not_common,
    ``OpenNotebook.CutResidues.row_output,
    ``OpenNotebook.CutResidues.row_le,
    ``OpenNotebook.CutResidues.row_flow,
    ``OpenNotebook.CutResidues.row_of_carries,
    ``OpenNotebook.CutResidues.selWord_cons_cons,
    ``OpenNotebook.CutResidues.head_eq,
    ``OpenNotebook.CutResidues.isConst_replicate,
    ``OpenNotebook.CutResidues.isConst_eq_replicate,
    ``OpenNotebook.CutResidues.const_eq,
    ``OpenNotebook.CutResidues.selWord_const,
    ``OpenNotebook.CutResidues.isConst_bool,
    ``OpenNotebook.CutResidues.selWord_eq_iff,
    ``OpenNotebook.CutResidues.nodup_map_on,
    ``OpenNotebook.CutResidues.selWords_count,
    ``OpenNotebook.CutResidues.sum_map_add_int,
    ``OpenNotebook.CutResidues.sum_map_sub_int,
    ``OpenNotebook.CutResidues.sum_indicator,
    ``OpenNotebook.CutResidues.sum_keySum,
    ``OpenNotebook.CutResidues.cut_flow,
    ``OpenNotebook.CutResidues.cnt_step,
    ``OpenNotebook.CutResidues.residue_counts,
    ``OpenNotebook.CutResidues.cnt_ge,
    ``OpenNotebook.CutResidues.cnt_le,
    ``OpenNotebook.CutResidues.ceil_odd,
    ``OpenNotebook.CutResidues.cutWord_spec,
    ``OpenNotebook.CutResidues.pair_balanced,
    ``OpenNotebook.CutResidues.bottom_balanced,
    ``OpenNotebook.CutResidues.cut_residue,
    ``OpenNotebook.CutResidues.viable_bound,
    ``OpenNotebook.CutResidues.viable_bound_odd,
    ``OpenNotebook.CutResidues.noAdj_false,
    ``OpenNotebook.CutResidues.noAdj_true_false,
    ``OpenNotebook.CutResidues.noAdj_snoc_false,
    ``OpenNotebook.CutResidues.count_true_aux,
    ``OpenNotebook.CutResidues.path_count,
    ``OpenNotebook.CutResidues.cycle_count,
    ``OpenNotebook.CutResidues.le_of_injOn,
    ``OpenNotebook.CutResidues.join_lower_bound,
    ``OpenNotebook.CutResidues.pigeonhole_labels,
    ``OpenNotebook.PinFamily.cyclicNext_inj,
    ``OpenNotebook.PinFamily.mem_cyclicEdges,
    ``OpenNotebook.PinFamily.cyclic_out_unique,
    ``OpenNotebook.PinFamily.cyclic_in_unique,
    ``OpenNotebook.PinFamily.countP_or_le,
    ``OpenNotebook.PinFamily.countP_unique_le_one,
    ``OpenNotebook.PinFamily.degree_le_three,
    ``OpenNotebook.PinFamily.family_degree,
    ``OpenNotebook.TemplateOverlap.groups_wf,
    ``OpenNotebook.TemplateOverlap.case_count,
    ``OpenNotebook.TemplateOverlap.all_conflict,
    ``OpenNotebook.TemplateOverlap.mem_cases,
    ``OpenNotebook.TemplateOverlap.tedge_of_mem,
    ``OpenNotebook.TemplateOverlap.mem_of_tedge,
    ``OpenNotebook.TemplateOverlap.tedge_lt,
    ``OpenNotebook.TemplateOverlap.conflict_sound,
    ``OpenNotebook.TemplateOverlap.no_overlap_le,
    ``OpenNotebook.TemplateOverlap.no_overlap,
    ``OpenNotebook.TemplateOverlap.pinned_case_count,
    ``OpenNotebook.PfaffianTriples.mul_eq_zero',
    ``OpenNotebook.PfaffianTriples.factor2,
    ``OpenNotebook.PfaffianTriples.triple_formula,
    ``OpenNotebook.PfaffianTriples.det_zero_of_left,
    ``OpenNotebook.PfaffianTriples.det_zero_of_right,
    ``OpenNotebook.PfaffianTriples.det_zero_iff,
    ``OpenNotebook.PfaffianTriples.exists_partner,
    ``OpenNotebook.PfaffianTriples.no_pfaffian_table,
    ``OpenNotebook.PaddingConnected.adj_symm,
    ``OpenNotebook.PaddingConnected.reach_trans,
    ``OpenNotebook.PaddingConnected.reach_symm,
    ``OpenNotebook.PaddingConnected.reach_append,
    ``OpenNotebook.PaddingConnected.isNode_append,
    ``OpenNotebook.PaddingConnected.inc_snoc,
    ``OpenNotebook.PaddingConnected.connected_snoc,
    ``OpenNotebook.PaddingConnected.padded_connected,
    ``OpenNotebook.PaddingConnected.exists_occurring,
    ``OpenNotebook.PaddingConnected.padded_connected_satisfiable,
    ``OpenNotebook.CapacityBounds.capacity_plain,
    ``OpenNotebook.CapacityBounds.exponent_bound,
    ``OpenNotebook.CapacityBounds.poly_budget,
    ``OpenNotebook.CapacityBounds.ratio_step,
    ``OpenNotebook.CapacityBounds.ratio_mono,
    ``OpenNotebook.CapacityBounds.linear_budget,
    ``OpenNotebook.CapacityBounds.padded_budgets,
    ``OpenNotebook.SubcubicCycle.pairs_append,
    ``OpenNotebook.SubcubicCycle.cyclic_flatMap,
    ``OpenNotebook.SubcubicCycle.pairs_block_sub,
    ``OpenNotebook.SubcubicCycle.expand_perm,
    ``OpenNotebook.SubcubicCycle.expand_degree,
    ``OpenNotebook.SubcubicCycle.expand_edges,
    ``OpenNotebook.SubcubicCycle.expand_bipartite,
    ``OpenNotebook.SubcubicCycle.expand_ne_ends,
    ``OpenNotebook.SubcubicCycle.expand_top_pair,
    ``OpenNotebook.SubcubicCycle.old_top_pair,
    ``OpenNotebook.SubcubicCycle.weight_lt,
    ``OpenNotebook.SubcubicCycle.expand_weights,
    ``OpenNotebook.SubcubicCycle.enlarged_alternates,
    ``OpenNotebook.SubcubicCycle.altTarget_bits,
    ``OpenNotebook.SubcubicCycle.old_target,
    ``OpenNotebook.SubcubicCycle.enlarged_target,
    ``OpenNotebook.SubcubicCycle.subcubic_promises,
    ``OpenNotebook.SubcubicCycle.six_cycle_hyps,
    ``OpenNotebook.SubcubicCycle.six_cycle_promises,
    ``OpenNotebook.SignedWindowStructure.row_linear_form,
    ``OpenNotebook.SignedWindowStructure.realization,
    ``OpenNotebook.SignedWindowStructure.field_solution,
    ``OpenNotebook.SignedWindowStructure.inRow_iff,
    ``OpenNotebook.SignedWindowStructure.occurrences,
    ``OpenNotebook.SignedWindowStructure.coef_ne_zero_iff,
    ``OpenNotebook.SignedWindowStructure.row_sum,
    ``OpenNotebook.SignedWindowStructure.circuit_dependent,
    ``OpenNotebook.SignedWindowStructure.circuit_minimal,
    ``OpenNotebook.SignedWindowStructure.not_parallel_x,
    ``OpenNotebook.SignedWindowStructure.not_parallel_z,
    ``OpenNotebook.SignedWindowStructure.column_nonzero,
    ``OpenNotebook.SignedWindowStructure.circuits_connected,
    ``OpenNotebook.SignedWindowStructure.meet_twice,
    ``OpenNotebook.SignedWindowStructure.live_sub,
    ``OpenNotebook.SignedWindowStructure.frontier_width,
    ``OpenNotebook.SharpCut.blocks_wellFormed,
    ``OpenNotebook.SharpCut.widths,
    ``OpenNotebook.SharpCut.plus_rows,
    ``OpenNotebook.SharpCut.zero_rows,
    ``OpenNotebook.SharpCut.minus_rows,
    ``OpenNotebook.SharpCut.free_rows,
    ``OpenNotebook.SharpCut.filterZero_rows,
    ``OpenNotebook.SharpCut.filterOne_rows,
    ``OpenNotebook.SharpCut.leftCap_rows,
    ``OpenNotebook.SharpCut.rightCap_rows,
    ``OpenNotebook.SharpCut.spacer_rows,
    ``OpenNotebook.SharpCut.swap_rows,
    ``OpenNotebook.SharpCut.register_iff,
    ``OpenNotebook.SharpCut.register_count,
    ``OpenNotebook.SharpCut.register_outputs,
    ``OpenNotebook.SharpCut.chain_iff,
    ``OpenNotebook.SharpCut.left_side,
    ``OpenNotebook.SharpCut.right_side,
    ``OpenNotebook.SharpCut.pcount_succ,
    ``OpenNotebook.SharpCut.residue_counts_pairs,
    ``OpenNotebook.OccurrenceNormalization.pin_iff,
    ``OpenNotebook.OccurrenceNormalization.link_iff,
    ``OpenNotebook.OccurrenceNormalization.link_iff_local,
    ``OpenNotebook.OccurrenceNormalization.link_extension_counts,
    ``OpenNotebook.OccurrenceNormalization.occurs_iff,
    ``OpenNotebook.OccurrenceNormalization.copies_eq,
    ``OpenNotebook.OccurrenceNormalization.normalize_sound,
    ``OpenNotebook.OccurrenceNormalization.normalize_complete,
    ``OpenNotebook.OccurrenceNormalization.restrict_ext,
    ``OpenNotebook.OccurrenceNormalization.ext_restrict,
    ``OpenNotebook.OccurrenceNormalization.normalize_parsimonious,
    ``OpenNotebook.OccurrenceNormalization.normalize_distinct,
    ``OpenNotebook.OccurrenceNormalization.normalize_length,
    ``OpenNotebook.OccurrenceNormalization.links_length_le,
    ``OpenNotebook.OccurrenceNormalization.occ_normalize,
    ``OpenNotebook.OccurrenceNormalization.occ_normalize_le,
    ``OpenNotebook.OccurrenceNormalization.occ_normalize_pos,
    ``OpenNotebook.OccurrenceNormalization.normalize_range,
    ``OpenNotebook.NormalizationRecovery.normalize_pairwise,
    ``OpenNotebook.NormalizationRecovery.shared_pin,
    ``OpenNotebook.NormalizationRecovery.normalize_nodup,
    ``OpenNotebook.NormalizationRecovery.normalize_shared_le,
    ``OpenNotebook.NormalizationRecovery.normalize_share_two,
    ``OpenNotebook.NormalizationRecovery.triangle_is_pin,
    ``OpenNotebook.NormalizationRecovery.pin_triangle,
    ``OpenNotebook.NormalizationRecovery.outside_counts,
    ``OpenNotebook.NormalizationRecovery.external_rows,
    ``OpenNotebook.NormalizationRecovery.rebuilt_iff,
    ``OpenNotebook.NormalizationRecovery.linked_iff,
    ``OpenNotebook.NormalizationRecovery.rep_least,
    ``OpenNotebook.NormalizationRecovery.decode_rebuilt,
    ``OpenNotebook.NormalizationRecovery.firstSlot_inj,
    ``OpenNotebook.MatchingRun.step_eq,
    ``OpenNotebook.MatchingRun.zero_column,
    ``OpenNotebook.MatchingRun.accepted_tuples,
    ``OpenNotebook.MatchingRun.column_table,
    ``OpenNotebook.MatchingRun.oneCol_eq,
    ``OpenNotebook.MatchingRun.one_column,
    ``OpenNotebook.MatchingRun.off_code,
    ``OpenNotebook.MatchingRun.length_chain,
    ``OpenNotebook.MatchingRun.chain_bound,
    ``OpenNotebook.MatchingRun.chain_split,
    ``OpenNotebook.MatchingRun.column_spec,
    ``OpenNotebook.MatchingRun.chain_spec,
    ``OpenNotebook.MatchingRun.run_carry,
    ``OpenNotebook.MatchingRun.zero_run,
    ``OpenNotebook.ResidualExamples.nine_cycle_table,
    ``OpenNotebook.ResidualExamples.nine_slots,
    ``OpenNotebook.ResidualExamples.k23_table,
    ``OpenNotebook.ResidualExamples.comp_sum,
    ``OpenNotebook.ResidualExamples.replace_iff,
    ``OpenNotebook.ResidualExamples.replace_rows,
    ``OpenNotebook.ResidualExamples.cyclic_counts,
    ``OpenNotebook.ResidualExamples.every_third,
    ``OpenNotebook.ResidualExamples.cyclic_sum,
    ``OpenNotebook.ResidualExamples.k4_system,
    ``OpenNotebook.ResidualExamples.collapse_changes_answer,
    ``OpenNotebook.SignatureBound.no_two,
    ``OpenNotebook.SignatureBound.one_switch,
    ``OpenNotebook.SignatureBound.witness_valid,
    ``OpenNotebook.SignatureBound.union_bound,
    ``OpenNotebook.MatchingExchange.exchange,
    ``OpenNotebook.MatchingExchange.pm_card,
    ``OpenNotebook.MatchingExchange.feasible_parity,
    ``OpenNotebook.MatchingExchange.signature_exchange,
    ``OpenNotebook.MatchingExchange.exchange_comp,
    ``OpenNotebook.MatchingExchange.matching_bound,
    ``OpenNotebook.SignatureConstruction.graph_simple,
    ``OpenNotebook.SignatureConstruction.sig_iff,
    ``OpenNotebook.SignatureConstruction.exact_union,
    ``OpenNotebook.SignatureConstruction.exactly_L,
    ``OpenNotebook.ThreePaths.unmarked_independent,
    ``OpenNotebook.ThreePaths.prefix_law,
    ``OpenNotebook.ThreePaths.exactly_one_mark,
    ``OpenNotebook.ThreePaths.path_iff,
    ``OpenNotebook.ThreePaths.unique_matching,
    ``OpenNotebook.ThreePaths.complementary,
    ``OpenNotebook.ThreePaths.not_forced,
    ``OpenNotebook.ThreePaths.shared_marks,
    ``OpenNotebook.SlackPropagation.nu_exists,
    ``OpenNotebook.SlackPropagation.nu_erase_le,
    ``OpenNotebook.SlackPropagation.nu_erase,
    ``OpenNotebook.SlackPropagation.nu_pair,
    ``OpenNotebook.SlackPropagation.nu_insert,
    ``OpenNotebook.SlackPropagation.internal_edge,
    ``OpenNotebook.SlackPropagation.one_marked,
    ``OpenNotebook.SlackPropagation.move_mark,
    ``OpenNotebook.SlackPropagation.slack_internal,
    ``OpenNotebook.SlackPropagation.slack_one_marked,
    ``OpenNotebook.SlackPropagation.slack_both_marked,
    ``OpenNotebook.SlackPropagation.slack_move_mark,
    ``OpenNotebook.DeficiencyBound.tot_cov_weighted,
    ``OpenNotebook.DeficiencyBound.inside_matching,
    ``OpenNotebook.DeficiencyBound.marks_bound,
    ``OpenNotebook.DeficiencyBound.true_bound,
    ``OpenNotebook.CapacityForms.rational_form,
    ``OpenNotebook.CapacityForms.floor_form,
    ``OpenNotebook.CapacityForms.padded_floor_form,
    ``OpenNotebook.SwitchRelations.required_word,
    ``OpenNotebook.SwitchRelations.count_eq,
    ``OpenNotebook.SwitchRelations.exact_one,
    ``OpenNotebook.SwitchRelations.witness_233,
    ``OpenNotebook.SwitchRelations.witness_211,
    ``OpenNotebook.SwitchRelations.witness_431,
    ``OpenNotebook.SwitchRelations.integer_closure,
    ``OpenNotebook.SwitchRelations.intClosed_of_selection,
    ``OpenNotebook.SwitchRelations.not_pairwise,
    ``OpenNotebook.SwitchRelations.splice_count,
    ``OpenNotebook.SwitchRelations.splice_total,
    ``OpenNotebook.SwitchRelations.splice_equated,
    ``OpenNotebook.SwitchRelations.share_first,
    ``OpenNotebook.SwitchRelations.share_second,
    ``OpenNotebook.SwitchRelations.share_third,
    ``OpenNotebook.ExactOneLayout.segment_outputs,
    ``OpenNotebook.ExactOneLayout.segment_iff,
    ``OpenNotebook.ExactOneLayout.acceptance,
    ``OpenNotebook.ExactOneLayout.segment_unique,
    ``OpenNotebook.ExactOneLayout.guard_early_edges,
    ``OpenNotebook.ExactOneLayout.guard_late_edges,
    ``OpenNotebook.ExactOneLayout.guard_iff,
    ``OpenNotebook.ExactOneLayout.anchored_iff,
    ``OpenNotebook.ExactOneLayout.anchored_count,
    ``OpenNotebook.ExactOneLayout.layout_iff,
    ``OpenNotebook.ExactOneLayout.layout_count_le,
    ``OpenNotebook.ExactOneLayout.encode_iff,
    ``OpenNotebook.ExactOneLayout.encode_decode,
    ``OpenNotebook.ExactOneLayout.layout_length,
    ``OpenNotebook.CarryPin.cyclic_triples,
    ``OpenNotebook.CarryPin.spurious_solution,
    ``OpenNotebook.CarryPin.spurious_carries,
    ``OpenNotebook.CarryPin.spurious_boundaries,
    ``OpenNotebook.CarryPin.pinned_excludes,
    ``OpenNotebook.CarryPin.pin_zero,
    ``OpenNotebook.CarryPin.pin_one,
    ``OpenNotebook.CarryProfiles.requiredAt_fun,
    ``OpenNotebook.CarryProfiles.carryFeasible_fun,
    ``OpenNotebook.IdentityMatrix.pair_degrees,
    ``OpenNotebook.IdentityMatrix.types_accept,
    ``OpenNotebook.IdentityMatrix.type_words,
    ``OpenNotebook.IdentityMatrix.outputs,
    ``OpenNotebook.IdentityMatrix.identity,
    ``OpenNotebook.IdentityMatrix.identity_count,
    ``OpenNotebook.IdentityMatrix.order_perm,
    ``OpenNotebook.IdentityMatrix.profile_feasible,
    ``OpenNotebook.IdentityMatrix.required_word,
    ``OpenNotebook.IdentityMatrix.identity_count_sel,
    ``OpenNotebook.IdentityMatrix.extends_iff,
    ``OpenNotebook.IdentityMatrix.solutions,
    ``OpenNotebook.IdentityMatrix.distinct_rows,
    ``OpenNotebook.IdentityMatrix.label_bound_of,
    ``OpenNotebook.IdentityMatrix.rect_bound_of,
    ``OpenNotebook.IdentityMatrix.label_bound,
    ``OpenNotebook.IdentityMatrix.rect_bound,
    ``OpenNotebook.CarryProfiles.propagate_cycle,
    ``OpenNotebook.CarryProfiles.eq_propagate,
    ``OpenNotebook.SmallSharpCut.order_eq,
    ``OpenNotebook.SmallSharpCut.target_eq,
    ``OpenNotebook.SmallSharpCut.cut_edges,
    ``OpenNotebook.SmallSharpCut.viable_iff,
    ``OpenNotebook.SmallSharpCut.viable_solutions,
    ``OpenNotebook.SmallSharpCut.solution_total,
    ``OpenNotebook.SmallSharpCut.weights_distinct,
    ``OpenNotebook.SmallSharpCut.weights_below,
    ``OpenNotebook.SmallSharpCut.common_pairs,
    ``OpenNotebook.SmallSharpCut.bipartite,
    ``OpenNotebook.SmallSharpCut.subcubic,
    ``OpenNotebook.SmallSharpCut.pages,
    ``OpenNotebook.EulerInstance.walk_cut,
    ``OpenNotebook.EulerInstance.mem_euler,
    ``OpenNotebook.EulerInstance.pathEdges_append,
    ``OpenNotebook.GroupedInstance.order_perm,
    ``OpenNotebook.GroupedInstance.runOf_col,
    ``OpenNotebook.GroupedInstance.runGraph_cut,
    ``OpenNotebook.GroupedInstance.dup_solution,
    ``OpenNotebook.GroupedInstance.cycleDegrees_pairSel,
    ``OpenNotebook.SeparationInstance.euler_sub,
    ``OpenNotebook.SeparationInstance.length_euler,
    ``OpenNotebook.SeparationInstance.departures_quotient,
    ``OpenNotebook.SeparationInstance.visits_quotient,
    ``OpenNotebook.SeparationInstance.quotient_widths,
    ``OpenNotebook.SeparationInstance.visits_solution,
    ``OpenNotebook.SeparationInstance.height_nine,
    ``OpenNotebook.TwoRunCertificates.switch_feasible,
    ``OpenNotebook.TwoRunCertificates.switch_required,
    ``OpenNotebook.TwoRunCertificates.switch_solution,
    ``OpenNotebook.TwoRunCertificates.hole_filters,
    ``OpenNotebook.TwoRunCertificates.hole_seeds,
    ``OpenNotebook.TwoRunCertificates.hole_not_interval,
    ``OpenNotebook.TwoRunCertificates.cost_mixed,
    ``OpenNotebook.TwoRunCertificates.monge_table,
    ``OpenNotebook.TwoRunCertificates.monge_minors,
    ``OpenNotebook.TwoRunCertificates.monge_zero_cost,
    ``OpenNotebook.TwoRunCertificates.gadget_degrees,
    ``OpenNotebook.TwoRunCertificates.gadget_degrees_one,
    ``OpenNotebook.TwoRunCertificates.gadget_table,
    ``OpenNotebook.TwoRunFamilies.coll_internal,
    ``OpenNotebook.TwoRunFamilies.coll_count,
    ``OpenNotebook.TwoRunFamilies.coll_signatures,
    ``OpenNotebook.TwoRunFamilies.coll_closes,
    ``OpenNotebook.TwoRunFamilies.coll_band,
    ``OpenNotebook.TwoRunFamilies.coll_collisions,
    ``OpenNotebook.TwoRunFamilies.coll_solution,
    ``OpenNotebook.TwoRunFamilies.anchorOrder_perm,
    ``OpenNotebook.TwoRunFamilies.anchorWord_eq,
    ``OpenNotebook.TwoRunFamilies.anchor_count,
    ``OpenNotebook.TwoRunFamilies.anchor_solutions,
    ``OpenNotebook.TwoRunFamilies.anchor_filters,
    ``OpenNotebook.TwoRunFamilies.closes_of_selection,
    ``OpenNotebook.TwoRunFamilies.switchCarries_inj,
    ``OpenNotebook.TwoRunFamilies.internal_eq,
    ``OpenNotebook.TwoRunHoles.rowOrder_perm,
    ``OpenNotebook.TwoRunHoles.rowWord_eq,
    ``OpenNotebook.TwoRunHoles.active_table,
    ``OpenNotebook.TwoRunHoles.row_ps,
    ``OpenNotebook.TwoRunHoles.row_count,
    ``OpenNotebook.TwoRunHoles.row_count_k,
    ``OpenNotebook.TwoRunHoles.row_subset,
    ``OpenNotebook.TwoRunHoles.row_total,
    ``OpenNotebook.TwoRunHoles.row_filters,
    ``OpenNotebook.TwoRunHoles.row_intervals,
    ``OpenNotebook.TwoRunHoles.row_solutions,
    ``OpenNotebook.ConsecutiveAnchors.ps_word,
    ``OpenNotebook.ConsecutiveAnchors.anchor_lemma,
    ``OpenNotebook.ConsecutiveAnchors.single_anchor,
    ``OpenNotebook.ConsecutiveAnchors.no_anchor,
    ``OpenNotebook.ConsecutiveAnchors.exists_word,
    ``OpenNotebook.ConsecutiveAnchors.anchor_subsets,
    ``OpenNotebook.ReturnExcursions.excOrder_perm,
    ``OpenNotebook.ReturnExcursions.excWord_eq,
    ``OpenNotebook.ReturnExcursions.exc_ps,
    ``OpenNotebook.ReturnExcursions.exc_count,
    ``OpenNotebook.ReturnExcursions.exc_total,
    ``OpenNotebook.ReturnExcursions.exc_pattern,
    ``OpenNotebook.ReturnExcursions.altSum_excOrder,
    ``OpenNotebook.ReturnExcursions.exc_split,
    ``OpenNotebook.ReturnExcursions.sigA_low,
    ``OpenNotebook.ReturnExcursions.sigB_low,
    ``OpenNotebook.ReturnExcursions.sigA_tail,
    ``OpenNotebook.ReturnExcursions.sigB_tail,
    ``OpenNotebook.ReturnExcursions.exc_signatures,
    ``OpenNotebook.ReturnExcursions.exc_filters,
    ``OpenNotebook.ReturnExcursions.count_le_one,
    ``OpenNotebook.ReturnExcursions.inClass_iff,
    ``OpenNotebook.ReturnExcursions.class_gap,
    ``OpenNotebook.TwoRunThresholds.thrOrder_perm,
    ``OpenNotebook.TwoRunThresholds.thr_arc,
    ``OpenNotebook.TwoRunThresholds.thrWord_eq,
    ``OpenNotebook.TwoRunThresholds.ps_gap,
    ``OpenNotebook.TwoRunThresholds.thr_gap,
    ``OpenNotebook.TwoRunThresholds.thr_cells,
    ``OpenNotebook.TwoRunThresholds.thr_designated,
    ``OpenNotebook.ThresholdGadgets.gadOrder_perm,
    ``OpenNotebook.ThresholdGadgets.map_rank,
    ``OpenNotebook.ThresholdGadgets.gadget_block,
    ``OpenNotebook.ThresholdGadgets.gadWord_eq,
    ``OpenNotebook.ThresholdGadgets.ps_gadget,
    ``OpenNotebook.ThresholdGadgets.gad_segments,
    ``OpenNotebook.ThresholdGadgets.gad_ps,
    ``OpenNotebook.ThresholdGadgets.gad_count,
    ``OpenNotebook.ThresholdGadgets.gad_signatures,
    ``OpenNotebook.ThresholdGadgets.rowLen_iff,
    ``OpenNotebook.ThresholdGadgets.gad_rows,
    ``OpenNotebook.ThresholdGadgets.gad_total,
    ``OpenNotebook.ThresholdGadgets.gad_solutions,
    ``OpenNotebook.ThresholdGadgets.realize,
    ``OpenNotebook.BalancedSignatures.balOrder_perm,
    ``OpenNotebook.BalancedSignatures.altSum_balOrder,
    ``OpenNotebook.BalancedSignatures.bal_signatures,
    ``OpenNotebook.BalancedSignatures.bal_internal,
    ``OpenNotebook.BalancedSignatures.bal_twice,
    ``OpenNotebook.BalancedSignatures.bal_closure,
    ``OpenNotebook.FourRectangles.fourOrder_perm,
    ``OpenNotebook.FourRectangles.fourWord_eq,
    ``OpenNotebook.FourRectangles.four_ps,
    ``OpenNotebook.FourRectangles.four_count,
    ``OpenNotebook.FourRectangles.four_total,
    ``OpenNotebook.FourRectangles.four_solutions,
    ``OpenNotebook.FourRectangles.four_signatures,
    ``OpenNotebook.FourRectangles.four_no_pin,
    ``OpenNotebook.FourRectangles.four_width,
    ``OpenNotebook.FourRectangles.four_segments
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
#print axioms OpenNotebook.columnsOfPositions_getElem
#print axioms OpenNotebook.identityPath_edges
#print axioms OpenNotebook.placeAligned_partition
#print axioms OpenNotebook.placeAligned_original_length
#print axioms OpenNotebook.placeAligned_size
#print axioms OpenNotebook.placeAligned_width_eq
#print axioms OpenNotebook.placeAligned_parity
#print axioms OpenNotebook.corePaths_count
#print axioms OpenNotebook.corePaths_nonempty
#print axioms OpenNotebook.coreVertices_nodup
#print axioms OpenNotebook.corePaths_partition
#print axioms OpenNotebook.CoreVertex.column_target
#print axioms OpenNotebook.coreVertices_columns
#print axioms OpenNotebook.coreVertices_length_le
#print axioms OpenNotebook.usedVariables_le_occurrences
#print axioms OpenNotebook.coreVertices_lastTarget
#print axioms OpenNotebook.corePathWires_adjacent
#print axioms OpenNotebook.corePathWires_covers
#print axioms OpenNotebook.projectEdges_selection
#print axioms OpenNotebook.projectEdges_columns
#print axioms OpenNotebook.projectEdges_carry_window
#print axioms OpenNotebook.projectEdges_forced_connector
#print axioms OpenNotebook.projectEdges_cyclic_connector
#print axioms OpenNotebook.completedCycle_project_bridge
#print axioms OpenNotebook.completedCycle_project_closing
#print axioms OpenNotebook.completedCycle_forces_bridge
#print axioms OpenNotebook.completedCycle_forces_closing
#print axioms OpenNotebook.exactOnePlacement_partition
#print axioms OpenNotebook.exactOneCycle_width_le
#print axioms OpenNotebook.exactOneCycle_fits
#print axioms OpenNotebook.exactOneCycle_distinctWeights
#print axioms OpenNotebook.exactOneCycle_edge_count
#print axioms OpenNotebook.exactOneCycle_weight_lt_pow
#print axioms OpenNotebook.exactOneCycle_encoding_le
#print axioms OpenNotebook.exactOneCycle_even_width
#print axioms OpenNotebook.exactOneCycle_weight_lt_target
#print axioms OpenNotebook.exactOneCycle_connectors_forced
#print axioms OpenNotebook.pathBlockEdges_sublist_cycle
#print axioms OpenNotebook.completedCycle_contains_path
#print axioms OpenNotebook.exactOneCycle_contains_path
#print axioms OpenNotebook.exactOneCycle_contains_identity_edge
#print axioms OpenNotebook.exactOneCycle_contains_core_wire
#print axioms OpenNotebook.placed_internal_edges
#print axioms OpenNotebook.placed_selection_iff
#print axioms OpenNotebook.completedCycle_low_edges
#print axioms OpenNotebook.exactOneCycle_low_edges
#print axioms OpenNotebook.exactOneCycle_pair_side
#print axioms OpenNotebook.exactOneCycle_read_low
#print axioms OpenNotebook.exactOneCycle_write_low
#print axioms OpenNotebook.exactOneCycle_wire_readback
#print axioms OpenNotebook.exactOneCycle_read_weights
#print axioms OpenNotebook.placedWireKeys_nodup
#print axioms OpenNotebook.exactOnePlacement_original
#print axioms OpenNotebook.placedCorePosition_inj
#print axioms OpenNotebook.coreSelectedColumns_incidence
#print axioms OpenNotebook.exactOneCycle_complete_low
#print axioms OpenNotebook.exactOneCycle_valid_low
#print axioms OpenNotebook.compileExactOne_reaches_target
#print axioms OpenNotebook.placed_wire_fields_inj
#print axioms OpenNotebook.exactOneCycle_encode_core
#print axioms OpenNotebook.exactOneCycle_low_core_unique
#print axioms OpenNotebook.exactOneCycle_low_carry
#print axioms OpenNotebook.exactOneCycle_low_target
#print axioms OpenNotebook.rebase_selected_rows
#print axioms OpenNotebook.exactOneCycle_materialize
#print axioms OpenNotebook.exactOneCycle_decode_valid
#print axioms OpenNotebook.exactOneCycle_solution_eq_of_low
#print axioms OpenNotebook.compileExactOne_parsimonious
#print axioms OpenNotebook.costInputBits_length
#print axioms OpenNotebook.indexComparisons_hit
#print axioms OpenNotebook.placementIndexCost_exact
#print axioms OpenNotebook.positionReadCells_hit
#print axioms OpenNotebook.placementPositionReads_eq
#print axioms OpenNotebook.compileExactOne_indexCost_input_bound
#print axioms OpenNotebook.otherOccurrenceTrace_result
#print axioms OpenNotebook.otherOccurrenceTrace_cost
#print axioms OpenNotebook.otherOccurrenceTrace_all_variables
#print axioms OpenNotebook.firstReadCells_find
#print axioms OpenNotebook.firstOccurrence_readCells_exact
#print axioms OpenNotebook.pathSelection_iff_edges
#print axioms OpenNotebook.pathEdges_unique
#print axioms OpenNotebook.cycleSelection_rotate
#print axioms OpenNotebook.cycleSelection_ones_iff
#print axioms OpenNotebook.pathCheck_iff
#print axioms OpenNotebook.cycleEdges_existsUnique
#print axioms OpenNotebook.LowDegree.mul
#print axioms OpenNotebook.LowDegree.mixedDiff_eq_zero
#print axioms OpenNotebook.mixedDiff_eq_top
#print axioms OpenNotebook.LowDegree.top_eq_zero
#print axioms OpenNotebook.LowDegree.top_even
#print axioms OpenNotebook.pathPenalty_eq_zero_iff
#print axioms OpenNotebook.pathPenalty_lowDegree
#print axioms OpenNotebook.totalDegree_lowDegree
#print axioms OpenNotebook.path_isolation_cube
#print axioms OpenNotebook.cycle_isolation_cube
#print axioms OpenNotebook.cycles_isolation_cube
#print axioms OpenNotebook.path_forbidden_tuple_le
#print axioms OpenNotebook.cycles_forbidden_tuple_le
#print axioms OpenNotebook.path_forbidden_tuple_le_two
#print axioms OpenNotebook.cycles_forbidden_tuple_le_three
#print axioms OpenNotebook.transferProduct_entry
#print axioms OpenNotebook.trace_transferProduct
#print axioms OpenNotebook.twoChoicePath_table
#print axioms OpenNotebook.sixCycle_table
#print axioms OpenNotebook.sixCycle_transfers
#print axioms OpenNotebook.sixCycleColumns_unique
#print axioms OpenNotebook.groupCoordinates_complete
#print axioms OpenNotebook.grouped_sixCycle
#print axioms OpenNotebook.grouped_twoChoicePath
#print axioms OpenNotebook.three_choice_sixCycle
#print axioms OpenNotebook.two_choice_path
#print axioms OpenNotebook.sixCycle_minimal
#print axioms OpenNotebook.triples_final
#print axioms OpenNotebook.triples_need_cycles
#print axioms OpenNotebook.tripleCycles_realize
#print axioms OpenNotebook.cycleSum_eq_degrees
#print axioms OpenNotebook.cycleSolution_iff
#print axioms OpenNotebook.cycleSolution_carries_unique
#print axioms OpenNotebook.mem_carryVectors
#print axioms OpenNotebook.count_degrees
#print axioms OpenNotebook.solution_count
#print axioms OpenNotebook.solution_count_le
#print axioms OpenNotebook.zero_run_carryCount
#print axioms OpenNotebook.one_run_carryCount
#print axioms OpenNotebook.carryCount_le_prod
#print axioms OpenNotebook.solution_count_le_prod
#print axioms OpenNotebook.cycleCount_eq_two_iff
#print axioms OpenNotebook.cyclePenalty_eq_zero_iff
#print axioms OpenNotebook.cycles_penalty_eq_zero_iff
#print axioms OpenNotebook.amgm
#print axioms OpenNotebook.witness_capacity
#print axioms OpenNotebook.paddingCompletions_true
#print axioms OpenNotebook.paddingCompletions_false
#print axioms OpenNotebook.padded_count_ge
#print axioms OpenNotebook.step_unisolating
#print axioms OpenNotebook.one_fixed_endpoint
#print axioms OpenNotebook.threshold_no_interior_tuple
#print axioms OpenNotebook.ThresholdPairs.pairs_need_cycles
#print axioms OpenNotebook.count_binaryValue
#print axioms OpenNotebook.bitOrder_cyclicWeights
#print axioms OpenNotebook.bitOrder_cycleSum
#print axioms OpenNotebook.dualFamily_count
#print axioms OpenNotebook.rankBase_gt
#print axioms OpenNotebook.RunTrees.caterpillar_width
#print axioms OpenNotebook.RunTrees.heavyOrder_width
#print axioms OpenNotebook.RunTrees.prefix_parts
#print axioms OpenNotebook.countP_allBoolLists_add
#print axioms OpenNotebook.padded_count
#print axioms OpenNotebook.satCount_split
#print axioms OpenNotebook.padded_satisfiable
#print axioms OpenNotebook.few_run_capacity
#print axioms OpenNotebook.contractionMap_twice
#print axioms OpenNotebook.contractionMap_succ
#print axioms OpenNotebook.cancellation_block
#print axioms OpenNotebook.pin_table
#print axioms OpenNotebook.swap_table
#print axioms OpenNotebook.inverter_table
#print axioms OpenNotebook.blocks_alternate
#print axioms OpenNotebook.block_congruence
#print axioms OpenNotebook.transmission_forced
#print axioms OpenNotebook.preserved_length
#print axioms OpenNotebook.localTarget_even
#print axioms OpenNotebook.localTarget_twelve
#print axioms OpenNotebook.localTarget_nine
#print axioms OpenNotebook.top_weight_lt_target
#print axioms OpenNotebook.output_width
#print axioms OpenNotebook.contractionMap_grid
#print axioms OpenNotebook.contractionMap_mod
#print axioms OpenNotebook.cancellation_flip
#print axioms OpenNotebook.portSum_eq
#print axioms OpenNotebook.subsetCount_eq
#print axioms OpenNotebook.blockCount_eq_fast
#print axioms OpenNotebook.alternatingTarget_twelve
#print axioms OpenNotebook.alternatingTarget_eighteen
#print axioms OpenNotebook.evenTransparent_table
#print axioms OpenNotebook.oddTransparent_table
#print axioms OpenNotebook.planarCrossing_table
#print axioms OpenNotebook.oddAlignedPin_table
#print axioms OpenNotebook.oddOpposedPin_table
#print axioms OpenNotebook.evenAlignedPin_table
#print axioms OpenNotebook.evenOpposedPin_table
#print axioms OpenNotebook.planarCrossing_words
#print axioms OpenNotebook.bipartite_alternate
#print axioms OpenNotebook.bipartiteCrossing_table
#print axioms OpenNotebook.bipartiteZeroPin_table
#print axioms OpenNotebook.bipartiteOnePin_table
#print axioms OpenNotebook.bipartiteCrossing_words
#print axioms OpenNotebook.suffixes_top_not_adjacent
#print axioms OpenNotebook.sevenTarget_eq
#print axioms OpenNotebook.sevenBlock_weights
#print axioms OpenNotebook.sevenBlock_signature
#print axioms OpenNotebook.sevenBlock_words
#print axioms OpenNotebook.sevenBlock_blockCount
#print axioms OpenNotebook.subcubic_width
#print axioms OpenNotebook.top_pair_exceeds_target
#print axioms OpenNotebook.LocalMinima.scan_determines
#print axioms OpenNotebook.LocalMinima.solutions_le_pow
#print axioms OpenNotebook.LocalMinima.countP_le_of_inj
#print axioms OpenNotebook.LocalMinima.countP_cycleSum_eq
#print axioms OpenNotebook.LocalMinima.sharp_family
#print axioms OpenNotebook.LocalMinima.sharp_block_weights
#print axioms OpenNotebook.RunCutwidth.family_cut
#print axioms OpenNotebook.RunCutwidth.family_width
#print axioms OpenNotebook.DegreeBalance.degree_balance
#print axioms OpenNotebook.DegreeBalance.zero_run_monotone
#print axioms OpenNotebook.DegreeBalance.one_run_monotone
#print axioms OpenNotebook.DegreeBalance.feasible_last
#print axioms OpenNotebook.DegreeBalance.feasible_required_le
#print axioms OpenNotebook.MatchgateColumn.exp_expansion
#print axioms OpenNotebook.MatchgateColumn.product_expansion
#print axioms OpenNotebook.MatchgateColumn.column_transform
#print axioms OpenNotebook.MatchgateColumn.open_chain_identities
#print axioms OpenNotebook.MatchgateColumn.table_eq
#print axioms OpenNotebook.MatchgateColumn.identity_total
#print axioms OpenNotebook.IntervalExample.zigzag_cut
#print axioms OpenNotebook.IntervalExample.zigzag_prefix
#print axioms OpenNotebook.Instances.numSubsets_perm
#print axioms OpenNotebook.Instances.solutionCount_perm
#print axioms OpenNotebook.Instances.binaryValue_append
#print axioms OpenNotebook.Instances.split_gap
#print axioms OpenNotebook.Instances.gap_carry_unique
#print axioms OpenNotebook.Instances.lowTotal_le
#print axioms OpenNotebook.Instances.core_count
#print axioms OpenNotebook.Instances.portSum_lt
#print axioms OpenNotebook.Instances.alternatingTarget_lt
#print axioms OpenNotebook.Instances.insert_count
#print axioms OpenNotebook.Instances.transparent_insert
#print axioms OpenNotebook.Instances.pin_insert
#print axioms OpenNotebook.Instances.path_ends_count
#print axioms OpenNotebook.Instances.insert_degree
#print axioms OpenNotebook.Instances.lowTotal_lt
#print axioms OpenNotebook.Instances.chain_count
#print axioms OpenNotebook.Instances.templates_perm
#print axioms OpenNotebook.Instances.transparent_templates
#print axioms OpenNotebook.Instances.pin_templates
#print axioms OpenNotebook.Instances.insertTarget_bits
#print axioms OpenNotebook.Instances.alternatingTarget_eq
#print axioms OpenNotebook.Instances.insert_alternating
#print axioms OpenNotebook.Instances.triangle_insert_check
#print axioms OpenNotebook.Instances.pinPath_block
#print axioms OpenNotebook.Instances.note10_pin_insert
#print axioms OpenNotebook.Instances.collapse
#print axioms OpenNotebook.Instances.insert_point
#print axioms OpenNotebook.Instances.lowPart_split
#print axioms OpenNotebook.Instances.carry_compare
#print axioms OpenNotebook.Instances.solution_split
#print axioms OpenNotebook.Instances.insert_low_le
#print axioms OpenNotebook.Instances.insert_low_high
#print axioms OpenNotebook.Instances.old_low_high
#print axioms OpenNotebook.Instances.insert_carry
#print axioms OpenNotebook.Instances.insert_constrained
#print axioms OpenNotebook.Instances.countP_pick_perm
#print axioms OpenNotebook.Instances.constrainedCount_perm
#print axioms OpenNotebook.Instances.constrainedCount_nil
#print axioms OpenNotebook.Instances.carryChain_count
#print axioms OpenNotebook.Instances.triangle_pin_chain
#print axioms OpenNotebook.Instances.subst_sum
#print axioms OpenNotebook.Instances.subst_point
#print axioms OpenNotebook.Instances.count_split_some
#print axioms OpenNotebook.Instances.count_split_none
#print axioms OpenNotebook.Instances.collapse_two
#print axioms OpenNotebook.Instances.substitute_count
#print axioms OpenNotebook.Instances.seven_substitute
#print axioms OpenNotebook.Instances.substitute_degree
#print axioms OpenNotebook.Instances.replaceChain_count
#print axioms OpenNotebook.Instances.triangle_replace_check
#print axioms OpenNotebook.Instances.faceAt_count
#print axioms OpenNotebook.Instances.faceAt_endpoints
#print axioms OpenNotebook.Instances.faceAt_pair
#print axioms OpenNotebook.Instances.ready_shift
#print axioms OpenNotebook.Instances.InOrder.toChain
#print axioms OpenNotebook.Instances.inOrder_exists
#print axioms OpenNotebook.Instances.note12_inOrder
#print axioms OpenNotebook.Instances.permutation_insufficient
#print axioms OpenNotebook.Instances.adjacent_replacements
#print axioms OpenNotebook.Instances.two_sum
#print axioms OpenNotebook.Instances.collapse4
#print axioms OpenNotebook.Instances.two_point
#print axioms OpenNotebook.Instances.two_count
#print axioms OpenNotebook.Instances.two_carry
#print axioms OpenNotebook.Instances.two_constrained
#print axioms OpenNotebook.Instances.two_degree
#print axioms OpenNotebook.Instances.swap_twoCount
#print axioms OpenNotebook.Instances.swap_perm
#print axioms OpenNotebook.Instances.swapChain_count
#print axioms OpenNotebook.Instances.top_carry_free
#print axioms OpenNotebook.Instances.note10_swap_top
#print axioms OpenNotebook.Instances.two_triangles_swap
#print axioms OpenNotebook.Instances.pinPath_pin
#print axioms OpenNotebook.Instances.two_triangles_chain
#print axioms OpenNotebook.RunTrees.length_subVerts
#print axioms OpenNotebook.RunTrees.length_subEdges
#print axioms OpenNotebook.RunTrees.side_const
#print axioms OpenNotebook.RunTrees.exists_split
#print axioms OpenNotebook.RunTrees.cut_pos
#print axioms OpenNotebook.RunTrees.cross_outside
#print axioms OpenNotebook.RunTrees.cut_step
#print axioms OpenNotebook.RunTrees.subtree_cut
#print axioms OpenNotebook.RunTrees.binaryTree_linearWidth
#print axioms OpenNotebook.RunTrees.cut_replicate
#print axioms OpenNotebook.RunTrees.separation_linearWidth
#print axioms OpenNotebook.RunTrees.height_nine
#print axioms OpenNotebook.RunTrees.subVerts_nodup
#print axioms OpenNotebook.RunTrees.snd_nodup
#print axioms OpenNotebook.RunTrees.cross_full
#print axioms OpenNotebook.RunTrees.cross_half
#print axioms OpenNotebook.RunTrees.cross_single
#print axioms OpenNotebook.RunTrees.cut_path_infix
#print axioms OpenNotebook.RunTrees.subtrees_group
#print axioms OpenNotebook.RunTrees.group_width
#print axioms OpenNotebook.RunTrees.singleton_cut
#print axioms OpenNotebook.RunTrees.separation
#print axioms OpenNotebook.RunTrees.separation_with_path
#print axioms OpenNotebook.RunTrees.height_nine_with_path
#print axioms OpenNotebook.SignedWindows.prod_iff
#print axioms OpenNotebook.SignedWindows.prefix_iff
#print axioms OpenNotebook.SignedWindows.solution_diag
#print axioms OpenNotebook.SignedWindows.prod_AA
#print axioms OpenNotebook.SignedWindows.prod_AB
#print axioms OpenNotebook.SignedWindows.prod_DAC
#print axioms OpenNotebook.SignedWindows.diag_B
#print axioms OpenNotebook.SignedWindows.negative_infeasible
#print axioms OpenNotebook.SignedWindows.projR_table
#print axioms OpenNotebook.SignedWindows.positive_projection
#print axioms OpenNotebook.SignedWindows.projection_zero_repetitions
#print axioms OpenNotebook.SignedWindows.positive_feasible
#print axioms OpenNotebook.SignedWindows.four_triples
#print axioms OpenNotebook.SignedWindows.trace_cyclic
#print axioms OpenNotebook.SignedWindows.wprod_pos
#print axioms OpenNotebook.SignedWindows.negative_trace
#print axioms OpenNotebook.SignedWindows.packetW_pos
#print axioms OpenNotebook.SignedWindows.weighted_A
#print axioms OpenNotebook.SignedWindows.weighted_C
#print axioms OpenNotebook.SignedWindows.weighted_A_triangular
#print axioms OpenNotebook.SignedWindows.cayley_hamilton
#print axioms OpenNotebook.SignedWindows.posTrace_rec
#print axioms OpenNotebook.SignedWindows.posTrace_base
#print axioms OpenNotebook.SignedWindows.positive_trace_add
#print axioms OpenNotebook.SignedWindows.positive_trace
#print axioms OpenNotebook.SignedWindows.seven_windows
#print axioms OpenNotebook.SignedWindows.diag_cyclic
#print axioms OpenNotebook.SignedWindows.prod_eq_bprod
#print axioms OpenNotebook.SignedWindows.solution_of_diag
#print axioms OpenNotebook.SignedWindows.trace_pos_of_solution
#print axioms OpenNotebook.SignedWindows.negative_words
#print axioms OpenNotebook.SignedWindows.prod_reps
#print axioms OpenNotebook.SignedWindows.deleted_A_one
#print axioms OpenNotebook.SignedWindows.deleted_A_A
#print axioms OpenNotebook.SignedWindows.deleted_B_one
#print axioms OpenNotebook.SignedWindows.deleted_B_A
#print axioms OpenNotebook.SignedWindows.deletion_diag
#print axioms OpenNotebook.SignedWindows.deletion_feasible
#print axioms OpenNotebook.SignedWindows.witness_diag
#print axioms OpenNotebook.SignedWindows.deletion_table
#print axioms OpenNotebook.SignedWindows.return_paths
#print axioms OpenNotebook.SignedWindows.allowed_zero
#print axioms OpenNotebook.SignedWindows.sol_zeros
#print axioms OpenNotebook.SignedWindows.sol_ones
#print axioms OpenNotebook.SignedWindows.sol_oneZero
#print axioms OpenNotebook.SignedWindows.zero_table
#print axioms OpenNotebook.SignedWindows.zero_projection
#print axioms OpenNotebook.SignedWindows.solCount_trace
#print axioms OpenNotebook.SignedWindows.walks_three
#print axioms OpenNotebook.SignedWindows.zero_count
#print axioms OpenNotebook.SignedWindows.change_point
#print axioms OpenNotebook.SignedWindows.not_product
#print axioms OpenNotebook.Flows.isum_single
#print axioms OpenNotebook.Flows.net_add
#print axioms OpenNotebook.Flows.net_sub
#print axioms OpenNotebook.Flows.isWalk_append
#print axioms OpenNotebook.Flows.net_walk
#print axioms OpenNotebook.Flows.aug_eq_count
#print axioms OpenNotebook.Flows.augment_feasible
#print axioms OpenNotebook.Flows.short_walk
#print axioms OpenNotebook.Flows.endpoints_lt
#print axioms OpenNotebook.Flows.cut_zero
#print axioms OpenNotebook.Flows.conformal_reach
#print axioms OpenNotebook.Flows.conformal_reach_step
#print axioms OpenNotebook.Flows.closed_through
#print axioms OpenNotebook.Flows.aug_single
#print axioms OpenNotebook.Flows.split_first
#print axioms OpenNotebook.Flows.not_inR_small
#print axioms OpenNotebook.Flows.inR_triple
#print axioms OpenNotebook.Flows.tournament
#print axioms OpenNotebook.Flows.cycle_word
#print axioms OpenNotebook.Flows.no_short_cycle
#print axioms OpenNotebook.Flows.no_pair
#print axioms OpenNotebook.Flows.triangle
#print axioms OpenNotebook.Flows.no_flow_realization
#print axioms OpenNotebook.Flows.no_flow_realization_R
#print axioms OpenNotebook.Flows.flip_net
#print axioms OpenNotebook.Flows.flip_feasible
#print axioms OpenNotebook.Flows.flip_realizes
#print axioms OpenNotebook.Flows.periodic_mod
#print axioms OpenNotebook.Flows.no_flow_control
#print axioms OpenNotebook.LocalMinima.sharpOrder_perm
#print axioms OpenNotebook.LocalMinima.sharp_minima
#print axioms OpenNotebook.LocalMinima.sharp_alternates
#print axioms OpenNotebook.LocalMinima.cycleSum_append
#print axioms OpenNotebook.LocalMinima.sharpSel_sum
#print axioms OpenNotebook.LocalMinima.sharp_count
#print axioms OpenNotebook.LocalMinima.sharp_weights
#print axioms OpenNotebook.CycleIntervals.size_eq
#print axioms OpenNotebook.CycleIntervals.monotone_threshold
#print axioms OpenNotebook.CycleIntervals.arc_iff_ends
#print axioms OpenNotebook.CycleIntervals.arc_iff
#print axioms OpenNotebook.CycleIntervals.interval_iff
#print axioms OpenNotebook.CircuitCompile.consts_forced
#print axioms OpenNotebook.CircuitCompile.and_gadget
#print axioms OpenNotebook.CircuitCompile.value_congr
#print axioms OpenNotebook.CircuitCompile.sat_value
#print axioms OpenNotebook.CircuitCompile.sat_canon
#print axioms OpenNotebook.CircuitCompile.sat_pins
#print axioms OpenNotebook.CircuitCompile.canon_sat
#print axioms OpenNotebook.CircuitCompile.sat_iff_canon
#print axioms OpenNotebook.CircuitCompile.canon_congr
#print axioms OpenNotebook.CircuitCompile.formula_vars
#print axioms OpenNotebook.CircuitCompile.formula_occurs
#print axioms OpenNotebook.CircuitCompile.length_formula
#print axioms OpenNotebook.CircuitCompile.exactOne_iff
#print axioms OpenNotebook.CircuitCompile.exactOne_used
#print axioms OpenNotebook.CircuitCompile.exactOne_ne_nil
#print axioms OpenNotebook.CircuitCompile.witness_bijection
#print axioms OpenNotebook.CircuitCompile.circuit_parsimonious
#print axioms OpenNotebook.CircuitCompile.circuit_layout
#print axioms OpenNotebook.CircuitCompile.closing_block
#print axioms OpenNotebook.SparseCNF.clause_exclude
#print axioms OpenNotebook.SparseCNF.localClauses_iff
#print axioms OpenNotebook.SparseCNF.cnf_iff
#print axioms OpenNotebook.SparseCNF.segment_iff
#print axioms OpenNotebook.SparseCNF.columns_iff_segment
#print axioms OpenNotebook.SparseCNF.cycleSum_iff_segment
#print axioms OpenNotebook.SparseCNF.extend_spec
#print axioms OpenNotebook.SparseCNF.sparse_parsimonious
#print axioms OpenNotebook.SparseCNF.internal_clauses
#print axioms OpenNotebook.SparseCNF.colClauses_le
#print axioms OpenNotebook.SparseCNF.cnf_size
#print axioms OpenNotebook.CubicSource.sat_iff
#print axioms OpenNotebook.CubicSource.cycle_const
#print axioms OpenNotebook.CubicSource.canon_sat
#print axioms OpenNotebook.CubicSource.sat_canon
#print axioms OpenNotebook.CubicSource.sat_first
#print axioms OpenNotebook.CubicSource.cubic_vars
#print axioms OpenNotebook.CubicSource.canon_congr
#print axioms OpenNotebook.CubicSource.cubic_parsimonious
#print axioms OpenNotebook.CubicSource.length_cubic
#print axioms OpenNotebook.CubicSource.cubic_distinct
#print axioms OpenNotebook.CubicSource.degree_cubic
#print axioms OpenNotebook.CubicSource.cnt_aff
#print axioms OpenNotebook.CubicSource.succ_inj
#print axioms OpenNotebook.CubicSource.succ_surj
#print axioms OpenNotebook.CubicSource.second_copy
#print axioms OpenNotebook.CubicSource.second_high
#print axioms OpenNotebook.CubicSource.cubic_degree
#print axioms OpenNotebook.CnfTriples.length_positive
#print axioms OpenNotebook.CnfTriples.pad_sat
#print axioms OpenNotebook.CnfTriples.gadget_core
#print axioms OpenNotebook.CnfTriples.gadget_holds
#print axioms OpenNotebook.CnfTriples.canon_sat
#print axioms OpenNotebook.CnfTriples.sat_T
#print axioms OpenNotebook.CnfTriples.clause_forced
#print axioms OpenNotebook.CnfTriples.sat_canon
#print axioms OpenNotebook.CnfTriples.sat_cnf
#print axioms OpenNotebook.CnfTriples.positive_parsimonious
#print axioms OpenNotebook.CnfTriples.positive_source
#print axioms OpenNotebook.CnfTriples.positive_var_lt
#print axioms OpenNotebook.CnfTriples.positive_used
#print axioms OpenNotebook.CnfTriples.cnf_cubic_parsimonious
#print axioms OpenNotebook.CnfTriples.cnf_cubic_degree
#print axioms OpenNotebook.CircuitCnf.gateCnf_iff
#print axioms OpenNotebook.CircuitCnf.cnf_iff
#print axioms OpenNotebook.CircuitCnf.tseitin_wf
#print axioms OpenNotebook.CircuitCnf.tseitin_length
#print axioms OpenNotebook.CircuitCnf.consistent_value
#print axioms OpenNotebook.CircuitCnf.value_fn
#print axioms OpenNotebook.CircuitCnf.tseitin_parsimonious
#print axioms OpenNotebook.CircuitCnf.circuit_cubic_parsimonious
#print axioms OpenNotebook.CircuitCnf.circuit_cubic_size
#print axioms OpenNotebook.CircuitCnf.empty_clause
#print axioms OpenNotebook.GuardedRows.guard_row
#print axioms OpenNotebook.GuardedRows.physical_row
#print axioms OpenNotebook.GuardedRows.top_row
#print axioms OpenNotebook.GuardedRows.guard_physical
#print axioms OpenNotebook.GuardedRows.guarded_chain_iff
#print axioms OpenNotebook.GuardedRows.physical_chain_iff
#print axioms OpenNotebook.GuardedRows.chain_correspondence
#print axioms OpenNotebook.PinBlocks.tableB
#print axioms OpenNotebook.PinBlocks.retained_B
#print axioms OpenNotebook.PinBlocks.closedB
#print axioms OpenNotebook.PinBlocks.closedB_pins
#print axioms OpenNotebook.PinBlocks.H_split
#print axioms OpenNotebook.PinBlocks.lowTable
#print axioms OpenNotebook.PinBlocks.highTable
#print axioms OpenNotebook.PinBlocks.combine
#print axioms OpenNotebook.PinBlocks.tableH
#print axioms OpenNotebook.PinBlocks.retained_H
#print axioms OpenNotebook.OddFibers.dot_vadd
#print axioms OpenNotebook.OddFibers.countP_translate
#print axioms OpenNotebook.OddFibers.fiber_eq_kernel
#print axioms OpenNotebook.OddFibers.feasible_affine
#print axioms OpenNotebook.OddFibers.odd_affine
#print axioms OpenNotebook.OddFibers.kernel_cons
#print axioms OpenNotebook.OddFibers.kernel_pow_two
#print axioms OpenNotebook.OddFibers.three_point
#print axioms OpenNotebook.OddFibers.pinCount_B
#print axioms OpenNotebook.OddFibers.no_linear_B
#print axioms OpenNotebook.TripleObstruction.accepted_count
#print axioms OpenNotebook.TripleObstruction.forbidden_count
#print axioms OpenNotebook.TripleObstruction.G_count
#print axioms OpenNotebook.TripleObstruction.accept_eq
#print axioms OpenNotebook.TripleObstruction.no_directions
#print axioms OpenNotebook.PinFamily.blockSum
#print axioms OpenNotebook.PinFamily.family_sum
#print axioms OpenNotebook.PinFamily.chain
#print axioms OpenNotebook.PinFamily.TT_eq
#print axioms OpenNotebook.PinFamily.LC_iff
#print axioms OpenNotebook.PinFamily.family_witnesses
#print axioms OpenNotebook.PinFamily.family_choice
#print axioms OpenNotebook.PinFamily.choice_labels
#print axioms OpenNotebook.PinFamily.famSel_surjective
#print axioms OpenNotebook.PinFamily.famSel_length
#print axioms OpenNotebook.PinFamily.famSel_eq_iff
#print axioms OpenNotebook.PinFamily.flatChoice_injective
#print axioms OpenNotebook.PinFamily.flat_witness_iff
#print axioms OpenNotebook.PinFamily.flat_count
#print axioms OpenNotebook.PinFamily.famOrder_perm
#print axioms OpenNotebook.PinFamily.length_famOrder
#print axioms OpenNotebook.PinFamily.pathWeightsTo_shift
#print axioms OpenNotebook.PinFamily.famWeights_le
#print axioms OpenNotebook.PinFamily.TT_ge
#print axioms OpenNotebook.PinFamily.family_weights
#print axioms OpenNotebook.PinFamily.pathEdgesTo_append
#print axioms OpenNotebook.PinFamily.pathEdgesTo_shift
#print axioms OpenNotebook.PinFamily.mem_shift
#print axioms OpenNotebook.PinFamily.shift_mem
#print axioms OpenNotebook.PinFamily.edgeOk_shift
#print axioms OpenNotebook.PinFamily.pathEdgesTo_H
#print axioms OpenNotebook.PinFamily.pathEdgesTo_succ
#print axioms OpenNotebook.PinFamily.famEdges_ok
#print axioms OpenNotebook.PinFamily.famEdges_cover
#print axioms OpenNotebook.PinFamily.cyclicEdges_famOrder
#print axioms OpenNotebook.PinFamily.family_union
#print axioms OpenNotebook.PinFamily.crosses_shift
#print axioms OpenNotebook.PinFamily.not_crosses_of_low
#print axioms OpenNotebook.PinFamily.not_crosses_of_high
#print axioms OpenNotebook.PinFamily.idxOf_shift
#print axioms OpenNotebook.PinFamily.mem_B_shift
#print axioms OpenNotebook.PinFamily.pos_H
#print axioms OpenNotebook.PinFamily.pos_B
#print axioms OpenNotebook.PinFamily.pos_rest
#print axioms OpenNotebook.PinFamily.pos_rest_ge
#print axioms OpenNotebook.PinFamily.pos_B_lt
#print axioms OpenNotebook.PinFamily.famPages
#print axioms OpenNotebook.PinFamily.family_pages
#print axioms OpenNotebook.PinFamily.chords_not_common
#print axioms OpenNotebook.CutResidues.row_output
#print axioms OpenNotebook.CutResidues.row_le
#print axioms OpenNotebook.CutResidues.row_flow
#print axioms OpenNotebook.CutResidues.row_of_carries
#print axioms OpenNotebook.CutResidues.selWord_cons_cons
#print axioms OpenNotebook.CutResidues.head_eq
#print axioms OpenNotebook.CutResidues.isConst_replicate
#print axioms OpenNotebook.CutResidues.isConst_eq_replicate
#print axioms OpenNotebook.CutResidues.const_eq
#print axioms OpenNotebook.CutResidues.selWord_const
#print axioms OpenNotebook.CutResidues.isConst_bool
#print axioms OpenNotebook.CutResidues.selWord_eq_iff
#print axioms OpenNotebook.CutResidues.nodup_map_on
#print axioms OpenNotebook.CutResidues.selWords_count
#print axioms OpenNotebook.CutResidues.sum_map_add_int
#print axioms OpenNotebook.CutResidues.sum_map_sub_int
#print axioms OpenNotebook.CutResidues.sum_indicator
#print axioms OpenNotebook.CutResidues.sum_keySum
#print axioms OpenNotebook.CutResidues.cut_flow
#print axioms OpenNotebook.CutResidues.cnt_step
#print axioms OpenNotebook.CutResidues.residue_counts
#print axioms OpenNotebook.CutResidues.cnt_ge
#print axioms OpenNotebook.CutResidues.cnt_le
#print axioms OpenNotebook.CutResidues.ceil_odd
#print axioms OpenNotebook.CutResidues.cutWord_spec
#print axioms OpenNotebook.CutResidues.pair_balanced
#print axioms OpenNotebook.CutResidues.bottom_balanced
#print axioms OpenNotebook.CutResidues.cut_residue
#print axioms OpenNotebook.CutResidues.viable_bound
#print axioms OpenNotebook.CutResidues.viable_bound_odd
#print axioms OpenNotebook.CutResidues.noAdj_false
#print axioms OpenNotebook.CutResidues.noAdj_true_false
#print axioms OpenNotebook.CutResidues.noAdj_snoc_false
#print axioms OpenNotebook.CutResidues.count_true_aux
#print axioms OpenNotebook.CutResidues.path_count
#print axioms OpenNotebook.CutResidues.cycle_count
#print axioms OpenNotebook.CutResidues.le_of_injOn
#print axioms OpenNotebook.CutResidues.join_lower_bound
#print axioms OpenNotebook.CutResidues.pigeonhole_labels
#print axioms OpenNotebook.PinFamily.cyclicNext_inj
#print axioms OpenNotebook.PinFamily.mem_cyclicEdges
#print axioms OpenNotebook.PinFamily.cyclic_out_unique
#print axioms OpenNotebook.PinFamily.cyclic_in_unique
#print axioms OpenNotebook.PinFamily.countP_or_le
#print axioms OpenNotebook.PinFamily.countP_unique_le_one
#print axioms OpenNotebook.PinFamily.degree_le_three
#print axioms OpenNotebook.PinFamily.family_degree
#print axioms OpenNotebook.TemplateOverlap.groups_wf
#print axioms OpenNotebook.TemplateOverlap.case_count
#print axioms OpenNotebook.TemplateOverlap.all_conflict
#print axioms OpenNotebook.TemplateOverlap.mem_cases
#print axioms OpenNotebook.TemplateOverlap.tedge_of_mem
#print axioms OpenNotebook.TemplateOverlap.mem_of_tedge
#print axioms OpenNotebook.TemplateOverlap.tedge_lt
#print axioms OpenNotebook.TemplateOverlap.conflict_sound
#print axioms OpenNotebook.TemplateOverlap.no_overlap_le
#print axioms OpenNotebook.TemplateOverlap.no_overlap
#print axioms OpenNotebook.TemplateOverlap.pinned_case_count
#print axioms OpenNotebook.PfaffianTriples.mul_eq_zero'
#print axioms OpenNotebook.PfaffianTriples.factor2
#print axioms OpenNotebook.PfaffianTriples.triple_formula
#print axioms OpenNotebook.PfaffianTriples.det_zero_of_left
#print axioms OpenNotebook.PfaffianTriples.det_zero_of_right
#print axioms OpenNotebook.PfaffianTriples.det_zero_iff
#print axioms OpenNotebook.PfaffianTriples.exists_partner
#print axioms OpenNotebook.PfaffianTriples.no_pfaffian_table
#print axioms OpenNotebook.PaddingConnected.adj_symm
#print axioms OpenNotebook.PaddingConnected.reach_trans
#print axioms OpenNotebook.PaddingConnected.reach_symm
#print axioms OpenNotebook.PaddingConnected.reach_append
#print axioms OpenNotebook.PaddingConnected.isNode_append
#print axioms OpenNotebook.PaddingConnected.inc_snoc
#print axioms OpenNotebook.PaddingConnected.connected_snoc
#print axioms OpenNotebook.PaddingConnected.padded_connected
#print axioms OpenNotebook.PaddingConnected.exists_occurring
#print axioms OpenNotebook.PaddingConnected.padded_connected_satisfiable
#print axioms OpenNotebook.CapacityBounds.capacity_plain
#print axioms OpenNotebook.CapacityBounds.exponent_bound
#print axioms OpenNotebook.CapacityBounds.poly_budget
#print axioms OpenNotebook.CapacityBounds.ratio_step
#print axioms OpenNotebook.CapacityBounds.ratio_mono
#print axioms OpenNotebook.CapacityBounds.linear_budget
#print axioms OpenNotebook.CapacityBounds.padded_budgets
#print axioms OpenNotebook.SubcubicCycle.pairs_append
#print axioms OpenNotebook.SubcubicCycle.cyclic_flatMap
#print axioms OpenNotebook.SubcubicCycle.pairs_block_sub
#print axioms OpenNotebook.SubcubicCycle.expand_perm
#print axioms OpenNotebook.SubcubicCycle.expand_degree
#print axioms OpenNotebook.SubcubicCycle.expand_edges
#print axioms OpenNotebook.SubcubicCycle.expand_bipartite
#print axioms OpenNotebook.SubcubicCycle.expand_ne_ends
#print axioms OpenNotebook.SubcubicCycle.expand_top_pair
#print axioms OpenNotebook.SubcubicCycle.old_top_pair
#print axioms OpenNotebook.SubcubicCycle.weight_lt
#print axioms OpenNotebook.SubcubicCycle.expand_weights
#print axioms OpenNotebook.SubcubicCycle.enlarged_alternates
#print axioms OpenNotebook.SubcubicCycle.altTarget_bits
#print axioms OpenNotebook.SubcubicCycle.old_target
#print axioms OpenNotebook.SubcubicCycle.enlarged_target
#print axioms OpenNotebook.SubcubicCycle.subcubic_promises
#print axioms OpenNotebook.SubcubicCycle.six_cycle_hyps
#print axioms OpenNotebook.SubcubicCycle.six_cycle_promises
#print axioms OpenNotebook.SignedWindowStructure.row_linear_form
#print axioms OpenNotebook.SignedWindowStructure.realization
#print axioms OpenNotebook.SignedWindowStructure.field_solution
#print axioms OpenNotebook.SignedWindowStructure.inRow_iff
#print axioms OpenNotebook.SignedWindowStructure.occurrences
#print axioms OpenNotebook.SignedWindowStructure.coef_ne_zero_iff
#print axioms OpenNotebook.SignedWindowStructure.row_sum
#print axioms OpenNotebook.SignedWindowStructure.circuit_dependent
#print axioms OpenNotebook.SignedWindowStructure.circuit_minimal
#print axioms OpenNotebook.SignedWindowStructure.not_parallel_x
#print axioms OpenNotebook.SignedWindowStructure.not_parallel_z
#print axioms OpenNotebook.SignedWindowStructure.column_nonzero
#print axioms OpenNotebook.SignedWindowStructure.circuits_connected
#print axioms OpenNotebook.SignedWindowStructure.meet_twice
#print axioms OpenNotebook.SignedWindowStructure.live_sub
#print axioms OpenNotebook.SignedWindowStructure.frontier_width
#print axioms OpenNotebook.SharpCut.blocks_wellFormed
#print axioms OpenNotebook.SharpCut.widths
#print axioms OpenNotebook.SharpCut.plus_rows
#print axioms OpenNotebook.SharpCut.zero_rows
#print axioms OpenNotebook.SharpCut.minus_rows
#print axioms OpenNotebook.SharpCut.free_rows
#print axioms OpenNotebook.SharpCut.filterZero_rows
#print axioms OpenNotebook.SharpCut.filterOne_rows
#print axioms OpenNotebook.SharpCut.leftCap_rows
#print axioms OpenNotebook.SharpCut.rightCap_rows
#print axioms OpenNotebook.SharpCut.spacer_rows
#print axioms OpenNotebook.SharpCut.swap_rows
#print axioms OpenNotebook.SharpCut.register_iff
#print axioms OpenNotebook.SharpCut.register_count
#print axioms OpenNotebook.SharpCut.register_outputs
#print axioms OpenNotebook.SharpCut.chain_iff
#print axioms OpenNotebook.SharpCut.left_side
#print axioms OpenNotebook.SharpCut.right_side
#print axioms OpenNotebook.SharpCut.pcount_succ
#print axioms OpenNotebook.SharpCut.residue_counts_pairs
#print axioms OpenNotebook.OccurrenceNormalization.pin_iff
#print axioms OpenNotebook.OccurrenceNormalization.link_iff
#print axioms OpenNotebook.OccurrenceNormalization.link_iff_local
#print axioms OpenNotebook.OccurrenceNormalization.link_extension_counts
#print axioms OpenNotebook.OccurrenceNormalization.occurs_iff
#print axioms OpenNotebook.OccurrenceNormalization.copies_eq
#print axioms OpenNotebook.OccurrenceNormalization.normalize_sound
#print axioms OpenNotebook.OccurrenceNormalization.normalize_complete
#print axioms OpenNotebook.OccurrenceNormalization.restrict_ext
#print axioms OpenNotebook.OccurrenceNormalization.ext_restrict
#print axioms OpenNotebook.OccurrenceNormalization.normalize_parsimonious
#print axioms OpenNotebook.OccurrenceNormalization.normalize_distinct
#print axioms OpenNotebook.OccurrenceNormalization.normalize_length
#print axioms OpenNotebook.OccurrenceNormalization.links_length_le
#print axioms OpenNotebook.OccurrenceNormalization.occ_normalize
#print axioms OpenNotebook.OccurrenceNormalization.occ_normalize_le
#print axioms OpenNotebook.OccurrenceNormalization.occ_normalize_pos
#print axioms OpenNotebook.OccurrenceNormalization.normalize_range
#print axioms OpenNotebook.NormalizationRecovery.normalize_pairwise
#print axioms OpenNotebook.NormalizationRecovery.shared_pin
#print axioms OpenNotebook.NormalizationRecovery.normalize_nodup
#print axioms OpenNotebook.NormalizationRecovery.normalize_shared_le
#print axioms OpenNotebook.NormalizationRecovery.normalize_share_two
#print axioms OpenNotebook.NormalizationRecovery.triangle_is_pin
#print axioms OpenNotebook.NormalizationRecovery.pin_triangle
#print axioms OpenNotebook.NormalizationRecovery.outside_counts
#print axioms OpenNotebook.NormalizationRecovery.external_rows
#print axioms OpenNotebook.NormalizationRecovery.rebuilt_iff
#print axioms OpenNotebook.NormalizationRecovery.linked_iff
#print axioms OpenNotebook.NormalizationRecovery.rep_least
#print axioms OpenNotebook.NormalizationRecovery.decode_rebuilt
#print axioms OpenNotebook.NormalizationRecovery.firstSlot_inj
#print axioms OpenNotebook.MatchingRun.step_eq
#print axioms OpenNotebook.MatchingRun.zero_column
#print axioms OpenNotebook.MatchingRun.accepted_tuples
#print axioms OpenNotebook.MatchingRun.column_table
#print axioms OpenNotebook.MatchingRun.oneCol_eq
#print axioms OpenNotebook.MatchingRun.one_column
#print axioms OpenNotebook.MatchingRun.off_code
#print axioms OpenNotebook.MatchingRun.length_chain
#print axioms OpenNotebook.MatchingRun.chain_bound
#print axioms OpenNotebook.MatchingRun.chain_split
#print axioms OpenNotebook.MatchingRun.column_spec
#print axioms OpenNotebook.MatchingRun.chain_spec
#print axioms OpenNotebook.MatchingRun.run_carry
#print axioms OpenNotebook.MatchingRun.zero_run
#print axioms OpenNotebook.ResidualExamples.nine_cycle_table
#print axioms OpenNotebook.ResidualExamples.nine_slots
#print axioms OpenNotebook.ResidualExamples.k23_table
#print axioms OpenNotebook.ResidualExamples.comp_sum
#print axioms OpenNotebook.ResidualExamples.replace_iff
#print axioms OpenNotebook.ResidualExamples.replace_rows
#print axioms OpenNotebook.ResidualExamples.cyclic_counts
#print axioms OpenNotebook.ResidualExamples.every_third
#print axioms OpenNotebook.ResidualExamples.cyclic_sum
#print axioms OpenNotebook.ResidualExamples.k4_system
#print axioms OpenNotebook.ResidualExamples.collapse_changes_answer
#print axioms OpenNotebook.SignatureBound.no_two
#print axioms OpenNotebook.SignatureBound.one_switch
#print axioms OpenNotebook.SignatureBound.witness_valid
#print axioms OpenNotebook.SignatureBound.union_bound
#print axioms OpenNotebook.MatchingExchange.exchange
#print axioms OpenNotebook.MatchingExchange.pm_card
#print axioms OpenNotebook.MatchingExchange.feasible_parity
#print axioms OpenNotebook.MatchingExchange.signature_exchange
#print axioms OpenNotebook.MatchingExchange.exchange_comp
#print axioms OpenNotebook.MatchingExchange.matching_bound
#print axioms OpenNotebook.SignatureConstruction.graph_simple
#print axioms OpenNotebook.SignatureConstruction.sig_iff
#print axioms OpenNotebook.SignatureConstruction.exact_union
#print axioms OpenNotebook.SignatureConstruction.exactly_L
#print axioms OpenNotebook.ThreePaths.unmarked_independent
#print axioms OpenNotebook.ThreePaths.prefix_law
#print axioms OpenNotebook.ThreePaths.exactly_one_mark
#print axioms OpenNotebook.ThreePaths.path_iff
#print axioms OpenNotebook.ThreePaths.unique_matching
#print axioms OpenNotebook.ThreePaths.complementary
#print axioms OpenNotebook.ThreePaths.not_forced
#print axioms OpenNotebook.ThreePaths.shared_marks
#print axioms OpenNotebook.SlackPropagation.nu_exists
#print axioms OpenNotebook.SlackPropagation.nu_erase_le
#print axioms OpenNotebook.SlackPropagation.nu_erase
#print axioms OpenNotebook.SlackPropagation.nu_pair
#print axioms OpenNotebook.SlackPropagation.nu_insert
#print axioms OpenNotebook.SlackPropagation.internal_edge
#print axioms OpenNotebook.SlackPropagation.one_marked
#print axioms OpenNotebook.SlackPropagation.move_mark
#print axioms OpenNotebook.SlackPropagation.slack_internal
#print axioms OpenNotebook.SlackPropagation.slack_one_marked
#print axioms OpenNotebook.SlackPropagation.slack_both_marked
#print axioms OpenNotebook.SlackPropagation.slack_move_mark
#print axioms OpenNotebook.DeficiencyBound.tot_cov_weighted
#print axioms OpenNotebook.DeficiencyBound.inside_matching
#print axioms OpenNotebook.DeficiencyBound.marks_bound
#print axioms OpenNotebook.DeficiencyBound.true_bound
#print axioms OpenNotebook.CapacityForms.rational_form
#print axioms OpenNotebook.CapacityForms.floor_form
#print axioms OpenNotebook.CapacityForms.padded_floor_form
#print axioms OpenNotebook.SwitchRelations.required_word
#print axioms OpenNotebook.SwitchRelations.count_eq
#print axioms OpenNotebook.SwitchRelations.exact_one
#print axioms OpenNotebook.SwitchRelations.witness_233
#print axioms OpenNotebook.SwitchRelations.witness_211
#print axioms OpenNotebook.SwitchRelations.witness_431
#print axioms OpenNotebook.SwitchRelations.integer_closure
#print axioms OpenNotebook.SwitchRelations.intClosed_of_selection
#print axioms OpenNotebook.SwitchRelations.not_pairwise
#print axioms OpenNotebook.SwitchRelations.splice_count
#print axioms OpenNotebook.SwitchRelations.splice_total
#print axioms OpenNotebook.SwitchRelations.splice_equated
#print axioms OpenNotebook.SwitchRelations.share_first
#print axioms OpenNotebook.SwitchRelations.share_second
#print axioms OpenNotebook.SwitchRelations.share_third
#print axioms OpenNotebook.ExactOneLayout.segment_outputs
#print axioms OpenNotebook.ExactOneLayout.segment_iff
#print axioms OpenNotebook.ExactOneLayout.acceptance
#print axioms OpenNotebook.ExactOneLayout.segment_unique
#print axioms OpenNotebook.ExactOneLayout.guard_early_edges
#print axioms OpenNotebook.ExactOneLayout.guard_late_edges
#print axioms OpenNotebook.ExactOneLayout.guard_iff
#print axioms OpenNotebook.ExactOneLayout.anchored_iff
#print axioms OpenNotebook.ExactOneLayout.anchored_count
#print axioms OpenNotebook.ExactOneLayout.layout_iff
#print axioms OpenNotebook.ExactOneLayout.layout_count_le
#print axioms OpenNotebook.ExactOneLayout.encode_iff
#print axioms OpenNotebook.ExactOneLayout.encode_decode
#print axioms OpenNotebook.ExactOneLayout.layout_length
#print axioms OpenNotebook.CarryPin.cyclic_triples
#print axioms OpenNotebook.CarryPin.spurious_solution
#print axioms OpenNotebook.CarryPin.spurious_carries
#print axioms OpenNotebook.CarryPin.spurious_boundaries
#print axioms OpenNotebook.CarryPin.pinned_excludes
#print axioms OpenNotebook.CarryPin.pin_zero
#print axioms OpenNotebook.CarryPin.pin_one
#print axioms OpenNotebook.CarryProfiles.requiredAt_fun
#print axioms OpenNotebook.CarryProfiles.carryFeasible_fun
#print axioms OpenNotebook.IdentityMatrix.pair_degrees
#print axioms OpenNotebook.IdentityMatrix.types_accept
#print axioms OpenNotebook.IdentityMatrix.type_words
#print axioms OpenNotebook.IdentityMatrix.outputs
#print axioms OpenNotebook.IdentityMatrix.identity
#print axioms OpenNotebook.IdentityMatrix.identity_count
#print axioms OpenNotebook.IdentityMatrix.order_perm
#print axioms OpenNotebook.IdentityMatrix.profile_feasible
#print axioms OpenNotebook.IdentityMatrix.required_word
#print axioms OpenNotebook.IdentityMatrix.identity_count_sel
#print axioms OpenNotebook.IdentityMatrix.extends_iff
#print axioms OpenNotebook.IdentityMatrix.solutions
#print axioms OpenNotebook.IdentityMatrix.distinct_rows
#print axioms OpenNotebook.IdentityMatrix.label_bound_of
#print axioms OpenNotebook.IdentityMatrix.rect_bound_of
#print axioms OpenNotebook.IdentityMatrix.label_bound
#print axioms OpenNotebook.IdentityMatrix.rect_bound
#print axioms OpenNotebook.CarryProfiles.propagate_cycle
#print axioms OpenNotebook.CarryProfiles.eq_propagate
#print axioms OpenNotebook.SmallSharpCut.order_eq
#print axioms OpenNotebook.SmallSharpCut.target_eq
#print axioms OpenNotebook.SmallSharpCut.cut_edges
#print axioms OpenNotebook.SmallSharpCut.viable_iff
#print axioms OpenNotebook.SmallSharpCut.viable_solutions
#print axioms OpenNotebook.SmallSharpCut.solution_total
#print axioms OpenNotebook.SmallSharpCut.weights_distinct
#print axioms OpenNotebook.SmallSharpCut.weights_below
#print axioms OpenNotebook.SmallSharpCut.common_pairs
#print axioms OpenNotebook.SmallSharpCut.bipartite
#print axioms OpenNotebook.SmallSharpCut.subcubic
#print axioms OpenNotebook.SmallSharpCut.pages
#print axioms OpenNotebook.EulerInstance.walk_cut
#print axioms OpenNotebook.EulerInstance.mem_euler
#print axioms OpenNotebook.EulerInstance.pathEdges_append
#print axioms OpenNotebook.GroupedInstance.order_perm
#print axioms OpenNotebook.GroupedInstance.runOf_col
#print axioms OpenNotebook.GroupedInstance.runGraph_cut
#print axioms OpenNotebook.GroupedInstance.dup_solution
#print axioms OpenNotebook.GroupedInstance.cycleDegrees_pairSel
#print axioms OpenNotebook.SeparationInstance.euler_sub
#print axioms OpenNotebook.SeparationInstance.length_euler
#print axioms OpenNotebook.SeparationInstance.departures_quotient
#print axioms OpenNotebook.SeparationInstance.visits_quotient
#print axioms OpenNotebook.SeparationInstance.quotient_widths
#print axioms OpenNotebook.SeparationInstance.visits_solution
#print axioms OpenNotebook.SeparationInstance.height_nine
#print axioms OpenNotebook.TwoRunCertificates.switch_feasible
#print axioms OpenNotebook.TwoRunCertificates.switch_required
#print axioms OpenNotebook.TwoRunCertificates.switch_solution
#print axioms OpenNotebook.TwoRunCertificates.hole_filters
#print axioms OpenNotebook.TwoRunCertificates.hole_seeds
#print axioms OpenNotebook.TwoRunCertificates.hole_not_interval
#print axioms OpenNotebook.TwoRunCertificates.cost_mixed
#print axioms OpenNotebook.TwoRunCertificates.monge_table
#print axioms OpenNotebook.TwoRunCertificates.monge_minors
#print axioms OpenNotebook.TwoRunCertificates.monge_zero_cost
#print axioms OpenNotebook.TwoRunCertificates.gadget_degrees
#print axioms OpenNotebook.TwoRunCertificates.gadget_degrees_one
#print axioms OpenNotebook.TwoRunCertificates.gadget_table
#print axioms OpenNotebook.TwoRunFamilies.coll_internal
#print axioms OpenNotebook.TwoRunFamilies.coll_count
#print axioms OpenNotebook.TwoRunFamilies.coll_signatures
#print axioms OpenNotebook.TwoRunFamilies.coll_closes
#print axioms OpenNotebook.TwoRunFamilies.coll_band
#print axioms OpenNotebook.TwoRunFamilies.coll_collisions
#print axioms OpenNotebook.TwoRunFamilies.coll_solution
#print axioms OpenNotebook.TwoRunFamilies.anchorOrder_perm
#print axioms OpenNotebook.TwoRunFamilies.anchorWord_eq
#print axioms OpenNotebook.TwoRunFamilies.anchor_count
#print axioms OpenNotebook.TwoRunFamilies.anchor_solutions
#print axioms OpenNotebook.TwoRunFamilies.anchor_filters
#print axioms OpenNotebook.TwoRunFamilies.closes_of_selection
#print axioms OpenNotebook.TwoRunFamilies.switchCarries_inj
#print axioms OpenNotebook.TwoRunFamilies.internal_eq
#print axioms OpenNotebook.TwoRunHoles.rowOrder_perm
#print axioms OpenNotebook.TwoRunHoles.rowWord_eq
#print axioms OpenNotebook.TwoRunHoles.active_table
#print axioms OpenNotebook.TwoRunHoles.row_ps
#print axioms OpenNotebook.TwoRunHoles.row_count
#print axioms OpenNotebook.TwoRunHoles.row_count_k
#print axioms OpenNotebook.TwoRunHoles.row_subset
#print axioms OpenNotebook.TwoRunHoles.row_total
#print axioms OpenNotebook.TwoRunHoles.row_filters
#print axioms OpenNotebook.TwoRunHoles.row_intervals
#print axioms OpenNotebook.TwoRunHoles.row_solutions
#print axioms OpenNotebook.ConsecutiveAnchors.ps_word
#print axioms OpenNotebook.ConsecutiveAnchors.anchor_lemma
#print axioms OpenNotebook.ConsecutiveAnchors.single_anchor
#print axioms OpenNotebook.ConsecutiveAnchors.no_anchor
#print axioms OpenNotebook.ConsecutiveAnchors.exists_word
#print axioms OpenNotebook.ConsecutiveAnchors.anchor_subsets
#print axioms OpenNotebook.ReturnExcursions.excOrder_perm
#print axioms OpenNotebook.ReturnExcursions.excWord_eq
#print axioms OpenNotebook.ReturnExcursions.exc_ps
#print axioms OpenNotebook.ReturnExcursions.exc_count
#print axioms OpenNotebook.ReturnExcursions.exc_total
#print axioms OpenNotebook.ReturnExcursions.exc_pattern
#print axioms OpenNotebook.ReturnExcursions.altSum_excOrder
#print axioms OpenNotebook.ReturnExcursions.exc_split
#print axioms OpenNotebook.ReturnExcursions.sigA_low
#print axioms OpenNotebook.ReturnExcursions.sigB_low
#print axioms OpenNotebook.ReturnExcursions.sigA_tail
#print axioms OpenNotebook.ReturnExcursions.sigB_tail
#print axioms OpenNotebook.ReturnExcursions.exc_signatures
#print axioms OpenNotebook.ReturnExcursions.exc_filters
#print axioms OpenNotebook.ReturnExcursions.count_le_one
#print axioms OpenNotebook.ReturnExcursions.inClass_iff
#print axioms OpenNotebook.ReturnExcursions.class_gap
#print axioms OpenNotebook.TwoRunThresholds.thrOrder_perm
#print axioms OpenNotebook.TwoRunThresholds.thr_arc
#print axioms OpenNotebook.TwoRunThresholds.thrWord_eq
#print axioms OpenNotebook.TwoRunThresholds.ps_gap
#print axioms OpenNotebook.TwoRunThresholds.thr_gap
#print axioms OpenNotebook.TwoRunThresholds.thr_cells
#print axioms OpenNotebook.TwoRunThresholds.thr_designated
#print axioms OpenNotebook.ThresholdGadgets.gadOrder_perm
#print axioms OpenNotebook.ThresholdGadgets.map_rank
#print axioms OpenNotebook.ThresholdGadgets.gadget_block
#print axioms OpenNotebook.ThresholdGadgets.gadWord_eq
#print axioms OpenNotebook.ThresholdGadgets.ps_gadget
#print axioms OpenNotebook.ThresholdGadgets.gad_segments
#print axioms OpenNotebook.ThresholdGadgets.gad_ps
#print axioms OpenNotebook.ThresholdGadgets.gad_count
#print axioms OpenNotebook.ThresholdGadgets.gad_signatures
#print axioms OpenNotebook.ThresholdGadgets.rowLen_iff
#print axioms OpenNotebook.ThresholdGadgets.gad_rows
#print axioms OpenNotebook.ThresholdGadgets.gad_total
#print axioms OpenNotebook.ThresholdGadgets.gad_solutions
#print axioms OpenNotebook.ThresholdGadgets.realize
#print axioms OpenNotebook.BalancedSignatures.balOrder_perm
#print axioms OpenNotebook.BalancedSignatures.altSum_balOrder
#print axioms OpenNotebook.BalancedSignatures.bal_signatures
#print axioms OpenNotebook.BalancedSignatures.bal_internal
#print axioms OpenNotebook.BalancedSignatures.bal_twice
#print axioms OpenNotebook.BalancedSignatures.bal_closure
#print axioms OpenNotebook.FourRectangles.fourOrder_perm
#print axioms OpenNotebook.FourRectangles.fourWord_eq
#print axioms OpenNotebook.FourRectangles.four_ps
#print axioms OpenNotebook.FourRectangles.four_count
#print axioms OpenNotebook.FourRectangles.four_total
#print axioms OpenNotebook.FourRectangles.four_solutions
#print axioms OpenNotebook.FourRectangles.four_signatures
#print axioms OpenNotebook.FourRectangles.four_no_pin
#print axioms OpenNotebook.FourRectangles.four_width
#print axioms OpenNotebook.FourRectangles.four_segments
