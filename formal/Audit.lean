import SpectralCertificates.Workbench
import Lean.Replay

/-! Print every authored library theorem and its transitive axioms. Then check
the compiled declarations again in a fresh environment importing only Mathlib. -/

#check SpectralCertificates.span_invariant
#print axioms SpectralCertificates.span_invariant
#check SpectralCertificates.run_mem
#print axioms SpectralCertificates.run_mem
#check SpectralCertificates.dimension_plateau
#print axioms SpectralCertificates.dimension_plateau
#check SpectralCertificates.inactive_cannot_win
#print axioms SpectralCertificates.inactive_cannot_win
#check SpectralCertificates.matching_bounds
#print axioms SpectralCertificates.matching_bounds
#check SpectralCertificates.separates
#print axioms SpectralCertificates.separates
#check SpectralCertificates.convex_bound
#print axioms SpectralCertificates.convex_bound
#check SpectralCertificates.block_violation
#print axioms SpectralCertificates.block_violation
#check SpectralCertificates.threshold_conserved
#print axioms SpectralCertificates.threshold_conserved
#check SpectralCertificates.rankOne_mul_entry
#print axioms SpectralCertificates.rankOne_mul_entry
#check SpectralCertificates.potential_path
#print axioms SpectralCertificates.potential_path
#check SpectralCertificates.potential_cycle
#print axioms SpectralCertificates.potential_cycle
#check SpectralCertificates.uniform_threshold
#print axioms SpectralCertificates.uniform_threshold
#check SpectralCertificates.homogenize_scalar
#print axioms SpectralCertificates.homogenize_scalar
#check SpectralCertificates.gap_survives
#print axioms SpectralCertificates.gap_survives
#check SpectralCertificates.return_factor
#print axioms SpectralCertificates.return_factor
#check SpectralCertificates.port_trace
#print axioms SpectralCertificates.port_trace
#check SpectralCertificates.probe_postcompose
#print axioms SpectralCertificates.probe_postcompose

#check SpectralCertificates.Compression.product_forward
#print axioms SpectralCertificates.Compression.product_forward
#check SpectralCertificates.Compression.product_equiv
#print axioms SpectralCertificates.Compression.product_equiv
#check SpectralCertificates.Compression.nonzero_convolution
#print axioms SpectralCertificates.Compression.nonzero_convolution

#check SpectralCertificates.Horizon.run_append
#print axioms SpectralCertificates.Horizon.run_append
#check SpectralCertificates.Horizon.layer_mono
#print axioms SpectralCertificates.Horizon.layer_mono
#check SpectralCertificates.Horizon.step_mem
#print axioms SpectralCertificates.Horizon.step_mem
#check SpectralCertificates.Horizon.top_of_plateau
#print axioms SpectralCertificates.Horizon.top_of_plateau
#check SpectralCertificates.Horizon.field_horizon
#print axioms SpectralCertificates.Horizon.field_horizon
#check SpectralCertificates.Horizon.local_horizon
#print axioms SpectralCertificates.Horizon.local_horizon

#check SpectralCertificates.Compression.probeEquiv_iff_map_eq
#print axioms SpectralCertificates.Compression.probeEquiv_iff_map_eq
#check SpectralCertificates.Compression.probeEquiv_span
#print axioms SpectralCertificates.Compression.probeEquiv_span
#check SpectralCertificates.Compression.probeEquiv_spanProduct
#print axioms SpectralCertificates.Compression.probeEquiv_spanProduct
#check SpectralCertificates.Compression.probeEquiv_sup
#print axioms SpectralCertificates.Compression.probeEquiv_sup
#check SpectralCertificates.Compression.probeEquiv_iSup
#print axioms SpectralCertificates.Compression.probeEquiv_iSup
#check SpectralCertificates.Compression.mem_probeHull
#print axioms SpectralCertificates.Compression.mem_probeHull
#check SpectralCertificates.Compression.le_probeHull
#print axioms SpectralCertificates.Compression.le_probeHull
#check SpectralCertificates.Compression.probeHull_equiv
#print axioms SpectralCertificates.Compression.probeHull_equiv
#check SpectralCertificates.Compression.le_probeHull_of_equiv
#print axioms SpectralCertificates.Compression.le_probeHull_of_equiv
#check SpectralCertificates.Compression.probeHull_idem
#print axioms SpectralCertificates.Compression.probeHull_idem
#check SpectralCertificates.Compression.probeHull_zeroRows
#print axioms SpectralCertificates.Compression.probeHull_zeroRows
#check SpectralCertificates.Compression.direct_context_of_words
#print axioms SpectralCertificates.Compression.direct_context_of_words

#check SpectralCertificates.Switching.variants_subset_actual
#print axioms SpectralCertificates.Switching.variants_subset_actual
#check SpectralCertificates.Switching.letter_spans
#print axioms SpectralCertificates.Switching.letter_spans
#check SpectralCertificates.Switching.products_mono
#print axioms SpectralCertificates.Switching.products_mono
#check SpectralCertificates.Switching.products_finite
#print axioms SpectralCertificates.Switching.products_finite
#check SpectralCertificates.Switching.products_nonempty
#print axioms SpectralCertificates.Switching.products_nonempty
#check SpectralCertificates.Switching.word_span_congr
#print axioms SpectralCertificates.Switching.word_span_congr
#check SpectralCertificates.Switching.mem_integers
#print axioms SpectralCertificates.Switching.mem_integers
#check SpectralCertificates.Switching.le_entryOrder_iff
#print axioms SpectralCertificates.Switching.le_entryOrder_iff
#check SpectralCertificates.Switching.bounds_of_equal_spans
#print axioms SpectralCertificates.Switching.bounds_of_equal_spans
#check SpectralCertificates.Switching.switching_minimum
#print axioms SpectralCertificates.Switching.switching_minimum
#check SpectralCertificates.Switching.tag_normalization
#print axioms SpectralCertificates.Switching.tag_normalization

#check SpectralCertificates.Switching.rationalOrder_prime
#print axioms SpectralCertificates.Switching.rationalOrder_prime
#check SpectralCertificates.Switching.unit_power_value
#print axioms SpectralCertificates.Switching.unit_power_value
#check SpectralCertificates.Switching.parent_and_port_values
#print axioms SpectralCertificates.Switching.parent_and_port_values
#check SpectralCertificates.Switching.entryOrder_eq_top
#print axioms SpectralCertificates.Switching.entryOrder_eq_top
#check SpectralCertificates.Switching.scale_actual
#print axioms SpectralCertificates.Switching.scale_actual
#check SpectralCertificates.Switching.scale_products
#print axioms SpectralCertificates.Switching.scale_products
#check SpectralCertificates.Switching.switching_minimum_between
#print axioms SpectralCertificates.Switching.switching_minimum_between
#check SpectralCertificates.Switching.restricted_between
#print axioms SpectralCertificates.Switching.restricted_between
#check SpectralCertificates.Switching.scale_restricted
#print axioms SpectralCertificates.Switching.scale_restricted
#check SpectralCertificates.Switching.normalize_rankOne
#print axioms SpectralCertificates.Switching.normalize_rankOne
#check SpectralCertificates.Switching.tagged_rankOne_minimum
#print axioms SpectralCertificates.Switching.tagged_rankOne_minimum
#check SpectralCertificates.Switching.uniform_bounds_between
#print axioms SpectralCertificates.Switching.uniform_bounds_between
#check SpectralCertificates.Switching.branch_replacement
#print axioms SpectralCertificates.Switching.branch_replacement
#check SpectralCertificates.Switching.replace_marked_word
#print axioms SpectralCertificates.Switching.replace_marked_word
#check SpectralCertificates.Switching.tied_choice_breaker
#print axioms SpectralCertificates.Switching.tied_choice_breaker

#check SpectralCertificates.Compression.spanProduct_eq_map₂
#print axioms SpectralCertificates.Compression.spanProduct_eq_map₂
#check SpectralCertificates.Compression.spanProduct_span
#print axioms SpectralCertificates.Compression.spanProduct_span
#check SpectralCertificates.Compression.rawProd_assoc
#print axioms SpectralCertificates.Compression.rawProd_assoc
#check SpectralCertificates.Compression.spanProduct_assoc
#print axioms SpectralCertificates.Compression.spanProduct_assoc
#check SpectralCertificates.Compression.spanProduct_iSup_left
#print axioms SpectralCertificates.Compression.spanProduct_iSup_left
#check SpectralCertificates.Compression.spanProduct_iSup_right
#print axioms SpectralCertificates.Compression.spanProduct_iSup_right
#check SpectralCertificates.Compression.spanProduct_one_left
#print axioms SpectralCertificates.Compression.spanProduct_one_left
#check SpectralCertificates.Compression.spanProduct_square
#print axioms SpectralCertificates.Compression.spanProduct_square

#check SpectralCertificates.Returns.marks_prefix
#print axioms SpectralCertificates.Returns.marks_prefix
#check SpectralCertificates.Returns.no_mark_split
#print axioms SpectralCertificates.Returns.no_mark_split
#check SpectralCertificates.Returns.first_mark_split
#print axioms SpectralCertificates.Returns.first_mark_split
#check SpectralCertificates.Returns.scaled_factor
#print axioms SpectralCertificates.Returns.scaled_factor
#check SpectralCertificates.Returns.value_prefix
#print axioms SpectralCertificates.Returns.value_prefix
#check SpectralCertificates.Returns.exactSet_zero
#print axioms SpectralCertificates.Returns.exactSet_zero
#check SpectralCertificates.Returns.exactSet_succ
#print axioms SpectralCertificates.Returns.exactSet_succ
#check SpectralCertificates.Returns.exactModule_zero
#print axioms SpectralCertificates.Returns.exactModule_zero
#check SpectralCertificates.Returns.exactModule_succ
#print axioms SpectralCertificates.Returns.exactModule_succ
#check SpectralCertificates.Returns.tailModule_power
#print axioms SpectralCertificates.Returns.tailModule_power
#check SpectralCertificates.Returns.marked_word_module
#print axioms SpectralCertificates.Returns.marked_word_module
#check SpectralCertificates.Returns.all_word_module
#print axioms SpectralCertificates.Returns.all_word_module

#check SpectralCertificates.Historical.no_path_mass
#print axioms SpectralCertificates.Historical.no_path_mass
#check SpectralCertificates.Historical.pathGain_curve
#print axioms SpectralCertificates.Historical.pathGain_curve
#check SpectralCertificates.Historical.pathGain_unbounded
#print axioms SpectralCertificates.Historical.pathGain_unbounded
#check SpectralCertificates.Historical.restore_signed_cost
#print axioms SpectralCertificates.Historical.restore_signed_cost
#check SpectralCertificates.Historical.signed_gap_invariant
#print axioms SpectralCertificates.Historical.signed_gap_invariant
#check SpectralCertificates.Historical.involution_breaker
#print axioms SpectralCertificates.Historical.involution_breaker

open Lean in
run_cmd
  let header := (← getEnv).header
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut project : Std.HashMap Name ConstantInfo := {}
  for i in [:header.moduleNames.size] do
    if (`SpectralCertificates).isPrefixOf header.moduleNames[i]! then
      for info in header.moduleData[i]!.constants do
        unless info.isUnsafe || info.isPartial do
          let axioms ← collectAxioms info.name
          for ax in axioms do
            unless allowed.contains ax do
              throwError "{info.name} depends on unexpected axiom {ax}"
          project := project.insert info.name info
  if project.isEmpty then throwError "no project declarations found"
  let base ← importModules #[{ module := `Mathlib }] {}
  let checked ← Environment.replay project base
  for (name, _) in project.toList do
    if base.contains name || !checked.contains name then
      throwError "kernel replay did not introduce {name}"
  logInfo m!"Kernel replay passed for {project.size} project declarations over the pinned Mathlib."
  for name in (project.toList.map Prod.fst).mergeSort Name.lt do
    let deps := (project[name]!.getUsedConstantsAsSet.toList.filter project.contains).mergeSort Name.lt
    logInfo m!"project-deps {name} {deps}"

