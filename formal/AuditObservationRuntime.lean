import SpectralCertificates.Runtime.ObservationTable
import Lean.Replay

/-! Opt-in audit for the observation runtime extension.  The historical
Workbench audit and its proof index remain unchanged.  The seven public
statements are printed, and every safe imported project declaration is checked
again in a fresh environment containing only the pinned Mathlib. -/

#check SpectralCertificates.ObservationTable.run_image
#print axioms SpectralCertificates.ObservationTable.run_image
#check SpectralCertificates.ObservationTable.checked_iff
#print axioms SpectralCertificates.ObservationTable.checked_iff
#check SpectralCertificates.ObservationTable.digit_bounds
#print axioms SpectralCertificates.ObservationTable.digit_bounds
#check SpectralCertificates.ObservationTable.carrier_complete
#print axioms SpectralCertificates.ObservationTable.carrier_complete
#check SpectralCertificates.ObservationTable.image_representative
#print axioms SpectralCertificates.ObservationTable.image_representative
#check SpectralCertificates.ObservationTable.table_sound
#print axioms SpectralCertificates.ObservationTable.table_sound
#check SpectralCertificates.ObservationTable.check_sound
#print axioms SpectralCertificates.ObservationTable.check_sound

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
  logInfo m!"Runtime kernel replay passed for {project.size} project declarations over the pinned Mathlib."
  -- Only this extension's direct dependencies are printed; the entire imported
  -- project has already been checked above, including its transitive axioms.
  for name in (project.toList.map Prod.fst).mergeSort Name.lt do
    if (`SpectralCertificates.ObservationTable).isPrefixOf name then
      if let .thmInfo _ := project[name]! then
        let deps := (project[name]!.getUsedConstantsAsSet.toList.filter project.contains).mergeSort Name.lt
        logInfo m!"runtime-deps {name} {deps}"
