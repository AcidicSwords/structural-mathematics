import SpectralCertificates.Applications.LaplacianEnergy
import Lean.Replay

/-! Independent audit of the exact matrix identity used by the real NetworkX
application.  Replay checks every safe imported project declaration against a
fresh environment containing only the pinned Mathlib. -/

#check SpectralCertificates.Applications.LaplacianEnergy.energy_drop
#print axioms SpectralCertificates.Applications.LaplacianEnergy.energy_drop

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
  logInfo m!"Laplacian energy kernel replay passed for {project.size} project declarations over the pinned Mathlib."
