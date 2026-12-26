import V6
import Lean.Compiler.Old
import Lean.Util.CollectAxioms
open Lean

set_option maxHeartbeats 0
run_cmd
  let env ← getEnv
  let mut acc : Lean.CollectAxioms.State := {}
  let mut lifted := 0
  let mut specialized := 0
  let mut num := 0
  let mut mods := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if modName.toString.startsWith "V6." then
      mods := mods + 1
      for ci in md.constants do
        if let .axiomInfo _ := ci then
          if Lean.Compiler.isEagerLambdaLiftingName ci.name then
            lifted := lifted + 1
          else
            let .str _ suffix := ci.name | throwError "Unexpected declaration {ci.name}"
            unless suffix.startsWith "_spec_" && (ci.name.toString.splitOn "._at.").length == 2 do
              throwError "Unexpected declaration {ci.name}"
            specialized := specialized + 1
        -- No exemptions in the dependency test below, including compiler names.
        if let .thmInfo _ := ci then
          num := num + 1
          acc := (((Lean.CollectAxioms.collect ci.name).run env).run acc).2
  unless mods == 590 && num > 0 do throwError "Unexpected coverage {mods} modules {num} theorem declarations"
  for ax in acc.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected dependency {ax}"
  logInfo m!"Compiler metadata entries for lambda lifting {lifted} and specialization {specialized}. None is allowed as a theorem dependency."
  logInfo m!"Audit passed. Modules {mods}, theorem declarations including generated auxiliaries {num}, axiom dependencies {acc.axioms}."



